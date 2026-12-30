import EntropyFormula1324.StationaryLower.Condition
import EntropyFormula1324.TraceIdentities.Examples
import Mathlib.Algebra.Ring.Periodic
import Mathlib.MeasureTheory.Measure.DiracProba

/-! # A matching mixture of two nonmatching periodic laws

The two shuffles have the same order of rows. Interchanging the two
contours exchanges the conditioned sign laws, even after choosing a phase.
-/

noncomputable section
open MeasureTheory
namespace EntropyFormula1324.PaperExamples
open RowLaw StationaryLower Bundle.Letter
open ReflectedEdge (avg avg_const uniform)
open TraceIdentities.Small (choice_legal shape)

private def firstTile : Tile 2 where
  letters := [c,d,a,c,d,a,b,b]
  legal := choice_legal true false [false,true,false,true] (by decide)
  counts := by intro i s; fin_cases i <;> cases s <;> rfl

private def secondTile : Tile 2 where
  letters := [c,c,d,a,b,d,a,b]
  legal := choice_legal false true [false,true,false,true] (by decide)
  counts := by intro i s; fin_cases i <;> cases s <;> rfl

variable {k m : ℕ} [NeZero m]

private def cyclic (w : Word k m) : W k :=
  fun n ↦ w ⟨n % m, Nat.mod_lt _ (NeZero.pos _)⟩

private theorem cyclic_prepend (w : Word k m) :
    prepend w (cyclic w) = cyclic w := by
  funext n
  by_cases h : n < m
  · simp [prepend, h, cyclic, Nat.mod_eq_of_lt h]
  · simp only [prepend, dite_eq_right h, cyclic]
    exact congrArg w (Fin.ext (Nat.mod_eq_sub_mod (Nat.le_of_not_lt h)).symm)

private theorem cyclic_fixed (w : Word k m) :
    diracProba (cyclic w) = step (uniform Unit) (fun _ ↦ w) (diracProba (cyclic w)) := by
  apply law_ext
  intro n v
  unfold prob
  rw [mass_step _ _ _ (clopen_cyl v).2.measurableSet, avg_const]
  by_cases h : cyclic w ∈ cyl v <;>
    simp [mass, Measure.real, Set.indicator, cyclic_prepend, h]

private def component (u : Tile 2) : domain :=
  joined (u := fun _ : Unit ↦ u) (cyclic_fixed u.block)

private theorem component_support (u : Tile 2) :
    ∀ᵐ x ∂((component u).val : Measure (W 4)), Function.Periodic x 8 ∧
      ∃ t, StationaryLower.read (shift t x) 8 = u.letters := by
  let x := cyclic u.block
  have period : Function.Periodic x 8 := by
    intro j
    change u.block ⟨(j + 8) % 8, _⟩ = u.block ⟨j % 8, _⟩
    exact congrArg u.block (Fin.ext (Nat.add_mod_right j 8))
  change ∀ᵐ y ∂(phase 8 (diracProba x) : Measure (W 4)), _
  simp only [phase, mix, ProbabilityMeasure.coe_mk, Measure.ae_sum_iff]
  intro j
  apply Measure.ae_smul_measure
  rw [ProbabilityMeasure.toMeasure_map]
  change ∀ᵐ y ∂((Measure.dirac x).map (shift j.val)), _
  rw [Measure.map_dirac' (continuous_shift _).measurable, ae_dirac_eq,
    Filter.eventually_pure]
  refine ⟨fun n ↦ ?_, 8 - j.val, ?_⟩
  · simp only [shift, ← Nat.add_assoc, period (j.val + n)]
  · have reset : shift 8 x = x := funext fun n ↦ (congrArg x (Nat.add_comm 8 n)).trans (period n)
    rw [shift_add, Nat.add_sub_of_le j.isLt.le, reset]
    exact (congrArg (fun y ↦ StationaryLower.read y 8) (cyclic_prepend u.block).symm).trans
      (u.read_block x)

private def rowLaw (r : Trace.Bits) : Law 2 :=
  phase 4 (diracProba (cyclic (signs 4 r)))

private theorem component_row (u : Tile 2) (i : Fin 2) :
    Q (component u) i = rowLaw (u.track i) := by
  unfold component rowLaw
  rw [conditioned_phase]
  apply congrArg (phase 4)
  exact fixed_unique (by decide)
    (row_fixed (u := fun _ : Unit ↦ u) (cyclic_fixed u.block) i)
    (cyclic_fixed (signs 4 (u.track i)))

-- Zero encodes an opening step. Only the single tree has a pair of
-- consecutive opens, and it has exactly one such start in four phases.
private theorem opens_probability (r : Trace.Bits) :
    prob (rowLaw r) ![0,0] = (4 : ℝ)⁻¹ *
      ∑ j : Fin 4, if pref 2 (shift j.val (cyclic (signs 4 r))) = ![0,0] then 1 else 0 := by
  rw [rowLaw, prob, phase_mass _ _ (clopen_cyl _).2.measurableSet,
    ← Fin.sum_univ_eq_sum_range, Nat.cast_ofNat]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split <;> rename_i h <;> simp [mass, Measure.real, Set.indicator, cyl, h]

private theorem distinct_rows : rowLaw (shape true) ≠ rowLaw (shape false) := by
  have one : ∀ j : Fin 4,
      pref 2 (shift j.val (cyclic (signs 4 (shape true)))) = ![0,0] ↔ j = 0 := by decide
  have none : ∀ j : Fin 4,
      pref 2 (shift j.val (cyclic (signs 4 (shape false)))) ≠ ![0,0] := by decide
  intro h
  have eq := congrArg (fun L ↦ prob L ![0,0]) h
  simp only [opens_probability, one, ite_eq_right (none _)] at eq
  norm_num at eq

private theorem mix_swapped (P₁ P₂ : domain)
    (h₀ : Q P₁ 0 = Q P₂ 1) (h₁ : Q P₁ 1 = Q P₂ 0) :
    ∃ P : domain, P ∈ matching ∧ ∀ B, MeasurableSet B →
      mass P.val B = (mass P₁.val B + mass P₂.val B) / 2 := by
  let M := mix (uniform Bool) (fun b ↦ if b then P₁.val else P₂.val)
  have half (A) : mass M A = (mass P₁.val A + mass P₂.val A) / 2 := by
    unfold M
    rw [mass_mix, avg, Fintype.sum_bool]
    simp [uniform]
    ring
  have ok : M ∈ domain := by
    refine ⟨(stationary_iff M).mpr ?_, ?_, ?_⟩
    · intro n w
      rw [half, (stationary_iff _).mp P₁.property.1 n w,
        (stationary_iff _).mp P₂.property.1 n w]
      exact (half (cyl w)).symm
    · intro a
      rw [half, P₁.property.2.1, P₂.property.2.1]
      norm_num
    · intro n w hw
      change mass M (cyl w) = 0
      rw [half]
      change (prob P₁.val w + prob P₂.val w) / 2 = 0
      rw [P₁.property.2.2 n w hw, P₂.property.2.2 n w hw, add_zero, zero_div]
  let P : domain := ⟨M, ok⟩
  have rows (i : Fin 2) (B) (hb : MeasurableSet B) :
      mass (Q P i) B = (mass (Q P₁ i) B + mass (Q P₂ i) B) / 2 := by
    rw [Q_mass (toUniform P) i hb, Q_mass (toUniform P₁) i hb, Q_mass (toUniform P₂) i hb]
    change 2 * mass M _ = _
    rw [half]
    ring
  refine ⟨P, (matching_iff P).mpr ?_, fun B _ ↦ half B⟩
  apply law_ext
  intro n w
  have hw := (clopen_cyl w).2.measurableSet
  rw [prob, prob, rows 0 _ hw, rows 1 _ hw, h₀, h₁, add_comm]

/-- The two blocks of 2314 and 1423 in the Questions example, each repeated
with uniform phase, give laws in the word domain that separately fail row
matching. Their equal mixture is admissible. Each block occurs contiguously
almost surely in its component, with the starting offset depending on phase. -/
theorem mixture_admissible :
    ∃ P₁ P₂ P : domain, P₁ ∉ matching ∧ P₂ ∉ matching ∧ P ∈ matching ∧
      (∀ B, MeasurableSet B → mass P.val B = (mass P₁.val B + mass P₂.val B) / 2) ∧
      (∀ᵐ x ∂(P₁.val : Measure (W 4)), Function.Periodic x 8 ∧
        ∃ t, StationaryLower.read (shift t x) 8 = [c,d,a,c,d,a,b,b]) ∧
      (∀ᵐ x ∂(P₂.val : Measure (W 4)), Function.Periodic x 8 ∧
        ∃ t, StationaryLower.read (shift t x) 8 = [c,c,d,a,b,d,a,b]) := by
  have l₁ : Q (component firstTile) 0 = rowLaw (shape true) := component_row firstTile 0
  have r₁ : Q (component firstTile) 1 = rowLaw (shape false) := component_row firstTile 1
  have l₂ : Q (component secondTile) 0 = rowLaw (shape false) := component_row secondTile 0
  have r₂ : Q (component secondTile) 1 = rowLaw (shape true) := component_row secondTile 1
  obtain ⟨P, hp, hm⟩ := mix_swapped _ _ (l₁.trans r₂.symm) (r₁.trans l₂.symm)
  refine ⟨component firstTile, component secondTile, P, ?_, ?_, hp, hm,
    component_support firstTile, component_support secondTile⟩
  · rw [matching_iff, l₁, r₁]
    exact distinct_rows
  · rw [matching_iff, l₂, r₂]
    exact distinct_rows.symm

end EntropyFormula1324.PaperExamples
