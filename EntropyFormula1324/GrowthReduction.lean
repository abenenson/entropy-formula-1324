import EntropyFormula1324.Statement
import EntropyFormula1324.Strip
import EntropyFormula1324.RowLaw
import EntropyFormula1324.ProjectedEntropy
import EntropyFormula1324.OrderedDecoder
import EntropyFormula1324.GrowthReduction.Orbit

/-! # Attainment from the coding, scan, clock and stationary variational laws

The first three inputs identify the entire set of feasible values. The last two
locate the maximum on the stationary side, independently of that identification.
-/

noncomputable section
open MeasureTheory
open scoped unitInterval
namespace EntropyFormula1324.GrowthReduction
open RowLaw
open ProjectedEntropy (rate score)

def Fair {k : ℕ} (P : Law k) : Prop :=
  Stationary P ∧ ∀ a : Fin k, mass P {x | x 0 = a} = 1 / (k : ℝ)

def RankIdentities (q : Fin 2 → I → I) (μ : Law 2) : Prop :=
  let r := OrderedDecoder.rank (μ : Measure (W 2))
  (∀ᵐ z ∂(μ : Measure (W 2)).prod lineMeasure, halfLabel (r z) = z.1 0) ∧
  (∀ᵐ z ∂(μ : Measure (W 2)).prod lineMeasure, G q (r z) = r (shift 1 z.1, z.2))

def rowSet (i : Fin 2) : Set I := if i = 0 then rowOne else rowTwo

structure Coding : Prop where
  four : ∀ p, Normalized p → MeasurePreserving (F p) lineMeasure lineMeasure ∧
    ∃ P, HasLaw (A p) P ∧ Fair P ∧ rate P = E p
  binary : ∀ q, Normalized q → MeasurePreserving (G q) lineMeasure lineMeasure ∧
    ∃ μ, HasLaw (B q) μ ∧ Fair μ ∧ rate μ = E q
  realizeFour : ∀ P : Law 4, Fair P → ∃ p, Normalized p ∧ HasLaw (A p) P
  realizeBinary : ∀ μ : Law 2, Fair μ →
    ∃ q, Normalized q ∧ HasLaw (B q) μ ∧ RankIdentities q μ

def Scan : Prop :=
  ∀ (p : Fin 4 → I → I) (P : Law 4), HasLaw (A p) P →
    MeasurePreserving (F p) lineMeasure lineMeasure →
    ((∃ U, RuleThree p U) ↔ ∀ n, ∀ w : Word 4 n, witness w → prob P w = 0)

structure Clocks : Prop where
  initial : ∀ (P : domain) (i : Fin 2) (a : Fin 2), mass (Q P i) {x | x 0 = a} = 1 / 2
  read : ∀ (P : domain) (i : Fin 2) p q Y, HasLaw (A p) P.val →
    MeasurePreserving (F p) lineMeasure lineMeasure →
    RuleTwo p q (rowSet i) Y → Measurable (G q) → HasLaw (B q) (Q P i)
  build : ∀ (P : domain) (i : Fin 2) p q, HasLaw (A p) P.val →
    MeasurePreserving (F p) lineMeasure lineMeasure →
    RankIdentities q (Q P i) → ∃ Y, RuleTwo p q (rowSet i) Y

/-- Uniqueness identifies the rates even for realizations chosen in reverse. -/
theorem score_eq (c : Coding) (P : domain) {p : Fin 4 → I → I} {q : Fin 2 → I → I}
    (hp : Normalized p) (hq : Normalized q) (hA : HasLaw (A p) P.val)
    (hB : HasLaw (B q) (Q P 0)) : score P 0 = 4 * E p - 2 * E q := by
  obtain ⟨R, hR, _, hr⟩ := (c.four p hp).2
  obtain ⟨μ, hμ, _, hs⟩ := (c.binary q hq).2
  rw [score, hB.unique hμ, hA.unique hR, hr, hs]

theorem values_eq_image (c : Coding) (s : Scan) (d : Clocks) :
    values = (fun P : domain ↦ Real.exp (score P 0)) '' matching := by
  ext v
  constructor
  · rintro ⟨p, q, Y₁, Y₂, U, ⟨hp, hq, h₁, hy₁, hy₂, h₃⟩, rfl⟩
    obtain ⟨hf, R, hR, fair, _⟩ := c.four p hp
    have hg := (c.binary q hq).1.measurable
    have pairs := (ruleOne_iff hf.measurable hR).mp h₁
    have scan := (s p R hR hf).mp ⟨U, h₃⟩
    have mem : R ∈ domain := by
      refine ⟨fair.1, ?_, fun n w h ↦ h.elim (pairs n w) (scan n w)⟩
      simpa only [Set.mem_ofPred_eq, RowLaw.initialLetter, Nat.cast_ofNat] using fair.2
    let P : domain := ⟨R, mem⟩
    have first := d.read P 0 p q Y₁ hR hf hy₁ hg
    have second := d.read P 1 p q Y₂ hR hf hy₂ hg
    exact ⟨P, (matching_iff P).mpr (first.unique second),
      congrArg Real.exp (score_eq c P hp hq hR first)⟩
  · rintro ⟨P, hm, rfl⟩
    have fair : Fair P.val := by
      refine ⟨P.property.1, ?_⟩
      simpa only [Set.mem_ofPred_eq, RowLaw.initialLetter, Nat.cast_ofNat] using P.property.2.1
    obtain ⟨p, hp, hA⟩ := c.realizeFour P.val fair
    have hf := (c.four p hp).1
    have h₁ := (ruleOne_iff hf.measurable hA).mpr fun n w h ↦ P.property.2.2 n w (.inl h)
    obtain ⟨U, h₃⟩ := (s p P.val hA hf).mpr fun n w h ↦ P.property.2.2 n w (.inr h)
    have fairQ : Fair (Q P 0) := by
      refine ⟨stationary_Q (toUniform P) 0, ?_⟩
      simpa only [Nat.cast_ofNat] using d.initial P 0
    obtain ⟨q, hq, hB, hr⟩ := c.realizeBinary (Q P 0) fairQ
    have hr' : RankIdentities q (Q P 1) := (matching_iff P).mp hm ▸ hr
    obtain ⟨Y₁, hy₁⟩ := d.build P 0 p q hA hf hr
    obtain ⟨Y₂, hy₂⟩ := d.build P 1 p q hA hf hr'
    exact ⟨p, q, Y₁, Y₂, U, ⟨hp, hq, h₁, hy₁, hy₂, h₃⟩,
      congrArg Real.exp (score_eq c P hp hq hA hB)⟩

def Lower : Prop := ∃ P ∈ matching, Real.log Strip.L ≤ score P 0

def Upper : Prop := ∀ P ∈ matching, score P 0 ≤ Real.log Strip.L

theorem isGreatest_of_bounds (lo : Lower) (hi : Upper) :
    IsGreatest ((fun P : domain ↦ score P 0) '' matching) (Real.log Strip.L) := by
  obtain ⟨P, hp, h⟩ := lo
  refine ⟨⟨P, hp, le_antisymm (hi P hp) h⟩, ?_⟩
  rintro _ ⟨R, hr, rfl⟩
  exact hi R hr

theorem attainment_of_reduction (c : Coding) (s : Scan) (d : Clocks) (lo : Lower) (hi : Upper) :
    EntropyFormula1324.AttainedGrowth := by
  refine ⟨Strip.L, Strip.root_limit, ?_⟩
  rw [values_eq_image c s d]
  obtain ⟨⟨P, hp, he⟩, bound⟩ := isGreatest_of_bounds lo hi
  have e := Real.exp_log Strip.L_pos
  refine ⟨⟨P, hp, (congrArg Real.exp he).trans e⟩, ?_⟩
  rintro _ ⟨R, hr, rfl⟩
  exact (Real.exp_le_exp.mpr (bound ⟨R, hr, rfl⟩)).trans_eq e

end EntropyFormula1324.GrowthReduction
