import EntropyFormula1324.ReverseEntropy.Probabilities
import Mathlib.Probability.Martingale.Convergence

/-! Finite observations of the tail and the increasing filtration they generate. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
namespace EntropyFormula1324.ReverseEntropy
open RowLaw ProjectedEntropy

variable {k n : ℕ} {P : Law k}

/-- The next n letters, starting at position one. -/
def window (n : ℕ) : W k → Word k n := pref n ∘ shift 1

theorem measurable_window (n : ℕ) : Measurable (window (k := k) n) :=
  (continuous_pref n).measurable.comp (continuous_shift 1).measurable

theorem cyl_cons (j : Fin k) (w : Word k n) :
    cyl (k := k) (n := n+1) (Fin.cons j w) = {x | x 0 = j ∧ window n x ∈ ({w} : Set (Word k n))} := by
  ext x
  change pref (n+1) x = Fin.cons j w ↔ x 0 = j ∧ window n x = w
  have e : pref (n+1) x = Fin.cons (x 0) (window n x) := by
    funext i
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero]; rfl
    | succ i =>
      rw [Fin.cons_succ]
      change x (i.val + 1) = x (1 + i.val)
      rw [Nat.add_comm]
  rw [e, Fin.cons_inj]

theorem window_mass (hP : Stationary P) (w : Word k n) :
    mass P (window n ⁻¹' {w}) = prob P w := by
  have hm := Measure.map_apply (μ := (P : Measure (W k))) (continuous_shift 1).measurable
    (clopen_cyl w).2.measurableSet
  rw [hP.map_shift] at hm
  exact congrArg ENNReal.toReal hm.symm

theorem shift_integral (hP : Stationary P) {f : W k → ℝ} (hf : Measurable f) :
    ∫ x, f (shift 1 x) ∂(P : Measure (W k)) = ∫ y, f y ∂(P : Measure (W k)) := by
  have e := integral_map (μ := (P : Measure (W k))) (continuous_shift 1).measurable.aemeasurable
    hf.aestronglyMeasurable
  rw [hP.map_shift] at e
  exact e.symm

/-- Each coordinate of a shorter observation is a coordinate of a longer one. -/
def windows (k : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (W k)) where
  seq n := MeasurableSpace.comap (window n) inferInstance
  mono' := by
    intro m n h
    have hn : Measurable[MeasurableSpace.comap (window (k := k) n) inferInstance]
        (window (k := k) n) := Measurable.of_comap_le le_rfl
    let m' : MeasurableSpace (W k) := MeasurableSpace.comap (window n) inferInstance
    apply Measurable.comap_le
    rw [measurable_pi_iff]
    intro i
    exact hn.eval (a := Fin.castLE h i)
  le' n := (measurable_window n).comap_le

theorem windows_sup (k : ℕ) :
    (⨆ n, windows k n) = MeasurableSpace.comap (shift (k := k) 1) inferInstance := by
  apply le_antisymm
  · refine iSup_le fun n ↦ ?_
    have hs : Measurable[MeasurableSpace.comap (shift (k := k) 1) inferInstance]
        (shift (k := k) 1) := Measurable.of_comap_le le_rfl
    exact ((continuous_pref n).measurable.comp hs).comap_le
  · let m' : MeasurableSpace (W k) := ⨆ n, windows k n
    apply Measurable.comap_le
    rw [measurable_pi_iff]
    intro i
    have hm : Measurable[⨆ n, windows k n] (window (k := k) (i+1)) :=
      Measurable.of_comap_le (le_iSup (fun n ↦ windows k n) (i+1))
    exact hm.eval (a := Fin.last i)

variable [Nonempty (Fin k)]

/-- Joint mass factors even on null cells, without choosing a quotient there. -/
theorem table_cons (hP : Stationary P) (w : Word k n) (j : Fin k) :
    table P (n+1) (Fin.cons j w) = prob P w * given P (window n) w j := by
  have h := measurable_window (k := k) n
  have hw := measurableSet_singleton w
  change mass P (cyl (n := n+1) (Fin.cons j w)) = prob P w * given P (window n) w j
  rw [cyl_cons, ← given_integral P h j hw]
  calc
    _ = ∫ _ in window n ⁻¹' {w}, given P (window n) w j ∂(P : Measure (W k)) := by
      apply setIntegral_congr_fun (h hw)
      intro x hx
      change window n x = w at hx
      exact congrArg (fun z ↦ given P (window n) z j) hx
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, ← window_mass hP w]
      rfl

theorem h_eq_integral (hP : Stationary P) (n : ℕ) :
    Entropy.h (table P) n =
      ∫ x, Entropy.H (given P (window n) (window n x)) ∂(P : Measure (W k)) := by
  let g := fun w ↦ Entropy.H (given P (window n) w)
  have hg : Measurable g := Entropy.continuous_H.measurable.comp (measurable_given P _)
  have hs := shift_integral hP (f := fun y ↦ g (pref n y))
    (hg.comp (continuous_pref n).measurable)
  refine Eq.trans ?_ hs.symm
  rw [pref_mean]
  unfold Entropy.h Entropy.cond
  apply Finset.sum_congr rfl
  intro w _
  simp_rw [table_cons hP]
  rw [Entropy.row_scale, Entropy.row_of_sum_one (given_total P (window n) w)]

/-- Lévy's upward theorem applied to the same letter event at every horizon. -/
theorem given_tendsto (P : Law k) :
    ∀ᵐ x ∂(P : Measure (W k)), Tendsto (fun n ↦ given P (window n) (window n x))
      atTop (𝓝 (reverseProb P (shift 1 x))) := by
  let μ := (P : Measure (W k))
  let Y := fun x : W k ↦ x 0
  have hy : Measurable Y := measurable_pi_apply 0
  have coord (j : Fin k) : ∀ᵐ x ∂μ, Tendsto (fun n ↦ given P (window n) (window n x) j)
      atTop (𝓝 (reverseProb P (shift 1 x) j)) := by
    let A := Y ⁻¹' {j}
    have ht := tendsto_ae_condExp (μ := μ) (ℱ := windows k) (A.indicator fun _ ↦ (1 : ℝ))
    rw [windows_sup] at ht
    have hf (n : ℕ) : (fun x ↦ given P (window n) (window n x) j) =ᵐ[μ]
        μ⟦A | windows k n⟧ :=
      condDistrib_ae_eq_condExp (μ := μ) (measurable_window n) hy (measurableSet_singleton j)
    have he := condDistrib_ae_eq_condExp (μ := μ) (continuous_shift 1).measurable hy
      (measurableSet_singleton j)
    filter_upwards [ht, ae_all_iff.mpr hf, he] with x hx hfin htail
    change reverseProb P (shift 1 x) j = _ at htail
    rw [htail]
    exact hx.congr fun n ↦ (hfin n).symm
  filter_upwards [ae_all_iff.mpr coord] with x hx
  exact tendsto_pi_nhds.mpr hx

end EntropyFormula1324.ReverseEntropy
