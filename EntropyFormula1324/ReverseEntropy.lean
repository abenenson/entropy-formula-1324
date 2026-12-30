import EntropyFormula1324.ReverseEntropy.Windows
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Entropy rate from the reverse letter law

For a stationary sequence, the finite conditional entropies converge both to their
infimum and to the mean entropy of the conditional law given the whole tail.
`IsReverse.rate_eq_integral` identifies these limits for any version of that law.
-/

noncomputable section
open MeasureTheory Filter Topology
namespace EntropyFormula1324.ReverseEntropy
open RowLaw ProjectedEntropy

variable {k : ℕ} {P : Law k} {p : W k → Fin k → ℝ}

theorem rate_eq_integral_reverseProb [Nonempty (Fin k)] (hP : Stationary P) :
    rate P = ∫ y, Entropy.H (reverseProb P y) ∂(P : Measure (W k)) := by
  let F := fun n (x : W k) ↦ Entropy.H (given P (window n) (window n x))
  let f := fun y ↦ Entropy.H (reverseProb P y)
  have hf : Measurable f := Entropy.continuous_H.measurable.comp
    (reverseProb_isReverse hP).measurable
  have hlim : Tendsto (fun n ↦ ∫ x, F n x ∂(P : Measure (W k))) atTop
      (𝓝 (∫ x, f (shift 1 x) ∂(P : Measure (W k)))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Real.log k) ?_
      (integrable_const _) ?_ ?_
    · intro n
      exact (Entropy.continuous_H.measurable.comp
        ((measurable_given P (window n)).comp (measurable_window n))).aestronglyMeasurable
    · intro n
      exact Eventually.of_forall fun x ↦ norm_entropy_le
        (fun j ↦ (given_bounds P (window n) (window n x) j).1)
        (given_total P (window n) (window n x))
    · filter_upwards [given_tendsto P] with x hx
      exact (Entropy.continuous_H.tendsto _).comp hx
  rw [shift_integral hP hf] at hlim
  have hrate : Tendsto (fun n ↦ ∫ x, F n x ∂(P : Measure (W k))) atTop (𝓝 (rate P)) :=
    (arrays hP).h_tendsto.congr (h_eq_integral hP)
  exact tendsto_nhds_unique hrate hlim

/-- The infimum of the finite conditional entropies uses natural logarithms. -/
theorem IsReverse.rate_eq_integral (hp : IsReverse P p) (hP : Stationary P) :
    rate P = ∫ y, Entropy.H (p y) ∂(P : Measure (W k)) := by
  let : Nonempty (Fin k) :=
    (nonempty_of_isProbabilityMeasure (P : Measure (W k))).map fun x ↦ x 0
  refine (rate_eq_integral_reverseProb hP).trans (integral_congr_ae ?_)
  filter_upwards [(reverseProb_isReverse hP).unique hp] with y hy
  exact congrArg Entropy.H hy

theorem exists_reverse_entropy (hP : Stationary P) :
    ∃ p, IsReverse P p ∧ (∀ y, ∑ j, p y j = 1) ∧
      rate P = ∫ y, Entropy.H (p y) ∂(P : Measure (W k)) := by
  obtain ⟨p, hp, ht⟩ := exists_reverse hP
  exact ⟨p, hp, ht, hp.rate_eq_integral hP⟩

/-- For period d + 1 the letter at index d of the tail recovers the first letter. -/
theorem periodic_reverse (hP : Stationary P) (d : ℕ)
    (hd : ∀ᵐ x ∂(P : Measure (W k)), shift (d+1) x = x) :
    IsReverse P (fun y j ↦ if y d = j then 1 else 0) := by
  have hm : Measurable (fun y : W k ↦ fun j ↦ if y d = j then (1 : ℝ) else 0) :=
    (measurable_of_countable (fun a : Fin k ↦ fun j ↦ if a = j then (1 : ℝ) else 0)).comp
      (measurable_pi_apply d)
  refine ⟨hm, ?_, ?_, ?_⟩
  · intro y j
    split <;> simp
  · exact Eventually.of_forall fun y ↦ by simp
  · intro j B hB
    have hj : Measurable (fun y : W k ↦ if y d = j then (1 : ℝ) else 0) :=
      (measurable_pi_apply j).comp hm
    have e := setIntegral_map (μ := (P : Measure (W k))) hB hj.aestronglyMeasurable
      (continuous_shift 1).measurable.aemeasurable
    rw [hP.map_shift] at e
    have hA : MeasurableSet {x : W k | x 0 = j} :=
      measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
    refine e.trans (Eq.trans (b := ∫ x in shift 1 ⁻¹' B,
      {z : W k | z 0 = j}.indicator (fun _ ↦ (1 : ℝ)) x ∂(P : Measure (W k))) ?_ ?_)
    · apply setIntegral_congr_ae ((continuous_shift 1).measurable hB)
      filter_upwards [hd] with x hx _
      have he : shift 1 x d = x 0 := by
        have h0 := congrFun hx 0
        simpa [shift, Nat.add_comm 1 d] using h0
      simp [Set.indicator, he]
    · rw [integral_indicator_const _ hA, measureReal_restrict_apply hA, smul_eq_mul, mul_one]
      rfl

theorem rate_eq_zero_of_periodic (hP : Stationary P) (d : ℕ)
    (hd : ∀ᵐ x ∂(P : Measure (W k)), shift (d+1) x = x) : rate P = 0 := by
  rw [(periodic_reverse hP d hd).rate_eq_integral hP]
  simp [Entropy.H, apply_ite Real.negMulLog]

end EntropyFormula1324.ReverseEntropy
