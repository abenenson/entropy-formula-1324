import EntropyFormula1324.ProjectedEntropy.Prefix
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Reverse letter probabilities on the space of tails. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
namespace EntropyFormula1324.ReverseEntropy
open RowLaw

variable {k : ℕ} {P : Law k} {p q : W k → Fin k → ℝ}

/-- A version of the conditional law of the first letter given the entire tail.
The reference measure on the tail space is the stationary law itself. -/
structure IsReverse (P : Law k) (p : W k → Fin k → ℝ) : Prop where
  measurable : Measurable p
  bounds : ∀ y j, p y j ∈ Set.Icc (0 : ℝ) 1
  total : ∀ᵐ y ∂(P : Measure (W k)), ∑ j, p y j = 1
  integral : ∀ (j : Fin k) (B : Set (W k)), MeasurableSet B →
    ∫ y in B, p y j ∂(P : Measure (W k)) = mass P {x | x 0 = j ∧ shift 1 x ∈ B}

theorem IsReverse.measurable_coord (hp : IsReverse P p) (j : Fin k) :
    Measurable fun y ↦ p y j :=
  (measurable_pi_apply j).comp hp.measurable

theorem IsReverse.integrable_coord (hp : IsReverse P p) (j : Fin k) :
    Integrable (fun y ↦ p y j) (P : Measure (W k)) := by
  refine Integrable.of_bound (hp.measurable_coord j).aestronglyMeasurable 1 ?_
  exact Eventually.of_forall fun y ↦ by
    rw [Real.norm_of_nonneg (hp.bounds y j).1]
    exact (hp.bounds y j).2

theorem norm_entropy_le {r : Fin k → ℝ} (hr : ∀ j, 0 ≤ r j) (ht : ∑ j, r j = 1) :
    ‖Entropy.H r‖ ≤ Real.log k := by
  rw [Real.norm_of_nonneg (Entropy.H_nonneg hr ht)]
  simpa using Entropy.H_le_log_card univ hr ht (fun j _ ↦ mem_univ j)

theorem IsReverse.integrable_entropy (hp : IsReverse P p) :
    Integrable (fun y ↦ Entropy.H (p y)) (P : Measure (W k)) := by
  refine Integrable.of_bound (Entropy.continuous_H.measurable.comp
    hp.measurable).aestronglyMeasurable (Real.log k) ?_
  filter_upwards [hp.total] with y hy
  exact norm_entropy_le (fun j ↦ (hp.bounds y j).1) hy

theorem IsReverse.unique_coord (hp : IsReverse P p) (hq : IsReverse P q) (j : Fin k) :
    (fun y ↦ p y j) =ᵐ[(P : Measure (W k))] fun y ↦ q y j :=
  Integrable.ae_eq_of_forall_setIntegral_eq _ _ (hp.integrable_coord j)
    (hq.integrable_coord j) fun B hB _ ↦ (hp.integral j B hB).trans (hq.integral j B hB).symm

theorem IsReverse.unique (hp : IsReverse P p) (hq : IsReverse P q) :
    p =ᵐ[(P : Measure (W k))] q := by
  filter_upwards [ae_all_iff.mpr (hp.unique_coord hq)] with y hy
  exact funext hy

section Kernel
variable [Nonempty (Fin k)] {S : Type} [MeasurableSpace S]

/-- Read the singleton masses of the conditional law given an observation. -/
def given (P : Law k) (X : W k → S) (s : S) (j : Fin k) : ℝ :=
  (condDistrib (fun x : W k ↦ x 0) X (P : Measure (W k)) s).real {j}

theorem measurable_given (P : Law k) (X : W k → S) : Measurable (given P X) :=
  Measurable.of_eval fun j ↦
    (Kernel.measurable_coe (condDistrib (fun x : W k ↦ x 0) X (P : Measure (W k)))
      (measurableSet_singleton j)).ennreal_toReal

theorem given_bounds (P : Law k) (X : W k → S) (s : S) (j : Fin k) :
    given P X s j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold given
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

theorem given_total (P : Law k) (X : W k → S) (s : S) : ∑ j, given P X s j = 1 := by
  simp [given]

theorem given_integral (P : Law k) {X : W k → S} (hX : Measurable X)
    (j : Fin k) {B : Set S} (hB : MeasurableSet B) :
    ∫ x in X ⁻¹' B, given P X (X x) j ∂(P : Measure (W k)) =
      mass P {x | x 0 = j ∧ X x ∈ B} := by
  let Y := fun x : W k ↦ x 0
  have hY : Measurable Y := measurable_pi_apply 0
  have hj := measurableSet_singleton j
  have hm : Measurable fun x ↦ condDistrib Y X (P : Measure (W k)) (X x) {j} :=
    (Kernel.measurable_coe (condDistrib Y X (P : Measure (W k))) hj).comp hX
  have he : {x | x 0 = j ∧ X x ∈ B} = X ⁻¹' B ∩ Y ⁻¹' {j} := by
    ext x
    exact and_comm
  unfold given mass
  simp only [measureReal_def]
  rw [integral_toReal hm.aemeasurable (Eventually.of_forall fun _ ↦ measure_lt_top _ _),
    setLIntegral_preimage_condDistrib hX hY.aemeasurable hj hB, he]

/-- A specific version, normalized even on exceptional tails. -/
def reverseProb (P : Law k) := given P (shift 1)

theorem reverseProb_isReverse (hP : Stationary P) : IsReverse P (reverseProb P) := by
  refine ⟨measurable_given P _, given_bounds P _, Eventually.of_forall (given_total P _), ?_⟩
  intro j B hB
  have hm : Measurable (fun y ↦ reverseProb P y j) :=
    (measurable_pi_apply j).comp (measurable_given P (shift 1))
  have e := setIntegral_map (μ := (P : Measure (W k))) hB hm.aestronglyMeasurable
    (continuous_shift 1).measurable.aemeasurable
  rw [hP.map_shift] at e
  exact e.trans (given_integral P (continuous_shift 1).measurable j hB)

end Kernel

theorem exists_reverse (hP : Stationary P) :
    ∃ p, IsReverse P p ∧ ∀ y, ∑ j, p y j = 1 := by
  let : Nonempty (Fin k) :=
    (nonempty_of_isProbabilityMeasure (P : Measure (W k))).map fun x ↦ x 0
  exact ⟨reverseProb P, reverseProb_isReverse hP, given_total P (shift 1)⟩

end EntropyFormula1324.ReverseEntropy
