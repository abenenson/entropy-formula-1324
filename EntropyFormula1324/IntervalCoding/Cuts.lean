import EntropyFormula1324.OrderedDecoder
import EntropyFormula1324.ReverseEntropy

/-! Ordered branches and their exact inverse cuts. -/

noncomputable section
open MeasureTheory Set Filter
open scoped unitInterval ENNReal
namespace EntropyFormula1324.IntervalCoding

scoped instance lineProb : IsProbabilityMeasure lineMeasure := by
  unfold lineMeasure
  infer_instance

variable {k : ℕ} {p : Fin k → I → I} {l : I → Fin k}

def lo (j : Fin k) : ℝ := j.val / (k : ℝ)
def hi (j : Fin k) : ℝ := lo j + 1 / (k : ℝ)

structure Partition (l : I → Fin k) : Prop where
  measurable : Measurable l
  bounds : ∀ x, (x : ℝ) ∈ Icc (lo (l x)) (hi (l x))

theorem letter_partition : Partition letter := by
  constructor
  · unfold letter
    exact Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
      measurable_const (Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
        measurable_const (Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
          measurable_const measurable_const))
  · intro x
    obtain ⟨a, b⟩ := x.property
    unfold letter
    split_ifs <;> norm_num [mem_Icc, hi, lo] <;> constructor <;> linarith

theorem half_partition : Partition halfLabel := by
  constructor
  · unfold halfLabel
    exact Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
      measurable_const measurable_const
  · intro x
    obtain ⟨a, b⟩ := x.property
    unfold halfLabel
    split_ifs <;> norm_num [mem_Icc, hi, lo] <;> constructor <;> linarith

theorem separated {i j : Fin k} (h : i < j) : hi i ≤ lo j := by
  unfold hi lo
  rw [← add_div]
  have hij : i.val < j.val := h
  have hstep : i.val + 1 ≤ j.val := hij
  exact div_le_div_of_nonneg_right (by exact_mod_cast hstep :
    (i.val : ℝ) + 1 ≤ j.val) (Nat.cast_nonneg _)

theorem Partition.mono (hl : Partition l) : Monotone l := by
  intro x y h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  exact le_of_not_gt fun e ↦ (not_le_of_gt (show (x : ℝ) < y from h))
    ((hl.bounds y).2.trans ((separated e).trans (hl.bounds x).1))

theorem Partition.interior (hl : Partition l) {x : I} {j : Fin k}
    (a : lo j < x) (b : (x : ℝ) < hi j) : l x = j := by
  rcases lt_trichotomy (l x) j with h | h | h
  · exact False.elim (a.not_ge ((hl.bounds x).2.trans (separated h)))
  · exact h
  · exact False.elim (b.not_ge ((separated h).trans (hl.bounds x).1))

theorem line_cut (x : I) : lineMeasure.real (Iic x) = x := by
  rw [measureReal_def, lineMeasure, unitInterval.volume_Iic, ENNReal.toReal_ofReal x.property.1]

theorem int_coord {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → I} (hf : Measurable f) : Integrable (fun x ↦ (f x : ℝ)) μ := by
  refine Integrable.of_bound (measurable_subtype_coe.comp hf).aestronglyMeasurable 1 ?_
  exact Eventually.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (f x).property.1]
    exact (f x).property.2

def area (p : Fin k → I → I) (j : Fin k) (y : I) : ℝ :=
  ∫ u in Iic y, (p j u : ℝ) ∂lineMeasure

theorem area_mono (hp : Normalized p) (j : Fin k) : Monotone (area p j) := by
  intro x y h
  exact setIntegral_mono_set (int_coord (hp.1 j))
    (Eventually.of_forall fun u ↦ (p j u).property.1) (Iic_subset_Iic.mpr h).eventuallySubset

theorem sum_area (hp : Normalized p) (x : I) : ∑ j, area p j x = (x : ℝ) := by
  unfold area
  rw [← integral_finsetSum _ (fun j _ ↦ int_coord (hp.1 j)),
    integral_congr_ae (ae_restrict_of_ae hp.2.1), setIntegral_const, line_cut,
    smul_eq_mul, mul_one]

theorem area_bound (hp : Normalized p) (j : Fin k) {x y : I} (h : x ≤ y) :
    area p j y - area p j x ≤ (y : ℝ) - x := by
  have e := Finset.single_le_sum (s := Finset.univ)
    (f := fun i ↦ area p i y - area p i x)
    (fun i _ ↦ sub_nonneg.mpr (area_mono hp i h)) (Finset.mem_univ j)
  rwa [Finset.sum_sub_distrib, sum_area hp, sum_area hp] at e

theorem continuous_cumulative (hp : Normalized p) (j : Fin k) :
    Continuous (cumulative p j) := by
  have h : LipschitzWith 1 (area p j) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    rcases le_total y x with e | e
    · rw [abs_of_nonneg (sub_nonneg.mpr (area_mono hp j e)),
        abs_of_nonneg (sub_nonneg.mpr (show (y : ℝ) ≤ x from e))]
      exact area_bound hp j e
    · rw [abs_sub_comm, abs_sub_comm (x : ℝ),
        abs_of_nonneg (sub_nonneg.mpr (area_mono hp j e)),
        abs_of_nonneg (sub_nonneg.mpr (show (x : ℝ) ≤ y from e))]
      exact area_bound hp j e
  exact continuous_const.add h.continuous

theorem cumulative_zero (p : Fin k → I → I) (j : Fin k) :
    cumulative p j 0 = lo j := by
  have hz : lineMeasure (Iic (0 : I)) = 0 := by
    rw [lineMeasure, unitInterval.volume_Iic]
    exact ENNReal.ofReal_zero
  simp only [cumulative, Measure.restrict_eq_zero.mpr hz, integral_zero_measure, add_zero, lo]

theorem cumulative_one (hp : Normalized p) (j : Fin k) : cumulative p j 1 = hi j := by
  have hu : Iic (1 : I) = univ := Iic_top
  rw [cumulative, hu, setIntegral_univ, hp.2.2 j]
  rfl

theorem hit (hp : Normalized p) {j : Fin k} {r : ℝ} {y : I}
    (a : lo j ≤ r) (b : r ≤ cumulative p j y) :
    ∃ u ∈ Icc (0 : I) y, cumulative p j u = r := by
  exact intermediate_value_Icc (show (0 : I) ≤ y from y.property.1)
    (continuous_cumulative hp j).continuousOn ⟨by rwa [cumulative_zero], b⟩

theorem cumulative_T (hp : Normalized p) (hl : Partition l) (x : I) :
    cumulative p (l x) (T p l x) = (x : ℝ) := by
  obtain ⟨u, _, hu⟩ := hit hp (hl.bounds x).1
    (show (x : ℝ) ≤ cumulative p (l x) 1 by rw [cumulative_one hp]; exact (hl.bounds x).2)
  have hc : IsClosed {y | cumulative p (l x) y = (x : ℝ)} :=
    isClosed_eq (continuous_cumulative hp _) continuous_const
  exact hc.sInf_mem ⟨u, hu⟩

theorem T_cut (hp : Normalized p) (hl : Partition l) (x y : I) :
    T p l x ≤ y ↔ (x : ℝ) ≤ cumulative p (l x) y := by
  constructor
  · intro h
    exact (cumulative_T hp hl x).symm.le.trans
      (add_le_add_right (area_mono hp (l x) h) (lo (l x)))
  · intro h
    obtain ⟨u, hu, e⟩ := hit hp (hl.bounds x).1 h
    exact (sInf_le (s := {u | cumulative p (l x) u = (x : ℝ)}) e).trans hu.2

theorem branch_mono (hp : Normalized p) (hl : Partition l) {x y : I}
    (h : x ≤ y) (e : l x = l y) : T p l x ≤ T p l y := by
  rw [T_cut hp hl, e, cumulative_T hp hl]
  exact h

theorem measurable_T (hp : Normalized p) (hl : Partition l) : Measurable (T p l) := by
  apply measurable_of_Iic
  intro y
  simp only [preimage, mem_Iic, T_cut hp hl]
  exact measurableSet_le measurable_subtype_coe
    ((measurable_of_finite fun j ↦ cumulative p j y).comp hl.measurable)

end EntropyFormula1324.IntervalCoding
