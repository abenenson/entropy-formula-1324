import EntropyFormula1324.IntervalCoding.Forward

/-! Pull reverse probabilities back through the ordered decoder.
The tail shift leaves the auxiliary coordinate fixed. -/

noncomputable section
open MeasureTheory Set Filter
open scoped unitInterval
namespace EntropyFormula1324.IntervalCoding
open RowLaw ReverseEntropy ProjectedEntropy
open OrderedDecoder (decoder measurable_decoder map_decoder measurable_rank map_rank decoder_rank)

variable {k : ℕ} {P : Law k}

def advance : W k × I → W k × I := Prod.map (shift 1) id

theorem measurable_advance : Measurable (advance (k := k)) :=
  (continuous_shift 1).measurable.prodMap measurable_id

theorem map_advance (hP : Stationary P) :
    ((P : Measure (W k)).prod lineMeasure).map advance = (P : Measure (W k)).prod lineMeasure := by
  unfold advance
  rw [← Measure.map_prod_map _ _ (continuous_shift 1).measurable measurable_id,
    Measure.map_id, show (P : Measure (W k)).map (shift 1) = P from hP]

theorem reverse_prod {q : W k → Fin k → ℝ} (hq : IsReverse P q) (j : Fin k)
    {B : Set (W k × I)} (hB : MeasurableSet B) :
    (∫ z in B, q z.1 j ∂(P : Measure (W k)).prod lineMeasure) =
      ((P : Measure (W k)).prod lineMeasure).real {z | z.1 0 = j ∧ advance z ∈ B} := by
  let μ := (P : Measure (W k))
  let A := {z : W k × I | z.1 0 = j ∧ advance z ∈ B}
  have ha : MeasurableSet A :=
    (measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_fst) measurable_const).inter
      (hB.preimage measurable_advance)
  have hf : Integrable (fun z : W k × I ↦ q z.1 j) (μ.prod lineMeasure) := by
    refine Integrable.of_bound ((hq.measurable_coord j).comp
      measurable_fst).aestronglyMeasurable 1 ?_
    exact Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (hq.bounds z.1 j).1]
      exact (hq.bounds z.1 j).2
  have hg : Integrable (1 : W k × I → ℝ) (μ.prod lineMeasure) := integrable_const _
  rw [← integral_indicator hB, ← integral_indicator_one ha,
    integral_prod_symm _ (hf.indicator hB), integral_prod_symm _ (hg.indicator ha)]
  apply integral_congr_ae
  refine Eventually.of_forall fun t ↦ ?_
  let S := (fun w : W k ↦ (w, t)) ⁻¹' B
  have hs : MeasurableSet S := hB.preimage (measurable_id.prodMk measurable_const)
  have ht : MeasurableSet {w : W k | w 0 = j ∧ shift 1 w ∈ S} :=
    (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter
      (hs.preimage (continuous_shift 1).measurable)
  change (∫ w, S.indicator (fun v ↦ q v j) w ∂μ) =
    ∫ w, {v : W k | v 0 = j ∧ shift 1 v ∈ S}.indicator 1 w ∂μ
  rw [integral_indicator hs, integral_indicator_one ht]
  exact hq.integral j S hs

variable [NeZero k]

def weights (P : Law k) (j : Fin k) (y : I) : I :=
  ⟨reverseProb P (decoder P y) j, given_bounds P (shift 1) _ j⟩

theorem weights_val (P : Law k) (j : Fin k) (y : I) :
    (weights P j y : ℝ) = reverseProb P (decoder P y) j := rfl

omit [NeZero k] in
theorem normalized_of_decoder {q : W k → Fin k → ℝ} {p : Fin k → I → I}
    (hq : IsReverse P q) (hb : Balanced P)
    {d : I → W k} (hd : Measurable d) (hed : lineMeasure.map d = (P : Measure (W k)))
    (hv : ∀ j y, (p j y : ℝ) = q (d y) j) : Normalized p := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have hm : Measurable (fun y ↦ (p j y : ℝ)) := by
      simp_rw [hv]
      exact (hq.measurable_coord j).comp hd
    exact hm.subtype_mk
  · have ht : ∀ᵐ w ∂lineMeasure.map d, ∑ i, q w i = 1 := by
      rw [hed]
      exact hq.total
    simp_rw [hv]
    exact ae_of_ae_map hd.aemeasurable ht
  intro j
  simp_rw [hv]
  have he := hq.integral j univ MeasurableSet.univ
  simp only [setIntegral_univ, mem_univ, and_true, hb j] at he
  exact (integral_map hd.aemeasurable
    (hq.measurable_coord j).aestronglyMeasurable (μ := lineMeasure)).symm.trans
      (by rw [hed]; exact he)

theorem weights_normalized (hP : Stationary P) (hb : Balanced P) : Normalized (weights P) := by
  let μ := (P : Measure (W k))
  have hd := measurable_decoder μ
  have he := map_decoder μ
  exact normalized_of_decoder (p := weights P) (reverseProb_isReverse hP) hb hd he (weights_val P)

theorem rate_weights (hP : Stationary P) : rate P = E (weights P) := by
  let μ := (P : Measure (W k))
  have hd := measurable_decoder μ
  have he := map_decoder μ
  apply rate_transport (p := weights P) hP (reverseProb_isReverse hP) hd he
  exact fun j ↦ Eventually.of_forall fun y ↦ (weights_val P j y).symm

theorem area_weights (hP : Stationary P) (hb : Balanced P) (j : Fin k) (y : I) :
    area (weights P) j y = ((P : Measure (W k)).prod lineMeasure).real
      {z | z.1 0 = j ∧ OrderedDecoder.rank P (advance z) ≤ y} := by
  let μ := (P : Measure (W k))
  let r := OrderedDecoder.rank μ
  have hm := measurable_rank μ
  have hs := measurableSet_Iic (a := y)
  have hf : Measurable (fun x ↦ (weights P j x : ℝ)) :=
    measurable_subtype_coe.comp ((weights_normalized hP hb).1 j)
  calc
    _ = ∫ x in Iic y, (weights P j x : ℝ) ∂(μ.prod lineMeasure).map r := by
      rw [show (μ.prod lineMeasure).map r = lineMeasure from map_rank μ]
      rfl
    _ = ∫ z in r ⁻¹' Iic y, reverseProb P z.1 j ∂μ.prod lineMeasure := by
      rw [setIntegral_map hs hf.aestronglyMeasurable hm.aemeasurable]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (decoder_rank μ)] with z hz
      rw [weights_val]
      exact congrArg (fun w ↦ reverseProb P w j) hz
    _ = _ := reverse_prod (reverseProb_isReverse hP) j (hs.preimage hm)

end EntropyFormula1324.IntervalCoding
