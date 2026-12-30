import EntropyFormula1324.IntervalCoding.Order

/-! The inverse and the shifted rank have identical marginals, so the
one-sided comparison is an equality. Stationarity gives all coordinates. -/

noncomputable section
open MeasureTheory Set Filter
open scoped unitInterval
namespace EntropyFormula1324.IntervalCoding
open RowLaw

theorem eq_of_uniform_le {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {f g : Ω → I} (hf : Measurable f) (hg : Measurable g)
    (ef : ν.map f = lineMeasure) (eg : ν.map g = lineMeasure) (hle : f ≤ᵐ[ν] g) :
    f =ᵐ[ν] g := by
  have he : ∫ z, (f z : ℝ) ∂ν = ∫ z, (g z : ℝ) ∂ν := by
    have hm : Measurable (fun y : I ↦ (y : ℝ)) := measurable_subtype_coe
    rw [← integral_map hf.aemeasurable hm.aestronglyMeasurable,
      ← integral_map hg.aemeasurable hm.aestronglyMeasurable, ef, eg]
  have hl : (fun z ↦ (f z : ℝ)) ≤ᵐ[ν] fun z ↦ (g z : ℝ) := hle
  filter_upwards [(integral_eq_iff_of_ae_le (int_coord hf) (int_coord hg) hl).mp he] with z hz
  exact Subtype.ext hz

variable {k : ℕ} [NeZero k] {P : Law k} {l : I → Fin k}

theorem T_rank (hP : Stationary P) (hb : Balanced P) (hl : Partition l) :
    ∀ᵐ z ∂(P : Measure (W k)).prod lineMeasure,
      T (weights P) l (OrderedDecoder.rank P z) =
        OrderedDecoder.rank P (shift 1 z.1, z.2) := by
  let μ := (P : Measure (W k))
  let r := OrderedDecoder.rank μ
  have hr := OrderedDecoder.measurable_rank μ
  have hp := weights_normalized hP hb
  have ht := measurable_T hp hl
  change T (weights P) l ∘ r =ᵐ[μ.prod lineMeasure] r ∘ advance
  apply eq_of_uniform_le (ht.comp hr) (hr.comp measurable_advance)
  · rw [← Measure.map_map ht hr, OrderedDecoder.map_rank, map_T hp hl]
  · rw [← Measure.map_map hr measurable_advance, map_advance hP, OrderedDecoder.map_rank]
  · filter_upwards [label_rank hP hb hl] with z hz
    change T (weights P) l (OrderedDecoder.rank P z) ≤ OrderedDecoder.rank μ (advance z)
    rw [T_cut hp hl, hz]
    exact rank_cumulative hP hb z

theorem itinerary_rank (hP : Stationary P) (hb : Balanced P) (hl : Partition l) :
    ∀ᵐ z ∂(P : Measure (W k)).prod lineMeasure,
      itinerary (weights P) l (OrderedDecoder.rank P z) = z.1 := by
  let μ := (P : Measure (W k))
  let a := fun z : W k × I ↦ itinerary (weights P) l (OrderedDecoder.rank μ z)
  have hall : ∀ n, ∀ᵐ z ∂μ.prod lineMeasure, a z n = z.1 n := by
    intro n
    induction n with
    | zero => exact label_rank hP hb hl
    | succ n ih =>
      have ht : ∀ᵐ z ∂(μ.prod lineMeasure).map advance, a z n = z.1 n := by
        rw [map_advance hP]
        exact ih
      filter_upwards [T_rank hP hb hl, ae_of_ae_map measurable_advance.aemeasurable ht]
        with z hz hi
      have hs : shift 1 (a z) = a (advance z) := by
        unfold a
        rw [itinerary_shift, hz]
        rfl
      have he := (congrFun hs n).trans hi
      change a z (1 + n) = z.1 (1 + n) at he
      rwa [Nat.one_add] at he
  filter_upwards [ae_all_iff.mpr hall] with z hz
  exact funext hz

theorem joint_recovery (hP : Stationary P) (hb : Balanced P) (hl : Partition l) :
    ∀ᵐ z ∂(P : Measure (W k)).prod lineMeasure,
      l (OrderedDecoder.rank P z) = z.1 0 ∧
      T (weights P) l (OrderedDecoder.rank P z) = OrderedDecoder.rank P (shift 1 z.1, z.2) ∧
      itinerary (weights P) l (OrderedDecoder.rank P z) = z.1 :=
  (label_rank hP hb hl).and ((T_rank hP hb hl).and (itinerary_rank hP hb hl))

theorem map_itinerary (hP : Stationary P) (hb : Balanced P) (hl : Partition l) :
    lineMeasure.map (itinerary (weights P) l) = (P : Measure (W k)) := by
  let μ := (P : Measure (W k))
  have he : itinerary (weights P) l ∘ OrderedDecoder.rank μ =ᵐ[μ.prod lineMeasure] Prod.fst :=
    itinerary_rank hP hb hl
  rw [← OrderedDecoder.map_rank μ, Measure.map_map
    (measurable_itinerary (weights_normalized hP hb) hl) (OrderedDecoder.measurable_rank μ),
    Measure.map_congr he, Measure.map_fst_prod, measure_univ, one_smul]

theorem law_weights (hP : Stationary P) (hb : Balanced P) (hl : Partition l) :
    law (weights_normalized hP hb) hl = P :=
  ProbabilityMeasure.toMeasure_injective (map_itinerary hP hb hl)

end EntropyFormula1324.IntervalCoding
