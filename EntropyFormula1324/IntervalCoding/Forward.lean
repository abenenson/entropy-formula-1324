import EntropyFormula1324.IntervalCoding.Fibers

/-! Identification of the reverse probabilities and the entropy rate. -/

noncomputable section
open MeasureTheory Set Filter
open scoped unitInterval
namespace EntropyFormula1324.IntervalCoding
open RowLaw ReverseEntropy ProjectedEntropy

variable {k : ℕ} {p : Fin k → I → I} {l : I → Fin k}
  {P : Law k} {q : W k → Fin k → ℝ}

theorem reverse_integral (hp : Normalized p) (hl : Partition l)
    (hq : IsReverse (law hp hl) q) (j : Fin k) {B : Set (W k)} (hB : MeasurableSet B) :
    ∫ x in itinerary p l ⁻¹' B, q (itinerary p l x) j ∂lineMeasure =
      ∫ x in itinerary p l ⁻¹' B, (p j x : ℝ) ∂lineMeasure := by
  have hm := measurable_itinerary hp hl
  have hs : MeasurableSet {w : W k | w 0 = j ∧ shift 1 w ∈ B} :=
    (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter
      (hB.preimage (continuous_shift 1).measurable)
  rw [← setIntegral_map hB (hq.measurable_coord j).aestronglyMeasurable hm.aemeasurable]
  change (∫ v in B, q v j ∂(law hp hl : Measure (W k))) = _
  rw [hq.integral j B hB, ← branch_integral hp hl j (hB.preimage hm)]
  change (lineMeasure.map (itinerary p l)).real _ = _
  rw [map_measureReal_apply hm hs]
  congr 1
  ext x
  change l x = j ∧ shift 1 (itinerary p l x) ∈ B ↔ l x = j ∧ itinerary p l (T p l x) ∈ B
  rw [itinerary_shift]

/-- Test on the zero coordinates and the zero-mass tails where the reconstructed
weight is larger. Off this test, atomic coordinates can only be one. -/
theorem reverse_coord (hp : Normalized p) (hl : Partition l)
    (hq : IsReverse (law hp hl) q) (j : Fin k) :
    ∀ᵐ x ∂lineMeasure, q (itinerary p l x) j = (p j x : ℝ) := by
  let μ := (law hp hl : Measure (W k))
  let r := fun v : W k ↦ OrderedDecoder.rank μ (v, 0)
  let f := fun x ↦ q (itinerary p l x) j
  let g := fun x ↦ (p j x : ℝ)
  let B := {v | q v j = 0 ∨ (OrderedDecoder.atom μ v = 0 ∧ q v j < g (r v))}
  have hm := measurable_itinerary hp hl
  have hr : Measurable r :=
    (OrderedDecoder.measurable_rank μ).comp (measurable_id.prodMk measurable_const)
  have hg : Measurable g := measurable_subtype_coe.comp (hp.1 j)
  have hB : MeasurableSet B :=
    (measurableSet_eq_fun (hq.measurable_coord j) measurable_const).union
      ((measurableSet_eq_fun (OrderedDecoder.measurable_atom μ) measurable_const).inter
        (measurableSet_lt (hq.measurable_coord j) (hg.comp hr)))
  have hf : Integrable f lineMeasure :=
    (hq.integrable_coord j).comp_measurable hm
  have hi : Integrable g lineMeasure := int_coord (hp.1 j)
  have he : ∀ᵐ x ∂lineMeasure, itinerary p l x ∈ B → f x = g x := by
    apply (ae_restrict_iff' (hB.preimage hm)).mp
    refine (integral_eq_iff_of_ae_le hf.restrict hi.restrict ?_).mp
      (reverse_integral hp hl hq j hB)
    filter_upwards [ae_restrict_mem (hB.preimage hm)] with x hx
    rcases hx with hz | ⟨hz, hlt⟩
    · exact hz.le.trans (p j x).property.1
    · have e : r (itinerary p l x) = x := recover_zero hp hl x hz
      rw [e] at hlt
      exact hlt.le
  have hzero := pure_atom (stationary hp hl) hq j
  change ∀ᵐ v ∂lineMeasure.map (itinerary p l),
    OrderedDecoder.atom μ v = 0 ∨ q v j = 0 ∨ q v j = 1 at hzero
  have hle : g ≤ᵐ[lineMeasure] f := by
    filter_upwards [he, ae_of_ae_map hm.aemeasurable hzero] with x hx hx'
    apply le_of_not_gt
    intro h
    apply h.ne
    apply hx
    rcases hx' with hz | hz | ho
    · exact Or.inr ⟨hz, by
        rw [show r (itinerary p l x) = x from recover_zero hp hl x hz]
        exact h⟩
    · exact Or.inl hz
    · exact False.elim (h.not_ge ((p j x).property.2.trans ho.ge))
  have htotal : ∫ x, f x ∂lineMeasure = ∫ x, g x ∂lineMeasure := by
    simpa only [preimage_univ, setIntegral_univ] using
      reverse_integral hp hl hq j MeasurableSet.univ
  exact ((integral_eq_iff_of_ae_le hi hf hle).mp htotal.symm).symm

theorem rate_transport (hP : Stationary P) (hq : IsReverse P q)
    {d : I → W k} (hd : Measurable d) (he : lineMeasure.map d = (P : Measure (W k)))
    (h : ∀ j, ∀ᵐ x ∂lineMeasure, q (d x) j = (p j x : ℝ)) : rate P = E p := by
  have hm : Measurable (fun y ↦ Entropy.H (q y)) :=
    Entropy.continuous_H.measurable.comp hq.measurable
  rw [hq.rate_eq_integral hP, ← he, integral_map hd.aemeasurable hm.aestronglyMeasurable,
    E, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr h] with x hx
  rw [Entropy.H_eq, show q (d x) = fun j ↦ (p j x : ℝ) from funext hx]

theorem rate_law (hp : Normalized p) (hl : Partition l) : rate (law hp hl) = E p := by
  obtain ⟨q, hq, _⟩ := exists_reverse (stationary hp hl)
  exact rate_transport (stationary hp hl) hq (measurable_itinerary hp hl) rfl
    (reverse_coord hp hl hq)

end EntropyFormula1324.IntervalCoding
