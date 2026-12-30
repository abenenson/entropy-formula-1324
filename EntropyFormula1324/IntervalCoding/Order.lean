import EntropyFormula1324.IntervalCoding.Kernel

/-! A cut at a word splits into the earlier letters and a cut at the tail.
The latter keeps the fraction of the tied word unchanged. -/

noncomputable section
open MeasureTheory Set Filter
open scoped unitInterval
namespace EntropyFormula1324.IntervalCoding
open RowLaw
open OrderedDecoder (left atom left_add_atom rank_bounds cut cut_mass)

variable {k : ℕ} {P : Law k} {l : I → Fin k}

theorem earlier (hb : Balanced P) (j : Fin k) :
    mass P {w | w 0 < j} = lo j := by
  let μ := (P : Measure (W k))
  let f := fun w : W k ↦ w 0
  have hm : Measurable f := measurable_pi_apply 0
  have he : {w : W k | w 0 < j} = f ⁻¹' (↑(Finset.Iio j) : Set (Fin k)) := by
    ext w
    change f w < j ↔ f w ∈ Finset.Iio j
    rw [Finset.mem_Iio]
  rw [mass, he, ← sum_measureReal_preimage_singleton (Finset.Iio j)
    (fun i _ ↦ hm (measurableSet_singleton i))]
  have hi (i : Fin k) : μ.real (f ⁻¹' {i}) = 1 / (k : ℝ) := hb i
  change ∑ i ∈ Finset.Iio j, μ.real (f ⁻¹' {i}) = lo j
  simp only [hi, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul, lo, ← mul_div_assoc, mul_one]

theorem rank_lower (hb : Balanced P) (z : W k × I) :
    lo (z.1 0) ≤ (OrderedDecoder.rank P z : ℝ) := by
  rw [← earlier hb]
  refine le_trans ?_ (rank_bounds (P : Measure (W k)) z.1 z.2).1
  exact measureReal_mono fun _ h ↦
    (OrderedDecoder.lex_iff _ _).mpr ⟨0, fun i hi ↦ (Nat.not_lt_zero i hi).elim, h⟩

theorem lex_rank_le (μ : Measure (W k)) [IsProbabilityMeasure μ]
    {v w : W k} (h : toLex v < toLex w) (s t : I) :
    OrderedDecoder.rank μ (v, s) ≤ OrderedDecoder.rank μ (w, t) := by
  refine (rank_bounds μ v s).2.trans (le_trans ?_ (rank_bounds μ w t).1)
  rw [left_add_atom]
  exact measureReal_mono fun _ h' ↦ lt_of_le_of_lt h' h

theorem cut_subset (μ : Measure (W k)) [IsProbabilityMeasure μ] (z : W k × I) :
    cut z.1 (Iic z.2) ⊆ ({w : W k | w 0 < z.1 0} ×ˢ univ) ∪
      {u | u.1 0 = z.1 0 ∧ OrderedDecoder.rank μ (advance u) ≤
        OrderedDecoder.rank μ (advance z)} := by
  rcases z with ⟨w,t⟩
  rintro ⟨v,s⟩ (⟨h, -⟩ | ⟨he, hs⟩)
  · obtain ⟨i, he, hi⟩ := (OrderedDecoder.lex_iff v w).mp h
    cases i with
    | zero => exact Or.inl ⟨hi, mem_univ _⟩
    | succ i =>
      refine Or.inr ⟨he 0 (Nat.zero_lt_succ i), ?_⟩
      apply lex_rank_le μ (v := shift 1 v) (w := shift 1 w) _ s t
      apply (OrderedDecoder.lex_iff _ _).mpr
      refine ⟨i, ?_, ?_⟩
      · intro j hj
        simp only [shift, Nat.one_add]
        exact he _ (Nat.succ_lt_succ hj)
      · simpa only [shift, Nat.one_add] using hi
  · change v = w at he
    subst v
    refine Or.inr ⟨rfl, ?_⟩
    change left μ (shift 1 w) + (s : ℝ) * atom μ (shift 1 w) ≤
      left μ (shift 1 w) + (t : ℝ) * atom μ (shift 1 w)
    exact add_le_add_right (mul_le_mul_of_nonneg_right (show (s : ℝ) ≤ t from hs)
      measureReal_nonneg) _

variable [NeZero k]

theorem rank_cumulative (hP : Stationary P) (hb : Balanced P) (z : W k × I) :
    (OrderedDecoder.rank P z : ℝ) ≤
      cumulative (weights P) (z.1 0) (OrderedDecoder.rank P (advance z)) := by
  let μ := (P : Measure (W k))
  have hc : (μ.prod lineMeasure).real (cut z.1 (Iic z.2)) = (OrderedDecoder.rank μ z : ℝ) :=
    cut_mass μ z measurableSet_Iic (unitInterval.volume_Iic z.2)
  change (OrderedDecoder.rank μ z : ℝ) ≤
    lo (z.1 0) + area (weights P) (z.1 0) (OrderedDecoder.rank P (advance z))
  rw [← hc, area_weights hP hb, ← earlier hb]
  refine (measureReal_mono (μ := μ.prod lineMeasure) (cut_subset μ z)).trans
    ((measureReal_union_le _ _).trans ?_)
  rw [measureReal_prod_prod, probReal_univ, mul_one]
  exact le_rfl

theorem label_rank (hP : Stationary P) (hb : Balanced P) (hl : Partition l) :
    ∀ᵐ z ∂(P : Measure (W k)).prod lineMeasure, l (OrderedDecoder.rank P z) = z.1 0 := by
  let μ := (P : Measure (W k))
  have hn : ∀ᵐ x : I ∂(μ.prod lineMeasure).map (OrderedDecoder.rank μ),
      ∀ j : Fin k, (x : ℝ) ≠ lo j ∧ (x : ℝ) ≠ hi j := by
    rw [OrderedDecoder.map_rank]
    exact ae_all_iff.mpr fun j ↦
      (OrderedDecoder.ae_ne_real (lo j)).and (OrderedDecoder.ae_ne_real (hi j))
  filter_upwards [ae_of_ae_map (OrderedDecoder.measurable_rank μ).aemeasurable hn] with z hz
  have hp := weights_normalized hP hb
  let j := z.1 0
  have hu : (OrderedDecoder.rank μ z : ℝ) ≤ hi j := by
    refine (rank_cumulative hP hb z).trans (le_trans ?_ (cumulative_one hp j).le)
    have hle : OrderedDecoder.rank μ (advance z) ≤ (1 : I) :=
      (OrderedDecoder.rank μ (advance z)).property.2
    exact add_le_add_right (area_mono hp j hle) (lo j)
  exact hl.interior (lt_of_le_of_ne (rank_lower hb z) (hz j).1.symm)
    (lt_of_le_of_ne hu (hz j).2)

end EntropyFormula1324.IntervalCoding
