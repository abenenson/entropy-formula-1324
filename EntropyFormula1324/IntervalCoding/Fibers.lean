import EntropyFormula1324.IntervalCoding.Branches

/-! Positive-mass tails have a deterministic predecessor. On the other fibers,
the lexicographic lower cut recovers the point. -/

noncomputable section
open MeasureTheory Set Filter
open scoped unitInterval
namespace EntropyFormula1324.IntervalCoding
open RowLaw ReverseEntropy
open OrderedDecoder (atom left measurable_atom measurable_left left_add_atom)

variable {k : ℕ} {P : Law k} {q : W k → Fin k → ℝ}
  {p : Fin k → I → I} {l : I → Fin k}

theorem atom_shift (hP : Stationary P) :
    ∀ᵐ w ∂(P : Measure (W k)), atom P w = atom P (shift 1 w) := by
  let μ := (P : Measure (W k))
  have hm := (continuous_shift (k := k) 1).measurable
  have he : μ.map (shift 1) = μ := hP
  have hi : Integrable (atom μ) μ := by
    refine Integrable.of_bound (measurable_atom μ).aestronglyMeasurable 1 ?_
    exact Eventually.of_forall fun w ↦ by
      unfold atom
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  have hi' : Integrable (atom μ ∘ shift 1) μ :=
    (show Integrable (atom μ) (μ.map (shift 1)) by rw [he]; exact hi).comp_measurable hm
  have hle : atom μ ≤ᵐ[μ] atom μ ∘ shift 1 := by
    refine Eventually.of_forall fun w ↦ ?_
    change μ.real {w} ≤ μ.real {shift 1 w}
    calc
      _ ≤ μ.real (shift 1 ⁻¹' {shift 1 w}) := measureReal_mono (singleton_subset_iff.mpr rfl)
      _ = _ := by rw [← map_measureReal_apply hm (measurableSet_singleton _), he]
  apply (integral_eq_iff_of_ae_le hi hi' hle).mp
  exact (congrArg (fun ν ↦ ∫ w, atom μ w ∂ν) he.symm).trans
    (integral_map hm.aemeasurable (measurable_atom μ).aestronglyMeasurable)

theorem pure_atom (hP : Stationary P) (hq : IsReverse P q) (j : Fin k) :
    ∀ᵐ v ∂(P : Measure (W k)), atom P v = 0 ∨ q v j = 0 ∨ q v j = 1 := by
  let μ := (P : Measure (W k))
  have hm := (continuous_shift (k := k) 1).measurable
  have he : μ.map (shift 1) = μ := hP
  have ht : ∀ᵐ w ∂μ, ∑ i, q (shift 1 w) i = 1 :=
    ae_of_ae_map hm.aemeasurable (show ∀ᵐ v ∂μ.map (shift 1), ∑ i, q v i = 1 by
      rw [he]; exact hq.total)
  have hs : MeasurableSet {v | atom μ v = 0 ∨ q v j = 0 ∨ q v j = 1} :=
    (measurableSet_eq_fun (measurable_atom μ) measurable_const).union
      ((measurableSet_eq_fun (hq.measurable_coord j) measurable_const).union
        (measurableSet_eq_fun (hq.measurable_coord j) measurable_const))
  suffices ht' : ∀ᵐ v ∂μ.map (shift 1), atom μ v = 0 ∨ q v j = 0 ∨ q v j = 1 by
    rw [he] at ht'
    exact ht'
  · apply (ae_map_iff hm.aemeasurable hs).mpr
    filter_upwards [atom_shift hP, ht] with w hw hw'
    let v := shift 1 w
    by_cases hz : atom μ v = 0
    · exact Or.inl hz
    right
    have hpos : 0 < atom μ v := lt_of_le_of_ne measureReal_nonneg (Ne.symm hz)
    have hi := hq.integral (w 0) {v} (measurableSet_singleton v)
    rw [integral_singleton, smul_eq_mul] at hi
    have hle : atom μ w ≤ atom μ v * q v (w 0) := by
      change (P : Measure (W k)).real {w} ≤ (P : Measure (W k)).real {v} * q v (w 0)
      rw [hi, mass]
      exact measureReal_mono (singleton_subset_iff.mpr ⟨rfl, rfl⟩)
    have hone : q v (w 0) = 1 := by
      apply le_antisymm (hq.bounds _ _).2
      apply le_of_mul_le_mul_left _ hpos
      rw [mul_one]
      exact hw.symm.le.trans hle
    by_cases hj : j = w 0
    · exact Or.inr (by rw [hj]; exact hone)
    have hsum : ∑ i ∈ ({j, w 0} : Finset (Fin k)), q v i ≤ ∑ i, q v i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ ↦ (hq.bounds v i).1)
    change ∑ i, q v i = 1 at hw'
    rw [Finset.sum_pair hj, hone, hw'] at hsum
    exact Or.inl (le_antisymm (by linarith) (hq.bounds v j).1)

theorem itinerary_mono (hp : Normalized p) (hl : Partition l) :
    Monotone (fun x ↦ toLex (itinerary p l x)) := by
  intro x y h
  apply le_of_not_gt
  rintro ⟨i, he, hi⟩
  have hm : ∀ n ≤ i, (T p l)^[n] x ≤ (T p l)^[n] y := by
    intro n
    induction n with
    | zero => exact fun _ ↦ h
    | succ n ih =>
      intro hn
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact branch_mono hp hl (ih (Nat.le_of_succ_le hn)) (he n hn).symm
  exact hi.not_ge (hl.mono (hm i le_rfl))

theorem recover_zero (hp : Normalized p) (hl : Partition l) (x : I)
    (hz : atom (law hp hl) (itinerary p l x) = 0) :
    OrderedDecoder.rank (law hp hl) (itinerary p l x, 0) = x := by
  let μ := (law hp hl : Measure (W k))
  let w := itinerary p l x
  have hm := measurable_itinerary hp hl
  have hs : MeasurableSet {v | toLex v < toLex w} :=
    (OrderedDecoder.measurableSet_lex k).preimage (measurable_id.prodMk measurable_const)
  have hs' : MeasurableSet {v | toLex v ≤ toLex w} := by
    have ht : MeasurableSet {v | toLex w < toLex v} :=
      (OrderedDecoder.measurableSet_lex k).preimage (measurable_const.prodMk measurable_id)
    have he : {v | toLex v ≤ toLex w} = {v | toLex w < toLex v}ᶜ := by
      ext v
      change toLex v ≤ toLex w ↔ ¬ toLex w < toLex v
      exact ⟨fun h ↦ not_lt_of_ge h, fun h ↦ le_of_not_gt h⟩
    rw [he]
    exact ht.compl
  have ha : left μ w ≤ (x : ℝ) := by
    change (lineMeasure.map (itinerary p l)).real {v | toLex v < toLex w} ≤ _
    rw [map_measureReal_apply hm hs, ← line_cut x]
    exact measureReal_mono fun y hy ↦ le_of_not_gt fun h ↦
      (not_lt_of_ge (itinerary_mono hp hl h.le)) hy
  have hb : (x : ℝ) ≤ left μ w + atom μ w := by
    rw [left_add_atom, ← line_cut x]
    change _ ≤ (lineMeasure.map (itinerary p l)).real {v | toLex v ≤ toLex w}
    rw [map_measureReal_apply hm hs']
    exact measureReal_mono fun _ hy ↦ itinerary_mono hp hl hy
  change atom μ w = 0 at hz
  rw [hz, add_zero] at hb
  apply Subtype.ext
  change left μ w + ((0 : I) : ℝ) * atom μ w = _
  rw [hz, mul_zero, add_zero]
  exact le_antisymm ha hb

end EntropyFormula1324.IntervalCoding
