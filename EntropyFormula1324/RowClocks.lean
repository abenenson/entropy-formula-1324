import EntropyFormula1324.Statement
import EntropyFormula1324.RowLaw
import EntropyFormula1324.OrderedDecoder
import EntropyFormula1324.RowClocks.Strip

/-! # Row clocks and their binary laws

Time on the square counts all letters. Time for a row advances only at visits
to that row, with the sign read before advancing. On the initial strip recurrence
therefore identifies the entire binary itinerary. In the reverse construction
the stream itself determines when to advance, even outside that strip.
-/

noncomputable section
open MeasureTheory Filter EntropyFormula1324.RowLaw
open scoped unitInterval
namespace EntropyFormula1324.RowClocks

variable {p : Fin 4 → I → I} {q : Fin 2 → I → I} {Y : I × I → I}

theorem along_orbit (hf : MeasurePreserving (F p) lineMeasure lineMeasure)
    {D : I × I → Prop} (h : ∀ᵐ z ∂squareMeasure, D z) :
    ∀ᵐ z ∂squareMeasure, ∀ n : ℕ, D ((F p)^[n] z.1, z.2) := by
  let : IsProbabilityMeasure lineMeasure := by unfold lineMeasure; infer_instance
  apply ae_all_iff.mpr
  intro n
  exact ((hf.iterate n).prod (MeasurePreserving.id lineMeasure)).quasiMeasurePreserving.ae h

theorem visit_rank (i : Fin 2) (w : W 4)
    (h : ∀ N : ℕ, ∃ t ≥ N, row (w t) = i) (j : ℕ) :
    ∃ t, row (w t) = i ∧ rank i w t = j := by
  have unbounded (k : ℕ) : ∃ t, k ≤ rank i w t := by
    induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨u, hu, hit⟩ := h t
      exact ⟨u + 1, lt_of_le_of_lt (ht.trans (rank_mono i w hu))
        (rank_strict i w hit (Nat.lt_succ_self u))⟩
  obtain ⟨t, ht⟩ := unbounded (j + 1)
  obtain ⟨u, _, hu⟩ := visit_of_lt i w (j := j) ht
  exact ⟨u, hu⟩

/-- The clock counts earlier visits, including when the current visit is the first. -/
theorem itinerary (P : domain) (i : Fin 2)
    (hf : MeasurePreserving (F p) lineMeasure lineMeasure)
    (hA : lineMeasure.map (A p) = (P.val : Measure (W 4)))
    (hY : RuleTwo p q (rowSet i) Y) :
    B q ∘ Y =ᵐ[strip i] Prod.fst ∘ readRow p i := by
  let : IsProbabilityMeasure lineMeasure := by unfold lineMeasure; infer_instance
  have ha : MeasurePreserving (A p) lineMeasure (P.val : Measure (W 4)) :=
    ⟨measurable_A hf.measurable, hA⟩
  have proj : MeasurePreserving Prod.fst squareMeasure lineMeasure := measurePreserving_fst
  have visits := (ha.comp proj).quasiMeasurePreserving.ae (recurs i P.property.1)
  obtain ⟨_, _, label, advance, stay⟩ := hY
  apply (ae_strip p hf.measurable i).mpr
  filter_upwards [visits, along_orbit hf label, along_orbit hf advance, along_orbit hf stay]
    with z hz hl ha' hs
  intro start
  have clock (n : ℕ) :
      Y ((F p)^[n] z.1, z.2) = (G q)^[rank i (A p z.1) n] (Y z) := by
    induction n with
    | zero => simp [rank]
    | succ n ih =>
      rw [Function.iterate_succ_apply', rank_succ]
      by_cases hit : row (A p z.1 n) = i
      · rw [ite_eq_left hit, Function.iterate_succ_apply', ← ih]
        exact ha' n ((mem_rowSet i _).mpr hit)
      · rw [ite_eq_right hit, Nat.add_zero, ← ih]
        exact hs n (fun e ↦ hit ((mem_rowSet i _).mp e))
  have recur : ∀ N : ℕ, ∃ t ≥ N, row (A p z.1 t) = i :=
    hz ⟨0, (mem_rowSet i z.1).mp start⟩
  funext j
  obtain ⟨n, hit, rfl⟩ := visit_rank i (A p z.1) recur j
  change halfLabel ((G q)^[rank i (A p z.1) n] (Y z)) = stream i (A p z.1) _
  rw [← clock n, stream_at i _ hit]
  exact (hl n ((mem_rowSet i _).mpr hit)).trans (sign_eq _).symm

/-- Every clock satisfying the square rule has the specified law from time zero. -/
theorem map_B (P : domain) (i : Fin 2)
    (hf : MeasurePreserving (F p) lineMeasure lineMeasure)
    (hA : lineMeasure.map (A p) = (P.val : Measure (W 4)))
    (hg : Measurable (G q)) (hY : RuleTwo p q (rowSet i) Y) :
    lineMeasure.map (B q) = (Q P i : Measure (W 2)) := by
  let : IsProbabilityMeasure lineMeasure := by unfold lineMeasure; infer_instance
  have proj : MeasurePreserving Prod.fst ((Q P i : Measure (W 2)).prod lineMeasure)
      (Q P i : Measure (W 2)) := measurePreserving_fst
  have hy : (strip i).map Y = lineMeasure := hY.2.1
  rw [← hy, Measure.map_map (measurable_B hg) hY.1,
    Measure.map_congr (itinerary P i hf hA hY)]
  exact (proj.comp (strip_law P i hf.measurable hA)).map_eq

/-- This identity also covers finite streams and streams with no visits. -/
theorem stream_step (p : Fin 4 → I → I) (i : Fin 2) (x : I) :
    stream i (A p (F p x)) =
      if row (EntropyFormula1324.letter x) = i then shift 1 (stream i (A p x))
      else stream i (A p x) := by
  have e : A p (F p x) = shift 1 (A p x) := by
    funext n
    simp only [A, shift, Nat.one_add, Function.iterate_succ_apply]
  have count : rank i (A p x) 1 = if row (EntropyFormula1324.letter x) = i then 1 else 0 := by
    by_cases h : row (EntropyFormula1324.letter x) = i <;> simp [rank, A, h]
  rw [e, stream_shift, count]
  split
  · rfl
  · funext n
    simp [shift]

/-- Use the ordered rank everywhere. Its two identities are needed only on the strip. -/
theorem ruleTwo_of_rank (P : domain) (i : Fin 2)
    (hf : MeasurePreserving (F p) lineMeasure lineMeasure)
    (hA : lineMeasure.map (A p) = (P.val : Measure (W 4)))
    (h : let μ := (Q P i : Measure (W 2))
         let r := OrderedDecoder.rank μ
         ∀ᵐ z ∂μ.prod lineMeasure, halfLabel (r z) = z.1 0 ∧
           G q (r z) = r (shift 1 z.1, z.2)) :
    ∃ Y, RuleTwo p q (rowSet i) Y := by
  let μ := (Q P i : Measure (W 2))
  let r := OrderedDecoder.rank μ
  have hr : MeasurePreserving r (μ.prod lineMeasure) lineMeasure :=
    ⟨OrderedDecoder.measurable_rank μ, OrderedDecoder.map_rank μ⟩
  have law := strip_law P i hf.measurable hA
  have pull := (ae_strip p hf.measurable i).mp (law.quasiMeasurePreserving.ae h)
  refine ⟨r ∘ readRow p i, (hr.comp law).measurable, (hr.comp law).map_eq, ?_, ?_, ?_⟩
  · filter_upwards [pull] with z hz
    intro hit
    have ho : A p z.1 ∈ origin i := (mem_rowSet i z.1).mp hit
    exact (hz hit).1.trans ((stream_first i _ ho).trans (sign_eq z.1))
  · filter_upwards [pull] with z hz
    intro hit
    change r (stream i (A p (F p z.1)), z.2) = G q (r (readRow p i z))
    rw [stream_step, ite_eq_left ((mem_rowSet i _).mp hit)]
    exact (hz hit).2.symm
  · exact ae_of_all _ fun z miss ↦ by
      change r (stream i (A p (F p z.1)), z.2) = r (stream i (A p z.1), z.2)
      rw [stream_step, ite_eq_right (mt (mem_rowSet i z.1).mpr miss)]

end EntropyFormula1324.RowClocks
