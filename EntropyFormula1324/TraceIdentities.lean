import EntropyFormula1324.IntervalCoding.Iterates
import EntropyFormula1324.TraceIdentities.Grid
import EntropyFormula1324.TraceIdentities.Reading
import EntropyFormula1324.TraceIdentities.Infimum
import EntropyFormula1324.TraceIdentities.Gap
import EntropyFormula1324.TraceIdentities.Examples

/-! # Finite traces and the entropy infimum

* `correspondence` and `reading_staircase` use arbitrary prescribed sizes.
* `reading_recovery` separates the grouping and closing hypotheses.
* `tested_infimum` applies before grouping, closing or row agreement.
* `source_gaps` gives both boundaries and the unique split at every bar.
  For the resulting path use `Cuts.encode_valid`, `Cuts.decode_encode`
  and `Cuts.encode_edges_injective`.
* `Small.choice_counts` and `Small.start_counts` give the finite examples.
* `IntervalCoding.T_iterate_rank` and its two specializations identify
  every shifted rank on a single full-measure set.
-/

namespace EntropyFormula1324.TraceIdentities
open Bundle

/-- Here `Bundle.Complete` means agreement and two Dyck rows. Legality
additionally excludes crossings. A witness is a word on the path alphabet
with the prescribed projections and passing adjacent restrictions. -/
theorem reading_recovery :
    (∀ (z : Triple) (w : Letters), Complete z → Expansion z w →
      (Passing w ↔ ¬ Crossing z)) ∧
    (∀ z : Triple, Complete z → (PartialTest z ↔ ¬ Crossing z)) ∧
    (∀ ws : List Letters, (∀ w ∈ ws, LegalExpansion w) → Passing ws.flatten) ∧
    (∀ u v : Letters, Bundled u → Bundled v → project u = project v → u = v) ∧
    (∀ l w r : Letters, Nonreject (l ++ w ++ r) → PartialTest (project w)) ∧
    (∀ l w r : Letters, Passing (l ++ w ++ r) → Passing w ∧ PartialTest (project w)) ∧
    (∀ (p : List ℕ) (t : Plot.Projection p), Plot.Complete p t →
      ∃ w, Fragments.Witness t w) ∧
    (∀ (D : ℕ) (t : Trace.Tracks D) (l w r : Trace.Word),
      Fragments.Witness t (l ++ w ++ r) →
        Fragments.Witness (Trace.project D w) w ∧ Trace.Agree (Trace.project D w) ∧
        ∀ i, PartialTest (Fragments.triple (Trace.project D w) i)) := by
  refine ⟨?_, ?_, concatenate, fun _ _ => recover, ?_, ?_, fun _ _ => complete_witness, ?_⟩
  · intro z w h e
    exact ⟨fun a => (e.iff_nonreject h).mpr a.2,
      fun ok => ⟨e.1.bundled, (e.iff_nonreject h).mp ok⟩⟩
  · intro z h
    refine ⟨PartialTest.no_crossing, fun ok => ?_⟩
    have a := ((expand_iff h).mp ok).partialTest
    rwa [(expand_spec h).2] at a
  · intro l w r h
    exact (Nonreject.factor (l := l) (w := w) (r := r) h).partialTest
  · intro l w r h
    have a : Passing w := h.factor
    exact ⟨a, a.encode.1⟩
  · intro D t l w r h
    have a : Fragments.Witness (Trace.project D w) w := h.factor
    exact ⟨a, Trace.agree_project D w, Fragments.Allowed.test ⟨w,a⟩⟩

end EntropyFormula1324.TraceIdentities
