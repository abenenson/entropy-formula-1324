import EntropyFormula1324.TraceIdentities.Bars

/-! A bar's index in the erased shuffle is the number of retained
symbols strictly before it. Adjacent bars therefore share the same cut. -/

namespace EntropyFormula1324.TraceIdentities
open Trace Cuts Contour

noncomputable def forest (w : Bits) : Forest := (erased_forest (Cuts.row w)).choose

theorem forest_marks (w : Bits) (x : Bool) :
    marks x (Contour.row (forest w)) = clean (marks x w) := by
  have h := (erased_forest (Cuts.row w)).choose_spec
  cases x
  · exact h.2.1
  · exact h.1

theorem forest_size (w : Bits) (x : Bool) :
    (clean (marks x w)).length = size (forest w) := by
  rw [← forest_marks, marks_length, row_count]

theorem forest_empty : forest [] = [] :=
  size_zero (forest_size [] true).symm

def eraseBars (d : Tape) := bits (d.filter fun e => e.2.isSome)

theorem erased_count (d : Tape) (x : Bool) : (eraseBars d).count x = kept x d := by
  unfold kept eraseBars
  rw [← side_len]
  suffices side x (d.filter fun e => e.2.isSome) = clean (side x d) by rw [this]
  induction d with
  | nil => rfl
  | cons p d ih =>
    obtain ⟨y,a⟩ := p
    cases a <;> cases x <;> cases y <;> simp_all

theorem erase_bar (l r : Tape) (x : Bool) :
    eraseBars (l ++ (x,none) :: r) = eraseBars l ++ eraseBars r := by
  simp [eraseBars]

theorem tied_bar (l : Tape) (x : Bool) :
    (eraseBars (l ++ [(x,none)])).length = (eraseBars l).length := by
  simp [eraseBars]

variable {z : Bundle.Triple} {d l r : Tape} {x : Bool}

theorem erased_join (h : Reads z d) :
    Join (forest z.first) (forest z.second) (eraseBars d) := by
  rw [Join, erased_count, erased_count, kept, kept, ← h.op, ← h.cl]
  exact ⟨forest_size _ _, forest_size _ _⟩

theorem common_gap (test : Bundle.PartialTest z) (h : Reads z d)
    (e : d = l ++ (x,none) :: r) :
    Free (forest z.first) (forest z.second) (eraseBars d) (eraseBars l).length ∧
    ∃! p, Split (forest z.first) (forest z.second) (eraseBars d) (eraseBars l).length p := by
  subst d
  have j := erased_join h
  suffices f : Free (forest z.first) (forest z.second)
      (eraseBars (l ++ (x,none) :: r)) (eraseBars l).length from
    ⟨f, split_of_free j f⟩
  obtain ⟨a,b⟩ := bar_clear h (h.test.mp test)
  rw [Free, erase_bar, List.take_left, erased_count, erased_count]
  rw [erase_bar] at j
  refine ⟨by simp, (erased_forest (Cuts.row z.first)).choose_spec.2.2 _ ?_ (.inl a),
    (erased_forest (Cuts.row z.second)).choose_spec.2.2 _ ?_ (.inr b)⟩
  · change kept true l ≤ size (forest z.first)
    rw [← j.1, List.count_append, erased_count]
    omega
  · change kept false l ≤ size (forest z.second)
    rw [← j.2, List.count_append, erased_count]
    omega

/-- Includes both exterior shuffles. Every decoration of the given
shuffle yields the cut, and the forest for a row is the same on both edges. -/
theorem source_gaps {D t i : ℕ} {T : Tracks D} (h : T ∈ Cuts.B D t) (hi : i ≤ D) :
    (∃ d, Reads (source T i) d) ∧
    ∀ d, Reads (source T i) d →
      let F := forest (cell T i)
      let G := forest (cell T (i+1))
      let s := eraseBars d
      Join F G s ∧ Free F G s 0 ∧ Free F G s s.length ∧
      ∀ l x r, d = l ++ (x,none) :: r →
        Free F G s (eraseBars l).length ∧ ∃! p, Split F G s (eraseBars l).length p := by
  have test := source_ok h hi
  refine ⟨reads_exists test.1, fun d hd => ?_⟩
  have j := erased_join hd
  exact ⟨j, free_zero _ _ _, free_end j, fun _ _ _ e => common_gap test hd e⟩

end EntropyFormula1324.TraceIdentities
