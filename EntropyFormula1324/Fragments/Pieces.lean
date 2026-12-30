import EntropyFormula1324.Fragments.Windows

/-! Cut after the (k+1)-st letter in the designated cell, then every r letters.
A cut is internal only when another letter of that cell remains. -/

noncomputable section
namespace EntropyFormula1324.Fragments
open Trace

variable {D r k : ℕ}

def Ends (j : ℕ) (u : Word) := ∃ l x, u = l ++ [x] ∧ Touch j x

theorem cut_at (j : ℕ) (w : Word) (k : ℕ) (h : k < (edge j w).length) :
    ∃ u v, w = u ++ v ∧ Ends j u ∧ (edge j u).length = k+1 := by
  induction w generalizing k with
  | nil => simp [edge] at h
  | cons x w ih =>
    by_cases hx : Touch j x
    · rw [edge, ite_eq_left hx, List.length_cons] at h
      cases k with
      | zero =>
        exact ⟨[x], w, rfl, ⟨[], x, rfl, hx⟩, by simp [edge, hx]⟩
      | succ k =>
        obtain ⟨u, v, rfl, ⟨l, z, rfl, hz⟩, e⟩ := ih k (by omega)
        exact ⟨x :: (l ++ [z]), v, rfl, ⟨x :: l, z, rfl, hz⟩,
          by rw [edge, ite_eq_left hx, List.length_cons, e]⟩
    rw [edge, ite_eq_right hx] at h
    obtain ⟨u, v, rfl, ⟨l, z, rfl, hz⟩, e⟩ := ih k h
    exact ⟨x :: (l ++ [z]), v, rfl, ⟨x :: l, z, rfl, hz⟩,
      by rw [edge, ite_eq_right hx, e]⟩

abbrev readRow (i : Fin D) (w : Word) := edge (cell i).val w

inductive Cuts (i : Fin D) (r : ℕ) : ℕ → Word → List (Tracks D) → Prop
  | last {k w} (h : (readRow i w).length ≤ k+1) : Cuts i r k w [project D w]
  | more {k u v l} (e : Ends (cell i).val u) (len : (readRow i u).length = k+1)
      (tail : 0 < (readRow i v).length) (next : Cuts i r (r-1) v l) :
      Cuts i r k (u ++ v) (project D u :: l)

variable {i : Fin D} {w : Word} {l : List (Tracks D)}

theorem cuts_exist (i : Fin D) (r k : ℕ) (w : Word) : ∃ l, Cuts i r k w l := by
  by_cases h : (readRow i w).length ≤ k+1
  · exact ⟨_, .last h⟩
  obtain ⟨u, v, eq, he, len⟩ := cut_at (cell i).val w k (by change k < (readRow i w).length; omega)
  have e : (readRow i w).length = (readRow i u).length + (readRow i v).length := by
    rw [eq, readRow, edge_append, List.length_append]
  change (readRow i u).length = k+1 at len
  obtain ⟨t, ht⟩ := cuts_exist i r (r-1) v
  rw [eq]
  exact ⟨_, .more he len (by omega) ht⟩
termination_by (readRow i w).length
decreasing_by omega

theorem Cuts.ne (h : Cuts i r k w l) : l ≠ [] := by cases h <;> simp

theorem Cuts.cat (h : Cuts i r k w l) (j : Fin (2*D-1)) :
    l.flatMap (fun t => t j) = project D w j := by
  induction h with
  | last => simp
  | more _ _ _ _ ih => rw [List.flatMap_cons, ih, project_append]

theorem Cuts.valid (h : Cuts i r k w l) (hw : Good D w) : ∀ t ∈ l, Allowed t := by
  induction h with
  | last => simpa using (show Allowed (project D _) from ⟨_, hw, rfl⟩)
  | @more k u v l _ _ _ _ ih =>
    have hu : Good D u := Good.factor (l := []) (r := v) hw
    have hv : Good D v := Good.factor (l := u) (r := []) (by simpa using hw)
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨_, hu, rfl⟩
    exact ih hv t ht

def short (i : Fin D) (r : ℕ) (t : Tracks D) : ℝ :=
  if (row i t).length < r then 1 else 0

def full (i : Fin D) (r : ℕ) (f : Bits → ℝ) (t : Tracks D) : ℝ :=
  if (row i t).length = r then f (row i t) else 0

theorem Cuts.size (h : Cuts i r k w l) (hk : k < r) :
    (∀ t ∈ l, (row i t).length ≤ r) ∧
    total (short i r) l ≤ 1 + (if k+1 < r then 1 else 0) := by
  induction h with
  | @last k w len =>
    change (row i (project D w)).length ≤ k+1 at len
    refine ⟨by simpa using len.trans hk, ?_⟩
    simp only [total_cons, total_nil, add_zero, short]
    split_ifs <;> norm_num
  | @more k u v l _ len _ _ ih =>
    change (row i (project D u)).length = k+1 at len
    obtain ⟨le, bound⟩ := ih (by omega)
    rw [ite_eq_right (by omega : ¬ r-1+1 < r), add_zero] at bound
    constructor
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · omega
      exact le t ht
    rw [total_cons, short, len, add_comm]
    exact add_le_add bound le_rfl

theorem score_last (hr : 0 < r) (hk : k < r) (a : Bits) (ha : a.length ≤ k+1)
    (f : Bits → ℝ) :
    (if a.length = r then f a else 0) = score r hr f a k := by
  have z : grid r hr f [] = 0 := by rw [grid, dite_eq_right (by simp [hr.ne'])]
  rw [score, List.drop_eq_nil_of_le ha, z, add_zero, start, List.take_of_length_le (ha.trans hk)]
  split_ifs <;> first | rfl | omega

theorem score_more (hr : 0 < r) (a b : Bits) (ha : a.length = k+1) (f : Bits → ℝ) :
    (if a.length = r then f a else 0) + score r hr f b (r-1) = score r hr f (a ++ b) k := by
  have tail : score r hr f b (r-1) = grid r hr f b := by
    rw [score, Nat.sub_add_cancel hr, ite_eq_left rfl, ← grid_step]
  rw [tail, score, ← ha, List.drop_left]
  by_cases e : a.length = r
  · subst r
    rw [start, ite_eq_left rfl, ite_eq_left rfl,
      ite_eq_left (by rw [List.length_append]; omega), List.take_left]
  rw [ite_eq_right e, ite_eq_right e]

theorem Cuts.full_eq (h : Cuts i r k w l) (hk : k < r) (hr : 0 < r) (f : Bits → ℝ) :
    total (full i r f) l = score r hr f (readRow i w) k := by
  induction h with
  | last len =>
    rw [total_cons, total_nil, add_zero]
    exact score_last hr hk _ len f
  | @more k u v l _ len _ _ ih =>
    rw [total_cons, ih (by omega)]
    unfold readRow
    rw [edge_append]
    exact score_more hr (readRow i u) (readRow i v) len f

end EntropyFormula1324.Fragments
