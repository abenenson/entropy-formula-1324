import EntropyFormula1324.Fragments.Code

/-! Sliding windows and offsets. The summand can test one word or all words. -/

noncomputable section
namespace EntropyFormula1324.Fragments
open Finset Trace

variable {α : Type}

@[simp] theorem total_nil (f : α → ℝ) : total f [] = 0 := rfl
@[simp] theorem total_cons (f : α → ℝ) (x : α) (l : List α) :
    total f (x :: l) = f x + total f l := rfl

theorem total_map (g : α → Bits) (f : Bits → ℝ) (l : List α) :
    total f (l.map g) = total (fun x => f (g x)) l := by simp [total, Function.comp_def]

def start (s : ℕ) (f : Bits → ℝ) (w : Bits) :=
  if s ≤ w.length then f (w.take s) else 0

/-- Each nonempty suffix contributes its first s letters if it has that many. -/
def windows (s : ℕ) (f : Bits → ℝ) : Bits → ℝ
  | [] => 0
  | b :: w => start s f (b :: w) + windows s f w

variable {s : ℕ} {f : Bits → ℝ}

theorem short_windows (h : ∀ w, 0 ≤ f w ∧ f w ≤ 1) (a b : Bits) (ha : a.length < s) :
    windows s f a = 0 ∧ windows s f b ≤ windows s f (a ++ b) ∧
      windows s f (a ++ b) ≤ windows s f b + a.length := by
  induction a with
  | nil => simp [windows]
  | cons x a ih =>
    obtain ⟨e, lo, hi⟩ := ih (by simp at ha; omega)
    have step : 0 ≤ start s f (x :: (a ++ b)) ∧ start s f (x :: (a ++ b)) ≤ 1 := by
      unfold start
      split
      · exact h _
      simp
    rw [windows, start, ite_eq_right (not_le.mpr ha), e, zero_add, List.cons_append,
      windows, List.length_cons, Nat.cast_add, Nat.cast_one]
    refine ⟨rfl, ?_⟩
    constructor <;> linarith only [lo, hi, step.1, step.2]

theorem append_windows (h : ∀ w, 0 ≤ f w ∧ f w ≤ 1) (a b : Bits) :
    windows s f a + windows s f b ≤ windows s f (a ++ b) ∧
    windows s f (a ++ b) ≤ windows s f a + windows s f b + ((s-1 : ℕ) : ℝ) := by
  induction a with
  | nil => simp [windows]
  | cons x a ih =>
    by_cases e : s ≤ (x :: a).length
    · have eq : start s f ((x :: a) ++ b) = start s f (x :: a) := by
        have he : s ≤ ((x :: a) ++ b).length := by rw [List.length_append]; omega
        rw [start, start, ite_eq_left he, ite_eq_left e, List.take_append_of_le_length e]
      rw [List.cons_append] at eq
      rw [List.cons_append, windows, windows, eq]
      constructor <;> linarith only [ih.1, ih.2]
    · obtain ⟨z, lo, hi⟩ := short_windows h (x :: a) b (lt_of_not_ge e)
      have le : ((x :: a).length : ℝ) ≤ ((s-1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by omega)
      rw [z, zero_add]
      exact ⟨lo, hi.trans (add_le_add le_rfl le)⟩

theorem split_windows (h : ∀ w, 0 ≤ f w ∧ f w ≤ 1) (A : α → Bits)
    (l : List α) (ne : l ≠ []) :
    total (fun x => windows s f (A x)) l ≤ windows s f (l.flatMap A) ∧
    windows s f (l.flatMap A) + ((s-1 : ℕ) : ℝ) ≤
      total (fun x => windows s f (A x) + ((s-1 : ℕ) : ℝ)) l := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    by_cases e : l = []
    · simp [e]
    have a := append_windows (s := s) h (A x) (l.flatMap A)
    rw [List.flatMap_cons, total_cons, total_cons]
    constructor <;> linarith only [a.1, a.2, (ih e).1, (ih e).2]

theorem split_length (A : α → Bits) (l : List α) :
    total (fun x => ((A x).length : ℝ)) l = (l.flatMap A).length := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]

variable {r : ℕ}

/-- Successive full blocks from the origin. -/
def grid (r : ℕ) (hr : 0 < r) (f : Bits → ℝ) (w : Bits) : ℝ :=
  if _ : r ≤ w.length then f (w.take r) + grid r hr f (w.drop r) else 0
termination_by w.length
decreasing_by rw [List.length_drop]; omega

theorem grid_step (hr : 0 < r) (f : Bits → ℝ) (w : Bits) :
    grid r hr f w = start r f w + grid r hr f (w.drop r) := by
  rw [grid, start]
  by_cases e : r ≤ w.length
  · rw [dite_eq_left e, ite_eq_left e]
  rw [dite_eq_right e, ite_eq_right e, grid, dite_eq_right (by rw [List.length_drop]; omega), zero_add]

theorem grid_sum (hr : 0 < r) (f : Bits → ℝ) (w : Bits) :
    ∑ k ∈ range r, grid r hr f (w.drop k) = windows r f w := by
  induction w with
  | nil =>
    have e : grid r hr f [] = 0 := by rw [grid, dite_eq_right (by simp [hr.ne'])]
    simp [e, windows]
  | cons x w ih =>
    obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    subst r
    rw [sum_range_succ']
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [grid_step hr f (x :: w), List.drop_succ_cons, windows]
    rw [sum_range_succ] at ih
    linarith only [ih]

/-- First block length k+1, followed by blocks of length r. -/
def score (r : ℕ) (hr : 0 < r) (f : Bits → ℝ) (w : Bits) (k : ℕ) :=
  (if k+1 = r then start r f w else 0) + grid r hr f (w.drop (k+1))

theorem score_sum (hr : 0 < r) (f : Bits → ℝ) (w : Bits) :
    ∑ k ∈ range r, score r hr f w k = windows r f w := by
  have hs : ∑ k ∈ range r, (if k+1 = r then start r f w else 0) = start r f w := by
    rw [sum_eq_single_of_mem (r-1) (mem_range.mpr (by omega)) (fun k _ hk => ite_eq_right (by omega)),
      ite_eq_left (by omega)]
  have slide := sum_range_succ' (fun k => grid r hr f (w.drop k)) r
  rw [sum_range_succ, grid_sum hr, List.drop_zero, grid_step hr f w] at slide
  unfold score
  rw [sum_add_distrib, hs]
  linarith only [slide]

end EntropyFormula1324.Fragments
