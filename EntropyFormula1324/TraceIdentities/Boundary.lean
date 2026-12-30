import EntropyFormula1324.ReflectedEdge.Append
import Mathlib.Data.Nat.Find

/-! Primitive contours, simultaneous cuts and the two sign projections. -/

namespace EntropyFormula1324.TraceIdentities.Contour
open Trace

def Primitive (u : Bits) : Prop :=
  Balanced u ∧ 0 < u.length ∧ ∀ n, 0 < n → n < u.length → ¬ Balanced (u.take n)

abbrev Tree := {u : Bits // Primitive u}
abbrev Forest := List Tree
def half (a : Tree) := a.val.length / 2
def size (F : Forest) := (F.map half).sum
def row (F : Forest) : Bits := (F.map Subtype.val).flatten

variable {u v : Bits} {F G : Forest} {i j k l : Nat}

theorem tree_counts (a : Tree) :
    a.val.count true = half a ∧ a.val.count false = half a ∧ 0 < half a := by
  have := Cuts.binary_length a.val
  have := a.property.1.1
  have := a.property.2.1
  unfold half
  omega

theorem size_cons (a : Tree) (F : Forest) : size (a :: F) = half a + size F := by
  simp [size]

theorem size_append (F G : Forest) : size (F ++ G) = size F + size G := by
  simp [size]

theorem row_cons (a : Tree) (F : Forest) : row (a :: F) = a.val ++ row F := rfl

theorem row_append (F G : Forest) : row (F ++ G) = row F ++ row G := by
  simp [row]

theorem balanced_append (hu : Balanced u) : Balanced (u ++ v) ↔ Balanced v := by
  constructor
  · intro h
    refine ⟨?_, fun n hn => ?_⟩
    · have := h.1
      simp only [List.count_append, hu.1] at this
      omega
    · have := h.2 (u.length + n) (by simp [hn])
      rw [List.take_length_add_append, List.count_append, List.count_append, hu.1] at this
      omega
  · intro hv
    refine ⟨by simp [hu.1, hv.1], fun n hn => ?_⟩
    by_cases e : n ≤ u.length
    · rw [List.take_append_of_le_length e]
      exact hu.2 _ e
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge e)
    rw [List.length_append] at hn
    rw [List.take_length_add_append, List.count_append, List.count_append, hu.1]
    exact Nat.add_le_add_left (hv.2 m (by omega)) _

theorem row_count (F : Forest) (x : Bool) : (row F).count x = size F := by
  induction F with
  | nil => rfl
  | cons a F ih =>
    rw [row_cons, List.count_append, ih, size_cons]
    cases x
    · rw [(tree_counts a).2.1]
    · rw [(tree_counts a).1]

theorem parse {w : Bits} (hw : Balanced w) : ∃ F : Forest, row F = w := by
  classical
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    by_cases e : w = []
    · exact ⟨[], e.symm⟩
    have pos := List.length_pos_of_ne_nil e
    have ex : ∃ n, 0 < n ∧ n ≤ w.length ∧ Balanced (w.take n) :=
      ⟨_, pos, le_rfl, by rwa [List.take_length]⟩
    let n := Nat.find ex
    obtain ⟨hn, le, bal⟩ : 0 < n ∧ n ≤ w.length ∧ Balanced (w.take n) := Nat.find_spec ex
    have len : (w.take n).length = n := by simp [Nat.min_eq_left le]
    have prim : Primitive (w.take n) := by
      refine ⟨bal, len.symm ▸ hn, fun m hm ml h => ?_⟩
      rw [len] at ml
      rw [List.take_take, Nat.min_eq_left ml.le] at h
      exact Nat.find_min ex ml ⟨hm, ml.le.trans le, h⟩
    have hd : Balanced (w.drop n) := (balanced_append bal).mp (by rwa [List.take_append_drop])
    obtain ⟨F, hF⟩ := ih (w.drop n) (show (w.drop n).length < w.length by
      rw [List.length_drop]; omega) hd
    exact ⟨⟨_, prim⟩ :: F, by rw [row_cons, hF]; exact List.take_append_drop n w⟩

def Join (F G : Forest) (s : Bits) : Prop :=
  s.count true = size F ∧ s.count false = size G

end EntropyFormula1324.TraceIdentities.Contour

namespace EntropyFormula1324.TraceIdentities.Contour
open Trace

def Boundary (F : Forest) (n : Nat) : Prop := ∃ A B : Forest, F = A ++ B ∧ n = size A

def Free (F G : Forest) (s : Bits) (j : Nat) : Prop :=
  j ≤ s.length ∧ Boundary F ((s.take j).count true) ∧ Boundary G ((s.take j).count false)

structure Pieces where
  x₁ : Forest
  x₂ : Forest
  y₁ : Forest
  y₂ : Forest
  front : Bits
  back : Bits

def Split (F G : Forest) (s : Bits) (j : Nat) (p : Pieces) : Prop :=
  F = p.x₁ ++ p.x₂ ∧ G = p.y₁ ++ p.y₂ ∧ s = p.front ++ p.back ∧ j = p.front.length ∧
  Join p.x₁ p.y₁ p.front ∧ Join p.x₂ p.y₂ p.back

variable {F G A B C D : Forest} {s u v : Bits} {n j : Nat} {p q : Pieces}

theorem size_zero (h : size F = 0) : F = [] := by
  cases F with
  | nil => rfl
  | cons a F =>
    rw [size_cons] at h
    have := (tree_counts a).2.2
    omega

theorem split_le (e : A ++ B = C ++ D) (h : size A ≤ size C) :
    ∃ U : Forest, C = A ++ U ∧ B = U ++ D := by
  induction A generalizing C with
  | nil => exact ⟨C, rfl, e⟩
  | cons a A ih =>
    cases C with
    | nil =>
      change size (a :: A) ≤ 0 at h
      rw [size_cons] at h
      have := (tree_counts a).2.2
      omega
    | cons c C =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, eq⟩ := e
      rw [size_cons, size_cons] at h
      obtain ⟨U, rfl, hu⟩ := ih eq (by omega)
      exact ⟨U, rfl, hu⟩

theorem split_eq (e : A ++ B = C ++ D) (h : size A = size C) : A = C ∧ B = D := by
  obtain ⟨U, rfl, rfl⟩ := split_le e h.le
  rw [size_append] at h
  rw [size_zero (show size U = 0 by omega)]
  simp

theorem boundary_zero (F : Forest) : Boundary F 0 := ⟨[], F, rfl, rfl⟩

theorem boundary_end (F : Forest) : Boundary F (size F) :=
  ⟨F, [], (List.append_nil _).symm, rfl⟩

theorem boundary_tail (A B : Forest) (n : Nat) :
    Boundary (A ++ B) (size A + n) ↔ Boundary B n := by
  constructor
  · rintro ⟨C, D, e, eq⟩
    obtain ⟨U, rfl, hu⟩ := split_le e (by omega)
    rw [size_append] at eq
    exact ⟨U, D, hu, by omega⟩
  · rintro ⟨C, D, rfl, rfl⟩
    exact ⟨A ++ C, D, (List.append_assoc _ _ _).symm, (size_append _ _).symm⟩

theorem free_zero (F G : Forest) (s : Bits) : Free F G s 0 :=
  ⟨Nat.zero_le _, boundary_zero _, boundary_zero _⟩

theorem free_end (h : Join F G s) : Free F G s s.length := by
  rw [Free, List.take_length, h.1, h.2]
  exact ⟨le_rfl, boundary_end _, boundary_end _⟩

theorem Split.unique (e : Split F G s j p) (d : Split F G s j q) : p = q := by
  cases p with
  | mk A B C D u v =>
    cases q with
    | mk E H I J w z =>
      simp only [Split] at e d
      obtain ⟨rfl, rfl, rfl, rfl, hu, _⟩ := e
      obtain ⟨x, y, t, len, hw, _⟩ := d
      have eq := congrArg (List.take u.length) t
      rw [List.take_left, len, List.take_left] at eq
      subst w
      obtain rfl := List.append_cancel_left t
      obtain ⟨rfl, rfl⟩ := split_eq x (hu.1.symm.trans hw.1)
      obtain ⟨rfl, rfl⟩ := split_eq y (hu.2.symm.trans hw.2)
      rfl

theorem split_of_free (h : Join F G s) : Free F G s j → ∃! p, Split F G s j p := by
  rintro ⟨le, ⟨A, B, rfl, a⟩, C, D, rfl, c⟩
  have t := h.1
  have f := h.2
  rw [← List.take_append_drop j s, List.count_append, a, size_append] at t
  rw [← List.take_append_drop j s, List.count_append, c, size_append] at f
  have e : Split (A ++ B) (C ++ D) s j ⟨A, B, C, D, s.take j, s.drop j⟩ :=
    ⟨rfl, rfl, (List.take_append_drop j s).symm, by simp [Nat.min_eq_left le],
      ⟨a, c⟩, Nat.add_left_cancel t, Nat.add_left_cancel f⟩
  exact ⟨_, e, fun _ d => Split.unique d e⟩

end EntropyFormula1324.TraceIdentities.Contour

/-! For an open, its descendants follow it. For a close they precede it.
Ranks after erasure count only matched occurrences. -/

namespace EntropyFormula1324.TraceIdentities
open Trace Cuts Contour

def Clear (x : Bool) (m : Marks) (n : ℕ) : Prop :=
  ∀ (a b : Marks) (v : Bits), m = a ++ some v :: b →
    if x then (clean a).length < n → (clean a).length + 1 + v.count true ≤ n
    else n ≤ (clean a).length → n + v.count false ≤ (clean a).length

variable {n : ℕ} {l r : Marks} {w v : Bits} {x : Bool}

theorem clear_none (h : Clear x (none :: l) n) : Clear x l n :=
  fun a b v e => h (none :: a) b v (by simp [e])

theorem clear_tail (h : Clear x (l ++ r) ((clean l).length + n)) : Clear x r n := by
  intro a b v e
  have d := h (l ++ a) b v (by simp [e])
  cases x <;> simp only [clean_append, List.length_append, Bool.false_eq_true,
    ite_false, ite_true] at d ⊢ <;> omega

theorem close_root (h : Balanced v) :
    ∃ a, marks false (tree v) = a ++ [some v] ∧ (clean a).length = v.count false := by
  obtain ⟨p,e⟩ := tree_root h
  have q := (pair_marks p).2
  have t : (tree v).take (v.length+1) = true :: v := by simp [tree]
  rw [t, e] at q
  change (marks false (tree v))[v.count false]? = some (some v) at q
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp q
  have len : (marks false (tree v)).length = v.count false + 1 := by simp [tree]
  have d := List.take_concat_get' (marks false (tree v)) (v.count false) lt
  rw [eq, ← len, List.take_length] at d
  refine ⟨_, d.symm, ?_⟩
  have c := clean_balanced (tree_balanced h) false
  rw [← d, clean_append, clean_some, clean_nil] at c
  rw [List.append_cancel_right c, List.length_take, Nat.min_eq_left lt.le]

theorem clear_block {A : Forest} (h : Balanced v) (e : Contour.row A = tree v)
    (hn : 0 < n) (c : Clear true (marks true (tree v) ++ l) n ∨
      Clear false (marks false (tree v) ++ r) n) : size A ≤ n := by
  rcases c with c | c
  · obtain ⟨a,ha,_⟩ := tree_head h
    have d : 0 + 1 + v.count true ≤ n :=
      c [] (a ++ l) v (by simp [ha]) hn
    rw [← row_count A true, e]
    simpa [tree, Nat.add_comm] using d
  · obtain ⟨a,ha,ca⟩ := close_root h
    have d : n ≤ (clean a).length → n + v.count false ≤ (clean a).length :=
      c a r v (by simp [ha])
    rw [← row_count A false, e]
    have : v.count false + 1 ≤ n := by omega
    simpa [tree] using this

/-- The erased forest is identified on both projections. Either row
criterion suffices for the corresponding rank to cut between trees. -/
theorem erased_forest (h : Row w l r) :
    ∃ F : Forest, marks true (Contour.row F) = clean l ∧
      marks false (Contour.row F) = clean r ∧
      ∀ n ≤ size F, Clear true l n ∨ Clear false r n → Boundary F n := by
  induction h with
  | nil =>
    refine ⟨[], rfl, rfl, fun n hn _ => ?_⟩
    exact (Nat.eq_zero_of_le_zero hn).symm ▸ boundary_zero []
  | close _ ih =>
    obtain ⟨F,a,b,d⟩ := ih
    exact ⟨F,a,b,fun n hn c => d n hn (c.imp_right clear_none)⟩
  | free _ _ ih =>
    obtain ⟨F,a,b,d⟩ := ih
    exact ⟨F,a,b,fun n hn c => d n hn (c.imp_left clear_none)⟩
  | @block v w l r hv _ ih =>
    obtain ⟨F,a,b,d⟩ := ih
    obtain ⟨A,e⟩ := parse (tree_balanced hv)
    have s := safe_left (plain_balanced (tree_balanced hv) true) (Contour.row F)
    refine ⟨A ++ F, ?_, ?_, ?_⟩
    · rw [row_append, e, s.marks_append, a, clean_append, clean_balanced (tree_balanced hv)]
    · rw [row_append, e, s.marks_append, b, clean_append, clean_balanced (tree_balanced hv)]
    intro n hn c
    by_cases z : n = 0
    · exact z.symm ▸ boundary_zero _
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (clear_block hv e (by omega) c)
    rw [size_append] at hn
    rw [boundary_tail]
    apply d k (by omega)
    have len (x : Bool) : (clean (marks x (tree v))).length = size A := by
      rw [clean_balanced (tree_balanced hv), marks_length, ← e, row_count]
    rcases c with c | c
    · rw [← len true] at c
      exact .inl (clear_tail c)
    · rw [← len false] at c
      exact .inr (clear_tail c)

end EntropyFormula1324.TraceIdentities
