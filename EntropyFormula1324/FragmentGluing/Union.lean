import EntropyFormula1324.Fragments

/-! Two strips of n+1 rows overlap in one row. The relation on witnesses
merges two matching events, allowing private letters in every gap. -/

namespace EntropyFormula1324.FragmentGluing
open Trace Fragments

variable {n : ℕ} {u v w : Word}

inductive Weave (n : ℕ) : Word → Word → Word → Prop
  | nil : Weave n [] [] []
  | left {u v w x} : x < 2*n → Weave n u v w → Weave n (x::u) v (x::w)
  | right {u v w y} : 2 ≤ y → Weave n u v w →
      Weave n u (y::v) ((2*n+y)::w)
  | both {u v w y} : y < 2 → Weave n u v w →
      Weave n ((2*n+y)::u) (y::v) ((2*n+y)::w)

theorem shift_sign (n x : ℕ) : sign (2*n+x) = sign x := by
  unfold sign
  rw [show (2*n+x)%2 = x%2 by omega]

theorem weave_exists (b : Bounded (2*(n+1)) u) (e : edge (2*n) u = edge 0 v) :
    ∃ w, Weave n u v w := by
  induction u generalizing v with
  | nil =>
    induction v with
    | nil => exact ⟨[], .nil⟩
    | cons y v ih =>
      by_cases h : Touch 0 y
      · simp [edge, h] at e
      simp only [edge, ite_eq_right h] at e
      obtain ⟨w, hw⟩ := ih e
      exact ⟨_, .right (by unfold Touch at h; omega) hw⟩
  | cons x u ih =>
    obtain ⟨hx, hu⟩ := bounded_cons.mp b
    by_cases h : x < 2*n
    · rw [edge, ite_eq_right (show ¬Touch (2*n) x by unfold Touch; omega)] at e
      obtain ⟨w, hw⟩ := ih hu e
      exact ⟨_, .left h hw⟩
    have tx : Touch (2*n) x := by unfold Touch; omega
    rw [edge, ite_eq_left tx] at e
    induction v with
    | nil => simp [edge] at e
    | cons y v jh =>
      simp only [edge] at e
      by_cases ty : Touch 0 y
      · rw [ite_eq_left ty, List.cons.injEq] at e
        have t : Touch (2*n) (2*n+y) := by unfold Touch at *; omega
        have ex := touch_inj tx t (e.1.trans (shift_sign n y).symm)
        obtain ⟨w, hw⟩ := ih hu e.2
        rw [ex]
        exact ⟨_, .both (by unfold Touch at ty; omega) hw⟩
      rw [ite_eq_right ty] at e
      obtain ⟨w, hw⟩ := jh e
      exact ⟨_, .right (by unfold Touch at ty; omega) hw⟩

theorem Weave.bounded (h : Weave n u v w) (b : Bounded (2*(n+1)) v) :
    Bounded (2*(n+n+1)) w := by
  induction h with
  | nil => simp [Bounded]
  | left hx _ ih => exact bounded_cons.mpr ⟨by omega, ih b⟩
  | right _ _ ih | both _ _ ih =>
    obtain ⟨hy, hv⟩ := bounded_cons.mp b
    exact bounded_cons.mpr ⟨by omega, ih hv⟩

theorem Weave.edge_left (h : Weave n u v w) (i : ℕ) (hi : i ≤ 2*n) :
    edge i w = edge i u := by
  induction h with
  | nil => rfl
  | left _ _ ih | both _ _ ih => simp only [edge, ih]
  | @right _ _ _ y hy _ ih =>
    rw [edge, ite_eq_right (show ¬Touch i (2*n+y) by unfold Touch; omega), ih]

theorem Weave.edge_right (h : Weave n u v w) (i : ℕ) :
    edge (2*n+i) w = edge i v := by
  have t (y : ℕ) : Touch (2*n+i) (2*n+y) ↔ Touch i y := by unfold Touch; omega
  induction h with
  | nil => rfl
  | @left _ _ _ x hx _ ih =>
    rw [edge, ite_eq_right (show ¬Touch (2*n+i) x by unfold Touch; omega), ih]
  | right _ _ ih | both _ _ ih => simp only [edge, ih, shift_sign, t]

theorem Weave.adj_left (h : Weave n u v w) (i : ℕ) (hi : i < n) :
    adjacent i w = adjacent i u := by
  induction h with
  | nil => rfl
  | left _ _ ih | both _ _ ih =>
    unfold adjacent at *
    simp only [List.filterMap_cons, ih]
  | @right _ _ _ y hy _ ih =>
    have e : localLetter i (2*n+y) = none := by unfold localLetter; split_ifs <;> first | omega | rfl
    simpa only [adjacent, List.filterMap_cons, e] using ih

theorem Weave.adj_right (h : Weave n u v w) (i : ℕ) :
    adjacent (n+i) w = adjacent i v := by
  have t (y : ℕ) : localLetter (n+i) (2*n+y) = localLetter i y := by
    unfold localLetter
    split_ifs <;> first | omega | rfl
  induction h with
  | nil => rfl
  | @left _ _ _ x hx _ ih =>
    have e : localLetter (n+i) x = none := by unfold localLetter; split_ifs <;> first | omega | rfl
    simpa only [adjacent, List.filterMap_cons, e] using ih
  | right _ _ ih | both _ _ ih =>
    unfold adjacent at *
    simp only [List.filterMap_cons, t, ih]

theorem Weave.good (h : Weave n u v w) (a : Good (n+1) u) (b : Good (n+1) v) :
    Good (n+n+1) w := by
  refine ⟨h.bounded b.1, fun i => ?_⟩
  by_cases hi : i.val < n
  · rw [h.adj_left _ hi]
    exact a.2 ⟨i.val, by omega⟩
  have e : adjacent i.val w = adjacent (i.val-n) v := by
    simpa only [Nat.add_sub_of_le (le_of_not_gt hi)] using h.adj_right (i.val-n)
  rw [e]
  exact b.2 ⟨i.val-n, by omega⟩

def lhs (t : Tracks (n+n+1)) : Tracks (n+1) := fun j => t ⟨j.val, by omega⟩
def rhs (t : Tracks (n+n+1)) : Tracks (n+1) := fun j => t ⟨2*n+j.val, by omega⟩

theorem compatible_union (hn : 2 ≤ n+1) {x y : Tracks (n+1)}
    (a : Allowed x) (b : Allowed y) (e : row (lastRow hn) x = row (firstRow hn) y) :
    ∃ t : Tracks (n+n+1), Allowed t ∧ lhs t = x ∧ rhs t = y := by
  obtain ⟨u, hu, rfl⟩ := a
  obtain ⟨v, hv, rfl⟩ := b
  obtain ⟨w, h⟩ := weave_exists hu.1 (v := v) e
  refine ⟨project _ w, ⟨w, h.good hu hv, rfl⟩, ?_, ?_⟩
  · funext j
    exact h.edge_left j.val (by omega)
  · funext j
    exact h.edge_right j.val

theorem isolated_row {D : ℕ} (i : Fin D) (a : Bits) :
    ∃ t : Tracks D, Allowed t ∧ row i t = a ∧ ∀ j, j ≠ i → row j t = [] :=
  single_allowed i a

end EntropyFormula1324.FragmentGluing
