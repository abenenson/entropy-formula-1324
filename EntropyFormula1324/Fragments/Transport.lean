import EntropyFormula1324.Fragments.Pieces

/-! Finite linear combinations of counting measures and their exact support. -/

noncomputable section
namespace EntropyFormula1324.Fragments
open Finset
open scoped Classical

variable {α β : Type}

def Represents (I : (α → ℝ) → ℝ) := ∃ μ : Table α, ∀ f, μ.eval f = I f

theorem rep_zero : Represents (fun _ : α → ℝ => 0) := by
  refine ⟨⟨∅, fun _ => 0, fun _ => le_rfl, fun _ _ => rfl⟩, fun f => ?_⟩
  simp [Table.eval]

theorem rep_atom (x : α) : Represents (fun f : α → ℝ => f x) := by
  refine ⟨⟨{x}, fun y => if y = x then 1 else 0, fun y => ?_, fun y h => ?_⟩, fun f => ?_⟩
  · split <;> norm_num
  · exact ite_eq_right (by simpa using h)
  simp [Table.eval]

theorem rep_add {I J : (α → ℝ) → ℝ} (h : Represents I) (k : Represents J) :
    Represents (fun f => I f + J f) := by
  obtain ⟨μ, e⟩ := h
  obtain ⟨ν, d⟩ := k
  exact ⟨μ.plus ν, fun f => by rw [Table.eval_plus, e, d]⟩

theorem rep_mul {I : (α → ℝ) → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : Represents I) :
    Represents (fun f => c * I f) := by
  obtain ⟨μ, e⟩ := h
  refine ⟨⟨μ.carrier, fun x => c * μ.wt x, fun x => mul_nonneg hc (μ.nn x),
    fun x hx => by rw [μ.off x hx, mul_zero]⟩, fun f => ?_⟩
  simp only [← e, Table.eval, mul_sum, mul_assoc]

theorem rep_sum (s : Finset β) (I : β → (α → ℝ) → ℝ) (h : ∀ b, Represents (I b)) :
    Represents (fun f => ∑ b ∈ s, I b f) := by
  induction s using Finset.induction_on with
  | empty => simpa using (rep_zero (α := α))
  | @insert x s hx ih =>
    simp only [sum_insert hx]
    exact rep_add (h x) ih

theorem rep_total (l : List α) : Represents (fun f => total f l) := by
  induction l with
  | nil => exact rep_zero
  | cons x l ih => exact rep_add (rep_atom x) ih

theorem transport_map (μ : Table α) (g : α → β) :
    ∃ ν : Table β, ∀ f, ν.eval f = μ.eval (fun x => f (g x)) :=
  rep_sum μ.carrier (fun x f => μ.wt x * f (g x)) fun x => rep_mul (μ.nn x) (rep_atom _)

variable {μ : Table α} {ν : Table β} {r : ℕ} {L : ℕ → α → List β}

def Transport (μ : Table α) (ν : Table β) (r : ℕ) (L : ℕ → α → List β) :=
  ∀ f, (r : ℝ) * ν.eval f = ∑ k ∈ range r, μ.eval (fun x => total f (L k x))

theorem transport_exists (μ : Table α) (L : ℕ → α → List β) (hr : 0 < r) :
    ∃ ν, Transport μ ν r L := by
  have pr : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have h := rep_sum (range r) (fun k f => μ.eval (fun x => total f (L k x))) (fun k =>
    rep_sum μ.carrier (fun x f => μ.wt x * total f (L k x)) fun x =>
      rep_mul (μ.nn x) (rep_total _))
  obtain ⟨ν, e⟩ := rep_mul (inv_pos.mpr pr).le h
  exact ⟨ν, fun f => by rw [e, mul_inv_cancel_left₀ pr.ne']⟩

theorem Transport.swap (h : Transport μ ν r L) (f : β → ℝ) :
    (r : ℝ) * ν.eval f = μ.eval (fun x => ∑ k ∈ range r, total f (L k x)) := by
  rw [h f]
  simp only [Table.eval, mul_sum]
  rw [sum_comm]

theorem Transport.lower (h : Transport μ ν r L) (hr : 0 < r) {f : β → ℝ} {c : ℝ}
    (le : ∀ k, k < r → c ≤ μ.eval (fun x => total f (L k x))) : c ≤ ν.eval f := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hr : (0:ℝ) < r)
  rw [h f]
  simpa using (sum_le_sum (s := range r) (f := fun _ => c)
    (g := fun k => μ.eval (fun x => total f (L k x))) fun k hk => le k (mem_range.mp hk))

theorem Transport.upper (h : Transport μ ν r L) (hr : 0 < r) {f : β → ℝ} {c : ℝ}
    (le : ∀ k, k < r → μ.eval (fun x => total f (L k x)) ≤ c) : ν.eval f ≤ c := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hr : (0:ℝ) < r)
  rw [h f]
  simpa using (sum_le_sum (s := range r) (g := fun _ => c)
    (f := fun k => μ.eval (fun x => total f (L k x))) fun k hk => le k (mem_range.mp hk))

def point (z y : β) : ℝ := if y = z then 1 else 0

theorem point_total (z : β) (l : List β) :
    0 ≤ total (point z) l ∧ (0 < total (point z) l ↔ z ∈ l) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases e : x = z
    · subst x
      simp only [total_cons, point, ↓reduceIte, List.mem_cons, true_or, iff_true]
      exact ⟨add_nonneg zero_le_one ih.1, add_pos_of_pos_of_nonneg zero_lt_one ih.1⟩
    rw [total_cons, point, ite_eq_right e, zero_add, List.mem_cons, or_iff_right (Ne.symm e)]
    exact ih

theorem Transport.support (h : Transport μ ν r L) (hr : 0 < r) (z : β) :
    0 < ν.wt z ↔ ∃ k < r, ∃ x, 0 < μ.wt x ∧ z ∈ L k x := by
  have e : (r : ℝ) * ν.wt z =
      ∑ k ∈ range r, ∑ x ∈ μ.carrier, μ.wt x * total (point z) (L k x) := by
    rw [← ν.eval_point z, h]
    rfl
  rw [← mul_pos_iff_of_pos_left (Nat.cast_pos.mpr hr : (0:ℝ) < r), e]
  constructor
  · intro pos
    by_contra hn
    apply pos.ne'
    apply sum_eq_zero
    intro k hk
    apply sum_eq_zero
    intro x _
    rcases (μ.nn x).eq_or_lt with a | a
    · rw [← a, zero_mul]
    have t := point_total z (L k x)
    have b := not_lt.mp (fun hp => hn ⟨k, mem_range.mp hk, x, a, t.2.mp hp⟩)
    rw [le_antisymm b t.1, mul_zero]
  rintro ⟨k, hk, x, hx, hz⟩
  have nn (j : ℕ) (a : α) := mul_nonneg (μ.nn a) (point_total z (L j a)).1
  exact sum_pos' (fun j _ => sum_nonneg fun a _ => nn j a)
    ⟨k, mem_range.mpr hk, sum_pos' (fun a _ => nn k a)
      ⟨x, μ.mem hx, mul_pos hx ((point_total z _).2.mpr hz)⟩⟩

end EntropyFormula1324.Fragments
