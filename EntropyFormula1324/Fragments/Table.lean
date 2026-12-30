import EntropyFormula1324.Entropy
import EntropyFormula1324.Fragments.Witness

/-! Finite measures with zero padding. Each point has one weight, even when a
construction visits the same point more than once. -/

noncomputable section
namespace EntropyFormula1324.Fragments
open Finset Real Trace
open scoped Classical

structure Table (α : Type) where
  carrier : Finset α
  wt : α → ℝ
  nn : ∀ x, 0 ≤ wt x
  off : ∀ x, x ∉ carrier → wt x = 0

namespace Table
variable {α : Type} (μ : Table α)

def eval (f : α → ℝ) := ∑ x ∈ μ.carrier, μ.wt x * f x
def mass := μ.eval fun _ => 1

theorem extend {s : Finset α} (h : μ.carrier ⊆ s) (f : α → ℝ) :
    μ.eval f = ∑ x ∈ s, μ.wt x * f x :=
  sum_subset h fun x _ hx => by rw [μ.off x hx, zero_mul]

theorem mem {x : α} (h : 0 < μ.wt x) : x ∈ μ.carrier :=
  by_contra fun hx => h.ne' (μ.off x hx)

def plus (ν : Table α) : Table α where
  carrier := μ.carrier ∪ ν.carrier
  wt x := μ.wt x + ν.wt x
  nn x := add_nonneg (μ.nn x) (ν.nn x)
  off x h := by
    simp only [mem_union, not_or] at h
    rw [μ.off x h.1, ν.off x h.2, add_zero]

theorem eval_plus (ν : Table α) (f : α → ℝ) :
    (μ.plus ν).eval f = μ.eval f + ν.eval f := by
  rw [μ.extend (subset_union_left (s₂ := ν.carrier)),
    ν.extend (subset_union_right (s₁ := μ.carrier))]
  simp only [eval, plus, add_mul, sum_add_distrib]

theorem eval_le {f g : α → ℝ} (h : ∀ x, 0 < μ.wt x → f x ≤ g x) :
    μ.eval f ≤ μ.eval g := by
  apply sum_le_sum
  intro x _
  rcases (μ.nn x).eq_or_lt with e | e
  · simp [← e]
  exact mul_le_mul_of_nonneg_left (h x e) e.le

theorem eval_eq {f g : α → ℝ} (h : ∀ x, 0 < μ.wt x → f x = g x) :
    μ.eval f = μ.eval g :=
  le_antisymm (μ.eval_le fun x hx => (h x hx).le) (μ.eval_le fun x hx => (h x hx).ge)

theorem eval_add (f g : α → ℝ) :
    μ.eval (fun x => f x + g x) = μ.eval f + μ.eval g := by
  simp only [eval, mul_add, sum_add_distrib]

theorem eval_mul (c : ℝ) (f : α → ℝ) :
    μ.eval (fun x => c * f x) = c * μ.eval f := by
  simp only [eval, mul_sum, mul_left_comm c]

theorem eval_const (c : ℝ) : μ.eval (fun _ => c) = μ.mass * c := by
  simp [mass, eval, sum_mul]

theorem eval_point (x : α) : μ.eval (fun y => if y = x then 1 else 0) = μ.wt x := by
  by_cases h : x ∈ μ.carrier
  · simp [eval, h]
  simp [eval, h, μ.off x h]

variable (A : α → Bits)

def fiber (a : Bits) := μ.carrier.filter fun x => A x = a
def marginal (a : Bits) := ∑ x ∈ μ.fiber A a, μ.wt x
def prob (x : α) := μ.wt x / μ.marginal A (A x)
def cost (x : α) := -log (μ.prob A x)
def conditional := μ.eval (μ.cost A)

theorem marginal_eval (a : Bits) :
    μ.marginal A a = μ.eval (fun x => if A x = a then 1 else 0) := by
  simp [marginal, fiber, eval, sum_filter]

theorem total_fibers (f : α → ℝ) :
    ∑ a ∈ μ.carrier.image A, ∑ x ∈ μ.fiber A a, f x = ∑ x ∈ μ.carrier, f x :=
  sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem A) _

theorem wt_le (x : α) : μ.wt x ≤ μ.marginal A (A x) := by
  by_cases h : x ∈ μ.carrier
  · exact single_le_sum (f := μ.wt) (fun y _ => μ.nn y) (mem_filter.mpr ⟨h, rfl⟩)
  rw [μ.off x h]
  exact sum_nonneg fun y _ => μ.nn y

theorem prob_nn (x : α) : 0 ≤ μ.prob A x :=
  div_nonneg (μ.nn _) ((μ.nn _).trans (μ.wt_le A x))

theorem prob_pos {x : α} (h : 0 < μ.wt x) : 0 < μ.prob A x :=
  div_pos h (h.trans_le (μ.wt_le A x))

theorem prob_sum (s : Finset α) (a : Bits) (h : ∀ x ∈ s, A x = a) :
    ∑ x ∈ s, μ.prob A x ≤ 1 := by
  have le : ∑ x ∈ s, μ.wt x ≤ μ.marginal A a := by
    rw [μ.marginal_eval, μ.extend (s := s ∪ μ.carrier) subset_union_right]
    refine le_trans (b := ∑ x ∈ s, μ.wt x * (if A x = a then 1 else 0)) ?_
      (sum_le_sum_of_subset_of_nonneg subset_union_left ?_)
    · exact le_of_eq (sum_congr rfl fun x hx => by simp [h x hx])
    · intro x _ _
      split <;> simp [μ.nn]
  calc
    _ = ∑ x ∈ s, μ.wt x / μ.marginal A a :=
      sum_congr rfl fun x hx => by rw [prob, h x hx]
    _ ≤ 1 := by
      simp only [div_eq_mul_inv, ← sum_mul]
      rw [← div_eq_mul_inv]
      by_cases e : μ.marginal A a = 0
      · simp [e]
      have hn : 0 ≤ μ.marginal A a := sum_nonneg fun x _ => μ.nn x
      exact (div_le_one (hn.lt_of_ne (Ne.symm e))).mpr le

theorem cost_nn (x : α) : 0 ≤ μ.cost A x := by
  have le := μ.prob_sum A {x} (A x) (by simp)
  exact neg_nonneg.mpr (log_nonpos (μ.prob_nn A x) (by simpa using le))

/-- The unnormalized sum of the entropies of the conditional laws, weighted
by the mass of each first word. Each row can be normalized by Entropy.row_normalize. -/
theorem conditional_rows :
    μ.conditional A = ∑ a ∈ μ.carrier.image A,
      Entropy.row (fun x : μ.fiber A a => μ.wt x) := by
  unfold conditional eval
  rw [← μ.total_fibers A]
  apply sum_congr rfl
  intro a _
  rw [Entropy.row_eq, sum_coe_sort, ← sum_coe_sort]
  apply sum_congr rfl
  intro x _
  have eq : A x = a := (mem_filter.mp x.property).2
  rcases (μ.nn x.val).eq_or_lt with e | e
  · rw [← e, zero_mul, zero_mul]
  have ha := e.trans_le (μ.wt_le A x)
  rw [cost, prob, log_div e.ne' ha.ne', neg_sub, eq, marginal]

theorem cross (q : α → ℝ) (nn : ∀ x, 0 ≤ q x)
    (pos : ∀ x, 0 < μ.wt x → 0 < q x)
    (sub : ∀ a, ∑ x ∈ μ.fiber A a, q x ≤ 1) :
    μ.conditional A ≤ μ.eval (fun x => -log (q x)) := by
  rw [conditional_rows, eval, ← μ.total_fibers A]
  apply sum_le_sum
  intro a _
  rw [← sum_coe_sort]
  exact Entropy.row_le_cross (q := fun x : μ.fiber A a => q x)
    (fun x => μ.nn x) (fun x => nn x) (by rw [sum_coe_sort]; exact sub a) (fun x => pos x)

theorem conditional_mono (ν : Table α) (h : ∀ x, μ.wt x ≤ ν.wt x) :
    μ.conditional A ≤ ν.conditional A := by
  refine (μ.cross A (ν.prob A) (ν.prob_nn A)
    (fun x hx => ν.prob_pos A (hx.trans_le (h x)))
    (fun a => ν.prob_sum A _ a fun _ hx => (mem_filter.mp hx).2)).trans ?_
  change μ.eval (ν.cost A) ≤ ν.eval (ν.cost A)
  rw [μ.extend (s := μ.carrier ∪ ν.carrier) subset_union_left,
    ν.extend (s := μ.carrier ∪ ν.carrier) subset_union_right]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h x) (ν.cost_nn A x)

theorem conditional_plus (ν : Table α) : μ.conditional A ≤ (μ.plus ν).conditional A :=
  μ.conditional_mono A _ fun x => le_add_of_nonneg_right (ν.nn x)

theorem conditional_congr (ν : Table α) (e : μ.wt = ν.wt) :
    μ.conditional A = ν.conditional A :=
  le_antisymm (μ.conditional_mono A ν fun x => (congrFun e x).le)
    (ν.conditional_mono A μ fun x => (congrFun e x).ge)

end Table
end EntropyFormula1324.Fragments
