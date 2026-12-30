import EntropyFormula1324.Fragments

/-! The relatively independent product of two finite tables. The entropy
identity uses point costs on positive entries only. -/

noncomputable section
namespace EntropyFormula1324.FragmentGluing
open Fragments Trace Finset Real
open scoped Classical

variable {α β : Type} (μ ν : Table α) (A B : α → Bits)

def coupled : Table (α × α) where
  carrier := μ.carrier ×ˢ ν.carrier
  wt p := if B p.2 = A p.1 then μ.wt p.1 * ν.wt p.2 / ν.marginal B (B p.2) else 0
  nn p := by
    split
    · exact div_nonneg (mul_nonneg (μ.nn _) (ν.nn _)) ((ν.nn _).trans (ν.wt_le B _))
    exact le_rfl
  off p h := by
    rw [mem_product, not_and_or] at h
    rcases h with a | a
    · simp [μ.off _ a]
    · simp [ν.off _ a]

theorem coupled_pos {p : α × α} (hp : 0 < (coupled μ ν A B).wt p) :
    0 < μ.wt p.1 ∧ 0 < ν.wt p.2 ∧ B p.2 = A p.1 := by
  simp only [coupled] at hp
  split at hp
  next e =>
    refine ⟨(μ.nn _).lt_of_ne ?_, (ν.nn _).lt_of_ne ?_, e⟩ <;>
      intro hz <;> simp [← hz] at hp
  exact absurd hp (lt_irrefl _)

theorem coupled_sum (m : μ.marginal A = ν.marginal B) (x : α) :
    ∑ y ∈ ν.carrier, (coupled μ ν A B).wt (x,y) = μ.wt x := by
  calc
    _ = μ.wt x * ν.marginal B (A x) / ν.marginal B (A x) := by
      rw [div_eq_mul_inv]
      conv_rhs =>
        lhs
        rw [ν.marginal_eval, Table.eval, mul_sum]
      rw [sum_mul]
      apply sum_congr rfl
      intro y _
      by_cases e : B y = A x <;> simp [coupled, e, div_eq_mul_inv]
    _ = μ.wt x := by
      rw [← m]
      rcases (μ.nn x).eq_or_lt with h | h
      · simp [← h]
      exact mul_div_cancel_right₀ _ (h.trans_le (μ.wt_le A x)).ne'

theorem coupled_symm (m : μ.marginal A = ν.marginal B) (x y : α) :
    (coupled μ ν A B).wt (x,y) = (coupled ν μ B A).wt (y,x) := by
  by_cases e : B y = A x
  · simp [coupled, e, m, mul_comm]
  simp [coupled, e, Ne.symm e]

theorem coupled_left (m : μ.marginal A = ν.marginal B) (f : α → ℝ) :
    (coupled μ ν A B).eval (fun p => f p.1) = μ.eval f := by
  unfold Table.eval
  change ∑ p ∈ μ.carrier ×ˢ ν.carrier, (coupled μ ν A B).wt p * f p.1 = _
  rw [sum_product]
  exact sum_congr rfl fun x _ => by simp only [← sum_mul, coupled_sum μ ν A B m]

theorem coupled_right (m : μ.marginal A = ν.marginal B) (f : α → ℝ) :
    (coupled μ ν A B).eval (fun p => f p.2) = ν.eval f := by
  unfold Table.eval
  change ∑ p ∈ μ.carrier ×ˢ ν.carrier, (coupled μ ν A B).wt p * f p.2 = _
  rw [sum_product_right]
  apply sum_congr rfl
  intro y _
  simp only [coupled_symm μ ν A B m, ← sum_mul, coupled_sum ν μ B A m.symm]

theorem coupled_entropy (m : μ.marginal A = ν.marginal B) (F : α → Bits) :
    (coupled μ ν A B).conditional (fun p => F p.1) = μ.conditional F + ν.conditional B := by
  let ρ := coupled μ ν A B
  have marg (a : Bits) : ρ.marginal (fun p => F p.1) a = μ.marginal F a := by
    rw [Table.marginal_eval, Table.marginal_eval]
    exact coupled_left μ ν A B m (fun x => if F x = a then 1 else 0)
  unfold Table.conditional
  rw [← coupled_left μ ν A B m (μ.cost F), ← coupled_right μ ν A B m (ν.cost B),
    ← Table.eval_add]
  apply ρ.eval_eq
  intro p hp
  obtain ⟨hx, hy, e⟩ := coupled_pos μ ν A B hp
  have pr : ρ.prob (fun q => F q.1) p = μ.prob F p.1 * ν.prob B p.2 := by
    rw [Table.prob, marg, Table.prob, Table.prob]
    simp only [ρ, coupled, ite_eq_left e, div_eq_mul_inv]
    ac_rfl
  unfold Table.cost
  rw [pr, log_mul (μ.prob_pos F hx).ne' (ν.prob_pos B hy).ne', neg_add]

variable {μ ν}

def Push (σ : Table α) (τ : Table β) (g : α → β) :=
  ∀ f, τ.eval f = σ.eval (fun x => f (g x))

variable {σ : Table α} {τ : Table β} {g : α → β}

theorem Push.support (h : Push σ τ g) {y : β} (hy : 0 < τ.wt y) :
    ∃ x, 0 < σ.wt x ∧ g x = y := by
  by_contra! hn
  rw [← τ.eval_point y, h] at hy
  have hz := σ.eval_eq (f := fun x => if g x = y then (1:ℝ) else 0) (g := fun _ => 0)
    (fun x hx => ite_eq_right (hn x hx))
  rw [hz, Table.eval_const, mul_zero] at hy
  exact lt_irrefl _ hy

theorem Push.recover (h : Push σ τ g) (r : β → α)
    (recov : ∀ x, 0 < σ.wt x → r (g x) = x) (x : α) (hx : 0 < σ.wt x) :
    τ.wt (g x) = σ.wt x := by
  rw [← τ.eval_point, h, ← σ.eval_point x]
  apply σ.eval_eq
  intro y hy
  have iff : g y = g x ↔ y = x :=
    ⟨fun e => by rw [← recov y hy, e, recov x hx], congrArg g⟩
  simp only [iff]

theorem Push.entropy (h : Push σ τ g) (r : β → α)
    (recov : ∀ x, 0 < σ.wt x → r (g x) = x) (F : α → Bits) (G : β → Bits)
    (same : ∀ x, 0 < σ.wt x → G (g x) = F x) : τ.conditional G = σ.conditional F := by
  have m (a : Bits) : τ.marginal G a = σ.marginal F a := by
    rw [Table.marginal_eval, h, Table.marginal_eval]
    exact σ.eval_eq fun x hx => by rw [same x hx]
  rw [Table.conditional, h, Table.conditional]
  exact σ.eval_eq fun x hx => by
    unfold Table.cost Table.prob
    rw [h.recover r recov x hx, m, same x hx]

end EntropyFormula1324.FragmentGluing
