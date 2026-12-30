import EntropyFormula1324.FragmentGluing.Join

/-! Pad a cut law with the positive part of the discrepancy on the shared word. -/

noncomputable section
namespace EntropyFormula1324.FragmentGluing
open Fragments Trace Finset
open scoped Classical

variable {D r : ℕ} {m : ℝ}

def excess (r : ℕ) (u v : Bits → ℝ) := ∑ a ∈ binary r, max (u a - v a) 0

def missing (q : Table Bits) (p : Bits → ℝ) (hp : ∀ a, 0 ≤ p a) : Table Bits where
  carrier := q.carrier
  wt a := max (q.wt a - p a) 0
  nn _ := le_max_right _ _
  off a h := by rw [q.off _ h, max_eq_right (sub_nonpos.mpr (hp a))]

theorem missing_bounds (q : Table Bits) (p : Bits → ℝ) (hp : ∀ a, 0 ≤ p a)
    (sh : q.eval (fun a => if a.length < r then 1 else 0) ≤ 2*m)
    (len : ∀ a, 0 < q.wt a → a.length ≤ r) (ex : excess r q.wt p ≤ m) :
    (missing q p hp).mass ≤ 3*m ∧
    (missing q p hp).eval (fun a => a.length) ≤ (r:ℝ) * (3*m) := by
  let δ := missing q p hp
  have le (a : Bits) : δ.wt a ≤ q.wt a :=
    max_le (sub_le_self _ (hp a)) (q.nn a)
  have short_le : δ.eval (fun a => if a.length < r then 1 else 0) ≤ 2*m := by
    apply le_trans _ sh
    unfold Table.eval
    exact sum_le_sum (s := q.carrier) fun a _ => by
      by_cases e : a.length < r <;> simp [e, le a]
  have full_le : δ.eval (fun a => if a.length = r then 1 else 0) ≤ m := by
    apply le_trans _ ex
    change _ ≤ ∑ a ∈ binary r, δ.wt a
    rw [Table.eval]
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg
      (fun a ha => (mem_binary a r).mpr (mem_filter.mp ha).2) (fun a _ _ => δ.nn a)
  have hm : δ.mass ≤ 3*m := by
    apply le_trans _ (show 2*m + m ≤ 3*m by linarith)
    apply le_trans _ (add_le_add short_le full_le)
    rw [← Table.eval_add]
    apply δ.eval_le
    intro a ha
    rcases (len a (ha.trans_le (le a))).eq_or_lt with e | e
    · simp [e]
    · simp [e, e.ne]
  refine ⟨hm, ?_⟩
  calc
    _ ≤ δ.eval (fun _ => (r:ℝ)) :=
      δ.eval_le fun a ha => Nat.cast_le.mpr (len _ (ha.trans_le (le a)))
    _ = (r:ℝ) * δ.mass := by rw [Table.eval_const, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

structure Padded (h : 2 ≤ D) (μ τ : TraceMeasure D) (i : Fin D) (q : Bits → ℝ) (r : ℕ) (m : ℝ) :
    Prop where
  valid : Valid τ
  lower : μ.mass ≤ τ.mass
  upper : τ.mass ≤ μ.mass + 3*m
  shared : ∀ a, marginal τ i a = max (marginal μ i a) (q a)
  empty : ∀ j, j ≠ i → ∀ f : Bits → ℝ, f [] = 0 →
    τ.eval (fun t => f (row j t)) = μ.eval (fun t => f (row j t))
  length : lengthIntegral τ i ≤ lengthIntegral μ i + (r:ℝ) * (3*m)
  total : S τ = S μ + (lengthIntegral τ i - lengthIntegral μ i)
  entropy : C h μ ≤ C h τ

theorem pad (h : 2 ≤ D) (μ ν : TraceMeasure D) (i j : Fin D) (v : Valid μ)
    (sh : ν.eval (short j r) ≤ 2*m) (len : ∀ t, 0 < ν.wt t → (row j t).length ≤ r)
    (ex : excess r (marginal ν j) (marginal μ i) ≤ m) :
    ∃ τ, Padded h μ τ i (marginal ν j) r m := by
  obtain ⟨q, eq⟩ := transport_map ν (row j)
  have push : Push ν q (row j) := eq
  have qw : q.wt = marginal ν j := by
    funext a
    rw [← q.eval_point, eq, marginal, Table.marginal_eval]
    exact ν.eval_eq fun x _ => by by_cases e : row j x = a <;> simp [e]
  have hp (a : Bits) : 0 ≤ marginal μ i a := sum_nonneg fun x _ => μ.nn x
  let δ := missing q (marginal μ i) hp
  have sl : q.eval (fun a => if a.length < r then 1 else 0) ≤ 2*m := by
    rw [eq]
    exact sh
  have bound (a) (ha : 0 < q.wt a) : a.length ≤ r := by
    obtain ⟨t,ht,rfl⟩ := push.support ha
    exact len t ht
  obtain ⟨dm,dl⟩ := missing_bounds q _ hp sl bound (by rw [qw]; exact ex)
  choose g hg using isolated_row i
  obtain ⟨π, ep⟩ := transport_map δ g
  have pp : Push δ π g := ep
  have mass : (μ.plus π).mass = μ.mass + δ.mass := by
    unfold Table.mass
    rw [Table.eval_plus, ep]
  have empty (k) (hk : k ≠ i) (f : Bits → ℝ) (hf : f [] = 0) :
      (μ.plus π).eval (fun t => f (row k t)) = μ.eval (fun t => f (row k t)) := by
    rw [Table.eval_plus, ep]
    simp only [fun a => (hg a).2.2 k hk, hf, Table.eval_const, mul_zero, add_zero]
  refine ⟨μ.plus π, ?_, ?_, ?_, ?_, empty, ?_, ?_, C_plus h μ π⟩
  · intro t ht
    change 0 < μ.wt t + π.wt t at ht
    rcases (μ.nn t).eq_or_lt with e | e
    · rw [← e, zero_add] at ht
      obtain ⟨a,_,rfl⟩ := pp.support ht
      exact (hg a).1
    exact v _ e
  · rw [mass]
    exact le_add_of_nonneg_right (sum_nonneg fun a _ => mul_nonneg (δ.nn a) zero_le_one)
  · rw [mass]
    exact add_le_add_right dm _
  · intro a
    unfold marginal
    rw [Table.marginal_eval, Table.eval_plus, ep]
    rw [← μ.marginal_eval]
    have atom : δ.eval (fun z => if row i (g z) = a then 1 else 0) = δ.wt a := by
      rw [← δ.eval_point a]
      exact δ.eval_eq fun z _ => by by_cases e : z = a <;> simp [fun b => (hg b).2.1, e]
    rw [atom]
    change marginal μ i a + max (q.wt a - marginal μ i a) 0 =
      max (marginal μ i a) (marginal ν j a)
    rw [qw, add_max, add_zero, max_comm,
      show marginal μ i a + (marginal ν j a - marginal μ i a) = marginal ν j a by ring]
  · unfold lengthIntegral
    rw [Table.eval_plus, ep]
    simp only [fun a => (hg a).2.1]
    exact add_le_add_right dl _
  · have diff : ∑ k, (lengthIntegral (μ.plus π) k - lengthIntegral μ k) =
        lengthIntegral (μ.plus π) i - lengthIntegral μ i := by
      apply sum_eq_single_of_mem i (mem_univ _)
      intro k _ hk
      exact sub_eq_zero.mpr (empty k hk (fun a => (a.length : ℝ)) (by simp))
    rw [sum_sub_distrib] at diff
    unfold S
    linarith

end EntropyFormula1324.FragmentGluing
