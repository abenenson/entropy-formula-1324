import EntropyFormula1324.FragmentGluing.Double

/-!
# Finite iteration along matching exterior words

`iteration` retains the history of the cuts and joins and charges two cuts
per join. `iterated_bounds` gives the resulting bounds with the common
entropy allowance at each scale.
-/

noncomputable section
namespace EntropyFormula1324.FragmentGluing
open Fragments Real

def Matches (σ : TraceMeasure 2) (M d : ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ d → CloseAt σ 0 1 (M^i) ∧ CloseAt σ 1 0 (M^i)

/-- Indices are the number of doublings, remaining exponent and number
of row gaps. The most recent cut has size M to the remaining exponent plus one. -/
inductive Built (σ : TraceMeasure 2) (M : ℕ) : ℕ → ℕ → (n : ℕ) → TraceMeasure (n+1) → Prop
  | start (l : ℕ) : Built σ M 0 l 1 σ
  | step {j l n : ℕ} {h : 2 ≤ n+1} {μ : TraceMeasure (n+1)} {τ : TraceMeasure (n+n+1)} :
      Built σ M j (l+1) n μ → μ.mass ≤ 2/(M:ℝ)^((l+1)+1) →
      Doubled σ h μ (M^(l+1)) τ → Built σ M (j+1) l (n+n) τ

def Estimate (σ : TraceMeasure 2) (M j l n : ℕ) : Prop :=
  ∃ (h : 2 ≤ n+1) (μ : TraceMeasure (n+1)), Stage σ h μ ∧ Built σ M j l n μ ∧
    μ.mass ≤ 2/(M:ℝ)^(l+1) ∧
    S μ ≤ (n:ℝ) + 1 + 6*((n:ℝ)-1)/M ∧
    (n:ℝ)*C (by decide) σ - 2*((n:ℝ)-1)*psi (2/M) ≤ C h μ

variable {σ : TraceMeasure 2} {M d : ℕ}

theorem iteration (hM : 10 ≤ M) (v : Valid σ) (pos : 0 < σ.mass)
    (mass : σ.mass ≤ 2/(M:ℝ)^(d+1))
    (first : lengthIntegral σ 0 = 1) (last : lengthIntegral σ 1 = 1)
    (close : Matches σ M d) (j l : ℕ) (e : j+l = d) : Estimate σ M j l (2^j) := by
  induction j generalizing l with
  | zero =>
    rw [pow_zero]
    rw [Nat.zero_add] at e
    subst l
    refine ⟨by decide, σ, ⟨v,pos,first,last,initial_deficit σ 0,initial_deficit σ 1⟩,
      .start _, mass, ?_, ?_⟩
    · unfold S
      rw [Fin.sum_univ_two, first, last]
      norm_num
    simp
  | succ j ih =>
    obtain ⟨h,μ,a,hist,ma,sl,ce⟩ := ih (l+1) (by omega)
    obtain ⟨lr,rl⟩ := close (l+1) (by omega) (by omega)
    have le : M ≤ M^(l+1) := le_self_pow₀ (by omega) (by omega)
    obtain ⟨τ,t⟩ := double a (show 1 ≤ M^(l+1) by omega) lr rl
    have mc : μ.mass ≤ 2 / ((M^(l+1) : ℕ) * (M:ℝ)) := by
      rw [Nat.cast_pow, ← pow_succ]
      exact ma
    obtain ⟨mt,_,st,ct⟩ := t.bounds (M := M) (by exact_mod_cast hM) (by exact_mod_cast le) mc
    rw [pow_succ, mul_two]
    refine ⟨by omega, τ, t.stage, .step hist ma t, ?_, ?_, ?_⟩
    · rw [Nat.cast_pow] at mt
      exact mt
    · rw [Nat.cast_add]
      simp only [div_eq_mul_inv] at sl st ⊢
      linarith only [sl, st]
    rw [Nat.cast_add]
    linarith only [ce, ct]

theorem psi_nonneg {x : ℝ} (p : 0 < x) : 0 ≤ psi x := by
  rw [psi_eq p]
  exact mul_nonneg p.le (add_nonneg (add_nonneg (log_nonneg (by norm_num)) zero_le_one)
    (log_nonneg (le_add_of_nonneg_right (one_div_pos.mpr p).le)))

theorem enough_rows (hd : 1 ≤ d) : 2 ≤ 2^d + 1 :=
  (le_self_pow₀ (by decide : 1 ≤ (2:ℕ)) (Nat.ne_of_gt hd)).trans (Nat.le_succ _)

/-- The same valid law gives both exterior normalizations and all three bounds. -/
theorem iterated_bounds (hd : 1 ≤ d) (hM : 10 ≤ M) (σ : TraceMeasure 2)
    (v : Valid σ) (pos : 0 < σ.mass) (mass : σ.mass ≤ 2/(M:ℝ)^(d+1))
    (first : lengthIntegral σ 0 = 1) (last : lengthIntegral σ 1 = 1)
    (close : Matches σ M d) :
    ∃ ν : TraceMeasure (2^d + 1), Valid ν ∧ 0 < ν.mass ∧ ν.mass ≤ 2/(M:ℝ) ∧
      lengthIntegral ν (firstRow (enough_rows hd)) = 1 ∧
      lengthIntegral ν (lastRow (enough_rows hd)) = 1 ∧
      S ν ≤ ((2^d + 1 : ℕ) : ℝ) + 6*(((2^d : ℕ) : ℝ)-1)/M ∧
      ((2^d : ℕ) : ℝ)*C (by decide) σ - 2*((2^d : ℕ) : ℝ)*psi (2/M) ≤
        C (enough_rows hd) ν := by
  obtain ⟨h,ν,a,_,m,s,c⟩ := iteration hM v pos mass first last close d 0 (by omega)
  refine ⟨ν,a.valid,a.pos,by simpa using m,a.first,a.last,?_,?_⟩
  · rw [Nat.cast_add, Nat.cast_one]
    exact s
  have pm : (0:ℝ) < M := Nat.cast_pos.mpr (by omega)
  have p := psi_nonneg (show (0:ℝ) < 2/M by positivity)
  linarith only [p,c]

end EntropyFormula1324.FragmentGluing
