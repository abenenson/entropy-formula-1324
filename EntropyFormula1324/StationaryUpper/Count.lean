import EntropyFormula1324.EdgeBound
import EntropyFormula1324.FragmentGluing

/-! A length code for the top of the iteration. The alphabet consists of
traces themselves, irrespective of how many witnesses produce a trace. -/

noncomputable section
namespace EntropyFormula1324.StationaryUpper
open Finset Real Fragments FragmentGluing
open scoped Classical

variable {D : ℕ} {ε : ℝ}

theorem supported {x : Trace.Tracks D} (hx : Allowed x) :
    x ∈ Cuts.B D (Cuts.mass x) := by
  refine Cuts.mem_B.mpr ⟨rfl, fun i hi => ?_⟩
  rw [Cuts.raw_eq x (2*i) (by omega), Cuts.raw_eq x (2*i+2) (by omega),
    Cuts.raw_eq x (2*i+1) (by omega)]
  exact hx.test ⟨i, by omega⟩

theorem eval_mass (μ : TraceMeasure D) : μ.eval (fun x => (Cuts.mass x : ℝ)) = S μ := by
  have e (x : Trace.Tracks D) :
      (Cuts.mass x : ℝ) = ∑ i : Fin D, ((row i x).length : ℝ) := by
    rw [Cuts.mass, Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Cuts.raw_eq x _ (by omega)]
    rfl
  simp only [Table.eval, e, mul_sum, S, lengthIntegral]
  rw [sum_comm]

def envelope (D : ℕ) (ε : ℝ) (t : ℕ) : ℝ :=
  (t + 1 : ℝ) ^ (3*D-1) * exp (-ε * t)

theorem envelope_sum (D : ℕ) (he : 0 < ε) : Summable (envelope D ε) := by
  have h := (summable_nat_add_iff 1).mpr (summable_pow_mul_exp_neg_nat_mul (3*D-1) he)
  refine (h.mul_right (exp ε)).congr fun t => ?_
  simp only [envelope, Nat.cast_add, Nat.cast_one, mul_assoc, ← exp_add]
  ring_nf

theorem code_sum (hd : 1 ≤ D) (he : 0 < ε) (s : Finset (Trace.Tracks D))
    (hs : ∀ x ∈ s, Allowed x) :
    ∑ x ∈ s, exp (-(log Strip.L / 2 + ε) * Cuts.mass x) ≤
      ∑' t, envelope D ε t := by
  refine le_trans (group_le s Cuts.mass _ (envelope D ε) ?_)
    ((envelope_sum D he).sum_le_tsum _ fun t _ => by unfold envelope; positivity)
  intro t _
  let u := s.filter fun x => Cuts.mass x = t
  have sub : u ⊆ Cuts.B D t := by
    intro x hx
    obtain ⟨m,e⟩ := mem_filter.mp hx
    exact e ▸ supported (hs x m)
  have le : (u.card : ℝ) ≤ (t + 1 : ℝ) ^ (3*D-1) * Strip.L ^ ((t : ℝ) / 2) :=
    (Nat.cast_le.mpr (card_le_card sub)).trans (EdgeBound.card_le hd t)
  calc
    _ = ∑ _x ∈ u, exp (-(log Strip.L / 2 + ε) * t) :=
      sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    _ = (u.card : ℝ) * exp (-(log Strip.L / 2 + ε) * t) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right le (exp_pos _).le).trans_eq (by
      rw [rpow_def_of_pos Strip.L_pos, mul_assoc, ← exp_add, envelope]
      ring_nf)

theorem top_bound (hd : 2 ≤ D) (he : 0 < ε) :
    ∃ z : ℝ, 0 ≤ z ∧ ∀ μ : TraceMeasure D, Valid μ →
      C hd μ ≤ (log Strip.L / 2 + ε) * S μ + μ.mass * z := by
  let Z := ∑' t, envelope D ε t
  have one : 1 ≤ Z := by
    have h := (envelope_sum D he).le_tsum 0 (fun t _ => by unfold envelope; positivity)
    simpa [envelope, Z] using h
  have zp : 0 < Z := zero_lt_one.trans_le one
  refine ⟨log Z, log_nonneg one, fun μ v => ?_⟩
  let q (x : Trace.Tracks D) :=
    if 0 < μ.wt x then exp (-(log Strip.L / 2 + ε) * Cuts.mass x) / Z else 0
  refine (μ.cross (row (firstRow hd)) q (fun x => by unfold q; split <;> positivity)
    (fun x hx => by unfold q; rw [ite_eq_left hx]; positivity) ?_).trans_eq ?_
  · intro a
    unfold q
    rw [← sum_filter]
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, div_le_one zp]
    exact code_sum (by omega) he _ (fun x hx => v x (mem_filter.mp hx).2)
  calc
    _ = μ.eval (fun x => (log Strip.L / 2 + ε) * Cuts.mass x + log Z) := by
      refine μ.eval_eq fun x hx => ?_
      unfold q
      rw [ite_eq_left hx, log_div (exp_pos _).ne' zp.ne', log_exp]
      ring
    _ = _ := by rw [Table.eval_add, Table.eval_mul, eval_mass, Table.eval_const]

end EntropyFormula1324.StationaryUpper
