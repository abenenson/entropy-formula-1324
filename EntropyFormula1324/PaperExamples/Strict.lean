import EntropyFormula1324.PaperExamples.Blocks
import EntropyFormula1324.StationaryUpper.Projection

/-! The strict comparisons in Remark 9. -/

noncomputable section
open Real MeasureTheory
namespace EntropyFormula1324.PaperExamples
open RowLaw ProjectedEntropy
open ReflectedEdge (info)

private theorem pair_bound (M : Fin 4 → Fin 4 → ℝ)
    (hn : ∀ b a, 0 ≤ M b a) (rows : ∀ b, ∑ a, M b a = 1/4)
    (col : ∑ b, M b 2 = 1/4)
    (ca : M 0 2 = 0) (cb : M 1 2 = 0) (db : M 1 3 = 0) (ad : M 3 0 = 0) :
    4 * (∑ b, Entropy.row (M b)) ≤ log 60 := by
  let K : Fin 4 → Fin 4 → ℝ :=
    ![![1,1,0,1], ![1,1,0,0], ![1,1,2,1], ![0,1,2,1]]
  have bound (b : Fin 4) :
      Entropy.row (M b) ≤ 1/4 * log (∑ i, K b i) - ∑ a, M b a * log (K b a) := by
    have pos (a) : 0 ≤ K b a := by fin_cases b <;> fin_cases a <;> norm_num [K]
    have supp (a) : 0 < M b a → 0 < K b a := by
      fin_cases b <;> fin_cases a <;> norm_num [K, ca, cb, db, ad]
    simpa only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, rows] using
      Entropy.row_le_score (hn b) pos supp
  have h := Finset.sum_le_sum (s := Finset.univ) fun b _ ↦ bound b
  norm_num [Fin.sum_univ_four, K] at h
  rw [Fin.sum_univ_four, ca, cb, zero_add, zero_add] at col
  rw [show (60 : ℝ) = 3 * 5 * 4 by norm_num, log_mul (by norm_num) (by norm_num),
    log_mul (by norm_num) (by norm_num), Fin.sum_univ_four]
  linarith only [h, congrArg (fun x ↦ x * log 2) col]

private theorem pair_rate (P : domain) :
    4 * rate P.val ≤ log 60 := by
  let A := arrays P.property.1
  let u (b : Fin 4) : Word 4 1 := fun _ ↦ b
  let v (b a : Fin 4) : Word 4 2 := Fin.cons a (u b)
  let M (b a : Fin 4) := table P.val 2 (v b a)
  have single (b) : table P.val 1 (u b) = 1/4 := by
    have e : cyl (u b) = RowLaw.initialLetter b := by
      ext x
      change pref 1 x = u b ↔ x 0 = b
      refine ⟨fun h ↦ congrFun h 0, fun h ↦ ?_⟩
      funext i
      rw [Fin.eq_zero i]
      exact h
    rw [table, prob, e, P.property.2.1 b]
  have rows (b) : ∑ a, M b a = 1/4 := (A.dropFirst 1 (u b)).trans (single b)
  have col : ∑ b, M b 2 = 1/4 := by
    have e (b) : v b 2 = Fin.snoc (u 2) b := by
      funext i
      fin_cases i <;> rfl
    simp only [M, e]
    exact (A.dropLast 1 (u 2)).trans (single 2)
  have hr : rate P.val ≤ Entropy.h (table P.val) 1 := by
    refine ciInf_le ⟨0, ?_⟩ 1
    rintro _ ⟨s, rfl⟩
    exact A.h_nonneg s
  have he : Entropy.h (table P.val) 1 = ∑ b, Entropy.row (M b) := by
    let e : Fin 4 ≃ Word 4 1 :=
      ⟨u, fun w ↦ w 0, fun _ ↦ rfl, fun w ↦ by funext i; rw [Fin.eq_zero i]⟩
    unfold Entropy.h Entropy.cond
    rw [← Equiv.sum_comp e]
    rfl
  rw [he] at hr
  refine (mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 4)).trans
    (pair_bound M (fun b a ↦ nonneg P.val (v b a)) rows col ?_ ?_ ?_ ?_)
  · exact P.property.2.2 2 (v 0 2) (.inl ⟨rfl, by decide, .inr ⟨rfl, by decide⟩⟩)
  · exact P.property.2.2 2 (v 1 2) (.inl ⟨rfl, by decide, .inr ⟨rfl, by decide⟩⟩)
  · exact P.property.2.2 2 (v 1 3) (.inl ⟨rfl, by decide, .inl ⟨rfl, by decide⟩⟩)
  · exact P.property.2.2 2 (v 3 0) (.inr
      ⟨⟨by decide, rfl⟩, by intro j; fin_cases j <;> decide, by decide⟩)

private theorem shuffle_info {Ω : Type} [Fintype Ω] {m : ℕ}
    (p : ReflectedEdge.Dist Ω) (z : Ω → Bundle.Triple)
    (ok : ∀ x, ReflectedEdge.LegalPair m (z x)) :
    info p z ≤ info p (fun x ↦ (z x).first) +
      info p (fun x ↦ (z x).second) + 2 * (m : ℝ) * log 2 := by
  have code (x) : ∃ w : Word 2 (2*m), StationaryUpper.bits w = (z x).shuffle := by
    have h := ok x
    have mem : (z x).shuffle ∈ Fragments.binary (2*m) := by
      rw [Fragments.mem_binary, Cuts.binary_length, ← h.1.1.1, ← h.1.1.2,
        ← h.1.2.2.1, h.2.2.1, h.2.2.2, two_mul]
    rw [StationaryUpper.all_bits, Finset.mem_image] at mem
    obtain ⟨w, _, hw⟩ := mem
    exact ⟨w, hw⟩
  choose s hs using code
  have bound : info p s ≤ 2 * (m : ℝ) * log 2 := by
    rw [ReflectedEdge.info_eq]
    refine (Entropy.H_le_log_card Finset.univ (Entropy.push_nonneg s (fun x ↦ (p.pos x).le))
      ((Entropy.mass_push s p.mass).trans p.total) (fun w _ ↦ Finset.mem_univ w)).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin, Nat.cast_pow,
      log_pow, Nat.cast_mul, Nat.cast_ofNat]
  have sub {A B : Type} (g : Ω → A) (k : Ω → B) :
      info p (fun x ↦ (g x, k x)) ≤ info p g + info p k := by
    simpa only [ReflectedEdge.info_const, add_zero] using
      ReflectedEdge.overlap p (fun _ ↦ ()) g k (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  let a := fun x ↦ (z x).first
  let b := fun x ↦ (z x).second
  have joint : info p z = info p (fun x ↦ ((a x, b x), s x)) := by
    apply ReflectedEdge.info_congr
    intro x y
    simp only [a, b, Prod.mk.injEq, ← StationaryUpper.bits_inj.eq_iff, hs]
    cases z x
    cases z y
    simp only [Bundle.Triple.mk.injEq, and_assoc]
  rw [joint]
  exact (sub (fun x ↦ (a x, b x)) s).trans (add_le_add (sub a b) bound)

private theorem complete_score_bound {m G : ℕ} (hm : 0 < m)
    {rows : Finset Trace.Bits} {outcomes : Finset (Trace.Bits × Trace.Bits)}
    {q : ↥rows → ↥outcomes → ℝ}
    (h : ReflectedEdge.EdgeLaw m G rows outcomes q) :
    2 * (Entropy.cond q / (m : ℝ)) ≤ log 60 + 2 * log 2 := by
  obtain ⟨Ω, inst, p, f, g, _, ok, X, P, _, _, _, _, _, _, _, _, joint, left, right,
    val, same⟩ := BlockLaws.complete_blocks hm q h.nonneg h.total h.support
  have eq := (matching_iff P).mp (same h.expectation)
  have sh := shuffle_info p _ ok
  rw [← joint, ← left, ← right, ← eq] at sh
  have projected : 4 * rate P.val ≤ 4 * rate (Q P 0) + 2 * log 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ) by exact_mod_cast hm)
    linarith only [sh]
  rw [← val, score]
  linarith only [projected, pair_rate P]

/-- The two-letter entropy bound and the shuffle bound give `Strip.L ^ 2 ≤ 60 * 2 ^ 2`. -/
theorem L_le_sqrt_240 : Strip.L ≤ Real.sqrt 240 := by
  have bound : 2 * log Strip.L ≤ log 60 + 2 * log 2 := by
    by_contra! h
    let ε := (2 * log Strip.L - (log 60 + 2 * log 2)) / 4
    have hε : 0 < ε := div_pos (sub_pos.mpr h) (by norm_num)
    obtain ⟨m, G, rows, outcomes, q, hm, law, lower⟩ :=
      StationaryLower.finite_approximation hε
    unfold ε at lower
    linarith only [h, lower, complete_score_bound hm law]
  apply Real.le_sqrt_of_sq_le
  apply (Real.log_le_log_iff (pow_pos Strip.L_pos 2) (by norm_num)).mp
  rw [log_pow, show (240 : ℝ) = 60 * 2 ^ 2 by norm_num,
    log_mul (by norm_num) (by norm_num), log_pow, Nat.cast_ofNat]
  exact bound

/-- The growth rate of 1324-avoiding permutations is strictly less than sixteen. -/
theorem L_lt_sixteen : Strip.L < 16 :=
  L_le_sqrt_240.trans_lt ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num))

/-- There is a law passing both word tests with unequal row laws and score above
`log Strip.L` when the first row is used. -/
theorem unequal_rows_strict :
    ∃ P : domain, Q P 0 ≠ Q P 1 ∧ log Strip.L < score P 0 := by
  obtain ⟨P, ne, h⟩ := unequal_rows Strip.L L_lt_sixteen
  exact ⟨P, ne, (Real.log_lt_iff_lt_exp Strip.L_pos).mpr h⟩

/-- There is a grouped law with equal row laws and score above `log Strip.L`
for which a two-letter closing violation has positive probability and occurs almost surely. -/
theorem without_closing_strict :
    ∃ P : Law 4,
      Stationary P ∧ (∀ a, mass P (initialLetter a) = 1/4) ∧
      (∀ n, ∀ v : Word 4 n, badPair v → prob P v = 0) ∧
      Q P 0 = Q P 1 ∧ Stationary (Q P 0) ∧
      (∀ i B, MeasurableSet B → mass (Q P 0) B = 2 * mass P (anchor i B)) ∧
      (∃ v : Word 4 2, witness v ∧ 0 < prob P v) ∧
      (∀ᵐ x ∂(P : Measure (W 4)), ∃ t, witness (pref 2 (shift t x))) ∧
      log Strip.L < score P 0 := by
  obtain ⟨P, R, stat, letters, group, rs, cond, pos, occ, h⟩ :=
    without_closing Strip.L L_lt_sixteen
  have eq (i : Fin 2) : Q P i = R := by
    apply law_ext
    intro n w
    have hw := (clopen_cyl w).2.measurableSet
    exact (Q_mass ⟨P, stat, letters⟩ i hw).trans (cond i _ hw).symm
  refine ⟨P, stat, letters, group, (eq 0).trans (eq 1).symm, ?_, ?_, pos, occ, ?_⟩
  · rwa [eq]
  · rwa [eq]
  · rw [score, eq]
    exact (Real.log_lt_iff_lt_exp Strip.L_pos).mpr h

end EntropyFormula1324.PaperExamples
