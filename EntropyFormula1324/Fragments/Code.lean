import EntropyFormula1324.Fragments.Lengths

/-! A conditional code for nonempty lists. Only finite sums are needed.
The induction parameter counts pieces, so empty first words cause no difficulty. -/

noncomputable section
namespace EntropyFormula1324.Fragments
open Finset Real Trace
open scoped Classical

variable {α β : Type}

theorem group_le [DecidableEq β] (s : Finset α) (key : α → β) (f : α → ℝ) (g : β → ℝ)
    (h : ∀ b ∈ s.image key, ∑ x ∈ s with key x = b, f x ≤ g b) :
    ∑ x ∈ s, f x ≤ ∑ b ∈ s.image key, g b := by
  rw [← sum_fiberwise_of_maps_to (s := s) (g := key) (t := s.image key)
    (fun _ => mem_image_of_mem key) f]
  exact sum_le_sum h

def total (f : α → ℝ) (l : List α) := (l.map f).sum
def code (p : α → ℝ) (l : List α) := (l.map p).prod

theorem code_nn {p : α → ℝ} (h : ∀ x, 0 ≤ p x) (l : List α) : 0 ≤ code p l := by
  induction l with
  | nil => simp [code]
  | cons x l ih => simpa only [code, List.map_cons, List.prod_cons] using mul_nonneg (h x) ih

theorem code_log (p f : α → ℝ) (l : List α)
    (h : ∀ x ∈ l, 0 < p x ∧ -log (p x) = f x) :
    0 < code p l ∧ -log (code p l) = total f l := by
  induction l with
  | nil => simp [code, total]
  | cons x l ih =>
    obtain ⟨hp, he⟩ := h x (by simp)
    obtain ⟨ht, hl⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    change 0 < p x * code p l ∧ -log (p x * code p l) = f x + total f l
    exact ⟨mul_pos hp ht, by rw [log_mul hp.ne' ht.ne', neg_add, he, hl]⟩

variable (ν : Table α) (A : α → Bits) (y : ℝ)

def token (x : α) := geom y (A x).length * ν.prob A x

theorem token_nn (hy : 0 ≤ y) (x : α) : 0 ≤ token ν A y x :=
  mul_nonneg (geom_nn hy _) (ν.prob_nn A x)

theorem heads (hy : 0 ≤ y) (s : Finset α) (a : Bits)
    (h : ∀ x ∈ s, ∃ b, A x ++ b = a) :
    ∑ x ∈ s, token ν A y x ≤ 1 := by
  let k (x : α) := (A x).length
  refine (group_le s k _ (geom y) ?_).trans (geom_sum hy _)
  intro n _
  let t := s.filter fun x => k x = n
  have ha : ∀ x ∈ t, A x = a.take n := by
    intro x hx
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    obtain ⟨b, rfl⟩ := h x hx
    rw [← he]
    exact List.take_left.symm
  calc
    _ = geom y n * ∑ x ∈ t, ν.prob A x := by
      rw [mul_sum]
      exact sum_congr rfl fun x hx => by
        change geom y (k x) * _ = _
        rw [(mem_filter.mp hx).2]
    _ ≤ _ := mul_le_of_le_one_right (geom_nn hy n) (ν.prob_sum A t _ ha)

def price (x : α) := log 2 + log (1+y) + (A x).length * log (1+1/y) + ν.cost A x

def half (x : α) := (2:ℝ)⁻¹ * token ν A y x

theorem half_nn (hy : 0 ≤ y) (x : α) : 0 ≤ half ν A y x :=
  mul_nonneg (by norm_num) (token_nn ν A y hy x)

theorem price_eq (hy : 0 < y) {x : α} (hx : 0 < ν.wt x) :
    0 < half ν A y x ∧ -log (half ν A y x) = price ν A y x := by
  have ht := mul_pos (geom_pos hy (A x).length) (ν.prob_pos A hx)
  have h : (0:ℝ) < 2 := by norm_num
  refine ⟨mul_pos (inv_pos.mpr h) ht, ?_⟩
  rw [half, token, log_mul (inv_ne_zero h.ne') ht.ne',
    log_mul (geom_pos hy _).ne' (ν.prob_pos A hx).ne', log_inv, price, Table.cost]
  linarith only [geom_log hy.le (A x).length]

variable [Inhabited α]

/-- Splitting at the head gives a factor 1/2. The empty tail and all nonempty
tails together cost at most two units of probability. -/
theorem lists_bound (hy : 0 ≤ y) (n : ℕ) (s : Finset (List α)) (a : Bits)
    (hs : ∀ l ∈ s, l ≠ [] ∧ l.length ≤ n ∧ l.flatMap A = a) :
    ∑ l ∈ s, code (half ν A y) l ≤ 1 := by
  let p := half ν A y
  let first (l : List α) := l.headD default
  induction n generalizing s a with
  | zero =>
    have e : s = ∅ := eq_empty_iff_forall_notMem.mpr fun l hl =>
      (hs l hl).1 (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hs l hl).2.1))
    simp [e]
  | succ n ih =>
    have decomp (l : List α) (hl : l ∈ s) : first l :: l.tail = l := by
      cases l with
      | nil => exact False.elim ((hs [] hl).1 rfl)
      | cons => rfl
    have he (l : List α) (hl : l ∈ s) : A (first l) ++ l.tail.flatMap A = a := by
      rw [← List.flatMap_cons, decomp l hl, (hs l hl).2.2]
    refine (group_le s first _ (token ν A y) ?_).trans (heads ν A y hy _ a ?_)
    · intro x _
      let t := s.filter fun l => first l = x
      let u := t.image List.tail
      have form (l : List α) (hl : l ∈ t) : x :: l.tail = l := by
        obtain ⟨h₁, h₂⟩ := mem_filter.mp hl
        rw [← h₂, decomp l h₁]
      have inj : Set.InjOn List.tail (↑t : Set (List α)) := by
        intro l hl m hm e
        exact (form l hl).symm.trans ((congrArg (List.cons x) e).trans (form m hm))
      have sub : ∑ l ∈ u.erase [], code p l ≤ 1 := by
        apply ih _ (a.drop (A x).length)
        intro l hl
        obtain ⟨hne, hmem⟩ := mem_erase.mp hl
        obtain ⟨m, hm, rfl⟩ := mem_image.mp hmem
        have z := hs m (mem_filter.mp hm).1
        have hm' := form m hm
        refine ⟨hne, ?_, ?_⟩
        · have len := congrArg List.length hm'
          rw [List.length_cons] at len
          omega
        · have eq := z.2.2
          rw [← hm', List.flatMap_cons] at eq
          rw [← eq, List.drop_left]
      have two : ∑ l ∈ u, code p l ≤ 2 := by
        by_cases e : [] ∈ u
        · rw [← add_sum_erase u _ e]
          have one : code p [] = 1 := by simp [code]
          linarith only [sub, one]
        rw [erase_eq_of_notMem e] at sub
        exact sub.trans (by norm_num)
      calc
        _ = p x * ∑ l ∈ u, code p l := by
          rw [show u = t.image List.tail from rfl, sum_image inj, mul_sum]
          apply sum_congr rfl
          intro l hl
          exact congrArg (code p) (form l hl).symm
        _ ≤ p x * 2 := mul_le_mul_of_nonneg_left two (half_nn ν A y hy x)
        _ = token ν A y x := by unfold p half; ring
    · intro x hx
      obtain ⟨l, hl, rfl⟩ := mem_image.mp hx
      exact ⟨_, he l hl⟩

theorem list_cross (μ : Table α) (hy : 0 < y) (L : α → List α)
    (inj : Function.Injective L) (ne : ∀ x, L x ≠ [])
    (cat : ∀ x, (L x).flatMap A = A x)
    (pos : ∀ x, 0 < μ.wt x → ∀ z ∈ L x, 0 < ν.wt z) :
    μ.conditional A ≤ μ.eval (fun x => total (price ν A y) (L x)) := by
  let q (x : α) := code (half ν A y) (L x)
  have ok (x : α) (hx : 0 < μ.wt x) : 0 < q x ∧ -log (q x) = total (price ν A y) (L x) :=
    code_log _ _ _ fun z hz => price_eq ν A y hy (pos x hx z hz)
  refine (μ.cross A q (fun x => code_nn (half_nn ν A y hy.le) _) (fun x h => (ok x h).1)
    ?_).trans_eq (μ.eval_eq fun x hx => (ok x hx).2)
  intro a
  let s := (μ.fiber A a).image L
  unfold q
  rw [← sum_image inj.injOn]
  apply lists_bound ν A y hy.le (s.sup List.length) _ a
  intro l hl
  have le := le_sup (f := List.length) (show l ∈ s from hl)
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hl
  exact ⟨ne x, le, (cat x).trans (mem_filter.mp hx).2⟩

end EntropyFormula1324.Fragments
