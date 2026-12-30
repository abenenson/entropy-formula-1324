import EntropyFormula1324.Plot

/-! Position increases rightwards and vertical rank downwards. Each cut takes
the highest remaining points and transposes the rest, so the next cut takes
the leftmost points. The first two cells share a column. All remaining
points lie to its right, which accounts for the forced suffix of the split.
Transposition makes the next shared column a horizontal strip. -/

namespace EntropyFormula1324.TraceIdentities
open Trace Plot

/-- In the original axes a transposed clean cell avoids 132. In the
untransposed axes `Clean` forbids 213 directly. -/
theorem even_clean (g : Graph) :
    Clean (fun x y => g y x) ↔
      ∀ ⦃a b c i j k⦄, g a i → g b j → g c k → a < b → b < c → j < k → k < i → False := by
  constructor
  · intro h a b c i j k u v w ab bc jk ki
    exact h v w u jk ki ab bc
  · intro h a b c i j k u v w ab bc ki ij
    exact h w u v ki ij ab bc

/-- At each cut record the full position split, the standardized cell,
and the standardized, transposed remainder. -/
abbrev Layout := List (Bits × Graph × Graph)

def Fits : List ℕ → Graph → Layout → Prop
  | [], g, [] => Square 0 g
  | m :: p, g, (w,a,b) :: l =>
    Split m p.sum w a b g ∧ Clean a ∧
      (∃ v : Bits, v.count true = m ∧ v.count false = first p ∧ w = v ++ pad p) ∧
      Fits p b l
  | _, _, _ => False

variable {p : List ℕ} {n : ℕ} {g : Graph} {l r : Layout}

theorem cuts_unique_at_profile (h : Fits p g l) (k : Fits p g r) : l = r := by
  induction p generalizing g l r with
  | nil => cases l <;> cases r <;> simp_all [Fits]
  | cons m p ih =>
    rcases l with _ | ⟨⟨w,a,b⟩,l⟩
    · exact False.elim h
    rcases r with _ | ⟨⟨v,c,d⟩,r⟩
    · exact False.elim k
    obtain ⟨rfl, rfl, rfl⟩ := h.1.unique k.1
    rw [ih h.2.2.2 k.2.2.2]

theorem draw_layout (t : Fixed p) : ∃ l, Fits p (draw p t.val) l := by
  induction p with
  | nil => exact ⟨[], t.property.spec.1⟩
  | cons m p ih =>
    have c := t.property
    have tail := c.2.2.2.2
    obtain ⟨l, hl⟩ := ih ⟨_, tail⟩
    exact ⟨(_,_,_) :: l, c.split tail.spec.1, walk_clean _,
      ⟨_, c.2.1, c.2.2.1, rfl⟩, hl⟩

theorem read_layout (h : Fits p g l) (s : Safe g) : ∃ t : Fixed p, draw p t.val = g := by
  induction p generalizing g l with
  | nil =>
    cases l with
    | cons => exact False.elim h
    | nil =>
      have sq : Square 0 g := h
      refine ⟨⟨fun i => Fin.elim0 i, trivial⟩, ?_⟩
      funext x y
      exact propext ⟨False.elim, fun e => Nat.not_lt_zero _ (sq.bounds e).1⟩
  | cons m p ih =>
    rcases l with _ | ⟨⟨w,a,b⟩,l⟩
    · exact False.elim h
    obtain ⟨sp, clean, ⟨v, yes, no, rfl⟩, tail⟩ := h
    obtain ⟨u, ⟨cu, rfl⟩, _⟩ := traversal sp.top clean
    obtain ⟨⟨t,c⟩, rfl⟩ := ih tail (sp.safe s)
    have e := push_seam yes no u t
    refine ⟨⟨push u v t, ?_⟩, ?_⟩
    · rw [Complete, push_zero, e, push_rest]
      exact ⟨cu, yes, no, noCrossing sp c.spec.2.2 s, c⟩
    · change draw (m :: p) (push u v t) = g
      rw [draw, e, push_zero, push_rest, ← sp.graph]

abbrev Gridding (p : List ℕ) (n : ℕ) :=
  {z : Avoider n × Layout // Fits p (dots z.1.val) z.2}

def forgetGrid (z : Gridding p n) : Avoider n := z.val.1

theorem forget_injective : Function.Injective (forgetGrid (p := p) (n := n)) := by
  rintro ⟨⟨a,l⟩,h⟩ ⟨⟨b,r⟩,k⟩ e
  change a = b at e
  subst b
  exact Subtype.ext (Prod.ext rfl (cuts_unique_at_profile h k))

noncomputable def grid (sum : p.sum = n) (t : Fixed p) : Gridding p n :=
  ⟨(fixed sum t, (draw_layout t).choose), by
    change Fits p (dots (fixed sum t).val) _
    rw [fixed_dots]
    exact (draw_layout t).choose_spec⟩

theorem grid_bijective (sum : p.sum = n) : Function.Bijective (grid sum) := by
  constructor
  · intro t u e
    exact fixed_injective sum (congrArg forgetGrid e)
  · intro z
    obtain ⟨t, ht⟩ := read_layout z.property (dots_safe.mpr z.val.1.property)
    refine ⟨t, forget_injective (Subtype.ext (dots_injective ?_))⟩
    exact (fixed_dots sum t).trans ht

noncomputable def correspondence (sum : p.sum = n) : Fixed p ≃ Gridding p n :=
  Equiv.ofBijective _ (grid_bijective sum)

/-- For a profile summing to n, the correspondence between complete traces and gridded
avoiders preserves the point set in both directions. Forgetting the grid is injective
at that profile, and the number of traces is at most the number of length-n avoiders. -/
theorem reading_staircase (sum : p.sum = n) :
    (∀ t : Fixed p, dots (forgetGrid (correspondence sum t)).val = draw p t.val) ∧
    (∀ z : Gridding p n, draw p ((correspondence sum).symm z).val = dots (forgetGrid z).val) ∧
    Function.Injective (forgetGrid (p := p) (n := n)) ∧
    Nat.card (Fixed p) ≤ Growth1324.a n := by
  refine ⟨fixed_dots sum, fun z => ?_, forget_injective, fixed_card_le sum⟩
  have e : ∀ t : Fixed p, dots (forgetGrid (correspondence sum t)).val = draw p t.val :=
    fixed_dots sum
  rw [← e, Equiv.apply_symm_apply]

end EntropyFormula1324.TraceIdentities
