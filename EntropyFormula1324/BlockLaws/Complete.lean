import EntropyFormula1324.StationaryLower

/-! # Independent complete blocks

The table indexes a first contour by its row and a second contour together
with a shuffle by its column. Only positive cells need legal expansions.
The fixed point of `step` prepends a fresh independent block, and `phase`
chooses an independent uniform shift inside that block.
-/

noncomputable section
namespace EntropyFormula1324.BlockLaws
open RowLaw ProjectedEntropy StationaryLower
open ReflectedEdge (LegalPair info)

/-- Expansion preserves all three observations, including the shuffle. -/
theorem expansion_info {m : ℕ} {Ω : Type} [Fintype Ω] (p : ReflectedEdge.Dist Ω)
    (z : Ω → Bundle.Triple) (ok : ∀ x, LegalPair m (z x)) :
    info p (fun x ↦ (Tile.ofPair (z x) (ok x)).block) = info p z := by
  apply ReflectedEdge.info_congr
  intro x y
  constructor
  · intro e
    have h := congrArg Bundle.project ((Tile.ofPair (z x) (ok x)).recover e)
    simpa only [Tile.ofPair_project] using h
  · intro e
    let encodePair := fun v : {v // LegalPair m v} ↦ (Tile.ofPair v.val v.property).block
    exact congrArg encodePair (show (⟨z x, ok x⟩ : {v // LegalPair m v}) =
      ⟨z y, ok y⟩ from Subtype.ext e)

/-- The retained stream has an independent first contour, and its uniform
phase has entropy per contour equal to the entropy of the observed forest. -/
theorem contour_law {m : ℕ} [NeZero m] {Ω : Type} [Fintype Ω]
    {p : ReflectedEdge.Dist Ω} {u : Ω → Tile m} {X : Law 4}
    (h : X = step p (fun x ↦ (u x).block) X) (i : Fin 2)
    (r : Ω → Trace.Bits) (hr : ∀ x, (u x).track i = r x) :
    X.map (stream i) = step p (fun x ↦ signs (2*m) (r x)) (X.map (stream i)) ∧
    2 * (m : ℝ) * rate (Q (joined h) i) = info p r := by
  have e : rowBlock u i = fun x ↦ signs (2*m) (r x) :=
    funext fun x ↦ congrArg (signs (2*m)) (hr x)
  constructor
  · rw [← e]
    exact row_fixed h i
  · have hm := NeZero.pos m
    rw [conditioned_phase, phase_rate (row_fixed h i), row_information,
      Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]
    exact congrArg (info p) (funext hr)

/-- Lemma 8. The same realization of the input table gives the full word
and both conditioned readings. Equality of marginals occurs only in the
last implication. Rows 0 and 1 denote the earlier and later forests. -/
theorem complete_blocks {m : ℕ} (hm : 0 < m)
    {rows : Finset Trace.Bits} {outcomes : Finset (Trace.Bits × Trace.Bits)}
    (q : ↥rows → ↥outcomes → ℝ) (hn : ∀ r o, 0 ≤ q r o)
    (ht : ∑ r, ∑ o, q r o = 1)
    (hs : ∀ r o, 0 < q r o → LegalPair m ⟨r.val, o.val.1, o.val.2⟩) :
    letI : NeZero m := ⟨hm.ne'⟩
    ∃ (Ω : Type) (_ : Fintype Ω) (p : ReflectedEdge.Dist Ω) (f : Ω → ↥rows) (g : Ω → ↥outcomes),
      let z := fun x ↦ Bundle.Triple.mk (f x).val (g x).val.1 (g x).val.2
      ReflectedEdge.table p f g = q ∧
      ∃ (ok : ∀ x, LegalPair m (z x)) (X : Law 4) (P : domain),
        X = step p (fun x ↦ (Tile.ofPair (z x) (ok x)).block) X ∧
        P.val = phase (4*m) X ∧ Stationary P.val ∧
        (∀ a, mass P.val (RowLaw.initialLetter a) = 1/4) ∧
        (∀ n, ∀ w : Word 4 n, badPair w ∨ witness w → prob P.val w = 0) ∧
        (∀ i, Q P i = phase (2*m) (X.map (stream i))) ∧
        X.map (stream 0) = step p (fun x ↦ signs (2*m) (z x).first) (X.map (stream 0)) ∧
        X.map (stream 1) = step p (fun x ↦ signs (2*m) (z x).second) (X.map (stream 1)) ∧
        4 * (m : ℝ) * rate P.val = info p z ∧
        2 * (m : ℝ) * rate (Q P 0) = info p (fun x ↦ (z x).first) ∧
        2 * (m : ℝ) * rate (Q P 1) = info p (fun x ↦ (z x).second) ∧
        score P 0 = Entropy.cond q / m ∧
        ((∀ F : Trace.Bits → ℝ, ∑ r, ∑ o, q r o * F r.val =
          ∑ r, ∑ o, q r o * F o.val.1) → P ∈ matching) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨Ω, inst, p, f, g, pos, eq⟩ := on_support q hn ht
  let z := fun x ↦ Bundle.Triple.mk (f x).val (g x).val.1 (g x).val.2
  have ok (x) : LegalPair m (z x) := hs _ _ (pos x)
  let u := fun x ↦ Tile.ofPair (z x) (ok x)
  have e (x) : Bundle.project (u x).letters = z x := Tile.ofPair_project _ _
  have left (x) : (u x).track 0 = (z x).first := congrArg Bundle.Triple.first (e x)
  have right (x) : (u x).track 1 = (z x).second := congrArg Bundle.Triple.second (e x)
  obtain ⟨X, h⟩ := exists_fixed p (fun x ↦ (u x).block) (NeZero.pos _)
  have l := contour_law h 0 (fun x ↦ (z x).first) left
  have r := contour_law h 1 (fun x ↦ (z x).second) right
  refine ⟨Ω, inst, p, f, g, eq, ok, X, joined h, h, rfl, phase_stationary h,
    letter_mass h, forbidden h, conditioned_phase h, l.1, r.1, ?_, l.2, r.2, ?_, ?_⟩
  · change 4 * (m : ℝ) * rate (phase (4*m) X) = info p z
    rw [phase_rate h, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]
    exact expansion_info p z ok
  · rw [joined_score h, ← eq]
    exact congrArg (fun a : ℝ ↦ a / m)
      ((congrArg₂ (· - ·) (expansion_info p z ok)
        (congrArg (info p) (funext left))).trans (info_triple p f g))
  · intro same
    apply joined_matching h
    intro F
    have he := same F
    rw [← eq, ReflectedEdge.table_sum p f g (fun r _ ↦ F r.val),
      ReflectedEdge.table_sum p f g (fun _ o ↦ F o.val.1)] at he
    simp_rw [left, right]
    exact he

end EntropyFormula1324.BlockLaws
