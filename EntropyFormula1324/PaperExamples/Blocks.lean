import EntropyFormula1324.PaperExamples.Grouping
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Data.Fintype.Powerset

/-! # Large scores when a condition is omitted

A forest is a Dyck word, and a shuffle is specified by the positions of
the first forest. The two constructions share a conditional entropy.
-/

noncomputable section
open Filter Topology Real
namespace EntropyFormula1324.PaperExamples
open RowLaw ProjectedEntropy StationaryLower Trace
open ReflectedEdge (uniform info info_uniform info_const info_prod avg avg_prod avg_const)

private theorem catalan_mono : Monotone catalan := by
  apply monotone_nat_of_le_succ
  intro n
  rw [catalan_succ]
  simpa using Finset.single_le_sum (f := fun i : Fin (n+1) ↦ catalan i * catalan (n-i))
    (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ 0)

private theorem catalan_pos (m : ℕ) : 0 < catalan m := by
  exact Nat.succ_le_iff.mp (by simpa using catalan_mono (Nat.zero_le m))

/-- The score from a uniform second forest and an independent uniform shuffle. -/
theorem score_limit :
    Tendsto (fun m : ℕ ↦ log (catalan m * (m.centralBinom : ℝ)) / m)
      atTop (𝓝 (log 16)) := by
  have lower : Tendsto (fun m : ℕ ↦ log 16 - 3 * (log ((m : ℝ) + 1) / m))
      atTop (𝓝 (log 16)) := by
    simpa using (tendsto_const_nhds (x := log 16)).sub
      ((tendsto_const_nhds (x := (3 : ℝ))).mul length_limit)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 4] with m hm
    have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hn := Nat.centralBinom_pos m
    have hc := catalan_pos m
    have hn' : (4:ℝ)^m ≤ ((m:ℝ)+1) * m.centralBinom := by
      exact_mod_cast (Nat.four_pow_lt_mul_centralBinom m hm).le.trans
        (Nat.mul_le_mul_right _ (Nat.le_succ m))
    have e : ((m:ℝ)+1) * catalan m = m.centralBinom := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom m
    have h : (16:ℝ)^m ≤ ((m:ℝ)+1)^3 * (catalan m * (m.centralBinom : ℝ)) := by
      calc
        _ = (4^m : ℝ)^2 := by rw [← pow_mul, mul_comm m, pow_mul]; norm_num
        _ ≤ (((m:ℝ)+1) * m.centralBinom)^2 := by gcongr
        _ = ((m:ℝ)+1)^2 * (((m:ℝ)+1) * catalan m) * m.centralBinom := by rw [e]; ring
        _ = _ := by ring
    have hl := log_le_log (by positivity) h
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at hl
    push_cast at hl
    rw [le_div_iff₀ hm', sub_mul, mul_assoc, div_mul_cancel₀ _ hm'.ne']
    linarith
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have hc := catalan_pos m
    have hn := Nat.centralBinom_pos m
    have hb := Nat.centralBinom_le_four_pow m
    have h : (catalan m : ℝ) * m.centralBinom ≤ (16:ℝ)^m := by
      rw [show (16:ℝ) = 4*4 by norm_num, mul_pow]
      have hc' : catalan m ≤ m.centralBinom :=
        (Nat.le_mul_of_pos_left _ m.succ_pos).trans_eq (succ_mul_catalan_eq_centralBinom m)
      exact_mod_cast Nat.mul_le_mul (hc'.trans hb) hb
    have hl := log_le_log (by positivity) h
    rw [log_pow, mul_comm (m:ℝ)] at hl
    exact (div_le_iff₀ (by positivity : (0:ℝ) < m)).mpr hl


private abbrev Forest (m : ℕ) := {w : DyckWord // w.semilength = m}
private abbrev Shuffle (m : ℕ) := {s : Finset (Fin (2*m)) // s.card = m}

private theorem forest_card (m : ℕ) : Fintype.card (Forest m) = catalan m :=
  DyckWord.card_dyckWord_semilength_eq_catalan m

private theorem shuffle_card (m : ℕ) : Fintype.card (Shuffle m) = m.centralBinom := by
  simp [Shuffle, Nat.centralBinom]

private instance (m : ℕ) : Nonempty (Forest m) :=
  Fintype.card_pos_iff.mp (by rw [forest_card]; exact catalan_pos m)

private instance (m : ℕ) : Nonempty (Shuffle m) :=
  Fintype.card_pos_iff.mp (by rw [shuffle_card]; exact Nat.centralBinom_pos m)

private def up : DyckStep → Bool
  | .U => true
  | .D => false

private theorem up_inj : Function.Injective up := by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction

variable {m : ℕ}

private def contour (w : Forest m) : Bits := w.val.toList.map up

private theorem contour_inj : Function.Injective (contour (m := m)) :=
  fun _ _ e ↦ Subtype.ext (DyckWord.ext (List.map_injective_iff.mpr up_inj e))

private theorem contour_spec (w : Forest m) :
    Balanced (contour w) ∧ (contour w).count true = m := by
  have u (v : List DyckStep) : (v.map up).count true = v.count .U :=
    List.count_map_of_injective v up up_inj .U
  have d (v : List DyckStep) : (v.map up).count false = v.count .D :=
    List.count_map_of_injective v up up_inj .D
  simp only [contour, Trace.Balanced, ← List.map_take, u, d]
  exact ⟨⟨w.val.count_U_eq_count_D, fun i _ ↦ w.val.count_D_le_count_U i⟩, w.property⟩

private def orderBits (s : Shuffle m) : Bits := List.ofFn fun j ↦ decide (j ∈ s.val)

private theorem order_inj : Function.Injective (orderBits (m := m)) := by
  intro s t h
  apply Subtype.ext
  ext j
  simpa using congrFun (List.ofFn_injective h) j

private theorem order_spec (s : Shuffle m) :
    (orderBits s).count true = m ∧ (orderBits s).count false = m := by
  have ht : (orderBits s).count true = m := by
    simpa [orderBits] using s.property
  have hl : (orderBits s).length = 2*m := List.length_ofFn
  rw [Cuts.binary_length] at hl
  exact ⟨ht, by omega⟩

private def roots : ℕ → Bits
  | 0 => []
  | n+1 => true :: false :: roots n

private theorem roots_spec (m : ℕ) :
    Balanced (roots m) ∧ (roots m).count true = m ∧ ∀ j, height (roots m) j ≤ 1 := by
  have cnt : (roots m).count true = m ∧ (roots m).count false = m := by
    induction m with
    | zero => simp [roots]
    | succ n ih => simp [roots, ih]
  have range (j : ℕ) : 0 ≤ height (roots m) j ∧ height (roots m) j ≤ 1 := by
    clear cnt
    induction m generalizing j with
    | zero => simp [roots, height, balance]
    | succ n ih =>
      match j with
      | 0 | 1 => simp [roots, height, balance]
      | j+2 => simpa [roots, height, balance] using ih j
  refine ⟨(balanced_iff _).mpr ⟨?_, fun j _ ↦ (range j).1⟩, cnt.1, fun j ↦ (range j).2⟩
  simp [height, balance, cnt]

private theorem roots_legal (w : Forest m) (s : Shuffle m) :
    ReflectedEdge.LegalPair m ⟨roots m, contour w, orderBits s⟩ := by
  obtain ⟨hb, hc, hh⟩ := roots_spec m
  obtain ⟨wb, wc⟩ := contour_spec w
  obtain ⟨st, sf⟩ := order_spec s
  refine ⟨⟨⟨hc.trans st.symm, wb.1.symm.trans (wc.trans sf.symm)⟩, hb, wb⟩, ?_, hc, wc⟩
  rintro ⟨_, _, i, _, _, _, _, ⟨_, k, j, l, _, _, p, q, ik, lj⟩, _⟩
  have hi := (balanced_iff _).mp hb |>.2 i (p.lt.trans p.bound).le
  have hk : height (roots m) i < height (roots m) k :=
    p.above k ik (q.lt.trans lj).le
  have he : height (roots m) (k+1) = height (roots m) k + 1 := q.ends.2.2.1
  have := hh (k+1)
  omega


private theorem info_first {A B C : Type} [Fintype A] [Fintype B]
    (p : ReflectedEdge.Dist A) (q : ReflectedEdge.Dist B) (f : A → C) :
    info (p.prod q) (fun x ↦ f x.1) = info p f := by
  have e := info_prod p q f (fun _ ↦ ())
  rw [info_const, add_zero] at e
  refine Eq.trans (ReflectedEdge.info_congr _ ?_) e
  simp

/-- With isolated first roots, the first row has zero entropy rate.
The second has strictly positive rate as soon as there are two forests. -/
theorem isolated_first (hm : 2 ≤ m) :
    ∃ P : domain, Q P 0 ≠ Q P 1 ∧ rate (Q P 0) = 0 ∧
      2 * (m : ℝ) * rate (Q P 1) = log (catalan m) ∧
      score P 0 = log (catalan m * (m.centralBinom : ℝ)) / m ∧
      score P 1 = log m.centralBinom / m := by
  let _ : NeZero m := ⟨by omega⟩
  let p := (uniform (Forest m)).prod (uniform (Shuffle m))
  let z := fun x : Forest m × Shuffle m ↦ Bundle.Triple.mk (roots m) (contour x.1) (orderBits x.2)
  have ok (x) : ReflectedEdge.LegalPair m (z x) := roots_legal _ _
  let u := fun x ↦ Tile.ofPair (z x) (ok x)
  obtain ⟨X,h⟩ := exists_fixed p (fun x ↦ (u x).block) (NeZero.pos _)
  have e (x) : Bundle.project (u x).letters = z x := Tile.ofPair_project _ _
  have l (x) : (u x).track 0 = roots m := congrArg Bundle.Triple.first (e x)
  have r (x) : (u x).track 1 = contour x.1 := congrArg Bundle.Triple.second (e x)
  have left := (BlockLaws.contour_law h 0 _ l).2
  have right := (BlockLaws.contour_law h 1 _ r).2
  rw [info_const] at left
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have zero := (mul_eq_zero.mp left).resolve_left (by positivity)
  unfold p at right
  rw [info_first, info_uniform contour_inj, forest_card] at right
  have big : 1 < (catalan m : ℝ) := by
    have le := catalan_mono hm
    rw [catalan_two] at le
    exact_mod_cast (show 1 < catalan m by omega)
  have diff : Q (joined h) 0 ≠ Q (joined h) 1 := by
    intro eq
    rw [← eq, left] at right
    exact (log_pos big).ne right
  have total : info p z = log (catalan m) + log m.centralBinom := by
    have joint := info_prod (uniform (Forest m)) (uniform (Shuffle m)) contour orderBits
    rw [info_uniform contour_inj, info_uniform order_inj, forest_card, shuffle_card] at joint
    refine Eq.trans (ReflectedEdge.info_congr _ ?_) joint
    simp [z]
  have val := joined_score h
  rw [BlockLaws.expansion_info p z ok, total, show (fun a ↦ (u a).track 0) =
    (fun _ ↦ roots m) from funext l, info_const, sub_zero] at val
  refine ⟨joined h, diff, zero, right, ?_, ?_⟩
  · have hn := Nat.centralBinom_pos m
    rw [log_mul (by positivity) (by positivity)]
    exact val
  · unfold score at val ⊢
    rw [zero, mul_zero, sub_zero] at val
    rw [val, ← right]
    field_simp
    ring

private theorem choose_size (c : ℝ) (hc : c < 16) :
    ∃ m : ℕ, 2 ≤ m ∧ c < exp (log (catalan m * (m.centralBinom : ℝ)) / m) := by
  have ht := score_limit.rexp
  rw [exp_log (by norm_num)] at ht
  exact ((eventually_ge_atTop 2).and (ht.eventually (lt_mem_nhds hc))).exists

/-- Dropping equality of the row laws allows every threshold below sixteen
to be exceeded, while both word tests still hold. -/
theorem unequal_rows (c : ℝ) (hc : c < 16) :
    ∃ P : domain, Q P 0 ≠ Q P 1 ∧ c < exp (score P 0) := by
  obtain ⟨m, hm, h⟩ := choose_size c hc
  obtain ⟨P, ne, _, _, he, _⟩ := isolated_first hm
  exact ⟨P, ne, he.symm ▸ h⟩


/-- Using the other row for the subtraction leaves the shuffle contribution. -/
theorem shuffle_limit :
    Tendsto (fun m : ℕ ↦ log m.centralBinom / (m : ℝ)) atTop (𝓝 (log 4)) := by
  have lower : Tendsto (fun m : ℕ ↦ log 4 - log ((m : ℝ) + 1) / m)
      atTop (𝓝 (log 4)) := by
    simpa using (tendsto_const_nhds (x := log 4)).sub length_limit
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 4] with m hm
    have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hn := Nat.centralBinom_pos m
    have hn' : (4:ℝ)^m ≤ ((m:ℝ)+1) * m.centralBinom := by
      exact_mod_cast (Nat.four_pow_lt_mul_centralBinom m hm).le.trans
        (Nat.mul_le_mul_right _ (Nat.le_succ m))
    have h := log_le_log (by positivity) hn'
    rw [log_mul (by positivity) (by positivity), log_pow] at h
    rw [le_div_iff₀ hm', sub_mul, div_mul_cancel₀ _ hm'.ne']
    linarith
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have hn := Nat.centralBinom_pos m
    have h : (m.centralBinom : ℝ) ≤ 4^m := by exact_mod_cast Nat.centralBinom_le_four_pow m
    have hl := log_le_log (by positivity) h
    rw [log_pow, mul_comm (m:ℝ)] at hl
    exact (div_le_iff₀ (by positivity : (0:ℝ) < m)).mpr hl


section Crossing
open Bundle.Letter

private theorem order_exists (v : Bits) (ht : v.count true = m) (hf : v.count false = m) :
    ∃ s : Shuffle m, orderBits s = v := by
  have len : v.length = 2*m := by rw [Cuts.binary_length, ht, hf, two_mul]
  let f := fun j : Fin (2*m) ↦ v[j.val]'(len.symm ▸ j.isLt)
  have eq : List.ofFn f = v := by
    apply List.ext_getElem
    · rw [List.length_ofFn, len]
    intro j _ _
    simp [f]
  rw [← eq, List.count_ofFn] at ht
  refine ⟨⟨Finset.univ.filter (fun i ↦ f i = true), ht⟩, ?_⟩
  simpa [orderBits] using eq

private theorem pad (k : ℕ) :
    ∃ (u : Forest k) (l : Bundle.Letters), Bundle.Blocks l ∧
      Bundle.project l = ⟨contour u, contour u, roots k⟩ := by
  induction k with
  | zero => exact ⟨⟨0, rfl⟩, [], .nil, rfl⟩
  | succ k ih =>
    obtain ⟨u, l, h, e⟩ := ih
    let v : Forest (k+1) := ⟨(0 : DyckWord).nest + u.val, by simp [u.property, Nat.add_comm]⟩
    refine ⟨v, a :: b :: c :: d :: l, .x 1 (.y 1 h), ?_⟩
    change Bundle.Triple.mk (true :: false :: (Bundle.project l).first)
      (true :: false :: (Bundle.project l).second)
      (true :: false :: (Bundle.project l).shuffle) = _
    rw [e]
    rfl

private abbrev Draw (m : ℕ) := Forest m × Forest m × Shuffle m

private def triple (x : Draw m) : Bundle.Triple :=
  ⟨contour x.1, contour x.2.1, orderBits x.2.2⟩

private theorem complete (x : Draw m) : Bundle.Complete (triple x) := by
  obtain ⟨l,lc⟩ := contour_spec x.1
  obtain ⟨r,rc⟩ := contour_spec x.2.1
  obtain ⟨st,sf⟩ := order_spec x.2.2
  exact ⟨⟨lc.trans st.symm, r.1.symm.trans (rc.trans sf.symm)⟩, l, r⟩

private def expansion (x : Draw m) := Bundle.expand (triple x) (complete x)

private theorem expands (x : Draw m) : Bundle.Expansion (triple x) (expansion x) :=
  Bundle.expand_spec (complete x)

private theorem crossing (hm : 2 ≤ m) :
    ∃ x : Draw m, (expansion x)[3]? = some a ∧ (expansion x)[4]? = some d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨u,l,hl,he⟩ := pad k
  let v : Forest (2+k) := ⟨(0 : DyckWord).nest.nest + u.val, by simp [u.property]⟩
  have cnt := roots_spec k
  obtain ⟨s,hs⟩ := order_exists (m := 2+k) (false :: true :: false :: true :: roots k)
    (by simp [cnt.2.1]; omega) (by simp [← cnt.1.1, cnt.2.1]; omega)
  let x : Draw (2+k) := (v,v,s)
  let word := c :: c :: d :: a :: d :: a :: b :: b :: l
  have blocks : Bundle.Blocks word := .y 2 (.x 0 (.y 0 (.x 2 hl)))
  have eq : Bundle.project word = triple x := by
    change Bundle.Triple.mk (true :: true :: false :: false :: (Bundle.project l).first)
      (true :: true :: false :: false :: (Bundle.project l).second)
      (false :: true :: false :: true :: (Bundle.project l).shuffle) =
      ⟨contour v, contour v, orderBits s⟩
    rw [hs, he]
    rfl
  refine ⟨x, ?_⟩
  rw [Bundle.recover (expands x).1.bundled blocks.bundled ((expands x).2.trans eq.symm)]
  exact ⟨rfl,rfl⟩

private def rowBits (i : Fin 2) (x : Draw m) :=
  if i = 0 then contour x.1 else contour x.2.1

private theorem rows (i : Fin 2) (x : Draw m) :
    Bundle.row (view i) (expansion x) = rowBits i x := by
  fin_cases i
  · exact congrArg Bundle.Triple.first (expands x).2
  · exact congrArg Bundle.Triple.second (expands x).2

private theorem counts (i : Fin 2) (x : Draw m) (s : Bool) :
    (rowBits i x).count s = m := by
  have e (u : Forest m) : (contour u).count s = m := by
    obtain ⟨hb, hc⟩ := contour_spec u
    cases s
    · exact hb.1.symm.trans hc
    · exact hc
  unfold rowBits
  split <;> exact e _

private theorem expanded_length (x : Draw m) : (expansion x).length = 4*m := by
  have e (l : Bundle.Letters) : l.length =
      (Bundle.row Bundle.left l).length + (Bundle.row Bundle.right l).length := by
    induction l with
    | nil => rfl
    | cons z l ih =>
      unfold Bundle.row at *
      cases z <;> simp [Bundle.left, Bundle.right, List.filterMap_cons, ih] <;> omega
  have len (i) : (Bundle.row (view i) (expansion x)).length = 2*m := by
    rw [rows, Cuts.binary_length, counts, counts, two_mul]
  rw [e]
  change (Bundle.row (view 0) _).length + (Bundle.row (view 1) _).length = _
  rw [len, len]
  omega

private def block (x : Draw m) : Word 4 (4*m) :=
  fun j ↦ encode ((expansion x).get ⟨j.val, by rw [expanded_length]; exact j.isLt⟩)

private theorem read_block (x : Draw m) (y : W 4) :
    read (prepend (block x) y) (4*m) = expansion x := by
  apply List.ext_getElem
  · rw [read_length, expanded_length]
  intro j _ _
  simp [StationaryLower.read, prepend, block, decode_encode]

private theorem block_inj : Function.Injective (block (m := m)) := by
  intro x y h
  have e : expansion x = expansion y := by rw [← read_block x default, ← read_block y default, h]
  have t := (expands x).2.symm.trans ((congrArg Bundle.project e).trans (expands y).2)
  exact Prod.ext (contour_inj (congrArg Bundle.Triple.first t))
    (Prod.ext (contour_inj (congrArg Bundle.Triple.second t))
      (order_inj (congrArg Bundle.Triple.shuffle t)))

end Crossing


open MeasureTheory

private theorem ad_occurs (hm : 2 ≤ m) [NeZero m] {p : ReflectedEdge.Dist (Draw m)}
    {X : Law 4} (h : X = step p block X) :
    ∀ᵐ x ∂(phase (4*m) X : Measure (W 4)), ∃ t, pref 2 (shift t x) = ![0,3] := by
  obtain ⟨a,ha,hd⟩ := crossing hm
  apply block_occurs h
  refine ⟨a,3,?_⟩
  intro x
  let y := prepend (block a) x
  have first := read_get (x := y) (j := 3) (n := 4*m) (by omega)
  have next := read_get (x := y) (j := 4) (n := 4*m) (by omega)
  rw [show read y (4*m) = expansion a from read_block a x, ha] at first
  rw [show read y (4*m) = expansion a from read_block a x, hd] at next
  funext j
  fin_cases j
  · change y 3 = 0
    generalize y 3 = z at first ⊢
    fin_cases z <;> first | rfl | contradiction
  · change y 4 = 3
    generalize y 4 = z at next ⊢
    fin_cases z <;> first | rfl | contradiction

private theorem positive_of_occurs {P : Law 4} (hp : Stationary P) {n : ℕ} (v : Word 4 n)
    (hv : ∀ᵐ x ∂(P : Measure (W 4)), ∃ t, pref n (shift t x) = v) : 0 < prob P v := by
  apply lt_of_le_of_ne measureReal_nonneg
  intro zero
  have avoid : ∀ᵐ x ∂(P : Measure (W 4)), ∀ t, pref n (shift t x) ≠ v := by
    rw [ae_all_iff]
    intro t
    rw [ae_iff, ← measureReal_eq_zero_iff]
    simp only [ne_eq, not_not]
    change mass P (shift t ⁻¹' cyl v) = 0
    unfold mass Measure.real
    rw [← Measure.map_apply (continuous_shift t).measurable (clopen_cyl v).2.measurableSet,
      hp.map_shift]
    exact zero.symm
  obtain ⟨_,⟨t,hit⟩,miss⟩ := (hv.and avoid).exists
  exact miss t hit

/-- Dropping closing, with two independent uniform forests and a uniform shuffle.
The word `ad` has positive mass and occurs almost surely. The one law `R`
is the conditional sign law for both choices of row. -/
theorem independent_forests (hm : 2 ≤ m) :
    ∃ (P : Law 4) (R : Law 2),
      Stationary P ∧ (∀ a, mass P (RowLaw.initialLetter a) = 1/4) ∧
      (∀ n, ∀ v : Word 4 n, badPair v → prob P v = 0) ∧
      Stationary R ∧ (∀ i B, MeasurableSet B → mass R B = 2 * mass P (anchor i B)) ∧
      witness ![0,3] ∧ 0 < prob P ![0,3] ∧
      (∀ᵐ x ∂(P : Measure (W 4)), ∃ t, pref 2 (shift t x) = ![0,3]) ∧
      2 * (m:ℝ) * rate R = log (catalan m) ∧
      4 * rate P - 2 * rate R = log (catalan m * (m.centralBinom : ℝ)) / m := by
  let _ : NeZero m := ⟨by omega⟩
  let f := uniform (Forest m)
  let s := uniform (Shuffle m)
  let p := f.prod (f.prod s)
  obtain ⟨X,h⟩ := exists_fixed p block (NeZero.pos _)
  have same (F : Bits → ℝ) : avg p (fun x ↦ F (rowBits 0 x)) =
      avg p (fun x ↦ F (rowBits 1 x)) := by
    change avg (f.prod (f.prod s)) (fun x ↦ F (contour x.1)) =
      avg (f.prod (f.prod s)) (fun x ↦ F (contour x.2.1))
    simp_rw [avg_prod, avg_const]
  obtain ⟨stat, letters, group, R, stationary, cond, total, marginal⟩ :=
    grouped_blocks h read_block (fun x ↦ (expands x).1) rows counts same
  have occ := ad_occurs hm h
  change 2 * (m:ℝ) * rate R = info (f.prod (f.prod s)) (fun x ↦ contour x.1) at marginal
  rw [info_first, info_uniform contour_inj, forest_card] at marginal
  refine ⟨phase (4*m) X, R, stat, letters, group, stationary, cond, ?_,
    positive_of_occurs stat _ occ, occ, marginal, ?_⟩
  · exact ⟨⟨by decide, rfl⟩, by intro j; fin_cases j <;> decide, by decide⟩
  · have joint : info p block = log (catalan m) + (log (catalan m) + log m.centralBinom) := by
      have e := info_prod f (f.prod s) contour (fun x ↦ (contour x.1, orderBits x.2))
      rw [info_prod f s contour orderBits, info_uniform contour_inj, info_uniform order_inj,
        forest_card, shuffle_card] at e
      refine Eq.trans (ReflectedEdge.info_congr _ ?_) e
      intro x y
      simp only [block_inj.eq_iff, Prod.mk.injEq, contour_inj.eq_iff, order_inj.eq_iff]
      exact Prod.ext_iff.trans (and_congr_right fun _ ↦ Prod.ext_iff)
    rw [joint] at total
    have hc := catalan_pos m
    have hn := Nat.centralBinom_pos m
    rw [log_mul (by positivity) (by positivity), eq_div_iff (by positivity : (m:ℝ) ≠ 0)]
    linarith only [total, marginal]

/-- With grouping and equal row laws, failure of closing still allows
the exponentiated score to exceed any threshold below sixteen. -/
theorem without_closing (c : ℝ) (hc : c < 16) :
    ∃ (P : Law 4) (R : Law 2),
      Stationary P ∧ (∀ a, mass P (RowLaw.initialLetter a) = 1/4) ∧
      (∀ n, ∀ v : Word 4 n, badPair v → prob P v = 0) ∧
      Stationary R ∧ (∀ i B, MeasurableSet B → mass R B = 2 * mass P (anchor i B)) ∧
      (∃ v : Word 4 2, witness v ∧ 0 < prob P v) ∧
      (∀ᵐ x ∂(P : Measure (W 4)), ∃ t, witness (pref 2 (shift t x))) ∧
      c < exp (4 * rate P - 2 * rate R) := by
  obtain ⟨m, hm, h⟩ := choose_size c hc
  obtain ⟨P,R,hp,hl,hg,hs,hr,hw,hv,ha,_,he⟩ := independent_forests hm
  refine ⟨P,R,hp,hl,hg,hs,hr,⟨_,hw,hv⟩,?_,he.symm ▸ h⟩
  filter_upwards [ha] with x hx
  obtain ⟨t,ht⟩ := hx
  exact ⟨t, ht.symm ▸ hw⟩

end EntropyFormula1324.PaperExamples
