import EntropyFormula1324.PaperExamples.Strict
import EntropyFormula1324.TraceIdentities.Boundary

/-! # The score without grouping

Read a single forest in which the two ends of each pair have the same colour.
Each colour gives a balanced row. Inside an earlier pair the later row is
balanced too, which rules out a closing violation even without grouping.
-/

noncomputable section
open MeasureTheory Filter Topology Real
namespace EntropyFormula1324.PaperExamples
open RowLaw ProjectedEntropy StationaryLower Trace
open ReflectedEdge (uniform avg info_uniform)

namespace Coloured
open Bundle (Letters Nonreject left right)
open Bundle.Letter

private def Good (w : Letters) : Prop :=
  Balanced (Bundle.row left w) ∧ Balanced (Bundle.row right w) ∧ Nonreject w

private theorem combine {u v : Letters} (hu : Good u) (hv : Good v) : Good (u ++ v) := by
  refine ⟨?_, ?_, hu.2.2.append hv.2.2 hu.1⟩
  · rw [Bundle.row, List.filterMap_append]
    exact (TraceIdentities.Contour.balanced_append hu.1).mpr hv.1
  · rw [Bundle.row, List.filterMap_append]
    exact (TraceIdentities.Contour.balanced_append hu.2.1).mpr hv.2.1

-- A scan beginning at the new letter sees a nonnegative later balance.
-- All other scans are translates of scans in the tail.
private theorem extend {u : Letters} {z : Bundle.Letter} (h : Nonreject u)
    (r : Balanced (Bundle.row right (z :: u))) : Nonreject (z :: u) := by
  have step (f : Bundle.View) (j : ℕ) :
      Bundle.level f (z :: u) (j+1) =
        balance (f z).toList + Bundle.level f u j := by
    unfold Bundle.level Bundle.row
    rw [List.take_succ_cons, List.filterMap_cons]
    have eq := balance_append (f z).toList ((u.take j).filterMap f)
    cases he : f z <;> rw [he] at eq <;> exact eq
  rintro (_|i) k hz ik hk act
  · rw [Bundle.level_cut right _ k]
    exact ((balanced_iff _).mp r).2 _ (Bundle.cut_bound _ _ _)
  obtain _|k := k
  · omega
  rw [step, step]
  refine add_le_add_right (h i k hz (by omega) (by simpa using hk) ?_) _
  intro t it tk
  have ht := act (t+1) (by omega) (by omega)
  rwa [step, step, add_lt_add_iff_left] at ht

private def wrap (x : Bool) (u : Letters) : Letters :=
  if x then a :: (u ++ [b]) else c :: (u ++ [d])

private theorem nest_good (x : Bool) {u : Letters} (h : Good u) : Good (wrap x u) := by
  have close (z : Bundle.Letter) (hz : z ≠ a) : Nonreject (u ++ [z]) := by
    apply h.2.2.append _ h.1
    rintro (_|i) k he <;> simp [hz] at he
  have balances : Balanced (Bundle.row left (wrap x u)) ∧
      Balanced (Bundle.row right (wrap x u)) := by
    cases x
    · simpa [wrap, Bundle.row, left, right, Cuts.tree, List.filterMap_cons] using
        And.intro h.1 (Cuts.tree_balanced h.2.1)
    · simpa [wrap, Bundle.row, left, right, Cuts.tree, List.filterMap_cons] using
        And.intro (Cuts.tree_balanced h.1) h.2.1
  refine ⟨balances.1, balances.2, ?_⟩
  cases x
  · exact extend (close d (by decide)) balances.2
  · exact extend (close b (by decide)) balances.2

-- Children form the left subtree, subsequent siblings the right.
private def paint : BinaryTree Unit → Bits → Letters
  | .nil, _ => []
  | .node _ l r, cs =>
    wrap (cs.headD true) (paint l (cs.tail.take l.numNodes)) ++
      paint r (cs.tail.drop l.numNodes)

private theorem paint_good (t : BinaryTree Unit) (cs : Bits) : Good (paint t cs) := by
  induction t generalizing cs with
  | nil => simp [paint, Good, Trace.Balanced, Bundle.row, Nonreject]
  | node _ l r hl hr => exact combine (nest_good _ (hl _)) (hr _)

private def erase : Bundle.Letter → DyckStep
  | a | c => .U
  | b | d => .D

private def colour : Bundle.View
  | a => some true
  | c => some false
  | _ => none

private theorem recover_paint (t : BinaryTree Unit) (cs : Bits) (len : cs.length = t.numNodes) :
    (paint t cs).map erase = (DyckWord.ofTree t).toList ∧
    (paint t cs).filterMap colour = cs ∧
    Bundle.row left (paint t (cs.map Bool.not)) = Bundle.row right (paint t cs) := by
  induction t generalizing cs with
  | nil =>
    have : cs = [] := List.length_eq_zero_iff.mp len
    subst cs
    exact ⟨rfl, rfl, rfl⟩
  | node _ l r hl hr =>
    cases cs with
    | nil => simp at len
    | cons x cs =>
      simp only [List.length_cons, BinaryTree.numNodes, Nat.succ.injEq] at len
      obtain ⟨el,cl,sl⟩ := hl (cs.take l.numNodes) (by simp [len])
      obtain ⟨er,cr,sr⟩ := hr (cs.drop l.numNodes) (by simp [len])
      have shape : (DyckWord.ofTree (BinaryTree.node () l r)).toList =
          (DyckStep.U :: ((DyckWord.ofTree l).toList ++ [.D])) ++
          (DyckWord.ofTree r).toList := rfl
      unfold Bundle.row at sl sr
      cases x <;> simp [paint, wrap, erase, colour, Bundle.row, left, right, shape,
        List.filterMap_cons, el, er, cl, cr, ← List.map_take, ← List.map_drop, sl, sr]

private abbrev Forest (m : ℕ) := {w : DyckWord // w.semilength = 2*m}
private abbrev Palette (m : ℕ) := {s : Finset (Fin (2*m)) // s.card = m}
private abbrev Draw (m : ℕ) := Forest m × Palette m

private theorem draw_card (m : ℕ) :
    Fintype.card (Draw m) = catalan (2*m) * m.centralBinom := by
  rw [Fintype.card_prod, DyckWord.card_dyckWord_semilength_eq_catalan]
  simp [Palette, Nat.centralBinom]

private theorem positive (n : ℕ) : 0 < catalan n := by
  have h := Nat.centralBinom_pos n
  rw [← succ_mul_catalan_eq_centralBinom] at h
  exact Nat.pos_of_mul_pos_left h

private instance (m : ℕ) : Nonempty (Draw m) :=
  Fintype.card_pos_iff.mp ((draw_card m).symm ▸ Nat.mul_pos (positive _) (Nat.centralBinom_pos _))

variable {m : ℕ}

private def colours (s : Palette m) : Bits := List.ofFn fun j ↦ decide (j ∈ s.val)

private def exchange (x : Draw m) : Draw m :=
  (x.1, ⟨x.2.valᶜ, by rw [Finset.card_compl, Fintype.card_fin, x.2.property]; omega⟩)

private theorem exchange_twice : Function.Involutive (exchange (m := m)) := by
  intro x
  exact Prod.ext rfl (Subtype.ext (compl_compl x.2.val))

private def word (x : Draw m) := paint x.1.val.toTree (colours x.2)

private theorem word_spec (x : Draw m) :
    (word x).map erase = x.1.val.toList ∧ (word x).filterMap colour = colours x.2 ∧
    Bundle.row left (word (exchange x)) = Bundle.row right (word x) := by
  have h := recover_paint x.1.val.toTree (colours x.2) (by simp [colours, x.1.property])
  rw [DyckWord.ofTree_toTree] at h
  have e : colours (exchange x).2 = (colours x.2).map Bool.not := by
    simp [colours, exchange, List.map_ofFn, Function.comp_def]
  exact ⟨h.1, h.2.1, by unfold word; rw [e]; exact h.2.2⟩

private def track (i : Fin 2) (x : Draw m) := Bundle.row (view i) (word x)

private theorem counts (i : Fin 2) (x : Draw m) (s : Bool) :
    (track i x).count s = m := by
  have left_count (y : Draw m) : (Bundle.row left (word y)).count s = m := by
    have eq (u : Letters) :
        (Bundle.row left u).count true = (u.filterMap colour).count true := by
      induction u with
      | nil => rfl
      | cons z u ih =>
        unfold Bundle.row at *
        cases z <;> simp [List.filterMap_cons, left, colour, ih]
    have bal := (show Good (word y) from paint_good _ _).1.1
    cases s <;> simp only [← bal, eq, (word_spec y).2.1] <;>
      simpa [colours] using y.2.property
  fin_cases i
  · exact left_count x
  · change (Bundle.row right (word x)).count s = m
    rw [← (word_spec x).2.2]
    exact left_count _

private theorem word_length (x : Draw m) : (word x).length = 4*m := by
  have h := congrArg List.length (word_spec x).1
  rw [List.length_map, ← DyckWord.two_mul_semilength_eq_length, x.1.property] at h
  omega

private def block (x : Draw m) : Word 4 (4*m) :=
  fun j ↦ encode ((word x).get ⟨j.val, by rw [word_length]; exact j.isLt⟩)

private theorem read_block (x : Draw m) (y : W 4) :
    read (prepend (block x) y) (4*m) = word x := by
  apply List.ext_getElem
  · rw [read_length, word_length]
  intro j _ _
  simp [StationaryLower.read, prepend, block, decode_encode]

private theorem block_inj : Function.Injective (block (m := m)) := by
  intro x y h
  have e : word x = word y := by rw [← read_block x default, ← read_block y default, h]
  apply Prod.ext
  · apply Subtype.ext
    apply DyckWord.ext
    rw [← (word_spec x).1, ← (word_spec y).1, e]
  · have eq : colours x.2 = colours y.2 := by
      rw [← (word_spec x).2.1, ← (word_spec y).2.1, e]
    apply Subtype.ext
    ext j
    simpa using congrFun (List.ofFn_injective eq) j

private theorem equal_avg (F : Bits → ℝ) :
    avg (uniform (Draw m)) (fun x ↦ F (track 0 x)) =
    avg (uniform (Draw m)) (fun x ↦ F (track 1 x)) := by
  let e : Draw m ≃ Draw m := ⟨exchange, exchange, exchange_twice, exchange_twice⟩
  unfold avg
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro x _
  change _ * F (Bundle.row left (word (exchange x))) = _ * F (Bundle.row right (word x))
  rw [(word_spec x).2.2]
  rfl

open Finset
variable {X : Law 4}

private theorem first_word (h : X = step (uniform (Draw m)) block X) :
    ∀ᵐ x ∂(X : Measure (W 4)), ∃ a : Draw m, read x (4*m) = word a := by
  let A := ⋃ a : Draw m, cyl (block a)
  have hm : MeasurableSet A := MeasurableSet.iUnion fun a ↦ (clopen_cyl (block a)).2.measurableSet
  have full : ∀ᵐ x ∂(X : Measure (W 4)), x ∈ A := by
    rw [ae_iff, ← measureReal_eq_zero_iff]
    change mass X Aᶜ = 0
    rw [fixed_mass h hm.compl]
    have e (a : Draw m) : prepend (block a) ⁻¹' Aᶜ = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ hx (Set.mem_iUnion.mpr ⟨a, pref_prepend _ _⟩)
    simp [avg, e, mass]
  filter_upwards [full] with x hx
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
  change pref (4*m) x = block a at ha
  refine ⟨a, Eq.trans ?_ (read_block a x)⟩
  unfold StationaryLower.read
  apply congrArg List.ofFn
  funext j
  exact congrArg decode (congrFun (ha.trans (pref_prepend _ _).symm) j)

private theorem full_words (h : X = step (uniform (Draw m)) block X) (j : ℕ) :
    ∀ᵐ x ∂(X : Measure (W 4)), Nonreject (read x (j*(4*m))) := by
  induction j with
  | zero => simp [StationaryLower.read, Bundle.Nonreject]
  | succ j ih =>
    have e : X.map (shift (4*m)) = X := by
      apply law_ext
      intro n w
      have hw := (clopen_cyl w).2.measurableSet
      rw [prob, mass_map X (continuous_shift _).measurable hw, fixed_shift h hw, prob]
    have tail : ∀ᵐ x ∂(X : Measure (W 4)), Nonreject (read (shift (4*m) x) (j*(4*m))) := by
      apply ae_of_ae_map (continuous_shift (4*m)).measurable.aemeasurable
        (p := fun y ↦ Nonreject (read y (j*(4*m))))
      change ∀ᵐ y ∂(X.map (shift (4*m)) : Measure (W 4)), _
      rwa [e]
    filter_upwards [first_word h, tail] with x hx ht
    obtain ⟨a,ha⟩ := hx
    have good : Good (word a) := paint_good _ _
    rw [Nat.succ_mul, Nat.add_comm, read_add, ha]
    exact good.2.2.append ht good.1

-- The closing part of the scan uses no adjacency condition.
private theorem no_closing (x : W 4) {n : ℕ} (pass : Bundle.Nonreject (read x n)) :
    ¬ witness (pref n x) := by
  rintro ⟨⟨hn, ha⟩, hl, hr⟩
  change x 0 = 0 at ha
  have h0 : (read x n)[0]? = some a := by rw [read_get hn, ha]; rfl
  have base (f) : Bundle.level f (read x n) 0 = 0 := by
    simp [Bundle.level, Bundle.row, Trace.balance]
  have alive : Bundle.Alive (read x n) 0 n := by
    rintro (_|t) ht le
    · omega
    rw [base, read_level x n Bundle.left earlierStep (by intro u; fin_cases u <;> rfl) _ le]
    have e : Iic (⟨t,le⟩ : Fin n) = univ.filter (fun j : Fin n ↦ j.val < t+1) := by
      ext j
      simp [Fin.le_def]
    specialize hl ⟨t,le⟩
    rw [e, sum_filter] at hl
    exact hl
  have r := pass 0 n h0 (Nat.zero_le n) (read_length x n).symm.le alive
  rw [base, read_level x n Bundle.right laterStep (by intro u; fin_cases u <;> rfl) _ le_rfl] at r
  simp only [Fin.isLt, ite_true] at r
  exact hr.not_ge r

private theorem closing [NeZero m] (h : X = step (uniform (Draw m)) block X)
    (n : ℕ) (w : Word 4 n) (bad : witness w) : prob (phase (4*m) X) w = 0 := by
  rw [prob, phase_mass _ _ (clopen_cyl w).2.measurableSet]
  have zero (s : ℕ) : mass X (shift s ⁻¹' cyl w) = 0 := by
    have avoid : ∀ᵐ x ∂(X : Measure (W 4)), x ∉ shift s ⁻¹' cyl w := by
      have le : s+n ≤ (s+n)*(4*m) := Nat.le_mul_of_pos_right _ (NeZero.pos _)
      obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le le
      filter_upwards [full_words h (s+n)] with x hx
      rw [hr, read_add, read_add x s n] at hx
      intro hw
      change pref n (shift s x) = w at hw
      rw [← hw] at bad
      exact no_closing _ hx.factor bad
    rw [mass, measureReal_eq_zero_iff]
    have hz := ae_iff.mp avoid
    simp only [not_not] at hz
    exact hz
  simp [zero]

private theorem track_length (i : Fin 2) (x : Draw m) : (track i x).length = 2*m := by
  rw [Cuts.binary_length, counts, counts, two_mul]

-- Counting all retained starts keeps the continuation of the row in the event.
private theorem retained [NeZero m] (h : X = step (uniform (Draw m)) block X)
    (i : Fin 2) {B : Set (W 2)} (hB : MeasurableSet B) :
    mass (phase (2*m) (X.map (stream i))) B =
      2 * mass (phase (4*m) X) (anchor i B) := by
  let A := fun j ↦ shift j ⁻¹' anchor i B
  let C := fun j ↦ stream i ⁻¹' (shift j ⁻¹' B)
  have ha (j) : MeasurableSet (A j) := (continuous_shift j).measurable (measurable_anchor i hB)
  have hc (j) : MeasurableSet (C j) := measurable_stream i ((continuous_shift j).measurable hB)
  have e : ∑ j ∈ range (4*m), mass X (A j) = ∑ j ∈ range (2*m), mass X (C j) := by
    rw [start_sum X _ A ha, start_sum X _ C hc]
    apply integral_congr_ae
    filter_upwards [first_word h] with x hx
    obtain ⟨a,he⟩ := hx
    have rk : rank i x (4*m) = 2*m := by rw [read_rank, he]; exact track_length i a
    have eq := congrFun (continued_eq i (4*m) B) x
    unfold continued at eq
    rw [rk] at eq
    refine eq.symm.trans ?_
    unfold tally
    refine sum_congr rfl fun j _ ↦ ?_
    classical
    unfold mark Set.indicator
    exact if_congr Iff.rfl rfl rfl
  rw [phase_mass _ _ hB, phase_mass _ _ (measurable_anchor i hB)]
  simp_rw [mass_map X (measurable_stream i) ((continuous_shift _).measurable hB)]
  change _ * ∑ j ∈ range (2*m), mass X (C j) = 2 * (_ * ∑ j ∈ range (4*m), mass X (A j))
  rw [e]
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  push_cast
  field_simp
  norm_num
  exact mul_comm _ _

private theorem row_step (h : X = step (uniform (Draw m)) block X) (i : Fin 2) :
    X.map (stream i) = step (uniform (Draw m))
      (fun a ↦ signs (2*m) (track i a)) (X.map (stream i)) := by
  apply fixed_map h (measurable_stream i)
  intro a x
  let y := prepend (block a) x
  have rk : rank i y (4*m) = 2*m := by unfold y; rw [read_rank, read_block]; exact track_length i a
  have head : pref (2*m) (stream i y) = signs (2*m) (track i a) := by
    have e := read_row i y (4*m)
    rw [rk, show read y (4*m) = word a from read_block a x, ← track] at e
    rw [e, signs_bits]
  have tail : shift (2*m) (stream i y) = stream i x := by
    rw [← rk, ← stream_shift]
    unfold y
    rw [shift_prepend]
  funext j
  change stream i y j = prepend (signs (2*m) (track i a)) (stream i x) j
  by_cases hj : j < 2*m
  · rw [prepend, dite_eq_left hj]
    exact congrFun head ⟨j,hj⟩
  · rw [prepend, dite_eq_right hj]
    have e := congrFun tail (j-2*m)
    rw [shift, Nat.add_sub_of_le (by omega : 2*m ≤ j)] at e
    exact e

private theorem letters [NeZero m] (h : X = step (uniform (Draw m)) block X) (c : Fin 4) :
    mass (phase (4*m) X) (RowLaw.initialLetter c) = 1/4 := by
  have hm := NeZero.pos m
  let A := fun j ↦ shift j ⁻¹' RowLaw.initialLetter c
  have ha (j) : MeasurableSet (A j) :=
    (continuous_shift j).measurable (clopen_letter c).2.measurableSet
  have e : (fun x ↦ ∑ j ∈ range (4*m), mark (A j) x) =ᵐ[(X : Measure (W 4))]
      (fun _ ↦ (m : ℝ)) := by
    filter_upwards [first_word h] with x hx
    obtain ⟨a,he⟩ := hx
    have ind (j) : mark (A j) x = if x j = c then 1 else 0 := by
      by_cases heq : x j = c <;> simp [mark, A, Set.indicator, RowLaw.initialLetter, shift, heq]
    simp_rw [ind]
    rw [read_count, he, ← track, counts]
  rw [phase_mass _ _ (clopen_letter c).2.measurableSet, start_sum X _ A ha, integral_congr_ae e]
  simp only [integral_const, probReal_univ, one_smul, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

private theorem common_row [NeZero m] (h : X = step (uniform (Draw m)) block X) :
    ∃ R : Law 2, Stationary R ∧
      ∀ i B, MeasurableSet B → mass R B = 2 * mass (phase (4*m) X) (anchor i B) := by
  have fix := row_step h
  have eq : X.map (stream 0) = X.map (stream 1) := by
    apply fixed_unique (NeZero.pos _) (fix 0)
    refine (fix 1).trans ?_
    apply law_ext
    intro j v
    have hv := (clopen_cyl v).2.measurableSet
    unfold prob
    rw [mass_step _ _ _ hv, mass_step _ _ _ hv]
    exact (equal_avg (m := m) (fun u ↦
      mass (X.map (stream 1)) (prepend (signs (2*m) u) ⁻¹' cyl v))).symm
  refine ⟨phase (2*m) (X.map (stream 0)), phase_stationary (fix 0), ?_⟩
  intro i B hB
  have hi : X.map (stream 0) = X.map (stream i) := by fin_cases i; rfl; exact eq
  rw [hi]
  exact retained h i hB

private theorem binary_bound {R : Law 2} (h : Stationary R) : rate R ≤ log 2 := by
  have A := arrays h
  have le : rate R ≤ Entropy.h (table R) 0 := by
    refine ciInf_le ⟨0, ?_⟩ 0
    rintro _ ⟨s, rfl⟩
    exact A.h_nonneg s
  rw [A.h_zero] at le
  refine le.trans ((Entropy.H_le_log_card univ (A.nonneg 1) (A.mass 1)
    (fun v _ ↦ mem_univ v)).trans_eq ?_)
  simp

private theorem word_rate [NeZero m] (h : X = step (uniform (Draw m)) block X) :
    4 * rate (phase (4*m) X) = log (catalan (2*m) * (m.centralBinom : ℝ)) / m := by
  have hm := NeZero.pos m
  rw [phase_rate h, info_uniform block_inj, draw_card, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

private theorem palette_exists (v : Bits) (ht : v.count true = m) (len : v.length = 2*m) :
    ∃ s : Palette m, colours s = v := by
  let f := fun j : Fin (2*m) ↦ v[j.val]'(len.symm ▸ j.isLt)
  have eq : List.ofFn f = v := by
    apply List.ext_getElem
    · rw [List.length_ofFn, len]
    intro j _ _
    simp [f]
  rw [← eq, List.count_ofFn] at ht
  refine ⟨⟨Finset.univ.filter (fun i ↦ f i = true), ht⟩, ?_⟩
  simpa [colours] using eq

-- A first-colour root with one second-colour child contributes acdb.
-- The last two letters already violate grouping.
private theorem example_word (k : ℕ) :
    ∃ x : Draw (k+1), ∃ u, word x = a :: c :: d :: b :: u := by
  obtain ⟨y⟩ := (inferInstance : Nonempty (Draw k))
  let t := BinaryTree.node () (.node () .nil .nil) y.1.val.toTree
  have size : (DyckWord.ofTree t).semilength = 2*(k+1) := by
    rw [← DyckWord.numNodes_toTree, DyckWord.toTree_ofTree]
    simp [t, y.1.property]
    omega
  obtain ⟨s,hs⟩ := palette_exists (m := k+1) (true :: false :: colours y.2)
    (by simp [colours, y.2.property]) (by simp [colours]; omega)
  refine ⟨(⟨DyckWord.ofTree t,size⟩,s), ?_⟩
  change ∃ u, paint (DyckWord.ofTree t).toTree (colours s) = _
  rw [DyckWord.toTree_ofTree, hs]
  exact ⟨paint y.1.val.toTree (colours y.2), rfl⟩

private theorem occurs [NeZero m] (h : X = step (uniform (Draw m)) block X) :
    ∀ᵐ x ∂(phase (4*m) X : Measure (W 4)), ∃ t, pref 2 (shift t x) = ![3,1] := by
  apply block_occurs h
  obtain _|k := m
  · exact False.elim (NeZero.ne 0 rfl)
  obtain ⟨x,u,hx⟩ := example_word k
  refine ⟨x, 2, fun y ↦ ?_⟩
  funext j
  have hj : 2 + j.val < 4*(k+1) := by omega
  change prepend (block x) y (2 + j.val) = _
  rw [prepend, dite_eq_left hj]
  simp only [block, List.get_eq_getElem, hx]
  fin_cases j <;> rfl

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

-- Subtract the shuffle rate to isolate the Catalan factor, then evaluate
-- it at twice the block parameter and restore the colour contribution.
private theorem lower_limit :
    Tendsto (fun n : ℕ ↦ log (catalan (2*n) * (n.centralBinom : ℝ)) / n - 2 * log 2)
      atTop (𝓝 (log 16)) := by
  have two : Tendsto (fun n : ℕ ↦ 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n (by decide : 0 < 2)) tendsto_id
  have cat := (score_limit.sub shuffle_limit).comp two
  have lim := (((tendsto_const_nhds (x := (2:ℝ))).mul cat).add shuffle_limit).sub
    (tendsto_const_nhds (x := 2 * log 2))
  have e : 2 * (log 16 - log 4) + log 4 - 2 * log 2 = log 16 := by
    rw [show (16:ℝ) = 2^4 by norm_num, show (4:ℝ) = 2^2 by norm_num, log_pow, log_pow]
    norm_num
    ring
  rw [e] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hc := positive (2*n)
  have hb := Nat.centralBinom_pos (2*n)
  have hs := Nat.centralBinom_pos n
  simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat,
    log_mul (by positivity : (catalan (2*n) : ℝ) ≠ 0)
      (by positivity : ((2*n).centralBinom : ℝ) ≠ 0),
    log_mul (by positivity : (catalan (2*n) : ℝ) ≠ 0)
      (by positivity : (n.centralBinom : ℝ) ≠ 0)]
  field_simp
  ring

end Coloured

open Coloured

/-- Without grouping, a uniform two-coloured forest gives a stationary law
with equal conditioned rows, no closing violation and score above the optimum.
A grouping violation has positive probability and occurs almost surely. -/
theorem without_grouping_strict :
    ∃ P : Law 4,
      Stationary P ∧ (∀ a, mass P (RowLaw.initialLetter a) = 1/4) ∧
      (∀ n, ∀ v : Word 4 n, witness v → prob P v = 0) ∧
      Q P 0 = Q P 1 ∧ Stationary (Q P 0) ∧
      (∀ i B, MeasurableSet B → mass (Q P 0) B = 2 * mass P (anchor i B)) ∧
      (∃ v : Word 4 2, badPair v ∧ 0 < prob P v) ∧
      (∀ᵐ x ∂(P : Measure (W 4)), ∃ t, badPair (pref 2 (shift t x))) ∧
      log Strip.L < score P 0 := by
  have gap := log_lt_log Strip.L_pos L_lt_sixteen
  obtain ⟨m,hm,large⟩ := ((eventually_gt_atTop 0).and
    (lower_limit.eventually (lt_mem_nhds gap))).exists
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨X,h⟩ := exists_fixed (uniform (Draw m)) block (NeZero.pos _)
  obtain ⟨R,stat,cond⟩ := common_row h
  have eq (i : Fin 2) : Q (phase (4*m) X) i = R := by
    apply law_ext
    intro n w
    have hw := (clopen_cyl w).2.measurableSet
    exact (Q_mass ⟨phase (4*m) X, phase_stationary h, letters h⟩ i hw).trans
      (cond i _ hw).symm
  have hit := occurs h
  have bad : badPair ![3,1] := ⟨rfl, by decide, .inl ⟨rfl, by decide⟩⟩
  refine ⟨phase (4*m) X, phase_stationary h, letters h, closing h,
    (eq 0).trans (eq 1).symm, ?_, ?_,
    ⟨_, bad, positive_of_occurs (phase_stationary h) _ hit⟩, ?_, ?_⟩
  · rwa [eq]
  · rwa [eq]
  · filter_upwards [hit] with x hx
    obtain ⟨t,ht⟩ := hx
    exact ⟨t, ht.symm ▸ bad⟩
  · rw [score, eq, word_rate h]
    exact large.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left
      (binary_bound stat) (by norm_num)) _)

end EntropyFormula1324.PaperExamples
