import EntropyFormula1324.BlockLaws.Complete

/-! # Independent blocks without the closing test

Conditioning on a retained letter and counting full blocks use only
the counts of each sign. Grouping also needs the two ends to fit.
-/

noncomputable section
open MeasureTheory Finset
namespace EntropyFormula1324.PaperExamples
open RowLaw ProjectedEntropy StationaryLower
open ReflectedEdge (avg avg_const info)

variable {Ω : Type} [Fintype Ω] {p : ReflectedEdge.Dist Ω} {m : ℕ} {X : Law 4}

/-- Every fixed word forced by one possible block occurs almost surely,
even after taking a random initial phase. -/
theorem block_occurs [NeZero m] {b : Ω → Word 4 m} (h : X = step p b X)
    {n : ℕ} (v : Word 4 n) (occ : ∃ a t, ∀ x, pref n (shift t (prepend (b a) x)) = v) :
    ∀ᵐ x ∂(phase m X : Measure (W 4)), ∃ t, pref n (shift t x) = v := by
  let A := (⋃ t : ℕ, shift t ⁻¹' cyl v)ᶜ
  have hm : MeasurableSet A :=
    (MeasurableSet.iUnion fun t ↦ (continuous_shift t).measurable
      (clopen_cyl v).2.measurableSet).compl
  have closed (j : ℕ) : A ⊆ shift j ⁻¹' A := by
    intro x hx hy
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
    apply hx
    exact Set.mem_iUnion.mpr ⟨j+i, by simpa only [Set.mem_preimage,
      StationaryLower.shift_add] using hi⟩
  have zero : mass X A = 0 := by
    by_contra hz
    have pos : 0 < mass X A := lt_of_le_of_ne measureReal_nonneg (Ne.symm hz)
    have le (a) : prepend (b a) ⁻¹' A ⊆ A := by
      intro x hx
      have hy : shift m (prepend (b a) x) ∈ A := closed m hx
      rwa [shift_prepend] at hy
    obtain ⟨a,t,he⟩ := occ
    have empty : prepend (b a) ⁻¹' A = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ hx (Set.mem_iUnion.mpr ⟨t, he x⟩)
    have lt : avg p (fun a ↦ mass X (prepend (b a) ⁻¹' A)) < avg p (fun _ ↦ mass X A) := by
      refine sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (measureReal_mono (le i))
        (p.pos i).le) ⟨a, mem_univ _, mul_lt_mul_of_pos_left ?_ (p.pos _)⟩
      simpa [empty, mass] using pos
    rw [← fixed_mass h hm, avg_const] at lt
    exact lt.false
  rw [ae_iff, ← measureReal_eq_zero_iff]
  have eq : {x | ¬ ∃ t, pref n (shift t x) = v} = A := by
    ext x
    simp [A, cyl]
  rw [eq]
  change mass (phase m X) A = 0
  rw [phase_mass _ _ hm]
  have each (j) (hj : j ∈ range m) : mass X (shift j ⁻¹' A) = 0 := by
    have sub : shift j ⁻¹' A ⊆ shift m ⁻¹' A := by
      intro x hx
      have hy : shift (m-j) (shift j x) ∈ A := closed (m-j) hx
      rw [StationaryLower.shift_add, Nat.add_sub_of_le (mem_range.mp hj).le] at hy
      exact hy
    exact measureReal_mono_null sub ((fixed_shift h hm).trans zero)
  rw [sum_eq_zero each, mul_zero]

variable {b : Ω → Word 4 (4*m)} {w : Ω → Bundle.Letters}
  {r : Fin 2 → Ω → Trace.Bits}

private theorem first_read (h : X = step p b X)
    (hb : ∀ a x, read (prepend (b a) x) (4*m) = w a) :
    ∀ᵐ x ∂(X : Measure (W 4)), ∃ a, read x (4*m) = w a := by
  let A := ⋃ a, cyl (b a)
  have hm : MeasurableSet A := MeasurableSet.iUnion fun a ↦ (clopen_cyl (b a)).2.measurableSet
  have full : ∀ᵐ x ∂(X : Measure (W 4)), x ∈ A := by
    rw [ae_iff, ← measureReal_eq_zero_iff]
    change mass X Aᶜ = 0
    rw [fixed_mass h hm.compl]
    have e (a : Ω) : prepend (b a) ⁻¹' Aᶜ = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ hx (Set.mem_iUnion.mpr ⟨a, pref_prepend _ _⟩)
    simp [avg, e, mass]
  filter_upwards [full] with x hx
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
  change pref (4*m) x = b a at ha
  refine ⟨a, Eq.trans ?_ (hb a x)⟩
  unfold StationaryLower.read
  apply congrArg List.ofFn
  funext j
  exact congrArg decode (congrFun (ha.trans (pref_prepend _ _).symm) j)

private theorem grouped [NeZero m] (h : X = step p b X)
    (hb : ∀ a x, read (prepend (b a) x) (4*m) = w a)
    (hw : ∀ a, Bundle.Blocks (w a)) (n : ℕ) (v : Word 4 n) (bad : badPair v) :
    prob (phase (4*m) X) v = 0 := by
  rcases bad with ⟨rfl, _, bad⟩
  have hv := (clopen_cyl v).2.measurableSet
  rw [prob, phase_mass _ _ hv]
  suffices ∀ s ∈ range (4*m), mass X (shift s ⁻¹' cyl v) = 0 by rw [sum_eq_zero this, mul_zero]
  intro s hs
  have hm := (continuous_shift s).measurable hv
  rw [fixed_mass h hm]
  have e (a a' : Ω) : prepend (b a') ⁻¹' (prepend (b a) ⁻¹' (shift s ⁻¹' cyl v)) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    let y := prepend (b a) (prepend (b a') x)
    change pref 2 (shift s y) = v at hx
    rw [← hx] at bad
    have both : Bundle.Bundled (read y (4*m + 4*m)) := by
      unfold y
      rw [read_add, hb, shift_prepend, hb]
      exact ((hw a).append (hw a')).bundled
    have ls := mem_range.mp hs
    have adj := both s _ _ (read_get (by omega)) (read_get (by omega))
    change (y (s+1) = 1 ∧ row (y (s+0)) ≠ 0) ∨ (y (s+0) = 2 ∧ row (y (s+1)) ≠ 1) at bad
    simp only [Nat.add_zero] at bad
    generalize y s = u at adj bad
    generalize y (s+1) = z at adj bad
    fin_cases u <;> fin_cases z <;> simp_all [Bundle.Adj, decode, row]
  have zero (a) : mass X (prepend (b a) ⁻¹' (shift s ⁻¹' cyl v)) = 0 := by
    rw [fixed_mass h ((continuous_prepend _).measurable hm)]
    simp [avg, e, mass]
  simp [avg, zero]


private theorem retained [NeZero m] (h : X = step p b X)
    (hb : ∀ a x, read (prepend (b a) x) (4*m) = w a)
    (hr : ∀ i a, Bundle.row (view i) (w a) = r i a)
    (len : ∀ i a, (r i a).length = 2*m)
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
    filter_upwards [first_read h hb] with x hx
    obtain ⟨a,he⟩ := hx
    have rk : rank i x (4*m) = 2*m := by rw [read_rank, he, hr, len]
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

private theorem row_step (h : X = step p b X)
    (hb : ∀ a x, read (prepend (b a) x) (4*m) = w a)
    (hr : ∀ i a, Bundle.row (view i) (w a) = r i a)
    (len : ∀ i a, (r i a).length = 2*m) (i : Fin 2) :
    X.map (stream i) = step p (fun a ↦ signs (2*m) (r i a)) (X.map (stream i)) := by
  apply fixed_map h (measurable_stream i)
  intro a x
  let y := prepend (b a) x
  have rk : rank i y (4*m) = 2*m := by unfold y; rw [read_rank, hb, hr, len]
  have head : pref (2*m) (stream i y) = signs (2*m) (r i a) := by
    have e := read_row i y (4*m)
    rw [rk, show read y (4*m) = w a from hb a x, hr] at e
    rw [e, signs_bits]
  have tail : shift (2*m) (stream i y) = stream i x := by
    rw [← rk, ← stream_shift]
    unfold y
    rw [shift_prepend]
  funext j
  change stream i y j = prepend (signs (2*m) (r i a)) (stream i x) j
  by_cases hj : j < 2*m
  · rw [prepend, dite_eq_left hj]
    exact congrFun head ⟨j,hj⟩
  · rw [prepend, dite_eq_right hj]
    have e := congrFun tail (j-2*m)
    rw [shift, Nat.add_sub_of_le (by omega : 2*m ≤ j)] at e
    exact e

/-- Version of the independent-block count for grouped expansions.
The equation on measurable sets specifies both row laws at retained origins.
No crossing or closing hypothesis enters the count. -/
theorem grouped_blocks [NeZero m] (h : X = step p b X)
    (hb : ∀ a x, read (prepend (b a) x) (4*m) = w a)
    (hw : ∀ a, Bundle.Blocks (w a))
    (hr : ∀ i a, Bundle.row (view i) (w a) = r i a)
    (cnt : ∀ i a s, (r i a).count s = m)
    (same : ∀ F : Trace.Bits → ℝ, avg p (fun a ↦ F (r 0 a)) = avg p (fun a ↦ F (r 1 a))) :
    let P := phase (4*m) X
    Stationary P ∧ (∀ c, mass P (RowLaw.initialLetter c) = 1/4) ∧
    (∀ n, ∀ v : Word 4 n, badPair v → prob P v = 0) ∧
    ∃ R : Law 2, Stationary R ∧
      (∀ i B, MeasurableSet B → mass R B = 2 * mass P (anchor i B)) ∧
      4 * (m:ℝ) * rate P = info p b ∧ 2 * (m:ℝ) * rate R = info p (r 0) := by
  have len (i a) : (r i a).length = 2*m := by rw [Cuts.binary_length, cnt, cnt, two_mul]
  have fix := row_step h hb hr len
  have eq : X.map (stream 0) = X.map (stream 1) := by
    apply fixed_unique (NeZero.pos _) (fix 0)
    refine (fix 1).trans ?_
    apply law_ext
    intro j v
    have hv := (clopen_cyl v).2.measurableSet
    unfold prob
    rw [mass_step _ _ _ hv, mass_step _ _ _ hv]
    exact (same (fun u ↦ mass (X.map (stream 1)) (prepend (signs (2*m) u) ⁻¹' cyl v))).symm
  have hm := NeZero.pos m
  refine ⟨phase_stationary h, ?_, grouped h hb hw, phase (2*m) (X.map (stream 0)),
    phase_stationary (fix 0), ?_, ?_, ?_⟩
  · intro c
    let A := fun j ↦ shift j ⁻¹' RowLaw.initialLetter c
    have ha (j) : MeasurableSet (A j) :=
      (continuous_shift j).measurable (clopen_letter c).2.measurableSet
    have e : (fun x ↦ ∑ j ∈ range (4*m), mark (A j) x) =ᵐ[(X : Measure (W 4))]
        (fun _ ↦ (m : ℝ)) := by
      filter_upwards [first_read h hb] with x hx
      obtain ⟨a,he⟩ := hx
      have ind (j) : mark (A j) x = if x j = c then 1 else 0 := by
        by_cases heq : x j = c <;> simp [mark, A, Set.indicator, RowLaw.initialLetter, shift, heq]
      simp_rw [ind]
      rw [read_count, he, hr, cnt]
    rw [phase_mass _ _ (clopen_letter c).2.measurableSet, start_sum X _ A ha, integral_congr_ae e]
    simp only [integral_const, probReal_univ, one_smul, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  · intro i B hB
    have hi : X.map (stream 0) = X.map (stream i) := by fin_cases i; rfl; exact eq
    rw [hi]
    exact retained h hb hr len i hB
  · rw [phase_rate h, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]
  · rw [phase_rate (fix 0), Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]
    apply ReflectedEdge.info_congr
    intro a a'
    have recover (x) :
        bits (prepend (signs (2*m) (r 0 x)) default) (2*m) = r 0 x := by
      apply List.ext_getElem
      · rw [bits, List.length_ofFn, len]
      intro j hj hk
      have lt : j < 2*m := by rwa [len] at hk
      simp [bits, prepend, signs, List.getElem?_eq_getElem (show j < (r 0 x).length by
        rw [len]; exact lt)]
    constructor
    · intro e
      rw [← recover a, ← recover a']
      exact congrArg (fun v ↦ bits (prepend v default) (2*m)) e
    · exact fun e ↦ congrArg (signs (2*m)) e

end EntropyFormula1324.PaperExamples
