import EntropyFormula1324.ProjectedEntropy
import EntropyFormula1324.Fragments

/-! Finite words in the support. The row-law alphabet is a,b,c,d.
The path alphabet is b,a,d,c, so a word passes through Bundle.code. -/

noncomputable section
namespace EntropyFormula1324.StationaryUpper
open Finset RowLaw Bundle.Letter MeasureTheory

def sym (r : Fin 4) : Bundle.Letter :=
  if r = 0 then a else if r = 1 then b else if r = 2 then c else d

def letters (x : W 4) (T : ℕ) : Bundle.Letters :=
  List.ofFn fun i : Fin T => sym (x i.val)

variable {P : domain} {T : ℕ} {x : W 4}

theorem at_letter {i : ℕ} (hi : i < T) :
    (letters x T)[i]? = some (sym (x i)) := by
  rw [List.getElem?_eq_getElem (by simpa [letters] using hi)]
  simp [letters]

theorem excluded (hp : 0 < prob P.val (pref T x)) {i n : ℕ} (h : i+n ≤ T)
    (bad : badPair (pref n (shift i x)) ∨ witness (pref n (shift i x))) : False := by
  have sub : cyl (pref T x) ⊆ shift i ⁻¹' cyl (pref n (shift i x)) := by
    intro y hy
    change pref T y = pref T x at hy
    change pref n (shift i y) = pref n (shift i x)
    funext j
    exact congrFun hy ⟨i+j.val, by omega⟩
  exact hp.not_ge ((measureReal_mono (μ := (P.val : Measure (W 4))) sub).trans_eq
    (forbidden_translate P _ bad i))

theorem pairs (hp : 0 < prob P.val (pref T x)) : Bundle.Bundled (letters x T) := by
  intro i u v hu hv
  have h := (List.getElem?_eq_some_iff.mp hv).1
  simp only [letters, List.length_ofFn] at h
  rw [at_letter (by omega)] at hu
  rw [at_letter h] at hv
  obtain rfl := (Option.some.inj hu).symm
  obtain rfl := (Option.some.inj hv).symm
  have ok : ¬ ((x (i+1) = 1 ∧ row (x i) ≠ 0) ∨ (x i = 2 ∧ row (x (i+1)) ≠ 1)) :=
    fun bad => excluded hp (i := i) (n := 2) (by omega) (.inl ⟨rfl, by decide, bad⟩)
  generalize x i = r, x (i+1) = s at ok ⊢
  revert ok
  fin_cases r <;> fin_cases s <;> unfold Bundle.Adj <;> decide

theorem increment (f : Bundle.View) (g : Fin 4 → ℤ)
    (e : ∀ r, Trace.balance (f (sym r)).toList = g r)
    (i n : ℕ) (h : i+n ≤ T) :
    Bundle.level f (letters x T) (i+n) =
      Bundle.level f (letters x T) i + ∑ j ∈ range n, g (x (i+j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Bundle.level_step f (at_letter (by omega)),
      ih (by omega), e, sum_range_succ, add_assoc]

theorem scan (hp : 0 < prob P.val (pref T x)) : Bundle.Nonreject (letters x T) := by
  intro i k ha hik hk alive
  simp only [letters, List.length_ofFn] at hk
  by_contra! low
  have ik : i < k := lt_of_le_of_ne hik (by rintro rfl; exact lt_irrefl _ low)
  rw [at_letter (by omega)] at ha
  have a0 : x i = 0 := by
    generalize x i = r at ha ⊢
    revert ha
    fin_cases r <;> decide
  apply excluded hp (i := i) (n := k-i) (by omega)
  right
  refine ⟨⟨by omega, a0⟩, ?_, ?_⟩
  · intro j
    have h := alive (i+(j.val+1)) (by omega) (by omega)
    rw [increment (T := T) Bundle.left earlierStep (by intro r; fin_cases r <;> decide)
      i (j.val+1) (by omega),
        lt_add_iff_pos_right] at h
    have e : ∑ u ∈ Iic j, earlierStep (pref (k-i) (shift i x) u) =
        ∑ u ∈ range (j.val+1), earlierStep (x (i+u)) := by
      apply sum_bij (fun u _ => u.val)
      · intro u hu
        exact mem_range.mpr (Nat.lt_succ_of_le (show u ≤ j from mem_Iic.mp hu))
      · exact fun _ _ _ _ e => Fin.ext e
      · intro u hu
        have l := mem_range.mp hu
        exact ⟨⟨u, by omega⟩, mem_Iic.mpr (show u ≤ j.val by omega), rfl⟩
      · exact fun _ _ => rfl
    exact e.symm ▸ h
  · have h := increment (x := x) (T := T) Bundle.right laterStep
      (by intro r; fin_cases r <;> decide) i (k-i) (by omega)
    rw [Nat.add_sub_of_le hik] at h
    rw [h, add_lt_iff_neg_left] at low
    exact (Fin.sum_univ_eq_sum_range (fun u => laterStep (x (i+u))) (k-i)).trans_lt low

def tracks (w : Word 4 T) : Trace.Tracks 2 :=
  Bundle.toTracks (Bundle.project (letters (pad w) T))

theorem passes {w : Word 4 T} (hp : 0 < prob P.val w) :
    Bundle.Passing (letters (pad w) T) := by
  have e : pref T (pad w) = w := by funext j; simp [pref, pad, j.isLt]
  have h : 0 < prob P.val (pref T (pad w)) := by rw [e]; exact hp
  exact ⟨pairs h, scan h⟩

theorem admissible {w : Word 4 T} (hp : 0 < prob P.val w) : Fragments.Allowed (tracks w) := by
  let l := letters (pad w) T
  obtain ⟨bnd, eq⟩ := Bundle.trace_project l
  refine ⟨l.map Bundle.code, ⟨bnd, ?_⟩, ?_⟩
  · intro i
    have zero : i.val = 0 := by omega
    rw [zero]
    have e : Fragments.adjacent 0 (l.map Bundle.code) = l := by
      clear bnd eq
      induction l with
      | nil => rfl
      | cons r l ih =>
        change List.filterMap _ _ = _ at ih
        cases r <;> simp [Fragments.adjacent, Bundle.code, Fragments.localLetter] at ih ⊢ <;> exact ih
    rw [e]
    exact passes hp
  · change _ = Bundle.toTracks (Bundle.project l)
    rw [← eq, Bundle.to_of]

theorem recover {w v : Word 4 T} (hp : 0 < prob P.val w) (hq : 0 < prob P.val v)
    (e : tracks v = tracks w) : v = w := by
  have eq := (passes hp).encode.2 _ (passes hq).1 (congrArg Bundle.ofTracks e)
  funext j
  have a := congrArg (fun l : Bundle.Letters => l[j.val]?) eq
  change (letters (pad v) T)[j.val]? = (letters (pad w) T)[j.val]? at a
  rw [at_letter j.isLt, at_letter j.isLt] at a
  simp [pad, j.isLt] at a
  have inj : Function.Injective sym := by
    intro u v
    fin_cases u <;> fin_cases v <;> decide
  exact inj a

end EntropyFormula1324.StationaryUpper
