import EntropyFormula1324.Statement
import EntropyFormula1324.RowLaw

/-! # Prefix tests along an orbit

Time counts the letters already read. At time one a scan is at the image of its
starting point, with balances one and zero.
-/

noncomputable section
open MeasureTheory
open scoped unitInterval
namespace EntropyFormula1324.ScanBalance

variable {p : Fin 4 → I → I} {x : I}

def code (p : Fin 4 → I → I) (x : I) : RowLaw.W 4 :=
  fun n ↦ letter ((F p)^[n] x)

theorem measurable_letter : Measurable letter := by
  unfold letter
  apply Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const) measurable_const
  apply Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const) measurable_const
  exact Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
    measurable_const measurable_const

theorem measurable_code (hf : Measurable (F p)) : Measurable (code p) :=
  Measurable.of_eval fun n ↦ measurable_letter.comp (hf.iterate n)

def depth (p : Fin 4 → I → I) (x : I) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, delta ((F p)^[i] x)

def balance (p : Fin 4 → I → I) (x : I) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, eta ((F p)^[i] x)

def Live (p : Fin 4 → I → I) (x : I) (n : ℕ) : Prop :=
  ∀ i < n, 0 < depth p x (i + 1)

def Safe (p : Fin 4 → I → I) (x : I) : Prop :=
  letter x = 0 → ∀ n, 0 < n → Live p x n → 0 ≤ balance p x n

theorem depth_succ (p : Fin 4 → I → I) (x : I) (n : ℕ) :
    depth p x (n + 1) = depth p x n + delta ((F p)^[n] x) :=
  Finset.sum_range_succ _ _

theorem balance_succ (p : Fin 4 → I → I) (x : I) (n : ℕ) :
    balance p x (n + 1) = balance p x n + eta ((F p)^[n] x) :=
  Finset.sum_range_succ _ _

theorem initial (p : Fin 4 → I → I) (ha : letter x = 0) :
    depth p x 1 = 1 ∧ balance p x 1 = 0 ∧ Live p x 1 := by
  have h : depth p x 1 = 1 := by simp [depth, delta, ha]
  refine ⟨h, by simp [balance, eta, ha], ?_⟩
  intro i hi
  have : i = 0 := by omega
  rw [this, h]
  decide

theorem depth_cut (p : Fin 4 → I → I) (x : I) {n : ℕ} (j : Fin n) :
    (∑ u ∈ Finset.Iic j, RowLaw.earlierStep (RowLaw.pref n (code p x) u)) =
      depth p x (j.val + 1) := by
  unfold depth
  refine Finset.sum_bij (fun u _ ↦ u.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_ (fun _ _ ↦ rfl)
  · intro u hu
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Iic.mp hu : u ≤ j))
  · intro i hi
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact ⟨⟨i, lt_of_le_of_lt h j.isLt⟩, Finset.mem_Iic.mpr h, rfl⟩

theorem balance_end (p : Fin 4 → I → I) (x : I) (n : ℕ) :
    (∑ u, RowLaw.laterStep (RowLaw.pref n (code p x) u)) = balance p x n := by
  unfold balance
  refine Finset.sum_bij (fun u _ ↦ u.val) (fun u _ ↦ Finset.mem_range.mpr u.isLt)
    (fun _ _ _ _ h ↦ Fin.ext h) ?_ (fun _ _ ↦ rfl)
  exact fun i hi ↦ ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩

theorem safe_iff (p : Fin 4 → I → I) (x : I) :
    Safe p x ↔ ∀ n, ¬ RowLaw.witness (RowLaw.pref n (code p x)) := by
  constructor
  · rintro h n ⟨⟨hn, ha⟩, hd, he⟩
    rw [balance_end] at he
    apply he.not_ge (h ha n hn ?_)
    intro i hi
    rw [← depth_cut p x (⟨i, hi⟩ : Fin n)]
    exact hd _
  · intro h ha n hn hd
    by_contra! he
    apply h n
    refine ⟨⟨hn, ha⟩, ?_, by rwa [balance_end]⟩
    intro j
    rw [depth_cut]
    exact hd j.val j.isLt

theorem ae_safe_iff (hf : Measurable (F p)) (P : RowLaw.Law 4)
    (hp : (P : Measure (RowLaw.W 4)) = lineMeasure.map (code p)) :
    (∀ᵐ x ∂lineMeasure, Safe p x) ↔
      ∀ n, ∀ w : RowLaw.Word 4 n, RowLaw.witness w → RowLaw.prob P w = 0 := by
  have cyl (n : ℕ) (w : RowLaw.Word 4 n) :
      RowLaw.prob P w = 0 ↔ ∀ᵐ x ∂lineMeasure, RowLaw.pref n (code p x) ≠ w := by
    unfold RowLaw.prob RowLaw.mass
    rw [measureReal_eq_zero_iff, hp,
      Measure.map_apply (measurable_code hf) (RowLaw.clopen_cyl w).2.measurableSet, ae_iff]
    simp only [ne_eq, not_not]
    rfl
  constructor
  · intro h n w hw
    apply (cyl n w).mpr
    filter_upwards [h] with x hx he
    exact (safe_iff p x).mp hx n (he.symm ▸ hw)
  · intro h
    have avoid (n : ℕ) (w : RowLaw.Word 4 n) :
        ∀ᵐ x ∂lineMeasure, RowLaw.witness w → RowLaw.pref n (code p x) ≠ w := by
      by_cases hw : RowLaw.witness w
      · exact ((cyl n w).mp (h n w hw)).mono fun _ hx _ ↦ hx
      · exact Filter.Eventually.of_forall fun _ hw' ↦ (hw hw').elim
    filter_upwards [ae_all_iff.mpr fun n ↦ ae_all_iff.mpr (avoid n)] with x hx
    exact (safe_iff p x).mpr fun n hw ↦ hx n _ hw rfl

end EntropyFormula1324.ScanBalance
