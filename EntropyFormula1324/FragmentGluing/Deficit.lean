import EntropyFormula1324.FragmentGluing.Padding

/-! At each scale the loss on an exterior is charged to its own lineage.
Only the deficit on the subtracted side contributes to a positive excess. -/

noncomputable section
namespace EntropyFormula1324.FragmentGluing
open Fragments Trace Finset

variable {D E r : ℕ} {σ : TraceMeasure 2} {μ ν ξ : TraceMeasure D} {τ : TraceMeasure E}
  {k l : Fin 2} {i j : Fin D} {o : Fin E} {h : 2 ≤ D}

def Deficit (σ : TraceMeasure 2) (k : Fin 2) (μ : TraceMeasure D) (i : Fin D) : Prop :=
  ∀ s, 1 ≤ s →
    (∀ a, occurrences μ i s a ≤ occurrences σ k s a) ∧
    ∑ a ∈ binary s, (occurrences σ k s a - occurrences μ i s a) ≤
      ((s-1 : ℕ) : ℝ) * (μ.mass - σ.mass)

def CloseAt (μ : TraceMeasure D) (i j : Fin D) (r : ℕ) : Prop :=
  excess r (occurrences μ i r) (occurrences μ j r) ≤ ((r-1 : ℕ) : ℝ) * μ.mass

theorem initial_deficit (σ : TraceMeasure 2) (k : Fin 2) : Deficit σ k σ k := by
  intro s _
  simp

theorem Deficit.step (d : Deficit σ k μ i) (c : OneCut h μ ν j r)
    (mass : ν.mass ≤ τ.mass)
    (same : ∀ f : Bits → ℝ, f [] = 0 →
      τ.eval (fun t => f (row o t)) = ν.eval (fun t => f (row i t))) :
    Deficit σ k τ o := by
  intro s hs
  have eq (a) : occurrences τ o s a = occurrences ν i s a :=
    same (windows s (point a)) rfl
  obtain ⟨d₁,d₂⟩ := d s hs
  obtain ⟨c₁,c₂⟩ := c.counts i s hs
  refine ⟨fun a => by rw [eq]; exact (c₁ a).trans (d₁ a), ?_⟩
  simp only [eq, sum_sub_distrib] at *
  have le := mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg (α := ℝ) (s-1))
  linarith only [d₂,c₂,le]

theorem uncut_excess (hr : 1 ≤ r) (d : Deficit σ k μ i) (e : Deficit σ l μ j)
    (b : CloseAt σ k l r) : CloseAt μ i j r := by
  obtain ⟨di,_⟩ := d r hr
  obtain ⟨ej,loss⟩ := e r hr
  unfold CloseAt excess at b ⊢
  calc
    _ ≤ ∑ a ∈ binary r, (max (occurrences σ k r a - occurrences σ l r a) 0 +
          (occurrences σ l r a - occurrences μ j r a)) := by
        apply sum_le_sum
        intro a _
        apply max_le
        · linarith only [di a, le_max_left (occurrences σ k r a - occurrences σ l r a) (0:ℝ)]
        exact add_nonneg (le_max_right _ _) (sub_nonneg.mpr (ej a))
    _ ≤ _ := by rw [sum_add_distrib]; linarith only [b, loss]

theorem full_excess (hr : 1 ≤ r) (hm : 0 < μ.mass)
    (a : OneCut h μ ν i r) (b : OneCut h μ ξ j r) (e : CloseAt μ i j r) :
    excess r (marginal ν i) (marginal ξ j) ≤ μ.mass := by
  have pr : (0:ℝ) < r := by exact_mod_cast hr
  unfold CloseAt at e
  unfold excess at e ⊢
  apply le_of_mul_le_mul_right _ pr
  rw [sum_mul]
  refine le_trans (b := ∑ z ∈ binary r, max (occurrences μ i r z - occurrences μ j r z) 0)
    (sum_le_sum ?_) (e.trans ?_)
  · intro z hz
    have len := (mem_binary z r).mp hz
    have ha := a.full_words z
    have hb := b.full_words z
    rw [ite_eq_left len] at ha hb
    rw [ha, hb, ← sub_div]
    apply (le_div_iff₀ pr).mp
    exact max_le (div_le_div_of_nonneg_right (le_max_left _ _) pr.le)
      (div_nonneg (le_max_right _ _) pr.le)
  rw [mul_comm μ.mass]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hm.le

structure Stage (σ : TraceMeasure 2) (h : 2 ≤ D) (μ : TraceMeasure D) : Prop where
  valid : Valid μ
  pos : 0 < μ.mass
  first : lengthIntegral μ (firstRow h) = 1
  last : lengthIntegral μ (lastRow h) = 1
  left : Deficit σ 0 μ (firstRow h)
  right : Deficit σ 1 μ (lastRow h)

theorem cut_total (a : OneCut h μ ν i r) : S ν = S μ :=
  sum_congr rfl fun k _ => a.lengths k

theorem ends_ne (h : 2 ≤ D) : firstRow h ≠ lastRow h := by
  unfold firstRow lastRow
  intro e
  have := congrArg Fin.val e
  dsimp at this
  omega

end EntropyFormula1324.FragmentGluing
