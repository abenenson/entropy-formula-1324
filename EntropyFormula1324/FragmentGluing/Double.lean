import EntropyFormula1324.FragmentGluing.Deficit

/-! A single doubling, retaining the two cuts, their padding and the join
that delivers all the estimates at once. -/

noncomputable section
namespace EntropyFormula1324.FragmentGluing
open Fragments Trace

variable {n r : ℕ}

structure Doubled (σ : TraceMeasure 2) (h : 2 ≤ n+1) (μ : TraceMeasure (n+1)) (r : ℕ)
    (τ : TraceMeasure (n+n+1)) : Prop where
  construction : ∃ x y p q : TraceMeasure (n+1),
    OneCut h μ x (lastRow h) r ∧ OneCut h μ y (firstRow h) r ∧
    Padded h x p (lastRow h) (marginal y (firstRow h)) r μ.mass ∧
    Padded h y q (firstRow h) (marginal x (lastRow h)) r μ.mass ∧
    Joined h p q τ
  stage : Stage σ (by omega) τ
  mass : τ.mass ≤ 1 / (r:ℝ) + 5 * μ.mass
  shared : lengthIntegral τ (L (lastRow h)) ≤ 1 + (r:ℝ) * (3 * μ.mass)
  total : S τ ≤ 2 * S μ - 1 + (r:ℝ) * (3 * μ.mass)
  entropy : 2 * C h μ - 2 * psi τ.mass ≤ C (by omega) τ

variable {σ : TraceMeasure 2} {h : 2 ≤ n+1} {μ : TraceMeasure (n+1)}

theorem double (a : Stage σ h μ) (hr : 1 ≤ r)
    (lr : CloseAt σ 0 1 r) (rl : CloseAt σ 1 0 r) :
    ∃ τ, Doubled σ h μ r τ := by
  obtain ⟨x,cx⟩ : ∃ x, OneCut h μ x (lastRow h) r :=
    one_cut h μ a.valid a.first a.last true hr
  obtain ⟨y,cy⟩ : ∃ y, OneCut h μ y (firstRow h) r :=
    one_cut h μ a.valid a.first a.last false hr
  have ex := full_excess hr a.pos cy cx (uncut_excess hr a.left a.right lr)
  have ey := full_excess hr a.pos cx cy (uncut_excess hr a.right a.left rl)
  obtain ⟨p,hp⟩ := pad h x y _ _ cx.valid cy.short_mass cy.no_long ex
  obtain ⟨q,hq⟩ := pad h y x _ _ cy.valid cx.short_mass cx.no_long ey
  obtain ⟨τ,j⟩ := join h hp.valid hq.valid (by
    funext z
    rw [hp.shared, hq.shared, max_comm])
  have mx := hp.lower.trans_eq j.mass.1.symm
  have my := hq.lower.trans_eq j.mass.2.symm
  have lx := (cx.lengths (lastRow h)).trans a.last
  have ly := (cy.lengths (firstRow h)).trans a.first
  have outside (f : Bits → ℝ) (hf : f [] = 0) :
      τ.eval (fun t => f (row (firstRow (by omega)) t)) = x.eval (fun t => f (row (firstRow h) t)) ∧
      τ.eval (fun t => f (row (lastRow (by omega)) t)) = y.eval (fun t => f (row (lastRow h) t)) :=
    ⟨(j.outside f).1.trans (hp.empty _ (ends_ne h) f hf),
      (j.outside f).2.trans (hq.empty _ (ends_ne h).symm f hf)⟩
  refine ⟨τ, ⟨x,y,p,q,cx,cy,hp,hq,j⟩, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨le,re⟩ := outside (fun z => (z.length:ℝ)) (by simp)
    exact ⟨j.valid, cx.positive.trans_le mx,
      le.trans ((cx.lengths _).trans a.first), re.trans ((cy.lengths _).trans a.last),
      a.left.step cx mx (fun f hf => (outside f hf).1),
      a.right.step cy my (fun f hf => (outside f hf).2)⟩
  · linarith only [j.mass.1, hp.upper, cx.upper]
  · rw [(j.lengths _).1]
    exact hp.length.trans_eq (by rw [lx])
  · rw [j.total, hp.total, hq.total, cut_total cx, cut_total cy, lx, ly]
    linarith only [hq.length, ly]
  · rw [j.entropy]
    linarith only [cx.entropy, cy.entropy, hp.entropy, hq.entropy,
      psi_mono cx.positive mx, psi_mono cy.positive my]

theorem scale_cost {M R m : ℝ} (hM : 10 ≤ M) (hr : 0 < R) (hm : m ≤ 2 / (R*M)) :
    1/R + 5*m ≤ 2/R ∧ R * (3*m) ≤ 6/M := by
  have p : 0 < M := by linarith
  have hmr := (le_div_iff₀ (mul_pos hr p)).mp hm
  constructor
  · have le : 5*m ≤ 1/R := by
      apply (le_div_iff₀ hr).mpr
      apply le_of_mul_le_mul_right _ p
      linarith only [hmr, hM]
    linarith only [le, show 2/R = 1/R + 1/R by ring]
  apply (le_div_iff₀ p).mpr
  linarith only [hmr]

theorem Doubled.bounds {τ : TraceMeasure (n+n+1)} (d : Doubled σ h μ r τ)
    {M : ℝ} (hM : 10 ≤ M) (hr : M ≤ (r:ℝ)) (hm : μ.mass ≤ 2/((r:ℝ)*M)) :
    τ.mass ≤ 2/(r:ℝ) ∧ lengthIntegral τ (L (lastRow h)) ≤ 1 + 6/M ∧
    S τ ≤ 2 * S μ - 1 + 6/M ∧ 2 * C h μ - 2 * psi (2/M) ≤ C (by omega) τ := by
  have p : 0 < M := by linarith
  obtain ⟨mc,lc⟩ := scale_cost hM (p.trans_le hr) hm
  have mt := d.mass.trans mc
  have pm := psi_mono d.stage.pos (mt.trans (div_le_div_of_nonneg_left (by norm_num) p hr))
  exact ⟨mt, d.shared.trans (add_le_add_right lc _), d.total.trans (add_le_add_right lc _),
    by linarith only [pm, d.entropy]⟩

end EntropyFormula1324.FragmentGluing
