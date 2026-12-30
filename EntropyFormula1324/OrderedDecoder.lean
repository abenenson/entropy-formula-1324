import EntropyFormula1324.OrderedDecoder.Uniform

/-! # Decoding the ordered rank

Each coordinate uses just one finite family of interval tests. Only the
countably many endpoints can interfere with simultaneous recovery.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped unitInterval Classical
namespace EntropyFormula1324.OrderedDecoder
open RowLaw

variable {k n : ℕ} (μ : Measure (W k))

def active (n : ℕ) (x : I) (p : Word k n) : Bool :=
  if (x : ℝ) ∈ Ioo (lower μ p) (upper μ p) then true else false

theorem measurable_active (n : ℕ) : Measurable (active μ n) := by
  apply measurable_pi_iff.mpr
  intro p
  exact Measurable.ite (measurable_subtype_coe measurableSet_Ioo)
    measurable_const measurable_const

theorem active_iff (x : I) (p : Word k n) :
    active μ n x p = true ↔ (x : ℝ) ∈ Ioo (lower μ p) (upper μ p) := by
  simp [active]

theorem ae_ne_real (a : ℝ) : ∀ᵐ x : I ∂lineMeasure, (x : ℝ) ≠ a := by
  have hs : {x : I | (x : ℝ) = a}.Subsingleton :=
    fun _ hx _ hy ↦ Subtype.ext (Eq.trans hx (Eq.symm hy))
  exact hs.countable.ae_notMem (volume : Measure I)

theorem ae_avoid_endpoints : ∀ᵐ x : I ∂lineMeasure, ∀ m, ∀ p : Word k m,
    (x : ℝ) ≠ lower μ p ∧ (x : ℝ) ≠ upper μ p :=
  ae_all_iff.mpr fun _ ↦ ae_all_iff.mpr fun p ↦
    (ae_ne_real (lower μ p)).and (ae_ne_real (upper μ p))

variable [NeZero k]

/-- On an empty family the last letter defaults to zero. -/
def lastLetter (n : ℕ) (f : Word k (n + 1) → Bool) : Fin k :=
  if h : ∃ p, f p = true then h.choose (Fin.last n) else 0

def decoder (x : I) : W k := fun i ↦ lastLetter i (active μ (i + 1) x)

theorem measurable_decoder : Measurable (decoder μ) :=
  measurable_pi_iff.mpr fun i ↦
    (measurable_of_finite (lastLetter i)).comp (measurable_active μ (i + 1))

variable [IsProbabilityMeasure μ]

theorem decoder_eq_of_prefix {x : I} {w : W k}
    (h : ∀ m, (x : ℝ) ∈ Ioo (lower μ (pref m w)) (upper μ (pref m w))) :
    decoder μ x = w := by
  funext i
  let p := pref (i + 1) w
  have hp : (x : ℝ) ∈ Ioo (lower μ p) (upper μ p) := h (i + 1)
  have he : ∃ q, active μ (i + 1) x q = true :=
    ⟨p, (active_iff μ x p).mpr hp⟩
  have hq := (active_iff μ x he.choose).mp he.choose_spec
  have eq : he.choose = p := by
    rcases lt_trichotomy (toLex he.choose) (toLex p) with hl | hl | hl
    · exact False.elim ((not_lt_of_ge (upper_le_lower μ hl)) (hp.1.trans hq.2))
    · exact toLex.injective hl
    · exact False.elim ((not_lt_of_ge (upper_le_lower μ hl)) (hq.1.trans hp.2))
  unfold decoder lastLetter
  rw [dite_eq_left he, eq]
  rfl

theorem decoder_rank : ∀ᵐ z ∂μ.prod lineMeasure, decoder μ (rank μ z) = z.1 := by
  have ha := ae_avoid_endpoints μ
  rw [← map_rank μ] at ha
  filter_upwards [ae_of_ae_map (measurable_rank μ).aemeasurable ha] with z hz
  apply decoder_eq_of_prefix μ
  intro m
  have hb := rank_mem_prefix μ m z
  have hn := hz m (pref m z.1)
  exact ⟨lt_of_le_of_ne hb.1 hn.1.symm, lt_of_le_of_ne hb.2 hn.2⟩

theorem map_decoder : lineMeasure.map (decoder μ) = μ := by
  rw [← map_rank μ, Measure.map_map (measurable_decoder μ) (measurable_rank μ)]
  have he : decoder μ ∘ rank μ =ᵐ[μ.prod lineMeasure] Prod.fst := decoder_rank μ
  rw [Measure.map_congr he]
  unfold lineMeasure
  rw [Measure.map_fst_prod, measure_univ, one_smul]

theorem joint_law :
    (μ.prod lineMeasure).map (fun z ↦ (z.1, rank μ z)) =
      lineMeasure.map (fun x ↦ (decoder μ x, x)) := by
  have hm : Measurable (fun x ↦ (decoder μ x, x)) :=
    (measurable_decoder μ).prodMk measurable_id
  conv_rhs => rw [← map_rank μ, Measure.map_map hm (measurable_rank μ)]
  apply Measure.map_congr
  filter_upwards [decoder_rank μ] with z hz
  exact Prod.ext hz.symm rfl

/-- Every point strictly inside the singleton interval decodes to its word. -/
theorem decoder_interior (w : W k) (x : I)
    (hx : (x : ℝ) ∈ Ioo (left μ w) (left μ w + atom μ w)) : decoder μ x = w := by
  apply decoder_eq_of_prefix μ
  intro m
  have hl := (rank_mem_prefix μ m (w, 0)).1
  have hu := (rank_mem_prefix μ m (w, 1)).2
  rw [rank_val, show ((0 : I) : ℝ) = 0 from rfl, zero_mul, add_zero] at hl
  rw [rank_val, show ((1 : I) : ℝ) = 1 from rfl, one_mul] at hu
  exact ⟨lt_of_le_of_lt hl hx.1, lt_of_lt_of_le hx.2 hu⟩

/-- The full fibre agrees a.e. with the closed interval of length `atom μ w`,
including the degenerate case. -/
theorem atom_interval (w : W k) : ∀ᵐ x ∂lineMeasure,
    decoder μ x = w ↔ (x : ℝ) ∈ Icc (left μ w) (left μ w + atom μ w) := by
  have hb : ∀ᵐ x ∂lineMeasure, decoder μ x = w →
      (x : ℝ) ∈ Icc (left μ w) (left μ w + atom μ w) := by
    rw [← map_rank μ]
    apply (ae_map_iff (measurable_rank μ).aemeasurable
      ((measurableSet_eq_fun (measurable_decoder μ) (measurable_const (a := w))).imp
        (measurable_subtype_coe measurableSet_Icc))).mpr
    filter_upwards [decoder_rank μ] with z hz
    intro he
    have hw : z.1 = w := hz.symm.trans he
    rw [← hw]
    exact rank_bounds μ z.1 z.2
  filter_upwards [hb, ae_ne_real (left μ w), ae_ne_real (left μ w + atom μ w)]
    with x h hl hu
  exact ⟨h, fun hx ↦ decoder_interior μ w x
    ⟨lt_of_le_of_ne hx.1 hl.symm, lt_of_le_of_ne hx.2 hu⟩⟩

end EntropyFormula1324.OrderedDecoder
