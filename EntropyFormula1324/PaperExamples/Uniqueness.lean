import EntropyFormula1324.Attained.Realization

/-! # Uniqueness in the two variational problems

A normalized list is determined almost everywhere by its itinerary law.
This includes atomic itinerary laws. The auxiliary clocks and the scan
function are existential witnesses throughout.
-/

noncomputable section
open MeasureTheory Set
open scoped unitInterval
namespace EntropyFormula1324.PaperExamples
open RowLaw
open IntervalCoding GrowthReduction
open ProjectedEntropy (score)

section Recovery
open OrderedDecoder

variable {k : ℕ} [NeZero k] {p p' : Fin k → I → I} {l : I → Fin k}

/-- The ordered decoder reads the itinerary off all finite prefix intervals
simultaneously, outside the countable set of interval endpoints. -/
private theorem decode_itinerary (hp : Normalized p) (hl : Partition l) :
    decoder (law hp hl) =ᵐ[lineMeasure] itinerary p l := by
  let μ := (law hp hl : Measure (W k))
  have hm := measurable_itinerary hp hl
  have mono := itinerary_mono hp hl
  filter_upwards [ae_avoid_endpoints μ] with x hx
  apply decoder_eq_of_prefix μ
  intro n
  let v := pref n (itinerary p l x)
  obtain ⟨hlow,hhigh⟩ := hx n v
  refine ⟨lt_of_le_of_ne ?_ hlow.symm, lt_of_le_of_ne ?_ hhigh⟩
  · have hs : MeasurableSet {w : W k | toLex (pref n w) < toLex v} :=
      (continuous_pref n).measurable (isOpen_discrete {u : Word k n | toLex u < toLex v}).measurableSet
    change (lineMeasure.map (itinerary p l)).real {w | toLex (pref n w) < toLex v} ≤ _
    rw [map_measureReal_apply hm hs, ← line_cut x]
    exact measureReal_mono fun y hy ↦ le_of_not_gt fun h ↦
      (pref_lt_imp_lt hy).not_ge (mono h.le)
  · have hs : MeasurableSet {w : W k | toLex (pref n w) ≤ toLex v} :=
      (continuous_pref n).measurable (isOpen_discrete {u : Word k n | toLex u ≤ toLex v}).measurableSet
    change _ ≤ (lineMeasure.map (itinerary p l)).real {w | toLex (pref n w) ≤ toLex v}
    rw [map_measureReal_apply hm hs, ← line_cut x]
    exact measureReal_mono fun y hy ↦ le_of_not_gt fun h ↦
      (pref_lt_imp_lt h).not_ge (mono hy)

private theorem weights_recover (hp : Normalized p) (hl : Partition l) (j : Fin k) :
    weights (law hp hl) j =ᵐ[lineMeasure] p j := by
  have rev := ReverseEntropy.reverseProb_isReverse (stationary hp hl)
  filter_upwards [decode_itinerary hp hl, reverse_coord hp hl rev j] with x hx he
  apply Subtype.ext
  rw [weights_val, hx]
  exact he

/-- Equality in law for the itineraries is exactly equality of the lists
up to null sets. The partition uses the same endpoint convention on both sides. -/
theorem law_eq_iff (hp : Normalized p) (hp' : Normalized p') (hl : Partition l) :
    law hp hl = law hp' hl ↔ ∀ j, p j =ᵐ[lineMeasure] p' j := by
  constructor
  · intro h j
    have e := weights_recover hp hl j
    rw [h] at e
    exact e.symm.trans (weights_recover hp' hl j)
  · intro h
    have he : cumulative p = cumulative p' := by
      funext j y
      unfold cumulative
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (h j)] with x hx
      rw [hx]
    apply ProbabilityMeasure.toMeasure_injective
    change lineMeasure.map (itinerary p l) = lineMeasure.map (itinerary p' l)
    unfold itinerary T
    rw [he]

end Recovery


/-- A maximizing admissible stationary law. The score uses the first row. -/
def MaximizingLaw (P : domain) : Prop :=
  P ∈ matching ∧ ∀ R ∈ matching, score R 0 ≤ score P 0

/-- A maximizing pair of lists. Only the two lists are compared for uniqueness. -/
def MaximizingLists (p : Fin 4 → I → I) (q : Fin 2 → I → I) : Prop :=
  (∃ Y₁ Y₂ U, Feasible p q Y₁ Y₂ U) ∧
  ∀ p' q' Y₁ Y₂ U, Feasible p' q' Y₁ Y₂ U → 4 * E p' - 2 * E q' ≤ 4 * E p - 2 * E q

variable {P R : domain} {p p' : Fin 4 → I → I} {q q' : Fin 2 → I → I}

private structure Represents (P : domain) (p : Fin 4 → I → I) (q : Fin 2 → I → I) : Prop where
  four : HasLaw (A p) P.val
  binary : HasLaw (B q) (Q P 0)
  feasible : ∃ Y₁ Y₂ U, Feasible p q Y₁ Y₂ U
  matching : P ∈ RowLaw.matching

private theorem Represents.value (h : Represents P p q) : score P 0 = 4 * E p - 2 * E q := by
  obtain ⟨_,_,_,hf⟩ := h.feasible
  exact score_eq Attained.coding P hf.1 hf.2.1 h.four h.binary

private theorem from_lists {Y₁ Y₂ U : I × I → I} (h : Feasible p q Y₁ Y₂ U) :
    ∃ P, Represents P p q := by
  obtain ⟨hp,hq,h₁,hy₁,hy₂,h₃⟩ := h
  obtain ⟨hf,X,hX,fair,_⟩ := Attained.coding.four p hp
  have hg := (Attained.coding.binary q hq).1.measurable
  have pairs := (ruleOne_iff hf.measurable hX).mp h₁
  have scan := (Attained.scan p X hX hf).mp ⟨U,h₃⟩
  have mem : X ∈ domain := by
    refine ⟨fair.1, ?_, fun n w hw ↦ hw.elim (pairs n w) (scan n w)⟩
    simpa only [Set.mem_ofPred_eq, RowLaw.initialLetter, Nat.cast_ofNat] using fair.2
  let P : domain := ⟨X,mem⟩
  have left := Attained.clocks.read P 0 p q Y₁ hX hf hy₁ hg
  have right := Attained.clocks.read P 1 p q Y₂ hX hf hy₂ hg
  exact ⟨P,hX,left,⟨Y₁,Y₂,U,hp,hq,h₁,hy₁,hy₂,h₃⟩,(matching_iff P).mpr (left.unique right)⟩

private theorem from_law (hm : P ∈ matching) : ∃ p q, Represents P p q := by
  have fair : Fair P.val := by
    refine ⟨P.property.1, ?_⟩
    simpa only [Set.mem_ofPred_eq, RowLaw.initialLetter, Nat.cast_ofNat] using P.property.2.1
  obtain ⟨p,hp,hA⟩ := Attained.coding.realizeFour P.val fair
  have hf := (Attained.coding.four p hp).1
  have h₁ := (ruleOne_iff hf.measurable hA).mpr fun n w h ↦ P.property.2.2 n w (.inl h)
  obtain ⟨U,h₃⟩ := (Attained.scan p P.val hA hf).mpr fun n w h ↦ P.property.2.2 n w (.inr h)
  have fairQ : Fair (Q P 0) := by
    refine ⟨stationary_Q (toUniform P) 0, ?_⟩
    simpa only [Nat.cast_ofNat] using Attained.clocks.initial P 0
  obtain ⟨q,hq,hB,hr⟩ := Attained.coding.realizeBinary (Q P 0) fairQ
  have hr' : RankIdentities q (Q P 1) := (matching_iff P).mp hm ▸ hr
  obtain ⟨Y₁,hy₁⟩ := Attained.clocks.build P 0 p q hA hf hr
  obtain ⟨Y₂,hy₂⟩ := Attained.clocks.build P 1 p q hA hf hr'
  exact ⟨p,q,hA,hB,⟨Y₁,Y₂,U,hp,hq,h₁,hy₁,hy₂,h₃⟩,hm⟩

private theorem Represents.optimal (h : Represents P p q) :
    MaximizingLaw P ↔ MaximizingLists p q := by
  constructor
  · intro hP
    refine ⟨h.feasible, ?_⟩
    intro p' q' Y₁ Y₂ U hf
    obtain ⟨R,g⟩ := from_lists hf
    rw [← h.value, ← g.value]
    exact hP.2 R g.matching
  · intro hl
    refine ⟨h.matching, ?_⟩
    intro R hr
    obtain ⟨p',q',g⟩ := from_law hr
    obtain ⟨Y₁,Y₂,U,hf⟩ := g.feasible
    rw [h.value, g.value]
    exact hl.2 p' q' Y₁ Y₂ U hf

private theorem Represents.eq_iff (h : Represents P p q) (g : Represents R p' q') :
    P = R ↔ (∀ j, p j =ᵐ[lineMeasure] p' j) ∧ (∀ j, q j =ᵐ[lineMeasure] q' j) := by
  obtain ⟨_,_,_,hf⟩ := h.feasible
  obtain ⟨_,_,_,gf⟩ := g.feasible
  rw [← law_eq_iff hf.1 gf.1 letter_partition, ← law_eq_iff hf.2.1 gf.2.1 half_partition]
  have e : law hf.1 letter_partition = P.val :=
    ProbabilityMeasure.toMeasure_injective h.four
  have e' : law gf.1 letter_partition = R.val :=
    ProbabilityMeasure.toMeasure_injective g.four
  have l : law hf.2.1 half_partition = Q P 0 :=
    ProbabilityMeasure.toMeasure_injective h.binary
  have l' : law gf.2.1 half_partition = Q R 0 :=
    ProbabilityMeasure.toMeasure_injective g.binary
  rw [e, e', l, l']
  exact ⟨by rintro rfl; exact ⟨rfl,rfl⟩, fun eq ↦ Subtype.ext eq.1⟩

/-- The uniqueness question has the same answer in the stationary and
integral formulations. Both sides include existence of a maximizer. -/
theorem maximizer_unique_iff :
    (∃! P, MaximizingLaw P) ↔
    ∃ p q, MaximizingLists p q ∧ ∀ p' q', MaximizingLists p' q' →
      (∀ j, p' j =ᵐ[lineMeasure] p j) ∧ (∀ j, q' j =ᵐ[lineMeasure] q j) := by
  constructor
  · rintro ⟨P,hP,unique⟩
    obtain ⟨p,q,h⟩ := from_law hP.1
    refine ⟨p,q,h.optimal.mp hP,?_⟩
    intro p' q' ht
    obtain ⟨_,_,_,hf⟩ := ht.1
    obtain ⟨R,g⟩ := from_lists hf
    exact (g.eq_iff h).mp (unique R (g.optimal.mpr ht))
  · rintro ⟨p,q,ht,unique⟩
    obtain ⟨_,_,_,hf⟩ := ht.1
    obtain ⟨P,h⟩ := from_lists hf
    refine ⟨P,h.optimal.mpr ht,?_⟩
    intro R hr
    obtain ⟨p',q',g⟩ := from_law hr.1
    exact (g.eq_iff h).mpr (unique p' q' (g.optimal.mp hr))

end EntropyFormula1324.PaperExamples
