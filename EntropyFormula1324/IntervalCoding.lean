import EntropyFormula1324.IntervalCoding.Recovery

/-!
# Interval coding of stationary words

For normalized interval weights, `law` is the distribution of the itinerary
starting at time zero. The reverse probabilities of this law recover the
weights almost everywhere, giving `rate_law`.

Conversely, `weights P` evaluates reverse probabilities at the ordered
decoder. The coupling in `joint_recovery` uses one tie coordinate for both
ranks, including when the law has atoms. The theorems below specialize these
results to the two endpoint conventions in the statement.
-/

noncomputable section
open MeasureTheory
open scoped unitInterval
namespace EntropyFormula1324.IntervalCoding
open RowLaw ProjectedEntropy

theorem itinerary_zero {k : ℕ} (p : Fin k → I → I) (l : I → Fin k) (x : I) :
    itinerary p l x 0 = l x := rfl

/-- For four normalized weights, `F p` is measurable and preserves Lebesgue measure,
and the measurable quarter itinerary intertwines it with the shift. The itinerary
law is stationary with each initial letter of mass 1/4 and entropy rate `E p`. -/
theorem F_forward {p : Fin 4 → I → I} (hp : Normalized p) :
    Measurable (F p) ∧ lineMeasure.map (F p) = lineMeasure ∧
    Measurable (itinerary p letter) ∧
    (∀ x, shift 1 (itinerary p letter x) = itinerary p letter (F p x)) ∧
    Stationary (law hp letter_partition) ∧ Balanced (law hp letter_partition) ∧
    rate (law hp letter_partition) = E p :=
  ⟨measurable_T hp letter_partition, map_T hp letter_partition,
    measurable_itinerary hp letter_partition, itinerary_shift p letter,
    stationary hp letter_partition, balanced hp letter_partition, rate_law hp letter_partition⟩

/-- For two normalized weights, `G p` is measurable and preserves Lebesgue measure,
and the measurable half-interval itinerary intertwines it with the shift. The itinerary
law is stationary with each initial sign of mass 1/2 and entropy rate `E p`. -/
theorem G_forward {p : Fin 2 → I → I} (hp : Normalized p) :
    Measurable (G p) ∧ lineMeasure.map (G p) = lineMeasure ∧
    Measurable (itinerary p halfLabel) ∧
    (∀ x, shift 1 (itinerary p halfLabel x) = itinerary p halfLabel (G p x)) ∧
    Stationary (law hp half_partition) ∧ Balanced (law hp half_partition) ∧
    rate (law hp half_partition) = E p :=
  ⟨measurable_T hp half_partition, map_T hp half_partition,
    measurable_itinerary hp half_partition, itinerary_shift p halfLabel,
    stationary hp half_partition, balanced hp half_partition, rate_law hp half_partition⟩

/-- For a stationary four-letter law P with initial masses 1/4, `weights P` is
normalized, its integrated entropy equals the rate of P, and the quarter itinerary
has law P under Lebesgue measure. For almost every word and uniform tie coordinate,
the rank recovers the first letter and the whole itinerary, and F takes it to the
shifted word's rank with the same tie coordinate. -/
theorem F_converse {P : Law 4} (hP : Stationary P) (hb : Balanced P) :
    Normalized (weights P) ∧ rate P = E (weights P) ∧
    lineMeasure.map (itinerary (weights P) letter) = (P : Measure (W 4)) ∧
    ∀ᵐ z ∂(P : Measure (W 4)).prod lineMeasure,
      letter (OrderedDecoder.rank P z) = z.1 0 ∧
      F (weights P) (OrderedDecoder.rank P z) = OrderedDecoder.rank P (shift 1 z.1, z.2) ∧
      itinerary (weights P) letter (OrderedDecoder.rank P z) = z.1 :=
  ⟨weights_normalized hP hb, rate_weights hP, map_itinerary hP hb letter_partition,
    joint_recovery hP hb letter_partition⟩

/-- For a stationary binary law P with initial masses 1/2, `weights P` is normalized,
its integrated entropy equals the rate of P, and the half-interval itinerary has law
P under Lebesgue measure. For almost every word and uniform tie coordinate, the rank
recovers the first sign and the whole itinerary, and G takes it to the shifted word's
rank with the same tie coordinate. -/
theorem G_converse {P : Law 2} (hP : Stationary P) (hb : Balanced P) :
    Normalized (weights P) ∧ rate P = E (weights P) ∧
    lineMeasure.map (itinerary (weights P) halfLabel) = (P : Measure (W 2)) ∧
    ∀ᵐ z ∂(P : Measure (W 2)).prod lineMeasure,
      halfLabel (OrderedDecoder.rank P z) = z.1 0 ∧
      G (weights P) (OrderedDecoder.rank P z) = OrderedDecoder.rank P (shift 1 z.1, z.2) ∧
      itinerary (weights P) halfLabel (OrderedDecoder.rank P z) = z.1 :=
  ⟨weights_normalized hP hb, rate_weights hP, map_itinerary hP hb half_partition,
    joint_recovery hP hb half_partition⟩

end EntropyFormula1324.IntervalCoding
