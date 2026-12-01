/- Bounded mixed sixth-moment realization and evaluation for Lemma I.4.16. -/
module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.ResidualSecond.General

/-!
Bounded second-residual-attachment assembly

The actual split-shape probability is bounded by the exact peeled diagram,
with a fully collapsed non-vacuity witness.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal BigOperators
open PercLib.Percolation.Bond
open PercLib.CriticalLRP.TreeExpansion.FivePoint

namespace PercLib.CriticalLRP.SixPoint.MixedSixth

open PercLib.CriticalLRP.TreeExpansion.SixPoint
open PercLib.CriticalLRP.TreeExpansion.SevenPoint

variable {V : Type*}

/-- **Bounded mixed sixth-moment case.**  At the identity-labelled first split `j = 2`
and second split `i = 7`, the total mass of the actual seven-terminal event is at most
`(E|K|²)² (E|K|)^5`.  The sums retain all repeated positions and no moment finiteness is
assumed. -/
theorem residualSecondEvent_tsum_le [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (o : V) :
    (∑' b1, ∑' b2, ∑' b3, ∑' b4, ∑' t, ∑' s, ∑' v, ∑' c, ∑' c',
        law π (residualSecondEvent ![o,b1,b2,b3,b4,t,s] v c c')) ≤
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  calc
    _ ≤ ∑' b1, ∑' b2, ∑' b3, ∑' b4, ∑' t, ∑' s,
        residualSecondSlot π o b1 b2 b3 b4 t s := by
      simp only [residualSecondSlot]
      exact ENNReal.tsum_le_tsum fun b1 => ENNReal.tsum_le_tsum fun b2 =>
        ENNReal.tsum_le_tsum fun b3 => ENNReal.tsum_le_tsum fun b4 =>
          ENNReal.tsum_le_tsum fun t => ENNReal.tsum_le_tsum fun s =>
            ENNReal.tsum_le_tsum fun v => ENNReal.tsum_le_tsum fun c =>
              ENNReal.tsum_le_tsum fun c' =>
                residualSecondEvent_le_prod π o b1 b2 b3 b4 t s v c c'
    _ = _ := residualSecondSlot_tsum π hq o

/-- Non-vacuity at a fully collapsed tuple: the restricted shape can hold with every
physical vertex equal and every walk empty. -/
theorem residualSecondEvent_collapsed [Countable V] (a : V) :
    (∅ : Config V) ∈ residualSecondEvent (fun _ : Fin 7 => a) a a a := by
  refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨a, ?_⟩⟩
  refine ⟨.nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil, ?_, ?_, ?_⟩
  · simp
  · exact SimpleGraph.Walk.start_mem_support _
  · exact SimpleGraph.Walk.start_mem_support _

set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.cert_of_walks
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.residualSecondEvent_subset_cert
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.residualSecondEvent_le_prod
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.residualSecondSlot_peel
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.residualSecondSlot_tsum
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.residualSecondEvent_tsum_le
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.residualSecondEvent_collapsed
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.residualSecondEventK_le_prod
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.residualSecondSlot_tsum_root_chain
set_option linter.hashCommand false in
#print axioms PercLib.CriticalLRP.SixPoint.MixedSixth.residualSecondEventK_tsum_le

end PercLib.CriticalLRP.SixPoint.MixedSixth
