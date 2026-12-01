/-
Accepted and independently rebuilt from Ultramath `smx52mqyn`, member `m4`.
Production review base `2aa944bc412e387592af74a505c0c93eb3896598`;
reviewed source archive `SecondArm-packet.tar.gz`, item `SecondArm/Evaluation.lean`.

-/

module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedSixth.SecondArm.RootLast

/-!
# Exact evaluations of the two ordered same-arm diagrams

The forward and backward slots are finite-terminal permutations of the proved
residual-second slot.  Both root classes evaluate to
`(secondMoment π 0)^2 * (∑' x, tau π 0 x)^5` in `ℝ≥0∞`, with no moment-finiteness
assumption.  Root-on-chain uses the separately proved root-last residual evaluation.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal BigOperators
open PercLib.Percolation.Bond
open PercLib.Probability
open PercLib.CriticalLRP.TreeExpansion.FivePoint

namespace PercLib.CriticalLRP.SixPoint.MixedSixth

open PercLib.CriticalLRP.TreeExpansion
open PercLib.CriticalLRP.TreeExpansion.SixPoint
open PercLib.CriticalLRP.TreeExpansion.SevenPoint

variable {V : Type*}

/-- The forward slot is the residual-second slot with `b₂,s` exchanged and the two
bound centre sums reversed. -/
theorem secondArmForwardSlot_eq_residual_swap [Countable V] (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s : V) :
    secondArmForwardSlot π o b1 b2 b3 b4 t s =
      residualSecondSlot π o b1 s b3 b4 t b2 := by
  simp only [secondArmForwardSlot, residualSecondSlot,
    secondArmForwardProd_eq_residual_swap]
  apply tsum_congr
  intro v
  exact ENNReal.tsum_comm

/-- The backward slot is the residual-second slot with residual arguments
`(b₂,t,s)` instantiated by `(t,s,b₂)`. -/
theorem secondArmBackwardSlot_eq_residual_swap [Countable V] (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s : V) :
    secondArmBackwardSlot π o b1 b2 b3 b4 t s =
      residualSecondSlot π o b1 t b3 b4 s b2 := rfl

/-- Pattern-permuted root-joint evaluation of the forward ordered diagram. -/
theorem secondArmForwardSlot_tsum_fin6_reindex [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (o : V)
    (f : Fin 6 → Fin 6) (hf : Function.Bijective f) :
    (∑' L : Fin 6 → V, secondArmForwardSlot π o
      (L (f 0)) (L (f 1)) (L (f 2)) (L (f 3)) (L (f 4)) (L (f 5))) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  let g : Fin 6 → Fin 6 := fun i => f (![0, 5, 2, 3, 4, 1] i)
  have hg : Function.Bijective g := hf.comp (by decide)
  calc
    _ = ∑' L : Fin 6 → V, residualSecondSlot π o
        (L (g 0)) (L (g 1)) (L (g 2)) (L (g 3)) (L (g 4)) (L (g 5)) := by
      apply tsum_congr
      intro L
      simpa [g] using (secondArmForwardSlot_eq_residual_swap π o
        (L (f 0)) (L (f 1)) (L (f 2)) (L (f 3)) (L (f 4)) (L (f 5)))
    _ = _ := residualSecondSlot_tsum_fin6_reindex π hq o g hg

/-- Pattern-permuted root-chain evaluation of the forward ordered diagram. -/
theorem secondArmForwardSlot_tsum_root_chain_fin6_reindex
    [Countable V] [AddCommGroup V] (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V)
    (f : Fin 6 → Fin 6) (hf : Function.Bijective f) :
    (∑' L : Fin 6 → V, secondArmForwardSlot π (L (f 0)) (L (f 1)) r
      (L (f 2)) (L (f 3)) (L (f 4)) (L (f 5))) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  let g : Fin 6 → Fin 6 := fun i => f (![0, 1, 5, 2, 3, 4] i)
  have hg : Function.Bijective g := hf.comp (by decide)
  calc
    _ = ∑' L : Fin 6 → V, residualSecondSlot π
        (L (g 0)) (L (g 1)) (L (g 2)) (L (g 3)) (L (g 4)) (L (g 5)) r := by
      apply tsum_congr
      intro L
      simpa [g] using (secondArmForwardSlot_eq_residual_swap π
        (L (f 0)) (L (f 1)) r (L (f 2)) (L (f 3)) (L (f 4)) (L (f 5)))
    _ = _ := residualSecondSlot_tsum_root_last_fin6_reindex π hq r g hg

/-- Pattern-permuted root-joint evaluation of the backward ordered diagram. -/
theorem secondArmBackwardSlot_tsum_fin6_reindex [Countable V] [AddCommGroup V]
    (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (o : V)
    (f : Fin 6 → Fin 6) (hf : Function.Bijective f) :
    (∑' L : Fin 6 → V, secondArmBackwardSlot π o
      (L (f 0)) (L (f 1)) (L (f 2)) (L (f 3)) (L (f 4)) (L (f 5))) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  let g : Fin 6 → Fin 6 := fun i => f (![0, 4, 2, 3, 5, 1] i)
  have hg : Function.Bijective g := hf.comp (by decide)
  calc
    _ = ∑' L : Fin 6 → V, residualSecondSlot π o
        (L (g 0)) (L (g 1)) (L (g 2)) (L (g 3)) (L (g 4)) (L (g 5)) := by
      apply tsum_congr
      intro L
      simpa [g] using (secondArmBackwardSlot_eq_residual_swap π o
        (L (f 0)) (L (f 1)) (L (f 2)) (L (f 3)) (L (f 4)) (L (f 5)))
    _ = _ := residualSecondSlot_tsum_fin6_reindex π hq o g hg

/-- Pattern-permuted root-chain evaluation of the backward ordered diagram. -/
theorem secondArmBackwardSlot_tsum_root_chain_fin6_reindex
    [Countable V] [AddCommGroup V] (π : Sym2 V → unitInterval)
    (hq : ∀ x y g : V, π s(x + g, y + g) = π s(x, y)) (r : V)
    (f : Fin 6 → Fin 6) (hf : Function.Bijective f) :
    (∑' L : Fin 6 → V, secondArmBackwardSlot π (L (f 0)) (L (f 1)) r
      (L (f 2)) (L (f 3)) (L (f 4)) (L (f 5))) =
      (secondMoment π 0) ^ 2 * (∑' x, tau π 0 x) ^ 5 := by
  let g : Fin 6 → Fin 6 := fun i => f (![0, 1, 4, 2, 3, 5] i)
  have hg : Function.Bijective g := hf.comp (by decide)
  calc
    _ = ∑' L : Fin 6 → V, residualSecondSlot π
        (L (g 0)) (L (g 1)) (L (g 2)) (L (g 3)) (L (g 4)) (L (g 5)) r := by
      apply tsum_congr
      intro L
      simpa [g] using (secondArmBackwardSlot_eq_residual_swap π
        (L (f 0)) (L (f 1)) r (L (f 2)) (L (f 3)) (L (f 4)) (L (f 5)))
    _ = _ := residualSecondSlot_tsum_root_last_fin6_reindex π hq r g hg

set_option linter.hashCommand false in
#print axioms secondArmForwardSlot_tsum_fin6_reindex
set_option linter.hashCommand false in
#print axioms secondArmBackwardSlot_tsum_root_chain_fin6_reindex

end PercLib.CriticalLRP.SixPoint.MixedSixth
