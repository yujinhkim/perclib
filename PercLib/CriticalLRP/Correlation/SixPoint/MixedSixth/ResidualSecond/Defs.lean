/-
Bounded second-residual-attachment case of Hutchcroft's Lemma I.4.16 at p = 6, k = 2.
All new definitions for this development are kept in this file.
-/
module

public import PercLib.CriticalLRP.Correlation.SixPoint.SevenPoint
public import PercLib.CriticalLRP.Correlation.SixPoint.TwoJointEval.Eval

/-!
Second-residual-attachment diagram

The first split is `j = 2` and the second `i = 7`. Splitting the residual
walk preserves two true joint groups and creates five singleton links.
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

/-- The two-joint/five-single diagram at first split `j = 2` and second split `i = 7`.
The centre `v` and the two successive landing points `c,c'` are explicit.  The two joint
terms are not factorized: each remains the probability of a genuine joint connection event. -/
noncomputable def residualSecondProd (π : Sym2 V → unitInterval) (o b1 b2 b3 b4 t s v c c' : V) :
    ℝ≥0∞ :=
  jointP π o b1 v * (jointP π b3 b4 v *
    (tau π b2 c * (tau π c v * (tau π t c' * (tau π c' c * tau π s c')))))

/-- Sum the spine centre and both landing points of `residualSecondProd`. -/
noncomputable def residualSecondSlot (π : Sym2 V → unitInterval)
    (o b1 b2 b3 b4 t s : V) : ℝ≥0∞ :=
  ∑' v, ∑' c, ∑' c', residualSecondProd π o b1 b2 b3 b4 t s v c c'

/-- The actual event used for this shape class.  The first attachment is on comb arm `2`
and the second on the residual arm `Q` (index `7`).  Only the two old comb centres `u,w`,
which no longer occur in the BK diagram, are unioned inside the measure; `v,c,c'` remain
available for the exact diagram summation. -/
def residualSecondEvent (T : Fin 7 → V) (v c c' : V) : Set (Config V) :=
  ⋃ u : V, ⋃ w : V, {ω : Config V |
    SevenShape (openGraph ω) 6 2 7 c c' u v w T}

/-- `Fin 9 → V` as an iterated product, used only to permute nine nonnegative sums. -/
def fin9Prod : (Fin 9 → V) ≃ V × V × V × V × V × V × V × V × V where
  toFun X := (X 0, X 1, X 2, X 3, X 4, X 5, X 6, X 7, X 8)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1,
    p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2]
  left_inv X := by funext i; fin_cases i <;> rfl
  right_inv p := by obtain ⟨a,b,c,d,e,f,g,h,i⟩ := p; rfl

/-- Terminal order to the peel order `v,b1,b3,b4,c,c',b2,t,s`. -/
def residualSecondPerm : Equiv.Perm (Fin 9) :=
  Equiv.ofBijective ![6, 0, 2, 3, 7, 8, 1, 4, 5] (by decide)

end PercLib.CriticalLRP.SixPoint.MixedSixth


namespace PercLib.CriticalLRP.SixPoint.MixedSixth

open PercLib.CriticalLRP.TreeExpansion.SixPoint
open PercLib.CriticalLRP.TreeExpansion.SevenPoint

variable {V : Type*}

/-- The same event with an arbitrary one of the fifteen terminal labellings. -/
def residualSecondEventK (k : Fin 15) (T : Fin 7 → V) (v c c' : V) : Set (Config V) :=
  ⋃ u : V, ⋃ w : V, {ω : Config V |
    SevenShape (openGraph ω) k 2 7 c c' u v w T}

/-- Terminal order to the root-on-residual-chain peel order
`c,v,c',b4,b3,b1,b0,t,s`. -/
def residualSecondChainPerm : Equiv.Perm (Fin 9) :=
  Equiv.ofBijective ![7, 6, 8, 3, 2, 1, 0, 4, 5] (by decide)

end PercLib.CriticalLRP.SixPoint.MixedSixth


namespace PercLib.CriticalLRP.SixPoint.MixedSixth

variable {V : Type*}

/-- The seven-terminal vector with root `0` and six free labels. -/
def rootVec [Zero V] (L : Fin 6 → V) : Fin 7 → V := ![0, L 0, L 1, L 2, L 3, L 4, L 5]

end PercLib.CriticalLRP.SixPoint.MixedSixth


namespace PercLib.CriticalLRP.SixPoint.MixedSixth

variable {V : Type*} [Zero V]

@[simp] theorem rootVec_zero (L : Fin 6 → V) : rootVec L 0 = 0 := rfl
@[simp] theorem rootVec_one (L : Fin 6 → V) : rootVec L 1 = L 0 := rfl
@[simp] theorem rootVec_two (L : Fin 6 → V) : rootVec L 2 = L 1 := rfl
@[simp] theorem rootVec_three (L : Fin 6 → V) : rootVec L 3 = L 2 := rfl
@[simp] theorem rootVec_four (L : Fin 6 → V) : rootVec L 4 = L 3 := rfl
@[simp] theorem rootVec_five (L : Fin 6 → V) : rootVec L 5 = L 4 := rfl
@[simp] theorem rootVec_six (L : Fin 6 → V) : rootVec L 6 = L 5 := rfl

end PercLib.CriticalLRP.SixPoint.MixedSixth
