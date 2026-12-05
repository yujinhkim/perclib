module

public import PercLib.CriticalLRP.Correlation.Gladkov.HigherGladkovInfinite.Main
public import PercLib.CriticalLRP.Analysis.GyrationMoments.Defs

/-!
# Ordered split terms for rooted four-point higher Gladkov

These are probability-level definitions used by the marginal I.5.7 analysis.
They are not replacements for `higherGladkovMajorant`; the proof module compares
the actual supremum with their sum.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace PercLib.CriticalLRP.I57CaseFour

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond
open PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS
open scoped ENNReal BigOperators

/-- The three split products obtained by inserting `x` into each nonempty subset
of `{a,b}`. The first joint probability is always the retained triple
`{o,a,b}`. -/
def rootedFourPointSplit {V : Type*} [DecidableEq V] (p : Sym2 V → unitInterval)
    (o a b x : V) (i : Fin 3) : ℝ≥0∞ :=
  match i with
  | 0 => law p (jointConn (↑({o, a, b} : Finset V) : Set V)) *
      (law p (conn a x) * law p (jointConn (↑({o, b, x} : Finset V) : Set V)))
  | 1 => law p (jointConn (↑({o, a, b} : Finset V) : Set V)) *
      (law p (conn b x) * law p (jointConn (↑({o, a, x} : Finset V) : Set V)))
  | 2 => law p (jointConn (↑({o, a, b} : Finset V) : Set V)) *
      (law p (jointConn (↑({a, b, x} : Finset V) : Set V)) * law p (conn o x))

/-- Sum over all three choices of missing non-root terminal and all three
nonempty subsets. There are nine ordered summands, as in the rooted higher
Gladkov majorant; no claim is made that the maximum has only three shapes. -/
def rootedFourPointNineBound {V : Type*} [DecidableEq V] (p : Sym2 V → unitInterval)
    (o y z x : V) : ℝ≥0∞ :=
  (∑ i : Fin 3, rootedFourPointSplit p o y z x i) +
    (∑ i : Fin 3, rootedFourPointSplit p o z x y i) +
    ∑ i : Fin 3, rootedFourPointSplit p o x y z i

/-- The residual three-vertex window factor attached to a split. -/
def rootedSpatialExternal (M : Orchestration.SourceModelData)
    (r : ℝ) (o a b _x : M.V) (i : Fin 3) : ℝ≥0∞ :=
  match i with
  | 0 => (law (M.cutProb r) (jointConn {o, a, b})) ^ (1 / 2 : ℝ) *
      M.cutTwoPointE r o b ^ (1 / 4 : ℝ)
  | 1 => (law (M.cutProb r) (jointConn {o, a, b})) ^ (1 / 2 : ℝ) *
      M.cutTwoPointE r o a ^ (1 / 4 : ℝ)
  | 2 => (law (M.cutProb r) (jointConn {o, a, b})) ^ (1 / 2 : ℝ) *
      M.cutTwoPointE r a b ^ (1 / 4 : ℝ)

/-- The three probability arms around the spatial point `x`. -/
def rootedSpatialInner (M : Orchestration.SourceModelData)
    (r : ℝ) (o a b x : M.V) (i : Fin 3) : ℝ≥0∞ :=
  match i with
  | 0 => M.cutTwoPointE r a x ^ (1 / 2 : ℝ) *
      M.cutTwoPointE r b x ^ (1 / 4 : ℝ) * M.cutTwoPointE r o x ^ (1 / 4 : ℝ)
  | 1 => M.cutTwoPointE r b x ^ (1 / 2 : ℝ) *
      M.cutTwoPointE r a x ^ (1 / 4 : ℝ) * M.cutTwoPointE r o x ^ (1 / 4 : ℝ)
  | 2 => M.cutTwoPointE r o x ^ (1 / 2 : ℝ) *
      M.cutTwoPointE r a x ^ (1 / 4 : ℝ) * M.cutTwoPointE r b x ^ (1 / 4 : ℝ)

end PercLib.CriticalLRP.I57CaseFour
