/-
New work in Ultramath `smxa3x7g7`, member `m7`.
Production source is read-only.  Source: Hutchcroft, proof of Proposition
I.5.2, displays (I.5.13)--(I.5.14), `paper-tex.txt` lines 2028--2043.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I52Uniform.Directional

/-! # Angled slabs for the static I.5.2 directional comparison

The printed one-sided condition in the source is corrected here to the absolute
angled slab.  The absolute condition is necessary both for the volume bound and
for the lower bound on the squared directional weight off the slab.
-/

set_option autoImplicit false
set_option linter.style.longLine false

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I514

open PercLib.CriticalLRP Orchestration M2

attribute [local instance] Classical.propDecidable

/-- Points in the source-norm annulus `[s,R]` whose Euclidean directional
coordinate has absolute value at most `ε * R`. -/
def angledSlab (M : SourceModelData) (s R ε : ℝ) (u : Fin M.d → ℝ) : Set M.V :=
  {x | s ≤ M.S.ρ (toVec x) ∧ M.S.ρ (toVec x) ≤ R ∧
    |dot (toVec x) u| ≤ ε * R}

/-- Expected cluster mass in the angled slab, written through the actual
normalized cutoff two-point function. -/
noncomputable def angledSlabMass (M : SourceModelData) (r s R ε : ℝ)
    (u : Fin M.d → ℝ) : ℝ≥0∞ :=
  ∑' x : M.V, if x ∈ angledSlab M s R ε u then cutTwoPointE M r x else 0

/-- The source-norm annulus used by the static comparison. -/
def sourceAnnulus (M : SourceModelData) (s R : ℝ) : Set M.V :=
  {x | s ≤ M.S.ρ (toVec x) ∧ M.S.ρ (toVec x) ≤ R}

/-- The part of the source annulus on which the directional coordinate is
strictly larger than `ε * R` in absolute value. -/
def offAngledSlab (M : SourceModelData) (s R ε : ℝ) (u : Fin M.d → ℝ) : Set M.V :=
  {x | s ≤ M.S.ρ (toVec x) ∧ M.S.ρ (toVec x) ≤ R ∧ ε * R < |dot (toVec x) u|}

/-- Expected cluster mass in the full source annulus. -/
noncomputable def annulusMass (M : SourceModelData) (r s R : ℝ) : ℝ≥0∞ :=
  ∑' x : M.V, if x ∈ sourceAnnulus M s R then cutTwoPointE M r x else 0

/-- Expected cluster mass outside the angled slab but inside its annulus. -/
noncomputable def offAngledSlabMass (M : SourceModelData) (r s R ε : ℝ)
    (u : Fin M.d → ℝ) : ℝ≥0∞ :=
  ∑' x : M.V, if x ∈ offAngledSlab M s R ε u then cutTwoPointE M r x else 0

/-- Delete one integer coordinate, setting it to zero. -/
def dropCoordinate {d : ℕ} (j : Fin d) (x : Fin d → ℤ) : Fin d → ℤ :=
  Function.update x j 0

/-- A box of integer vectors with the distinguished coordinate set to zero. -/
def coordinateBox {d : ℕ} (j : Fin d) (N : ℤ) : Set (Fin d → ℤ) :=
  Set.pi Set.univ (fun i => if i = j then {0} else Set.Icc (-N) N)

/-- The fiber of an angled slab above a deleted-coordinate vector. -/
def slabFiber (M : SourceModelData) (s R ε : ℝ) (u : Fin M.d → ℝ)
    (j : Fin M.d) (y : Fin M.d → ℤ) : Set M.V :=
  {x | x ∈ angledSlab M s R ε u ∧ dropCoordinate j x = y}

/-- Integer interval used to bound a one-coordinate slab fiber. -/
def realIntegerInterval (a b : ℝ) : Set ℤ :=
  {z | a ≤ (z : ℝ) ∧ (z : ℝ) ≤ b}

end PercLib.CriticalLRP.I514
