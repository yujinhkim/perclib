/-
Reviewed conditional normalized leading assembly from smx9ymoo4/m2.
Restored/mixed-cluster and common moment inputs remain explicit.
-/

/-
Scoped I.5.29 leading assembly, actual restored monomial splittings.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Source: supplied tom1.pdf, p.85; paper-tex.txt lines 2536--2617.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I529.Riemann.Source
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528.SourceAssembly.Assembly

/-! # Actual oriented restored contributions and two-cluster leading products -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Topology

namespace PercLib.CriticalLRP.I529

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I527
open PercLib.CriticalLRP.I528
open PercLib.CriticalLRP.Orchestration
open LongRangePercolation.LatticeBallRiemann

attribute [local instance] Classical.propDecidable

/-- A pair consisting of an index set and one ordered splitting of every
monomial with that index.  The finite family `splittingFinset` below restricts
to nonempty index sets and genuine factorizations. -/
abbrev SplittingIndex (d n : ℕ) :=
  Σ I : Finset (Fin n), (i : I) → Fin 3 → Multiset (Fin d → ℝ)

/-- All nonempty family splittings, without quotienting repeated directions or
losing ordered-colouring multiplicities. -/
noncomputable def splittingFinset {d n : ℕ} (P : Fin n → SourceMonomial d) :
    Finset (SplittingIndex d n) :=
  (Finset.univ.filter fun I : Finset (Fin n) => I.Nonempty).sigma
    (fun I => familySplittingSet P I)

/-- One oriented contribution of one family splitting on the actual finite old
and restored clusters.  Both attachment membership and exclusion of the far
endpoint are retained. -/
noncomputable def orientedRestoredSplitReal {V : Type*} [Countable V]
    [AddCommGroup V] {d n : ℕ} (ell : (Fin d → ℝ) → V → ℝ)
    (P : Fin n → SourceMonomial d) (o x y : V) (I : Finset (Fin n))
    (S : (i : I) → Fin 3 → Multiset (Fin d → ℝ)) (ω : Config V) : ℝ :=
  if x ∈ cluster ω o then
    if y ∈ cluster ω o then 0 else
      if hx : (cluster ω o).Finite then
        if hy : (cluster ω y).Finite then
          restoredSplitTerm ell hx.toFinset hy.toFinset P I S x y
        else 0
      else 0
  else 0

/-- Both orientations of one splitting on an unordered edge, evaluated in the
configuration with that edge closed. -/
noncomputable def closedRestoredSplitReal {V : Type*} [Countable V]
    [AddCommGroup V] {d n : ℕ} (ell : (Fin d → ℝ) → V → ℝ)
    (P : Fin n → SourceMonomial d) (o : V) (I : Finset (Fin n))
    (S : (i : I) → Fin 3 → Multiset (Fin d → ℝ)) (e : Sym2 V)
    (ω : Config V) : ℝ :=
  Sym2.lift ⟨fun x y => if s(x, y) ∈ ω then 0 else
    orientedRestoredSplitReal ell P o x y I S ω +
      orientedRestoredSplitReal ell P o y x I S ω, by
    intro x y
    simp only [Sym2.eq_swap, add_comm]⟩ e

/-- The genuine loop-safe cutoff support times the closed oriented splitting
increment. -/
noncomputable def sourceClosedRestoredSplitReal (M : SourceModelData)
    (r : ℝ) {n : ℕ} (P : Fin n → SourceMonomial M.d) (I : Finset (Fin n))
    (S : (i : I) → Fin 3 → Multiset (Fin M.d → ℝ)) (e : Sym2 M.V)
    (ω : Config M.V) : ℝ :=
  if Orchestration.inSupport M r e then
    closedRestoredSplitReal (fun u x => I59.latticeDot x u) P 0 I S e ω
  else 0

/-- The complete restored-flux contribution of one splitting, before the
literal source coefficient `β_c |J'|` is extracted. -/
noncomputable def restoredSplitFlux (M : SourceModelData) (r : ℝ) {n : ℕ}
    (P : Fin n → SourceMonomial M.d) (I : Finset (Fin n))
    (S : (i : I) → Fin 3 → Multiset (Fin M.d → ℝ)) : ℝ :=
  ∑' e : Sym2 M.V, ∫ ω, sourceClosedRestoredSplitReal M r P I S e ω ∂(M.cutLaw r)

/-- The attachment monomial on the old cluster. -/
noncomputable def oldAttachment (M : SourceModelData) {n : ℕ}
    (I : Finset (Fin n)) (S : (i : I) → Fin 3 → Multiset (Fin M.d → ℝ)) : M.V → ℝ :=
  fun x => ∏ i : I, multisetEval (fun u z => I59.latticeDot z u) (S i 0) x

/-- Expected old-cluster product: one rooted attachment sum and all monomials
whose indices lie outside `I`. -/
noncomputable def oldSplitMoment (M : SourceModelData) (r : ℝ) {n : ℕ}
    (P : Fin n → SourceMonomial M.d) (I : Finset (Fin n))
    (S : (i : I) → Fin 3 → Multiset (Fin M.d → ℝ)) : ℝ :=
  ∫ ω, rootedClusterProductReal (oldAttachment M I S)
    (fun j : Fin Iᶜ.card => (P (Iᶜ.orderEmbOfFin rfl j)).eval)
    (0 : M.V) ω ∂(M.cutLaw r)

/-- Expected translated restored-cluster product, with repetitions and signs
retained. -/
noncomputable def newSplitMoment (M : SourceModelData) (r : ℝ) {n : ℕ}
    (I : Finset (Fin n)) (S : (i : I) → Fin 3 → Multiset (Fin M.d → ℝ)) : ℝ :=
  ∫ ω, clusterProductReal
    (fun j : Fin I.card => multisetEval (fun u z => I59.latticeDot z u)
      (S (I.orderIsoOfFin rfl j) 1))
    (0 : M.V) ω ∂(M.cutLaw r)

/-- The absolute two-cluster factor needed even when the signed unit-ball
integral vanishes.  It includes the exact ordered-splitting multiplicity. -/
noncomputable def twoClusterFactor (M : SourceModelData) (r : ℝ) {n : ℕ}
    (P : Fin n → SourceMonomial M.d) (I : Finset (Fin n))
    (S : (i : I) → Fin 3 → Multiset (Fin M.d → ℝ)) : ℝ :=
  (familyMultiplicity P I S : ℝ) * oldSplitMoment M r P I S * newSplitMoment M r I S

/-- The actual source-norm unit-ball integral of the complete third-factor
product. -/
noncomputable def splittingUnitBallIntegral (M : SourceModelData) {n : ℕ}
    (I : Finset (Fin n)) (S : (i : I) → Fin 3 → Multiset (Fin M.d → ℝ)) : ℝ :=
  ∫ z in M.S.toLatticeBallRiemann.normBall 1,
    ∏ i : I, realMonomialEval (S i 2) z

/-- The complete signed third-factor lattice sum on the actual source ball. -/
noncomputable def sourceBridgeBallSum (M : SourceModelData) (r : ℝ) {n : ℕ}
    (I : Finset (Fin n)) (S : (i : I) → Fin 3 → Multiset (Fin M.d → ℝ)) : ℝ :=
  ∑ x ∈ M.S.toLatticeBallRiemann.ballFinset (by have hd := M.hd; omega) r,
    ∏ i : I, multisetEval (fun u z => I59.latticeDot z u) (S i 2) x

/-- The asserted two-cluster/unit-ball leading product `A_{I,S}`. -/
noncomputable def leadingSplitProduct (M : SourceModelData) (r : ℝ) {n : ℕ}
    (P : Fin n → SourceMonomial M.d) (I : Finset (Fin n))
    (S : (i : I) → Fin 3 → Multiset (Fin M.d → ℝ)) : ℝ :=
  twoClusterFactor M r P I S * splittingUnitBallIntegral M I S

/-- The genuine remaining percolation predecessor: complete restored flux
minus the translated, decoupled two-cluster lattice-ball product.  In
particular this contains all old/new/mixed-cluster, exclusion, orientation and
mass-transport errors, rather than an arbitrary scalar `R`. -/
noncomputable def restoredSplitResidual (M : SourceModelData) (r : ℝ) {n : ℕ}
    (P : Fin n → SourceMonomial M.d) (I : Finset (Fin n))
    (S : (i : I) → Fin 3 → Multiset (Fin M.d → ℝ)) : ℝ :=
  restoredSplitFlux M r P I S - sourceBridgeBallSum M r I S * twoClusterFactor M r P I S

/-- Indexed complete restored contribution `R_i`. -/
noncomputable def splittingContribution (M : SourceModelData) (r : ℝ) {n : ℕ}
    (P : Fin n → SourceMonomial M.d) (i : SplittingIndex M.d n) : ℝ :=
  restoredSplitFlux M r P i.1 i.2

/-- Indexed two-cluster/unit-ball leading product `A_i`. -/
noncomputable def splittingLeading (M : SourceModelData) (r : ℝ) {n : ℕ}
    (P : Fin n → SourceMonomial M.d) (i : SplittingIndex M.d n) : ℝ :=
  leadingSplitProduct M r P i.1 i.2

/-- Indexed third-factor degree. -/
def splittingThirdDegree {d n : ℕ} (i : SplittingIndex d n) : ℕ :=
  thirdDegree i.2

end PercLib.CriticalLRP.I529
