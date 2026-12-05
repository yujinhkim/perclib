/-
Integrated from `.ultramath/smx9u3mr3/m4/src/I528M4/Defs.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Imported from the reviewed smx9u3mr3 packet; remaining source inputs stay explicit.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528.Russo.Monomial
public import PercLib.CriticalLRP.RussoInf.SpatialExchange

/-! # Truncated ordered cluster weights for Lemmas I.5.28 and I.5.29 -/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open scoped BigOperators
open Finset

namespace PercLib.CriticalLRP.I528

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I527

attribute [local instance] Classical.propDecidable

/-- The ordered product of the spatially weighted sums of one cluster,
truncated to a common finite vertex set `A`.  Repetitions and signs are
retained: this is a product over ordered coordinates, not a sum over a
a pair-separation encoding or pairwise-distinct tuples. -/
noncomputable def clusterWeightTrunc {V : Type*} [Countable V] {n : ℕ}
    (q : Fin n → V → ℝ) (o : V) (A : Finset V) (ω : Config V) : ℝ :=
  ∏ i, sMomentTrunc (q i) o A ω

/-- The finite, generally signed-weight domination envelope for
`clusterWeightTrunc`. -/
noncomputable def clusterWeightBound {V : Type*} {n : ℕ} (q : Fin n → V → ℝ)
    (A : Finset V) : ℝ :=
  ∏ i, ∑ x ∈ A, |q i x|

/-- The part of a possibly infinite cluster inside a fixed finite spatial
truncation. -/
noncomputable def truncatedCluster {V : Type*} [Countable V] (o : V)
    (A : Finset V) (ω : Config V) : Finset V :=
  A.filter fun x => x ∈ cluster ω o

/-- One oriented restored-cluster contribution, evaluated in the configuration
with the candidate pivotal bond closed.  The two tests retain both the
attachment-point membership and the genuine exclusion of the far endpoint;
there is no pairwise-distinct-tuple or pair-separation replacement. -/
noncomputable def orientedRestoredIncrement {V : Type*} [Countable V]
    [AddCommGroup V] {d n : ℕ} (ell : (Fin d → ℝ) → V → ℝ)
    (P : Fin n → SourceMonomial d) (o : V) (A : Finset V) (x y : V)
    (ω : Config V) : ℝ :=
  if x ∈ cluster ω o then
    if y ∈ cluster ω o then 0 else
      restoredIncrement ell (truncatedCluster o A ω) (truncatedCluster y A ω) P x y
  else 0

/-- The signed spatial weight of a possibly infinite cluster.  On a finite
cluster this is an ordinary finite sum; all probabilistic uses below make the
almost-sure finite-cluster support explicit. -/
noncomputable def clusterSpatialReal {V : Type*} [Countable V]
    (q : V → ℝ) (o : V) (ω : Config V) : ℝ :=
  ∑' x : V, (cluster ω o).indicator q x

/-- The signed ordered-product weight of a possibly infinite cluster.
Coordinates are independent and repetitions are allowed.  A real `tsum`, not a
difference of totalized extended-real quantities, is used. -/
noncomputable def clusterProductReal {V : Type*} [Countable V] {n : ℕ}
    (q : Fin n → V → ℝ) (o : V) (ω : Config V) : ℝ :=
  ∑' x : Fin n → V, if (∀ i, x i ∈ cluster ω o) then ∏ i, q i (x i) else 0

/-- A rooted spatial factor times the ordered old-cluster factors, all on the
same cluster. -/
noncomputable def rootedClusterProductReal {V : Type*} [Countable V] {n : ℕ}
    (root : V → ℝ) (q : Fin n → V → ℝ) (o : V) (ω : Config V) : ℝ :=
  clusterSpatialReal root o ω * clusterProductReal q o ω

/-- The spatial truncation of `rootedClusterProductReal` used for dominated
window passages. -/
noncomputable def rootedClusterProductTrunc {V : Type*} [Countable V] {n : ℕ}
    (root : V → ℝ) (q : Fin n → V → ℝ) (o : V) (A : Finset V)
    (ω : Config V) : ℝ :=
  sMomentTrunc root o A ω * clusterWeightTrunc q o A ω

/-- Total degree assigned to the bridge (third) factors of a splitting.  This
is the scale forced by multilinearity in the unit-ball replacement. -/
def thirdDegree {d n : ℕ}
    {I : Finset (Fin n)} (S : (i : I) → Fin 3 → Multiset (Fin d → ℝ)) : ℕ :=
  ∑ i : I, (S i 2).card

/-- The source restored increment on the actual old and restored clusters.
Finite-cluster witnesses turn the unordered source clusters into the finite
sets used by the trinomial splitting.  Infinite clusters contribute zero; all
probabilistic uses must separately supply finite-cluster support. -/
noncomputable def restoredIncrementReal {V : Type*} [Countable V]
    [AddCommGroup V] {d n : ℕ} (ell : (Fin d → ℝ) → V → ℝ)
    (P : Fin n → SourceMonomial d) (o : V) (x y : V)
    (ω : Config V) : ℝ :=
  if x ∈ cluster ω o then
    if y ∈ cluster ω o then 0 else
      if hx : (cluster ω o).Finite then
        if hy : (cluster ω y).Finite then
          restoredIncrement ell hx.toFinset hy.toFinset P x y
        else 0
      else 0
  else 0

/-- The two oriented contributions on an unordered edge, evaluated in the
configuration with that edge closed. -/
noncomputable def closedRestoredIncrement {V : Type*} [Countable V]
    [AddCommGroup V] {d n : ℕ} (ell : (Fin d → ℝ) → V → ℝ)
    (P : Fin n → SourceMonomial d) (o : V) (A : Finset V) (e : Sym2 V)
    (ω : Config V) : ℝ :=
  Sym2.lift ⟨fun x y => if s(x, y) ∈ ω then 0 else
    orientedRestoredIncrement ell P o A x y ω +
      orientedRestoredIncrement ell P o A y x ω, by
    intro x y
    simp only [Sym2.eq_swap, add_comm]⟩ e

/-- The same unordered closed-edge increment on the actual clusters. -/
noncomputable def closedRestoredIncrementReal {V : Type*} [Countable V]
    [AddCommGroup V] {d n : ℕ} (ell : (Fin d → ℝ) → V → ℝ)
    (P : Fin n → SourceMonomial d) (o : V) (e : Sym2 V)
    (ω : Config V) : ℝ :=
  Sym2.lift ⟨fun x y => if s(x, y) ∈ ω then 0 else
    restoredIncrementReal ell P o x y ω + restoredIncrementReal ell P o y x ω, by
    intro x y
    simp only [Sym2.eq_swap, add_comm]⟩ e

/-- A source-supported truncated closed-edge increment: loops and edges
outside the loop-safe cutoff range vanish. -/
noncomputable def sourceClosedRestoredIncrement (M : Orchestration.SourceModelData)
    (r : ℝ) {d n : ℕ} (ell : (Fin d → ℝ) → M.V → ℝ)
    (P : Fin n → SourceMonomial d) (A : Finset M.V) (e : Sym2 M.V)
    (ω : Config M.V) : ℝ :=
  if Orchestration.inSupport M r e then closedRestoredIncrement ell P 0 A e ω else 0

/-- The source-supported untruncated closed-edge increment on the actual
clusters, retaining both orientations and both exclusion indicators. -/
noncomputable def sourceClosedRestoredIncrementReal (M : Orchestration.SourceModelData)
    (r : ℝ) {d n : ℕ} (ell : (Fin d → ℝ) → M.V → ℝ)
    (P : Fin n → SourceMonomial d) (e : Sym2 M.V)
    (ω : Config M.V) : ℝ :=
  if Orchestration.inSupport M r e then closedRestoredIncrementReal ell P 0 e ω else 0

end PercLib.CriticalLRP.I528
