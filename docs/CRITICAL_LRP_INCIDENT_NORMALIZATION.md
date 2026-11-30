# Incident-pair normalization for the canonical revealment budget

`DecisionTree/Revealment/IncidentWeight.lean` converts the incident-weight convention used by the
adaptive revealment budget into the vertex-indexed convention used by the long-range model.
The endpoint equivalence itself is in `IncidentWeight/Defs.lean`. The interface was recovered from
the `smx36qlwx` endpoint finding and independently rebuilt, rather than accepted from an unbuilt
member claim.

## Exact conversion

For `lft rgt : Sym2 V → V` satisfying `∀ e, s(lft e, rgt e) = e`,
`IncidentSum.weightAtE_eq_tsum_mk` proves
$$weightAtE(l,r,J,v) = \sum'_x ENNReal.ofReal(J(s(v,x))).$$
The intrinsic incident set is `{e | v ∈ e}`. The edge-pair equivalence uses `Sym2.Mem.other'`, so
every incident unordered pair has one vertex representation. In particular, a loop contributes
once, not twice. No endpoint enumeration, factor two, or loop correction appears in the general
identity.

The canonical `lftSym`/`rgtSym` maps satisfy the reconstruction hypothesis. The swapped maps give
the same answer, and any two reconstructing endpoint pairs give the same `weightAtE`. A further
dictionary identifies the existing `Sym2Model.IncidentBound` formulation with the new canonical
weight bound.

At the source model, `Model.kernel_self_eq_zero` proves `M.kernel s(v,v) = 0`. Thus
`weightAtE_kernel_eq_tsum_ne` removes the diagonal with the correct zero, rather than silently
changing the unit-ball normalization. This does not replace the radial kernel with the sup-norm
example.

## What this supplies to the KL layer

Under nonnegativity, per-vertex summability and a common real incident total
$\sum'_x J(s(v,x)) = A$, `weightAtE_lftSym_eq_ofReal` supplies the budget normalization
`weightAtE = ENNReal.ofReal A`. The source-model wrapper uses the model's own nonnegativity. The
budget and finite-replay KL wrappers preserve this conversion explicitly. The original
finite-replay wrappers retain `hJpos`, which cannot hold at the radial model's zero loop weight.
`AdaptivePlan/NonnegKL` supplies nonnegative-weight counterparts without this obstruction: zero-weight
edges have the same conditional law at both intensities. The general argument requires summability
at only one vertex, by translation invariance. A concrete one-dimensional witness proves that input
and a positive total.

`AdaptivePlan/KLRevLE.lean` contains the independently accepted lower-assumption budget layer.
The abstract template requires a uniform upper bound only on discovered vertices, uniform variants
require it at every vertex, and `_iSup` forms use the incident-weight supremum. Its KL corollaries
retain their original positive-edge and finite-depth premises.

## Still open

No numerical or finite bound $A$ is computed here for the normalized radial model. The real
summability and common-total inputs remain explicit. Nor is an untruncated KL comparison,
infinite-volume susceptibility estimate, or critical tail inferred from a fixed cap and finite
answer depth.
