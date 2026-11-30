# Nonnegative edge weights in the adaptive KL and cluster-replay bounds

`DecisionTree/AdaptivePlan/NonnegKL.lean` removes a premise that the earlier finite replay theorem
could not satisfy at the source model. New encoding and lattice equivalences are in
`AdaptivePlan/NonnegKL/Defs.lean`.

## Zero-weight edges are not exceptional in the probability law

The earlier `AdaptivePlan/KLRev` versions required `∀ e, 0 < J e`. That is false for the source's
radial kernel on loop pairs. The new `*_of_nonneg` versions require only `0 ≤ J e` and prove that
this suffices throughout the finite answer-stream argument.

At a queried edge `e` with `J e = 0`, the open probability is zero at both intensities: the edge
is almost surely closed under both laws. The conditional answer laws agree, the relevant
zero-mass/support cases coincide, and the one-edge divergence contribution is zero. These are
proved directly, rather than treating the degenerate case as a limit or an approximation.

`klStream_eq_chain_of_nonneg` therefore gives the finite adaptive chain
$D(P_{\beta_1}\Vert P_{\beta_2})$ in the source orientation, and `klStream_le_budget_of_nonneg`
preserves its quadratic estimate in `β₂ − β₁`. The revealment and finite cap-`n` cluster-replay
bounds are carried through the same canonical interfaces. No untruncated KL comparison follows
from these fixed-depth statements.

## Radial-model input, reduced to one vertex

`SourceModelData.kernel_clusterTail` applies the new bound to the actual radial kernel, with zero
loops included. It takes real summability and a common incident-total input. Translation invariance
reduces that family to summability at the origin and the explicit coefficient
$\sum'_x M.kernel(s(0,x))$, as stated in `kernel_clusterTail_of_base`.

`Orchestration/SourceModelRowSum` now proves this summability for every source model. It combines
the derivative's logarithmic-error bound, the defining kernel integral, a positive lower bound for
nonzero lattice radii, and summability of the lattice power. Its `kernel_clusterTail_nonneg` gives the
finite replay bound with no added summability or loop-positivity premise. This still leaves the
infinite answer-stream comparison and finite subcritical mean as separate steps.

## Concrete non-vacuity witness

The one-dimensional production witness `sourceModelWitness 1 le_rfl 1 zero_lt_one` is evaluated as
a sum proportional to $|n|^{-2}$ in the integer-coordinate model. The coordinate series is proved
summable, translation invariance is checked directly, and a nearest-neighbour term shows that the
incident total is strictly positive. Consequently `SourceWitness.W_kernel_clusterTail` has no other
premise beyond the theorem's explicit intensities, cap, root and depth. It is a genuine nonnegative
radial-kernel application, not an artificial positive-loop kernel.

It is still a finite-depth, capped cluster estimate. No general-dimension summability assertion,
infinite-volume susceptibility bound, untruncated comparison, or critical-tail theorem is claimed.
The dimension-one case is a non-vacuity example; at $lpha=1$ it does not satisfy the
high-effective-dimensional hypothesis $d > \min\{6,3lpha\}$. It is not used as a substitute
for a theorem in that regime.
