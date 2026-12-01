# Proposition I.5.30: ordered spatial-tree recurrence component

`Analysis/TreeRecurrence/Basic.lean` was independently reviewed from
`smx44ymlk/m7`. Its carrier is an actual `G.IsTree` on `Fin (k+1)`, with
`rootExtend x 0 = 0` and `orderedEdges G = {(i,j) | i < j, G.Adj i j}`.
The native `Sym2` edge bijection is proved, hence a tree has exactly `k`
ordered edges.

The module defines the real edge-kernel product and its spatial integral with
arbitrary spatial weights, `piLebesgue`, `conv`, the closed `unitBallIndicator`,
coordinate monomials and one-edge replacements. It proves:

- coordinate-monomial and product-total-degree homogeneity;
- `hasDerivAt_parametricIntegrand`, the exact finite product rule;
- `hasDerivAt_parametricIntegral`, differentiation under the integral from
  ordinary measurability, integrability and local-domination hypotheses;
- the coefficient calculation `qA(1)=A'(1)` for constant scaled functions;
- `spatial_recurrence_of_scaling`:
  $$(p+ck)I = c\sum_{e\in\mathrm{orderedEdges}(G)} I_e,$$
  from the distinct scale identity and `D 1 = c * R`.

The Brownian and long-range replacement choices can be taken as `c=2`,
`R=conv volume κ κ` and `c=α`,
`R=conv volume (conv volume κ unitBallIndicator) κ`, respectively. A nonzero
two-vertex Dirac example checks every premise of the general theorem and has
unmarked integral one; it is not a source-process model.

## Explicit remaining gaps

This does not prove transition-density self-similarity or the source `hscale`
identity, the stopped Brownian/Lévy derivative (I.5.43), or the source kernel's
regularity and integral domination. These remain separate hypotheses, exactly
as the source proof's percolation and superprocess inputs remain separate. The
line-graph corollary and scaling-limit theorem are not deduced. I.5.30 is
therefore PARTIAL, not FULL.
