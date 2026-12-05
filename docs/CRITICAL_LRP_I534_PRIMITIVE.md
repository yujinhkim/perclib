# Primitive tree and Riesz-decay infrastructure for I.5.34

`LevyAnalysis/I534/Primitive/{Defs,Basic,Final,Audit}.lean` integrates the
*proved contents* of `.ultramath/smx6qbmks/m4`. The packet's introductory
comments described additional results that it did not prove; those comments
have been corrected in the integrated modules, and none of those results is
included here.

## What is proved

- `RTree` is a rooted ordered binary tree shape. Its prefix encoding is
  uniquely decodable, with `(2p-1)` symbols for a tree with `p` leaves;
  `card_shape_le_pow` bounds the corresponding finite shape type by `4^p`.
- `rieszKernel β x y = ‖x-y‖^(β-n)` is defined in the extended reals on finite
  dimensional inner-product spaces. `integrableOn_rieszReal_ball` and
  `integral_rieszReal_ball` prove local integrability and exact positive-ball
  scaling for `0<β<n`; the corresponding ENNReal versions are included.
- `decayWeight δ x = (1+‖x‖)^(-δ)` has exact multiplication into exponent
  `2δ`, monotonicity, measurability and integrability when `δ>n`.
- `diagramWeight_le`: if `hconv` maps the weight with exponent `2(n-β)` into a
  multiple of that with exponent `n-β`, then every subtree weight obeys the
  displayed `(A K)^leaves K^nodes` estimate whenever `1≤A`. `rootDiagram_le`
  provides the associated binary root integral bound.
- `lemma_I_5_34_reduced` is an elementary comparison: if a scalar sequence is
  bounded by `(p+1)(4AKKC)^p`, then it is bounded by `(8AKKC)^p p!`.
  `reduced_constant_ne_top` records the necessary separate finiteness of
  `A`, `K` and `C`.

## What is not proved

Within `Primitive/Final.lean`, `convConst` is an unused formula and `hconv` is
an explicit analytic premise. The companion production module
`RieszConv/Basic.lean` now proves that premise for the explicit Riesz kernel,
with a finite constant, and gives finite plane-tree and factorial diagram
bounds. Riesz convolution and ball-scaling identities do not instantiate the
actual stable or covariance Green functions.

The production Riesz module has no declaration named `diagramMoment_le` or
source-level `lemma_I_5_34`. The source labelled-tree correspondence and
actual canonical-measure formula are not established. Nothing here supplies
canonical excursion moment estimates, multivariate determinacy, or a
Brownian-snake/CRT construction. Accordingly Lemma I.5.34 remains PARTIAL.
See `docs/CRITICAL_LRP_I534_RIESZ.md`.

All four files and the 15-declaration audit were independently rebuilt with
the required strict flags. Only `propext`, `Classical.choice` and `Quot.sound`
occur in the axiom reports.
