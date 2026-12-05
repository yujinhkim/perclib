# A genuine local Brownian spatial dominant for I.5.30

`LevyAnalysis/I530/BrownianDominant.lean`, with its separate
`BrownianDominantAudit.lean`, integrates the independently reviewed
`.ultramath/smx6stqzi/m3/Kernel.lean` and `Ax.lean`.

## Checked analytic content

- Exact Gaussian exponential moment $\int p_t(x)e^{ux}\,dx=e^{tu^2/2}$ and
  stopped Brownian exponential integrability for both the resolvent and
  Gamma(2)-timed kernel whenever $u^2<2a$.
- Monotone decreasing rate bounds for the stopped kernel and its timed
  derivative, allowing one fixed rate $16/25$ to dominate the whole cutoff
  neighborhood $(3/4,5/4)$.
- `brownianDominantEuclid` is integrable on the actual finite tree's Euclidean
  product space for every one-dimensional coordinate monomial sequence, using
  the already proved MGF/over-edge replacement engine. It uses actual Gaussian
  heat densities, not a bounded test-function convention or a finite window
  substituted for the lattice ball.
- `norm_parametricReplacedIntegrand_le`: for each cutoff in the open interval
  $(3/4,5/4)$ and each replaced tree edge, the actual derivative replacement
  is bounded by a single explicit product using rate $16/25$ and the constant
  $128/27$. The derivative uses the literal `brownianStoppedKernelSlope` at
  every positive cutoff; the cutoff-one convention is part of the actual
  Brownian branch, not a source-law replacement.

This is a real local spatial majorant/moment type, not an assertion that a
product is integrable merely because it has exponential moments under a
different measure.

## What remains

The explicit finite-edge majorant must be packaged as the exact production
`bound` against `piLebesgue`, including `toEuclideanTree` transport and the
plain/Euclidean product identification. Original and replacement integrability
at unit cutoff must be recovered in exactly the production interface, and the
Brownian heat/resolvent scale identity must be connected. Forest geometry,
general covariance and the $\alpha<2$ stable branch also remain absent.

Therefore this is **not** a FULL I.5.30 or the final tree recurrence. Nor does
it attach a universal pointwise domination property to the earlier stable branch.
The strict build and six capstone axiom reports use only `propext`,
`Classical.choice` and `Quot.sound`.
