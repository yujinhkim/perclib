# Follow-up closure campaign (`smx9xhkmx`)

Seven independent packets were reviewed, rebuilt and accepted. This report states what they actually prove. It does not identify conditional FULL with unconditional canonical model completeness.

## I.2.13 — conditional finite-block/full-source completion

`Tightness/I213Final` completes the non-HD averaged two-point estimate from `HierarchicalFinalBlockInput`, whose precise input is the lower/upper finite-block inequalities in the final proof of Hutchcroft, [arXiv:2202.07634v2](https://arxiv.org/abs/2202.07634). The $m=n-1$ reindexing was checked directly in the primary source, including $(L-2)^dL^{dm}$ and the upper $L^{(d+\alpha)(m+1)}$.

New proves include division by the complete block factor, passage to the actual uncut critical law by finite-box left continuity, geometric-scale arbitrary integer-radius interpolation, and containment of a source-norm ball in an $\ell^\infty$ box. `spatialTwoPointAverage_of_sourceRegimes` combines that with the direct proof when $d\le\alpha`. All radii $r\ge1$, arbitrary source norms and both $\alpha<1$ and $1\le\alpha<d$ are included at the named scope.

The cited hierarchical renormalization—the decomposition, restricted configurations, ancestral goodness, sharpness, full-space BK derivation, compactness, and finite-block estimates—is the named predecessor, **not proved here**. No pointwise power law is inferred.

## I.5.14 — completed branches, proposition retained PARTIAL

`Analysis/GyrationMoments/I514StableAnalytic` supplies genuine positive-radius local analyticity. The contraction bound proves absolute convergence of the source and inverse coefficients from $\sum_n\|c_n\rho^n\|<1$; an actual FMS radius gives `AnalyticAt`, and absolute Cauchy convergence gives the numerical factor law. `sourceBallPow_abs_le_geometric` uses the true arbitrary normalized source ball and its unit volume. `stable_source_even_full_inverse` retains the full order-zero/one constant term.

`Analysis/GyrationMoments/I514Assembly` supplies the Gaussian positive-$c$ elimination using the full I.5.18 `higherODERhs`. The repaired formula is
$(A+D)/(A+d)-1=(D/d-1)d/(A+d)$, preserving the common $2\alpha F_p$ term. A strong induction handles $p=1$ separately, and the sharp source capstone handles Case 1 at $\alpha=2$ using the proved logarithmic I.5.2 asymptotic. Only the HD(2)/(3) `hSecond` and critical `hqCritical` predecessor is retained at that boundary. The stable and Gaussian branches both handle order zero and zero direction at their proved resolution.

These are separate branch assemblies; their full joint proposition with all source regime and model instantiations is not asserted. In particular, compact AC, the complete derivative/ratio ODE, critical extinction, positive criticality, and subcritical finite mean/uncut divergence remain their own inputs.

## I.5.21 — conditional arbitrary real polynomials

`LevyAnalysis/I521/PolynomialAssembly` lifts actual `MvPolynomial (Fin d) ℝ` families and arbitrary signed coefficients. It proves finite expansion of polynomial products, summable tuple and Bochner-integral linearity, recursive signed tree/position-integral expansions, and the global/tree-choice reindexing. It then proves `source_stable_scaled_polynomial_tendsto_of_I544` and `source_brownian_scaled_polynomial_tendsto_of_I544`, with the sign-safe little-o form.

The coefficient is a genuine sum of labelled nonplane tree diagrams; **it is not the target polynomial limit passed as a hypothesis**. Supporting monomial limits are obtained by the already integrated source I.5.44 induction. Residuals are finite tuple summability, integrability of each supporting monomial, signed-tree inner and outer integrability, and the established percolation/derivative/driver/tree recurrence inputs. Empty supports, order-zero cases, and zero limiting coefficient are covered. Canonical $N$, polynomial-to-bounded-continuous localization, and concrete model identification are not supplied.

## I.5.29 — Riemann mechanism, proposition retained PARTIAL

`VolumeMoments/HigherMoments/I529/Riemann` proves arbitrary multiset, sign, orientation, repetition, and empty/positive degree products over the literal source unit-cell lattice. It proves exact $R^{d+c}$ scaling and the O($R^{d+c-1}$) estimate, normalized convergence, and a bridge multiset whose cardinality is exactly `I528.thirdDegree`. This is the needed source-ball Riemann predecessor.

The matching SharedError input also includes restored old/new cluster decoupling, mixed-HD estimates, exclusion/mass-transport errors and common leading-moment bounds. Those remain unproved; the I.5.28 derivative premises are not discharged. In particular, this does not erase the necessary $r^c$ factor, nor promote an incorrect literal leading display.

## I.5.30 — conditional arbitrary-source stable recurrence

`LevyAnalysis/I530/SourceL1/Basic` proves the arbitrary-source stable recurrence for every ordered tree and grouped inner-product monomial family, with $(p+\alpha k)$ on the left and the true $\alpha$ times ordered-edge-replacement sum on the right. The replacement is exactly $K_1 * 1_B * K_1$ at the source-radius ball.

The remaining analytic hypothesis is explicit: the global unweighted $L^1$ difference-quotient limit at cutoff one to $\alpha\,\mathrm{sourceStableReplacement}$. The nested compound-Poisson extra-jump coupling, mass formulas, Tonelli interchange and finite-density facts actually prove the ratio's a.e. nonnegativity. Weighted MGF differentiation is used only at its legitimate scope; it is not confused with the displayed $L^1$ premise. The Euclidean ball or ellipsoidal kernel is not substituted. Existing genuine positive-definite Brownian covariance recurrence remains the Brownian regime, with no claim that either gives canonical percolation instantiation or the raw spatial derivative.

## I.5.34 — real absolute-moment factorial bound for a candidate kernel

`LevyAnalysis/I534/SourceAssembly` reduces $N[|\mu[\phi]|^p]$ to $N[(\mu[|\phi|])^p]$ by the standard norm/integral inequality—not a signed Fubini premise. The literal `realAbsTestMoment` is an ENNReal lintegral, so an infinite moment cannot masquerade as the Bochner integral's junk-zero value. It then supplies factorial bounds at Riesz, covariance-transported Brownian and actual stable Green kernels for supplied candidates satisfying `I111.HasCanonicalMomentFormula`.

The labelled nonplane diagram/root-parent edge, a.e. Green comparison and its volume-preserving transport are retained. Stable requires explicit off-diagonal near/far heat-kernel estimates; diagonal a.e. exceptions are not replaced by assertion at zero. No canonical-measure existence, source coupling, concrete candidate moment formula, or stable heat-kernel theorem is constructed.

## Verification at the accepted batch

The integrated parent build passed 2328 imported modules. The complete source-matched validation passes at digest `2769a5feb8f025802e462dff1a78b65d5dd4636e62d21d808507b233e65202cf`, with strict checks for 343 unique source paths, the whole-package axiom audit, 71 Python tests, and 2328-module import/semantic/source-restitution guards. Independently rebuilt candidates had 122 standard-only axiom reports; the final whole-package rule applies equally to every imported declaration.

Production remains local and uncommitted. No commit, push, PR, release or canonical-model verification is asserted by this report.
