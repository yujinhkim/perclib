# Scoped successor packet: `smx58k2i8`

This note records the scope of the eight accepted `smx58k2i8` packets in nine
Lean modules. The source is Hutchcroft, *Critical long-range percolation I*,
arXiv:2508.18807v1. Every packet was read and rebuilt independently before
acceptance. This note is not itself a full-validation marker. The paper remains
incomplete.

## Joint stable density and the old Gaussian carrier

`LevyAnalysis/LevyTransition/JointDensity/Basic.lean` constructs a jointly
measurable density using `Kernel.rnDeriv` against the finite equivalent
reference `μ.toFinite`, multiplied by `μ.toFinite.rnDeriv μ`. For each positive
`PiOne` time this gives the exact Haar `withDensity` representation. The accepted
StoppedKernel Tonelli theorem then yields an explicit density of the genuine
`expOne.bind` stopped law. Time zero remains the separate Dirac law.

This is more than independently chosen sectionwise RN representatives. It does
not prove continuity, positivity, spatial derivatives, a càdlàg process, or the
source-specific limiting cluster law.

`LevyAnalysis/GaussianCovariance/Carrier.lean` identifies the matrix quadratic
form with `covarianceBilin`, computes the actual exponential-Gaussian
characteristic function, and uses characteristic-function uniqueness to identify
every old-interface carrier with the explicit stopped Gaussian mixture. The
positive-definite AC and RN results transfer to those carriers. The actual
`exists_laplaceMixture` construction is instantiated from `S.PosDef`, with its
covariance nonnegativity and Gaussian characteristic-function inputs proved; no
carrier satisfying AC is supplied as a premise.

This fills an interface bridge, not the construction of the paper's matrix
$\Sigma$, its unit-trace proof, the percolation scaling limit, an alpha-case-split
assembly, or the stable branch. Lemma I.5.17 remains PARTIAL.

## Case-2 logarithmic error and high-temperature cutoffs

`Analysis/Cutoff/PowerLawCase2/LogError.lean` proves the exact normalized error
$$H_r=(\beta_c/\alpha)r^{-\alpha}\mathbb E_{\beta_c,r}|K|-1$$
is `Analysis.IsLogErrorFunction`, and equivalently that `M.p2H` has that form.
It derives the Case-2 radial defect from the actual triangle estimate, combines
the two cutoff errors, and invokes the genuine off-corner power-law ODE and
Hardy transform. The normalized asymptotic is not used as a proof of
log-integrability. Measurability and the limit to zero are proved as well.

The theorem explicitly retains `SubcriticalFiniteMean`, critical uncut-mean
divergence, and literal `Case2HD`. It does not prove those inputs, the other
source alternatives, or all-subcritical sharpness; I.4.2 remains PARTIAL.

`Analysis/HighTemperature/Uniform.lean` converts finite-partial row bounds into
honest off-diagonal ENNReal sums. At $\beta A<1$, where $A=\sum_xJ(0,x)$, the
actual source model has susceptibility at most $(1-\mathrm{ofReal}(\beta A))^{-1}$
at every root. That one finite constant bounds every real cutoff first moment,
including negative radii by monotonicity to zero. The explicit and least
admissible $r_0(\beta)$ thresholds of the first-moment bootstrap follow.

The high-temperature inequality remains a hypothesis of every such theorem.
This is not a uniform-in-beta estimate, `SubcriticalFiniteMean`, or full
all-subcritical cutoff sharpness; Lemma I.4.9 remains PARTIAL. The phase
transition is not inferred from zero percolation probability or a real shadow
of an infinite moment.

## Spatial stopped Brownian regularity

`BrownianStoppedDensity/HigherDimensional/SpatialResolvent/Basic.lean` proves a
genuine spatial Fréchet derivative of the actual isotropic stopped heat integral
for every finite dimension, positive rate $a$, and $x\ne0$. It differentiates
under the positive-time Bochner integral on the ball of radius $\|x\|/2$ and
uses an explicit integrable inverse-time Gaussian dominant, including the extra
inverse-time derivative factor. Scalar `innerSL` and unit-rate forms follow.

The result does not cover the origin, the stable branch, the source covariance
$\Sigma$, scale derivative I.5.43, tree recurrence, càdlàg paths, or full
I.5.30.

## Another literal mixed-sixth class

`Correlation/SixPoint/MixedSixth/CentralArm/Basic.lean` proves every `Fin 15`
labelling of the literal `SevenShape ... 0 3` event. The two genuine joints and
five residual links retain every original walk, global edge `Nodup`, and both
support landings. A proved `p3/p4` list permutation instantiates the accepted
outer-arm certificate, and an explicit `b3/b4` permutation transports both
exact evaluations. The bound is exactly
$(E|K|^2)^2(E|K|)^5$ in ENNReal, without finiteness premises.

This is one new class at $j=0,i=3$, not arbitrary Lemma I.4.16, the 840/945
coefficient assembly, or the global sixth moment.

## Higher DFS and continuation/HK for one split

`HigherRouteGeometry/Snapshot/{Defs,Basic}.lean` defines `higherRun` and
`higherDfs` on the concrete native DFS state and transitions, stopping when all
terminals except `missing` are visited. It proves the work-bound termination,
route invariants, revealed discovery walks, connectedness of the actual visited
subgraph, and a spanning `IsTree` with open revealed edges.

The first-hit connector induction supplies two continuation walks from the
missing terminal to active stack vertices. Their edges are in the respective
actual configurations and outside the original revealed set; each walk meets
visited vertices only at its attachment. Both literal `jointConn A` events and
the one-direction revealed-open agreement remain explicit.

`HigherRouteGeometry/Continuation/Basic.lean` then proves, for
$B=route\cap jointConn\{root,y,z,w\}$,
$$P(B)^2\le 2P(route)\tau(\{w\}\cup L)\tau(\{w\}\cup R).$$
It composes real continuation/HK on the adaptive `FiniteTree.joint` of the same
$B$ in both copies with the two oriented SharedTreeSplit vdBK certificates. The
factor two comes from a measure-union bound, not an assertion that the two
alternatives have factor one. Both retained terminal sets and the literal
complement-`evalSet` connectors are preserved.

These are scoped components, not I.5.10. The snapshot still needs conversion
from a subtype-carried tree to an actual host SharedTreeSplit with nontrivial
terminal partition. The pointwise two-orientation input is not the source's
probabilistic-symmetry proof. Full continuation realization, terminal sums,
square assembly, and infinite-volume passage remain open.

## Review boundary

Every new target's focused coordinator rebuild passed the required strict flags
against production `371f2ac6`; later dashboard-only revision `e2c80b1b` was
checked to have an anchor-identical `PercLib` source tree. Target axiom reports
use only `propext`, `Classical.choice`, and `Quot.sound`. Production integration,
whole-package axiom closure, Python tests, and integrity guards are a separate
fresh gate and are not implied by the member-packet checks.
