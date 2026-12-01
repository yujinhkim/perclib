# Scoped successor packet: `smx57g043`

This note records the mathematical scope and independent member-packet review of
all eight accepted directions in Ultramath `smx57g043`. The source is
Hutchcroft, *Critical long-range percolation I*, arXiv:2508.18807v1. These
components do **not** completely formalize the paper. Production integration and
its full validation are a separate gate; this note is not, by itself, a passing
validation marker.

## Stable and cutoff-stable transition densities

`LevyAnalysis/LevyTransition/StoppedDensity/Basic.lean` proves weak continuity of
the canonical Lévy transition from its characteristic function, then Giry
measurability and an actual Markov kernel. It establishes bounded real and
complex integration through a probability measure bind and computes the
exponential-time characteristic function `(1 + levyPsi)⁻¹`.

The actual `expOne.bind` of `PiOne` marginals is Haar absolutely continuous:
positive-time fixed-marginal AC is used only for positive times, and the
exponential law assigns zero mass to the Dirac boundary at time zero.
Characteristic-function uniqueness transfers AC and an exact measurable
Radon–Nikodym representation to every law with the characteristic function used
by `exists_nuDisp`. Thus this packet proves the stable `α < 2` stopped-density
branch for the old stopped-law carrier. It does not prove time-zero AC, choose a
jointly measurable time–space RN representative, or construct càdlàg paths.

`PiLamAbsoluteContinuity/Basic.lean` specializes the established positive-time
`PiOne` Fourier inversion result to the literal transported `PiLam` densities.
At positive times it proves the exact `withDensity` identity, AC, measurable-set
evaluation, spatial measurability, ENNReal and Bochner total mass one, genuine
real L1 integrability, and characteristic-function-uniqueness corollaries. It
also proves the Dirac law at time zero and falsity of an all-times AC assertion.
This is fixed-time `PiLam`, not the stopped dispersion theorem by itself.

`StoppedKernel/Basic.lean` proves domination of a measurable measure bind, a
Tonelli density theorem under **genuine joint measurability** of a sectionwise
density, a spatial RN representative under explicit finiteness conditions, and
characteristic-function integration through a Markov probability kernel. Its
positive-time `PiOne` mixture results retain the explicit `hκ` kernel-realization
premise. Arbitrary sectionwise RN choices are not asserted to be jointly
measurable, and the older stopped-law carrier is not identified merely by this
conditional kernel packet.

These sources affect I.5.17 and I.5.30, but do not identify the particular
source covariance, construct the limiting cluster process, or prove the later
process regularity assertions.

## Nondegenerate covariance and isotropic heat derivatives

`LevyAnalysis/GaussianCovariance/Basic.lean` transports densities through
continuous linear equivalences and nonzero-determinant endomorphisms, using the
exact additive-Haar inverse-determinant Jacobian. It identifies the determinant
of `Matrix.toEuclideanCLM A` with `A.det` and proves invertibility of
`CFC.sqrt S` for `S.PosDef`. Consequently the actual
`multivariateGaussian 0 S` has an explicit density transported through the
covariance square root, with normalization `det(S)^(-1/2)`. It and the actual
`expGaussianMixture` are absolutely continuous and have measurable RN densities.
A unit-covariance example compiles.

The boundary is positive definiteness, not arbitrary positive semidefiniteness.
The source's particular covariance specialization and the stable-process stop
are not inferred from this Gaussian result.

`BrownianStoppedDensity/HigherDimensional/SpatialDerivative/Basic.lean` proves
the spatial Fréchet derivative and arbitrary-tangent second derivative of a
radial Gaussian factor, its Laplacian in a finite orthonormal basis, and the
positive-time derivative with full real-power normalization. The final identity
for production's literal `euclideanGaussianPDFReal` is
`d_t p = (1/2) Δp` at every finite dimension, positive time, and spatial point.
This is an isotropic heat-density result, not a stopped-mixture derivative,
general-covariance assertion, zero-variance density claim, or full I.5.43
recurrence.

## Shared-tree vdBK geometry

`Correlation/Gladkov/FiniteDFS/HigherRouteGeometry/TreeSplit/Basic.lean` defines
a connected acyclic two-piece split meeting at exactly one vertex. For arbitrary
nonempty retained-terminal sets and connector walks off the revealed set `S`, it
proves forcing certificates for the two literal joint connection events and the
freshness inclusion `I ∩ J ⊆ Sᶜ`. It realizes these at actual `copy false` and
`evalFirst` configurations and applies the existing finite-tree vdBK valuation.

A degree-four star example is compiled, separating this component from the
previous simple-path and shared-Y cases. It does not construct higher DFS
routes, prove continuation/HK or symmetry factors, sum terminal partitions, or
assemble the four-point square inequality. I.5.10 therefore remains NOT
FORMALIZED despite this substantial geometric component.

## New literal mixed-sixth class

`Correlation/SixPoint/MixedSixth/OuterArm/{Defs,Realization,Evaluation,Main}.lean`
proves every `Fin 15` labelling of the literal `SevenShape` class at first split
`j=0` and second attachment `i=4`. Two genuine joint certificates retain every
one of the nine walks and use suffixes only internally; five residual singleton
certificates and all cross-group disjointness obligations are explicit. Exact
ENNReal evaluation yields two second moments and five susceptibility factors,
with no finiteness premise or collapsed cover.

This is one additional class, not all other splits, the terminal coefficient
union, absorption of 840 constructive shapes into the printed 945, arbitrary
Lemma I.4.16, or the global mixed-sixth moment inequality.

## Conditional Case-2 first moment and triangle adapters

`Analysis/Cutoff/PowerLawCase2/Main.lean` derives literal uncut-triangle
finiteness and the whole-ENNReal limit `nablaSup → 0` from the second `Case2HD`
alternative. It then specializes the canonical triangle route to the normalized
critical cutoff first-moment limit, in both `cutMassAt` and `cutMoment 1` forms.

`Adapters.lean` uses that limit in the accepted d=7 and d=8 weighted-triangle
bounds, retaining their exact conclusions and radius conventions. All these
results retain:

- `M.SubcriticalFiniteMean`, i.e. finite uncut mean at every strictly
  subcritical intensity;
- `M.uncutMean M.betaCrit = ⊤`, i.e. critical uncut-mean divergence;
- the literal `M.Case2HD` hypothesis;
- at dimension seven, `2 ≤ α` in addition to the displayed model parameters.

No joint realization of these premises is asserted. High-temperature row-sum
estimates do not discharge them. This packet is not unconditional
Proposition I.4.2, full sharpness, or complete Lemma I.5.12.

## Independent member-packet review

Every accepted packet was read by the coordinator and rebuilt with strict flags
against production `b56e2c8f51c01699db9fc84218e96eda518fb256`, using its own
staged dependency method. The Gaussian covariance strict build had already
completed at that revision. The remaining focused checks were run in
`jmx585i5f` and `jmx5871hd`, with exit status zero.

All printed target axiom reports used only `propext`, `Classical.choice`, and
`Quot.sound`. No member-side import count, declaration count, or clean member
log is treated as production integration or paper completeness.
