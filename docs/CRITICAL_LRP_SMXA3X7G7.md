# Last-inputs campaign `smxa3x7g7`: reviewed partial advances

## Outcome and scope

The run has ended with five accepted, independently rebuilt **partial** packets and
three directions that ended without a submission. Nothing in this report makes the
paper unconditional, discharges `DirectionalGyrationLower`, proves `hE`, or repairs
the normalized I.5.29 capstone. The accepted Cases-2/3 high-loop packet is described
separately in `CRITICAL_LRP_CASES23_HIGH_LOOP.md`.

The four newly integrated packets passed strict production-path elaboration with
`-DwarningAsError=true -DautoImplicit=false` and
`-Dweak.linter.mathlibStandardSet=true`. Their checked axiom reports use only
`propext`, `Classical.choice`, and `Quot.sound`. The independent packet rebuild log is
`.scratch/review-smxa3x7g7/four-packet-rebuild.log`; the integration checks are
`integrated-endpoint-build.log` and `integrated-focused.log` in that directory.
These checks are not source-fidelity claims by themselves.

## I.5.36 displacement predecessor and Case-1 scale (`m1`)

Production module:
`VolumeMoments/HigherMoments/I529/DirectMean/Basic.lean`.

The new `I529.DirectMean` namespace proves the exact ordered two-colouring
expansion of an arbitrary source monomial evaluated at `x-y`. It preserves repeated
directions, total degree and unit directions in an ordinary family on `Fin (n+n)`
physical points, counts the colourings as `2 ^ totalDegree P`, and bounds the actual
cutoff displacement expectation by a finite sum of ordinary I.5.27 monomial
lintegrals in `ENNReal`. No finite-moment or `toReal ∞ = 0` shortcut is used.

It also proves:

* `exists_tendsto_sizeBiasedMean_div_twoAlpha_caseOne`, giving
  `Ehat_r / r^(2α) → A/c` from the actual first/second-moment limits;
* `tendsto_sizeBiasedMean_sq_div_caseOne`, giving
  `Ehat_r² / r^(d+α) → 0` when `3α < d`, under `SubcriticalFiniteMean` and an
  infinite uncut critical mean.

This is a predecessor for (I.5.36), not an `hE` proof. The remaining work is the
actual attachment/bridge assembly at shared physical points, the two-cluster BK/FKG
comparison, flux identification, positive-degree I.5.14 input and the distinct
hydrodynamic/I.5.37 argument.

## Signed source-ball algebra and the `hA` obstruction (`m3`)

Production modules:
`VolumeMoments/HigherMoments/I529/Leading/SourceBound/{Defs,SourceBall,Signed,Counterexample,Audit}.lean`.

The packet proves explicit finite bounds for monomial integrals over the actual
unit-volume source-norm ball, odd-degree vanishing by reflection, empty-factor
integrals equal to one, and `abs_splittingLeading_le_common`. The last theorem
transports any genuine common bound on the old/new two-cluster factor at a
nonnegative scale `G` to the actual signed leading product, with an explicit finite
constant determined by the splitting directions and a lower norm-equivalence
constant.

It also proves a material normalization obstruction. For the one-element constant
monomial family and its full-index empty-factor splitting,
`splittingLeading = (M.cutMoment 1 r).toReal²`, the bridge degree is zero and the
unit-ball integral is one. Consequently `no_uniform_hA_at_firstMoment_scale`
refutes every fixed-`B` bound by `B * (M.cutMoment 1 r).toReal` when the uncut
critical mean is infinite and cutoff first moments are eventually finite.

**Interpretation:** this refutes the current fixed-`B` `hA` interface when
`H = (M.cutMoment 1 r).toReal` at degree zero. It does not refute Lemma I.5.29.
The source's leading derivative term is not itself required to be `O(H)`. The
capstone `tendsto_normalized_actualSplittingRate` remains true conditionally, but
this obstruction shows that its proposed `hA` route cannot be instantiated at the
printed first-moment scale for the constant family. Merely changing `H` to
`r^α H` is not justified: it requires a new two-cluster estimate and a joint
recomputation of the Riemann/shared-error normalization.

The genuine percolation old/new product estimate at one explicitly justified common
scale remains open. No normalized repair is claimed here.

## Restored-tail algebra and local-uniform finite-edge flux (`m5`)

Production module:
`VolumeMoments/HigherMoments/I529/RestoredBounds/UniformTail.lean`.

The exact nested-carrier estimate bounds a signed restored increment difference by
the **difference** of its full and truncated absolute envelopes, rather than by
their sum. It preserves every splitting, multiplicity, ordered factor, attachment,
bridge displacement, orientation and loop-safe source-support condition.

For a fixed ordered monomial spatial truncation, the packet further proves finite
signed Russo-window domination and
`summable_fluxDom_clusterWeightTrunc_of_rightBound`: an actual finite first cutoff
moment at the right endpoint and the literal uniform pivotal-rate bound supply the
summable touching majorant.
`tendstoLocallyUniformlyOn_finsetSum_pivotalFlux_clusterWeightTrunc_of_rightBound`
then proves locally uniform convergence of finite edge sums to the full **uncut**
`pivotalFlux` series on a positive right-bounded window, for each fixed truncation.

This is only the T1 component. It does not prove the separate `cutFun` insertion
limit, locally uniform expectation convergence of the mixed restored-envelope
tails, `hrestored`, `hwindow`, or higher-moment domination. Fixed-radius summability
is not presented as a proof of joint local uniformity.

## Static HD(2)/HD(3) angled-slab predecessor (`m7`)

Production modules:
`Analysis/GyrationMoments/I514Slab/{Defs,Basic,Main,Scale,Case23,Comparison,Scaled,Audit}.lean`.

The packet proves a uniform nonzero-direction lattice angled-slab count with an
explicit `R^(d-1)` integer-boundary term, actual uncut critical HD(2)/HD(3) annular
two-point profiles, uniform cutoff slab-mass bounds via cutoff domination, scaled
`R/L` forms, the exact annulus/slab/off-slab partition and

```text
(εR)² * offSlabMass ≤ displacementMoment M 1 r u.
```

The arbitrary source norm is retained; Euclidean coordinates are used only for the
fibre count, through a proved lower sup-norm comparison. Direction negation handles
the sign of the selected nonzero coordinate.

### Source-reading correction

In the proof of Proposition I.5.2 around (I.5.14), the inline condition
`⟨x,u⟩ ≤ εR` cannot literally support both the claimed volume estimate and the
lower directional-square bound on its complement: it contains a negative
half-space. The necessary reading is `|⟨x,u⟩| ≤ εR`, used here. This is an explicit
proof-step correction, not a strengthening of a Lean theorem based on the false
one-sided set.

### Remaining gap

Radial annulus calibration and an independent `G ≲ R²χ` comparison are still
missing. Existing conditional radial asymptotics that consume
`DirectionalGyrationLower` cannot be used circularly. Therefore this packet does
not complete `DirectionalGyrationLower`, Proposition I.5.2, I.5.14 or I.5.18.

## Directions without accepted submissions

* `m2` ended after identifying the same constant-monomial normalization obstruction
  as the accepted `m3` packet. No absolute two-cluster product theorem was supplied.
* `m6` reported a strict finite-hierarchy selection lemma, but ended without a
  submission. It is not counted or integrated as an accepted result; the actual
  I.2.13 restricted-law/block producer remains open.
* `m8` reported a right spatial `L¹` nested-gap limit, but ended without a
  submission. It is not counted or integrated as an accepted result; the arbitrary-
  source stopped-kernel spatial `L¹` derivative remains open.

The earlier accepted `m4` Cases-2/3 on-path high-loop work remains partial: the
normalized source-window little-o, `ℓ=3,4`, off-path estimate and restoration-to-
diagram reduction are still missing.

## Validation and publication boundary

Production-path focused checks for the newly integrated modules pass. The complete
validation subsequently passed on the exact integrated Lean-source snapshot with
SHA-256 `a048a8b855e639cb0422db6fb8f43e6bb5580648b20f6d134eb8c91602fe2f4a`:
full build with warnings as errors, every strict listed elaboration, whole-package
axiom/no-`sorryAx` checks, 71 Python tests, and import/semantic/source-restitution
guards. Import closure covers 2,364 modules. The validation marker and log are under
`.scratch/verification/`; the dashboard has been refreshed against that marker.

This report does not change any ledger row to unconditional completion. The
production integration commit is
`e6b725180564a357c2b6fb7dea6bb2a9fc8bf362`. A direct push of the production
branch was rejected because its history contains a workflow update outside the
GitHub App's permission; no remote production branch was created. The identical
Lean sources were instead independently rebuilt on the source-only mirror and
published as
`be1826b1bb30c1a0935f170415b5f7ed1f47ad4a` on
`work/yujinhkim-critical-lrp-orchestration-source-only`, then fetch-verified.
That publication contains no workflow changes. No PR, CI completion or release
is claimed. A Lean source edit after this digest requires new validation.
