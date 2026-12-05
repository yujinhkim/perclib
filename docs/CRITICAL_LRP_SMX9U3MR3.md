# Fourth conditional-assembly campaign (`smx9u3mr3`)

This report distinguishes downstream proofs from their named inputs. A conditional FULL row is not a construction of the canonical superprocess, a proof of every remaining model-level input, or an unconditional assertion of the paper. SOURCE: Hutchcroft, *Critical long-range percolation I*, arXiv:2508.18807v1.

## I.5.28: conditional FULL only off cutoff corners

`VolumeMoments/HigherMoments/I528/SourceAssembly/Assembly` proves
`PercLib.CriticalLRP.I528.SourceModelData.hasDerivAt_sourceMonomial_of_two_sided_window`
on a positive open interval disjoint from `M.cornerRadii`. The carrier is the arbitrary normalized `SourceModelData`, and ordered monomials use `P.eval`. The theorem keeps both orientations, old/restored exclusion indicators, and `beta_c |deriv M.K r0|`.

The actual hypotheses retain vertex and edge exhaustion, derivative/touching-event flux domination, finite-edge-window convergence at fixed spatial truncation, almost-sure finite support and an integrable common moment majorant, and locally uniform convergence of truncated restored flux to the true untruncated restored flux. No source instantiation of those inputs is claimed; no attained-corner differentiability is claimed.

Earlier finite Russo and monomial-splitting results remain components. The I.5.29 `r^c` correction is not removed.

## I.5.29: PARTIAL retained, corrected degree bookkeeping

`VolumeMoments/HigherMoments/I528/SourceAssembly/SharedError` proves a common restored/Riemann/rate error on the scale `r⁻¹ H` and a little-o convergence theorem. It includes the third-factor total degree `c` and corresponding physical `r^c` factor after extracting `β_c r^(-α-1)`. The discrepancy proof and its omission from the leading display remain visible in `smx9u3mr3/m4/SCOPE.md`.

Missing are the genuine HD+ restored/mixed-cluster inequalities, the general signed-monomial Riemann replacement, and the bounds on old/restored leading moments. These are not asserted.

## I.5.30: PARTIAL retained, genuine Laplace/replacement component

`LevyAnalysis/I530/SourceAssembly/Replacement` proves
`hasDerivAt_integral_exp_eq_alpha_sourceReplacement` for the actual arbitrary normalized source in the nonempty spatial dimension with `0 < α < 2`. Its domain is `levyCoshPsi (sourceModelPiOne M) u < 1`, and its replacement is the literal source-ball nested convolution. The proof includes the underlying radial/layer-cake Euler derivative, exponential-law identification, MGF scaling, and additive-Haar transport.

This is not an almost-everywhere or global spatial `L¹` cutoff derivative, nor the arbitrary-source tree recurrence. The still-required spatial difference-quotient bounds, independent-product domination and incidence/Fubini differentiation remain open. Brownian covariance and ellipsoidal recurrence results are not silently extended to arbitrary norms.

## I.5.36: conditional signed recursive/all-vertex bridge

`LevyAnalysis/I536/SignedBridge` is new substantive work beyond a target-shaped wrapper. It identifies independent-leaf recursive diagrams with actual arbitrary-vertex diagrams by genuine product-Haar reindexing and recursive Fubini. Each internal-node obligation in `SignedFubiniReady` is explicit; signed Fubini is not asserted globally. It preserves nonplane swap orbits, one root-parent edge, tests only at leaves, and exact `2^(2*n-2)` normalization.

`lemma_I_5_36_conditional` uses `clusterProductMoment` at the literal cutoff `σInv (s*R)`, I.5.33 spatial rescaling and mass normalization, and signed compactly supported continuous tests. It proves both each positive-scale internal limit and the outer limit under explicit inputs:
`hinner` (the fixed-scale restored percolation limit); recursive signed-Fubini domains for every scaled kernel and limit kernel; `HasSignedRealCanonicalMomentFormula` for a supplied candidate; and actual local-kernel/diagram domination. No canonical measure is constructed and no deferred percolation regime or signed real moment formula is solved here.

## I.5.37: conditional actual normalized raw-moment assembly

`LevyAnalysis/I537/SourceAssembly` defines the literal `η⁻¹` scaled cutoff reference law and scaled-cluster observables. For positive `n`, it proves the inner and outer bounded-test joint limits from raw moments `Y^k X^n`, including order zero and every fixed/outer factorial estimate. For `n=0`, it uses exactly the first-weighted moments of order `k+1`, the sharp-support quotient and separately proves `x=0` without using `0/0`. Zero spatial tests are handled separately.

The inputs are still the actual inner/outer moments (to supplied `ρ_B(s)` and candidate `N`), fixed-scale and outer factorial bounds, measurability/finiteness, and nonzero weighted normalizers. No moment formula, factorial bound, fixed-scale law, or canonical measure has been produced by the wrapper.

## I.5.22: conditional actual empirical carrier

`LevyAnalysis/I522/SourceAssembly` constructs the genuine volume-size-biased finite configuration measure and source mean `E|K|² / E|K|`; `ScalingCheck` confirms that the normalized empirical measure has exactly the source constants and spatial scaling. A supplied finite realization is required measurable and identified a.e. with that literal empirical measure.

The capstone calls a real moment/Prokhorov theorem. Outer regularity, tightness, every bounded-continuous mixed-moment integrability and convergence input, and moment determinacy of a supplied candidate remain named inputs. No canonical CRT genealogy, chi-square mass instantiation, spatial process identification, or polynomial-to-bounded-continuous localization is proved.

## Checks and limits

The complete strict rewrite/copied-source validation passed at base `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, toolchain Lean 4.35.0, Lean source digest `cd3a09739ab3391924e48c9afbf668cb387feee6899decfb7cf3e0823e259d92`. The script ran a full package build, all 310 listed strict elaborations, the whole-package standard-logic audit, all 71 Python tests, and 2295-module import/semantic/source-restitution guards. Current validation marker and logs are under `.scratch/verification/`.

Independently rebuilt pending submissions reported 45 standard-only axiom reports (19 for I.5.36 and 26 for I.5.37/I.5.22); the integrated I.5.28 and I.5.30 packet audits likewise use only the three standard axioms. No custom axioms, `sorry`, `admit`, or `native_decide` were used. This certifies compilation and trust premises, not source completeness.

Four fourth-wave directions (old I.2.13, I.5.14, I.5.21 and I.5.34) ended without submissions. They are not silently represented by accepted results from other directions.
