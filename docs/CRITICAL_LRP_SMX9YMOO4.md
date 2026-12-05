# Targeted final assembly (`smx9ymoo4`)

## I.5.14 — joint proof at explicit conditional source scope

`Analysis/GyrationMoments/I514Join/Main.proposition_I_5_14_ac_of_HDplus` joins the already reviewed stable and Gaussian branches at the actual source carrier and normalization. This is not just a conjunction of unrelated helpers: `stable_source_proposition_ac_of_HDplus` uses exactly `stableCoeff M.α (sourceBallPow M u)` for positivity, all moment limits, and the local reciprocal generating function.

The Gaussian part uses the full I.5.18 `higherODERhs`, preserves the common $2αF_p$ term, and covers every order, including zero, and every direction. The separate I.5.18 derivative representative/ratio and the HD(2)/(3) second-moment and critical-scale predecessors remain named. Case-1 $\alpha=2$ and $\alpha>2$ scale convergence are proved from the established I.5.2 package. Positive-radius analytic convergence is proved by the earlier weighted contraction proof, not by formal-series algebra alone.

`Analysis/GyrationMoments/I514Critical/Predecessor` further reduces the two Gaussian HD(2)/(3) hypotheses to the genuine static `DirectionalGyrationLower` comparison. This is a predecessor in the I.5.2 slab/annulus argument, not a proved slab estimate. No canonical excursion measure or unconditional critical/model instantiation is supplied.

## I.5.29 — restored algebra, not the leading estimate

`VolumeMoments/HigherMoments/I529/Restoration` proves exact flip/restoration identities for genuine untruncated ordered signed cluster products. It handles attachment/exclusion, both orientations and arbitrary configuration/forced-off forms with the actual finite cluster hypotheses and all multiplicities intact. In particular, it does not substitute unrestricted pair separation for those finite-component assumptions.

This is an exact predecessor to integration and subsequent asymptotic analysis. It does not prove the leading I.5.29 identity, H+ mixed-window bounds, leading-moment bounds or the SharedError inputs. I.5.29 remains PARTIAL.

The intended next distinction is still between the actual derivative/source splitting and its restored/mixed-cluster estimates; an identity in finite components is not an infinite-volume or dominated-convergence proof.

## Public source cross-check

For the I.2.13 packet in the preceding campaign, the cited theorem and its final two block estimates were checked directly in [Hutchcroft, arXiv:2202.07634v2](https://arxiv.org/abs/2202.07634), not just in an agent summary. A local reference copy of that public v2 PDF is also retained only under `.scratch/references/`, not treated as an unmodified theorem paper supplied by the user.

## Completed additional partial artifacts, independently rebuilt by the coordinator

Late findings supplied three verified partial packages, not additional FULL rows. They were independently rebuilt with matching private artifacts and all 35 substantial axiom reports standard-only:

* `VolumeMoments/HigherMoments/I529/Riemann/Weighted.lean` proves four signed weighted translated Riemann theorems. A universal K,T controls arbitrary centres and arbitrary summable signed weights, with exact `(∑' w) * R^(d+c) * J` leading value and error `K R^(d+c-1) * ∑' |w|`. It integrates no HD+ error bound, no `Summable w` proof, and no derivative assembly.
* `VolumeMoments/HigherMoments/I529/RestoredBounds/{Defs,Bounds,Dominated,Series}.lean` proves actual signed restored-splitting envelopes, per-edge expectation bounds and two-orientation closed-edge dominated convergence. With explicit per-edge envelope integrability and summability, its Series capstone extends the actual source `cutEdgeDeriv * pivotalFlux` series to the source coefficient times the complete restored unordered-edge series. This is a real finite-to-infinite step over `Sym2 M.V`, not a normalized little-o result or a discharge of its own source summability hypothesis.
* `Analysis/GyrationMoments/I514StableAnalytic/Positivity.lean` proves exact directional $t^{2p}$ homogeneity of the actual recursive stable coefficients, corresponding generating-series changes of variable, strict positivity of integrated coefficients and zero-direction values. Convergence is not inferred from an unconditional tsum identity; positive-radius analyticity remains the independently proved input.

This work addresses algebra, measurability, classical Riemann convergence and coefficient normalization. The actual I.5.29 leading identity, HD+ regularity/moment bounds and `hR`/`hA` inequalities are still not proved.

## I.5.29: conditional normalized leading assembly, not unconditional HD+ completion

The independently reviewed `VolumeMoments/HigherMoments/I529/Leading` package supplies a real mathematical join on both derivative algebra and normalized estimates, not a target-shaped wrapper:

* `splittingFinset` is the actual nonempty triple monomial-splitting family, and `restoredIncrementReal_eq_sum_splitting` expands the complete increment with ordered colour multiplicities and arbitrary directions/signs/integers. The infinite flux is then identified with the finite sum of complete `splittingContribution` quantities under explicit integrable/summable lineage.
* The actual attachment complement and translated new-cluster products carry genuine cardinal-indexed factors, with no fake factors of $|K|` from dummy monomials. Their integral product plus the exact multiplicity gives `twoClusterFactor`; `splittingLeading` additionally uses the real arbitrary-source unit-ball third-factor integral.
* `SourceModelData.hasDerivAt_sourceMonomial_eq_sum_splittingContribution` identifies the off-corner I.5.28 derivative with `β_c |deriv M.K r₀|` times the sum of those actual complete restored contributions. Off-corner intervals and the I.5.28 flux/majorant/window inputs are retained rather than asserting an all-radius derivative.
* `abs_splittingContribution_sub_scaledLeading_le_common` proves the Riemann part of the residual inequality. This controls the absolute two-cluster factor separately, so a zero signed unit-ball integral cannot hide a nonzero discrepancy. The entire splitting family then consumes the proved corrected SharedError bound, retaining $r^{\mathrm{splittingThirdDegree}}$.
* `tendsto_normalized_actualSplittingRate` proves the normalized leading-error theorem `[(1+δ) rate * sum R_i - β_c r^(-α-1) sum r^{c_i} A_i]/(r^{-1}H)→0`, at the genuine actual source observables.

**Named inputs remain:** the true restored/mixed-cluster residual `hE`, absolute two-cluster control `hL`, signed leading-moment control `hA`, and the actual derivative/domain inputs. Those are the substantive HD+ or regime estimates in the paper; this packet does not establish them. `hE`/`hL`/`hA` are not free scalar declarations replacing the original `R_i`/`A_i`: both quantities are explicitly constructed from the actual splitting/module data. Nevertheless, the resulting classification is conditional FULL at this exact corrected normalized-leading/off-corner-derivative scope, not a counterproof of every source radius/model instance and not a completion of HD+/canonical probability.
