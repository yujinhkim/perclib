# I.5.21 conditional monomial assembly — m5

## Scope recommendation

**Retain PARTIAL for the full numbered row.** This packet proves a new, source-normalized conditional capstone for arbitrary finite families of signed monomials, in both stable and Brownian regimes. It also supplies the exact arbitrary-edge atlas/convolution interfaces. The full printed theorem additionally quantifies over arbitrary real polynomials; a finite-monomial expansion and linearity assembly for those polynomials is not proved here. No unconditional canonical-model instantiation is claimed.

The final monomial capstones are:

* `source_stable_scaled_monomial_tendsto_of_I544`;
* `source_brownian_scaled_monomial_tendsto_of_I544`;
* `source_scaled_monomial_tendsto_of_unscaled`;
* `source_scaled_monomial_isLittleO_of_tendsto`.

They conclude convergence of the actual scaled cluster-monomial expectation at `M.cutLaw r`, divided by `(Ê_r|K|)^(n-1) E_r|K|`, to the signed nonplane tree coefficient. The separate little-`o` theorem gives the printed `(coefficient ± o(1))` form.

## Source checked and normalization correction

Read `attachments/i-want-you-to-ljpx/tom1.pdf`, especially PDF pp. 79 and 90–92, and `.scratch/source/paper-tex.txt` lines 2373–2387 and 2715–2772. The induction uses the unscaled display

`E Σ_x ∏ P_i(x_i) = (A ± o(1)) σ^p (Ê|K|)^(n-1) E|K|`

in (I.5.44)–(I.5.46), whereas the theorem statement uses `P_i(x_i/σ)` and only the mass prefactor `(Ê|K|)^(n-1) E|K|`. An early internal adapter that mixed these two was corrected and was not submitted. Final files explicitly separate `sourceInductionMoment` from `sourceScaledMoment` and prove exact homogeneity at the tuple sum, cutoff integral, normalizer, ratio, and limit levels.

The stable indices are `a=(n+1)α`, `b=p+(2n-1)α`; Brownian uses `a=2(n+1)`, `b=p+2(2n-1)`. The Brownian driver retains exactly `q(S)=0`. Signed coefficients may be zero or negative. The source's two exclusions in `S'`, its exact colour multiplicities, and the unit-ball bridge weights are unchanged.

## New compiled mathematics

### `Defs` / `Assembly`

* Defines arbitrary finite-type coefficient families, `(n,p)` lexicographic descent, lower-limit interfaces, and both signed splitting drivers.
* `tendsto_of_normalized_derivative_induction` proves the full strong induction from the I.5.44 derivative step. At a current family, only lower-order normalized limits are supplied to its universally quantified driver. The current/final cluster limit is not an input.
* Conditional I.5.27 enters only as `|F| ≤ C H` normalized domination, used by I.5.26 to absorb the homogeneous error.
* `isLittleO_of_normalized_derivative_induction` and `isLittleO_of_tendsto_div` supply the exact signed little-`o` conclusion.

### `Regimes`

Proves both specializations with the exact indices, denominators, and Brownian bridge-degree restriction. These are proofs of the recurrence/ODE assembly, not recurrences relabelled as asymptotics.

### `SourceDefs` / `SourceAssembly`

* `scaledClusterMonomial` is the ordered signed tuple sum over `M.V`; repeated indices remain, and the indicator is exactly membership of every tuple entry in `cluster ω 0`. Its `tsum` totalization is documented, not used as an integrability proof.
* `sourceInductionMoment` and `sourceScaledMoment` integrate this observable against the actual `M.cutLaw r`, respectively at scale one and at `I527.i527Scale M r`.
* `sourceUnscaledNormalizer` and `sourceScaledMassNormalizer` preserve the two distinct printed normalizations.
* `signedTreeCoefficient` uses the real `I521.SignedDiagram.positionIntegral`, one representative per `RTree.swapOrbits` class, leaf-only tests, root parent zero, and no internal-vertex weight. Arbitrary finite index types are handled by transporting `RTree.LT` through `RTree.LTEquiv (Fintype.equivFin ι)`.
* `ballSplitWeight` is the literal integral of the selected bridge monomials over the supplied source ball.
* `scaledClusterMonomial_of_familyDegree_zero` proves all leaf tests are one at degree zero.

### Explicit atlas and convolution

* `stableKernelReplacement` is `κ * 1_B * κ`; `brownianKernelReplacement` is `κ * κ`, using production's real `TreeRecurrence.conv`.
* `replacedVertexWeight` uses the accepted arbitrary intrinsic-tree `vertexChart`, replaces exactly one `RTree.Pos t` edge, retains every other edge once, and preserves every signed leaf test.
* `StableVertexAtlasEquation` and `BrownianVertexAtlasEquation` expose the exact per-tree edge-summed recurrences with `Fintype.card (RTree.Pos t)`.
* `card_pos_fullyLabelled_fin` proves this edge count is exactly `2n-1`.
* `replacedVertexWeight_self` proves that replacing by the unchanged kernel restores the original charted integrand.

### Exact rescaling

`continuumMonomialEval_smul`, `scaledClusterMonomial_homogeneous`, `sourceMonomialMoment_homogeneous`, `source_unscaled_ratio_eq_scaled`, and `source_scaled_monomial_tendsto_of_unscaled` prove the passage to the printed scaled statement. Cancellation requires only eventual nonzero `σ`; no nonzero-cluster-coefficient assumption occurs.

## Every remaining input

The conditional capstones display all of these hypotheses; none is asserted proved on the canonical model.

1. **Regular variation (`D`).** Positive regularly varying data for each unscaled source normalizer at the stable/Brownian index above. For the final little-`o` helper, corresponding data for the scaled mass normalizer.
2. **Differentiability (`hderiv`).** The unscaled real cutoff-law moment has the supplied derivative on `(0,∞)`. This still requires the source summability/infinite-volume Russo support; the packet does not assume an infinite Russo identity separately.
3. **Normalized domination (`hI527`).** Some finite `C` for each family bounds `|F| ≤ C H` eventually. Production's conditional I.5.27 is at the actual absolute-valued source scale, but the Bochner/signed/ENNReal conversion and finiteness needed to feed this exact real interface remain to be connected. No target asymptotic is taken from I.5.27.
4. **Boundary ratios (`hBoundary`).** The `n≤1` or `p=0` cases, including I.4.20/I.5.14 and their identification with the one-edge/constant signed tree coefficients. The packet does not claim those still-partial inputs are proved.
5. **I.5.44 derivative drivers (`hI544`).** Folded unscaled derivative ratios, universally quantified over coefficients with exactly the proved lower-order limits. Stable and Brownian terms retain their original splitting weights. Deriving this from the still-partial I.5.28/I.5.29 and the mixed-window/HD+ errors remains external.
6. **Signed tree recurrence (`hTree`).** The signed nonplane coefficient satisfies I.5.45/I.5.46. What remains is to derive it from production's ordered-graph I.5.30 via the supplied arbitrary-edge replacement equations: canonical enumeration, root-cut splitting, real Fubini/integrability, convolution insertion, unit-ball change of variables, and the exact `N(S)` grouping. The atlas equations themselves are not relabelled as that proof.
7. **Eventual nonzero scale (`hσ`).** Needed only to cancel the common power in the unscaled/scaled ratio identity.
8. **Arbitrary polynomials.** A finite expansion into these linear-form monomials, linearity of the cluster expectation and signed tree integral, and summation of the scaled limits are not formalized. This is the reason not to promote the full printed row.
9. **Concrete kernels/model.** `μ`, `B`, and `G` remain parameters. No canonical superprocess, canonical excursion measure `N`, or canonical-model imitation is constructed.

## Verification

Production base `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, current uncommitted production sources (read-only), Lean 4.35.0. No production/sibling file was changed; no checkout/reset/pin change, package-wide build, lake clean, commit, or push was run.

Run from this directory:

```bash
bash build.sh
```

The script uses production Lake, own `-R`, own `I521M5` import root, import-matched outputs under `.scratch/I521M5`, and exactly

```text
lake env lean -DwarningAsError=true -DautoImplicit=false -Dweak.linter.mathlibStandardSet=true <file>
```

with the required `-R` and `-o` arguments. It serially checks `Defs`, `Assembly`, `Regimes`, `SourceDefs`, `SourceAssembly`, `SourceScaling`, `Capstone`, and `Audit`. The exact successful final log is `logs/build.strict.log`; status was zero. `logs/axioms-audit.log` reports only `propext`, `Classical.choice`, and `Quot.sound` for every substantial export.

There is no `sorry`, `admit`, `native_decide`, custom/global axiom, `hTarget`, unsafe cutoff family, or final-cluster-limit premise in the packet.
