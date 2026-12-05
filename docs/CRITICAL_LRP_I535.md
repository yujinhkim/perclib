# Lemma I.5.35, arbitrary source norm: source comparison

## Verdict and environment

This packet formalizes the complete local-`L¹` statement of Lemma I.5.35 in both regimes,
including the identification of the comparison kernels with the production stopped displacement
laws. The capstone is
`PercLib.CriticalLRP.LevyAnalysis.I535.SourceSpace.lemma_I_5_35_sourceDisplacementDensity`
in `src/Source.lean`.

Production base: `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, Lean 4.35.0. Source: Hutchcroft,
arXiv:2508.18807v1, supplied PDF p.96; `.scratch/source/paper-tex.txt`, statement at lines
2894–2900 and proof at 2902–2928. This resumes, rather than restarts, the multi-module artifact
`.ultramath/smx5vv37h/m2/src/`; its inner-product Brownian component is retained in `Basic.lean`.

## Exact mathematical interface

For `M : SourceModelData`, the theorem takes a production
`R : SourceDisplacementRegime M`, the transience inequality
`min 2 M.α < (M.d : ℝ)`, and an arbitrary compact set `D` in
`EuclideanSpace ℝ (Fin M.d)`. It proves convergence at `atTop` to zero of

```
fun lam => ∫ x in D,
  |normalizedSourceDisplacementDensity R lam x - sourceGreen R x|
```

where the two branch expressions are written directly by dependent pattern matching in the
theorem statement:

* stable branch `R = .stable h`: normalization `lam ^ (M.α - M.d)` and the Green kernel
  `stableGreenEReal M.S M.hα h`;
* Gaussian branch `R = .gaussian G`: normalization `lam ^ (2 - M.d)` and
  `transportedGreenReal (matrixCovarianceMap G.covariance) ...`.

Thus the exponent is exactly `min{2,α}-d`, including its sign in the real-valued formula. The
normalized density is the real part of the `ENNReal` product of the scalar factor and the actual
production Radon–Nikodym derivative `sourceDisplacementDensity R` at `lam⁻¹ • x`. No homogeneous
Riesz-kernel ansatz is substituted for either Green function.

The only analytic dimension premise is transience, `min 2 M.α < d`. In the stable branch this
specializes to `α < d`; in the Gaussian branch it specializes to `2 < d`. These are the conditions
under which the corresponding Green kernels are locally integrable and are valid in the paper's
high-dimensional scope. `M.hd` supplies `Nonempty (Fin M.d)` internally, so no separate
nonemptiness hypothesis remains on the capstone.

### Retained source data, not added convergence hypotheses

A Gaussian regime `G` is part of the production definition of the source displacement law. It
contains `2 ≤ M.α`, the positive-definite covariance `G.covariance`, eventual finiteness of the
gyration numerator, and convergence of the actual normalized cutoff covariance matrices to that
covariance. These identify which source Gaussian law is being discussed; they are not assumptions
of AC, ODE, heat-kernel convergence, stopped-density identification, or the local-`L¹` conclusion.
The stable regime carries only `M.α < 2`. There is no arbitrary norm premise beyond the literal
`M.S : SourceNormData M.d`, whose unit metric ball has volume one.

There are no retained `hac`, `hae`, measurability, source-shaped-limit, process-coupling, or
compact-domination hypotheses. No clause of Lemma I.5.35 remains as a premise or unfinished proof.

## Stable branch: actual arbitrary norm and stopped law

`Defs.lean` constructs `SourceSpace M.S` with norm literally `M.S.ρ`, not the Euclidean norm.
`Measure.lean` and `Fourier.lean` transport this space by the identity linear equivalence to the
Euclidean Fourier carrier. The theorem `sourceModel_piOneE` identifies `piOneE M.S M.α` with the
production `sourceNormPiOne (sourceModelRadius M) M.α volume`. The Haar transport has Jacobian one
by construction, and `haar_ball_zero_one` uses `SourceNormData.unitBall_volume`; consequently the
extra-jump rate is exactly `lam ^ (-α)`, with no missing volume factor.

The Process/Scaling/Coupling modules prove coercivity by two-sided comparison of norms, Fourier
time decay, the exact transition scaling law, and the finite extra-jump no-jump coupling. The norm
comparison is used only for analysis after transport: it never replaces the source radius in the
cutoff measures. The Joint/Green/Local modules construct jointly measurable RN representatives,
prove the complete killed-clock identity, and apply time-space dominated convergence. In
particular, `lemma_I_5_35_stable_sourceNorm` already gives the full compact-set limit, not merely
fixed-time convergence or compact Green finiteness.

The final source identification was repaired in this submission:

* `sourceStableDisplacementLaw_eq_piOneE_mixture` identifies the distinguished production stable
  law with the exponential-time mixture of the transported unit-cutoff transition laws by
  characteristic-function uniqueness;
* `stableKappaEJointDensity_eq_sourceDisplacementDensity` identifies their volume densities a.e.;
* `stableScaledKappaEReal_eq_sourceStableScaledDisplacementReal_ae` pulls that identity back under
  dilation for every `lam > 0`;
* `lemma_I_5_35_sourceStableDisplacementDensity` transfers the actual arbitrary-source compact
  limit to `sourceDisplacementDensity`.

The proof uses finiteness supplied by the probability-law and compact time-space estimates when
converting lintegrals to real integrals. It does not use `ENNReal.toReal ⊤ = 0` as a mathematical
shortcut.

## Gaussian/Brownian branch: covariance transport and exact Jacobian

The completed `Basic.lean` proves the isotropic compact-`L¹` resolvent/Green limit and transports it
by an arbitrary invertible covariance square root. For a positive-definite matrix `Σ`, the map is
`matrixCovarianceMap Σ`, induced by `CFC.sqrt Σ`. The density factor is literally
`|det(matrixCovarianceMap Σ)⁻¹|`. `withDensity_matrixCovarianceKappaReal` identifies the resulting
volume density with `expGaussianMixture (multivariateGaussian 0 Σ)`, and
`map_matrixCovarianceRoot_stdGaussian` identifies that Gaussian with the actual covariance matrix.

The new source-side declarations are:

* `sourceGaussianDisplacementDensity_eq_transportedKappaReal_ae`: uniqueness of densities with the
  same `volume.withDensity` law identifies the production RN derivative with the transported real
  representative a.e.;
* `sourceGaussianScaledDisplacementReal_eq_transportedBrownianScaled_ae`: dilation preserves this
  identification for every positive `lam`, including the covariance determinant factor;
* `lemma_I_5_35_sourceGaussianDisplacementDensity`: every compact set has the source Brownian
  local-`L¹` limit with the transported Green kernel.

No inner-product norm is assigned to `M.S.ρ`. The Brownian regime uses only the covariance of its
Gaussian transition law, exactly as in the source proof; its covariance transport is not presented
as a stable-process norm transport.

## Printed (I.5.53) normalization

As recorded in the resumed accepted comparison, the first displayed superscript on `p` in
(I.5.53) is typographically inconsistent with the following prose. This packet implements the
actual `PiLam` family and the second equality: the scaled stopped density is
`exp(-lam^(-α)t)` times the `PiLam` transition density. It does not silently alter the process or
clock to match the stray printed superscript.

## Validation

Run `./build.sh`. It sequentially runs the required focused command for every one of
`Defs`, `Basic`, `Measure`, `Fourier`, `Process`, `Scaling`, `Coupling`, `Joint`, `Green`, `Local`,
and `Source`, with

```
lake env lean -R <member>/src -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true -o <member>/build/olean/Module.olean \
  <member>/src/Module.lean
```

Logs are in `build/`. No package-wide or concurrent build is run. Every principal declaration has a
`#print axioms` report; after the final rebuild every report contains only `propext`,
`Classical.choice`, and `Quot.sound`. There are no `sorry`, `admit`, `native_decide`, or custom
axioms in the source files. The capstone retains only the documented source-regime data and
transience inequality.


## Production integration

The complete eleven-module development is integrated under `PercLib/CriticalLRP/LevyAnalysis/I535/`, with internal imports rewritten to the production package path. A clean package-target build checks the dependency chain; strict focused elaboration of the capstone repeats the accepted audit.
