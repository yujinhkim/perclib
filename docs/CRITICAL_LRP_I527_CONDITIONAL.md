# I.5.27 conditional assembly — member m6

## Ledger recommendation

**Recommend FULL for I.5.27 at precisely the conditional scope below, not unconditional FULL.** If the ledger row is intended to track only an unconditional canonical-model theorem, it must remain PARTIAL. This packet supplies a substantive compiled target assembly, not a relabelled wrapper.

The general capstone is `PercLib.CriticalLRP.I527.source_monomial_eventually_le_of_I514` and the literal four-way source adapter is `source_monomial_eventually_le_hdplus_of_I514`, both in `I527M6/Capstone.lean`.

## Source-faithful target

For every `n ≥ 1`, ordered family `P₁,…,Pₙ` of source monomials of total degree `p`, and `ε > 0`, the capstone gives a single positive `C`, independent of `n`, `p`, and the monomials, such that eventually

`E[Σ_{x₁,…,xₙ∈K} Πᵢ |Pᵢ(xᵢ)|] ≤ (1+ε) C^(n+p) n! p! (σ(r)^p (Ê|K|)^(n-1) E|K|)`.

The left side is `i527MonomialMass`: an actual `clusterWeightedSum` integrated against `M.cutLaw r`, allowing repeated indices. The right side is `i527NormalizedBound`:

- `i527FirstMoment = (M.cutMoment 1 r).toReal`;
- `i527SizeBiasedMean = (M.cutMoment 2 r).toReal / (M.cutMoment 1 r).toReal`;
- `i527Scale = (LevyAnalysis.sourceScaleE M r).toReal`, hence the actual Definition-I.5.16 scale `r` when `α < 2` and `√ξ₂²` when `α ≥ 2`.

`UnitSourceMonomial` requires `M2.dot u u = 1` for every ordered linear direction. This is essential: production `SourceMonomial` permits arbitrary vectors, and a uniform constant is false without the source's unit normalization. Degree zero and positive degree are proved separately.

## Explicit conditional inputs

The ordinary named phase inputs are `M.SubcriticalFiniteMean` and `M.uncutMean M.betaCrit = ⊤`.

The general volume alternative is exactly the production I.4.20 three-alternative interface:

1. `3α < d`; or
2. `d = 3α` and `Hydro M`; or
3. the finite open-triangle condition, `(M.nablaTail r).toReal → 0`, and the named nonnegative `CriticalVolumeTail` envelope.

The literal adapter instead takes `HDplus M`, together with the named implication that a finite open triangle supplies the `CriticalVolumeTail` envelope in the Case-2/Case-3 triangle branches. It derives the three alternatives by `i420_phase_of_HDplus`.

The only new intermediate premise, named `hI514` in the theorem type, is the following **single-direction, single-cluster even-moment upper estimate**. There is `A > 0` such that for every integer `p ≥ 1`, every unit `u`, and every `ε > 0`, eventually

`(M2.displacementMoment M p r u).toReal ≤ (1+ε) A^p (2p)! σ(r)^(2p) (M.cutMoment 1 r).toReal`.

This is strictly narrower than I.5.27: it contains no ordered tuple, no general monomial, no higher-point cluster sum, and no factorial comparison in `n`. For `α ≥ 2`, it is the upper consequence of Proposition I.5.14 with `A = 1/2`. For `α < 2`, it is the upper consequence of that proposition's neighbourhood-of-zero exponential-generating-function statement, with a common choice on the unit directions. **The packet does not prove or instantiate `hI514`, and does not claim canonical-model I.5.14 coverage.**

`hsub`, `htop`, and `A` are no wider than the documented proof-gap consumption described above. No assumption is a renamed ordered-monomial conclusion.

## Regime accounting

The literal `HDplus` adapter covers all four source alternatives. Its fourth clause remains `d = 3α < 6` with `Hydro`, not a silently enlarged hypothesis.

The general three-alternative capstone also covers `d = 3α ≥ 6` with `Hydro` whenever the same explicit `hI514` and criticality inputs are supplied. This records the requested split rather than discarding it. It does **not** derive the stronger even-spatial estimate from the weaker Proposition-I.5.3 gyration statement, and is therefore a conditional extension, not a claim that the literal four-way `HDplus` includes this regime.

## Compiled proof content

- `Assembly.lean` independently rebuilds the degree-zero I.4.20 assembly and ratio-to-eventual-upper-bound argument.
- `Flat.lean` independently rebuilds flattened AM–GM over all `p` ordered linear factors and product-space Cauchy–Schwarz. It retains the actual directional `2p` moments rather than introducing an additive-envelope loss.
- `Positive.lean` repairs and checks the former unsubmitted draft: the actual `cutLaw`/cardinality-moment identity, the dependent direction family, finite real conversion, and arbitrary-order spatial finiteness at positive radius.
- `Algebra.lean` proves the natural-power I.4.20 normalization, the square-root product identity for the volume/spatial scales, and the factorial estimate with `A^p` retained.
- `PositiveAssembly.lean` intersects the finitely many directional bounds, proves all `toReal` conversions with genuine finiteness, and sums weights averaging to one. Its explicit uniform constant is `C = 2 * max 4 (4 * sqrt (2*A))`.
- `Capstone.lean` combines the two degree branches and converts the eventual uniform bound to the source's arbitrary-`ε` form.

The proof uses volume order `2n-1`, whose I.4.20 coefficient `VolumeMoments.M (2n-2)` is the source's `(4n-5)!!`; there is no factorial off-by-one. No restoration/Russo identity or I.5.28/I.5.29 conclusion is asserted.

## Verification

Run from any directory:

```bash
bash /workspace/nucleus/work/projects/p-80652143d93744198f28e95ad14b4477/repo/.ultramath/smx9p1fdo/m6/build.sh
```

or set `CRITICAL_LRP_PRODUCTION` to the current production worktree. The script uses the current production Lake environment, own `-R`, a separate `I527M6` import root to avoid shadowing production `PercLib`, and import-matched `.olean`/`.ilean` outputs. It runs no package-wide build and modifies no production file.

Every module is checked with Lean 4.35.0 and:

```text
-DwarningAsError=true -DautoImplicit=false -Dweak.linter.mathlibStandardSet=true
```

The full script was run successfully against production revision `02feb43807cc159ad3ae2fb37bae8b8dfab7a480` and its current integrated files. `logs/rebuild.log` is the exact end-to-end log; `logs/Main.log` contains 23 principal axiom audits. Every reported declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`. `logs/rebuild.log` contains all 49 reports from the complete rebuild. `logs/source-sha256.txt` records the final source hashes. A command scan found no `sorry`, `admit`, `native_decide`, custom/global axiom, or `sorryAx` in the packet/audit output.

## Remaining unconditional obstacle

A final unconditional I.5.27 theorem still requires the actual directional even-spatial estimate `hI514` (the substantive remaining I.5.14/I.5.18 content) and, for the triangle branches, the named critical-volume-tail envelope. This packet deliberately stops at that source-declared conditional assembly and does not promote the still-partial Proposition I.5.14 or claim an unconditional canonical witness.
