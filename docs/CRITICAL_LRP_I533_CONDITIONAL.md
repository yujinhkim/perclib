# I.5.33 conditional source assembly (m7)

## Outcome and ledger recommendation

**Recommendation: FULL for I.5.33 at precisely the conditional scope of
`PercLib.CriticalLRP.LevyAnalysis.I533.lemma_I_5_33_conditional`.**  This is a
new substantive compiled target assembly, not a relabelling of the analytic
core.  It does **not** construct the canonical measure or claim unconditional
model instantiation, and it does not assert that the remaining hypotheses have
been proved elsewhere.

The deliverable is a drop-in replacement for production
`PercLib/CriticalLRP/LevyAnalysis/I533/Basic.lean`.  The existing theorem
`exists_innerLimits_and_iteratedLimit_of_uniform_truncation` is retained
verbatim and independently rebuilt, so the previous PARTIAL component is
preserved.  All new definitions are in `Basic.lean`, as required.

## Source statement checked

The source is `paper-tex.txt` lines 2799--2809 (statement) and 2997--3003
(proof).  With `U` denoting the exported `cutoffExpectation`, the capstone
produces `L : ℝ → ℝ` such that for every fixed `s > 0`

```
Tendsto (fun R : ↥(Set.Ici 1) => U s R.1) atTop (𝓝 (L s))
```

and, along the ordinary real filter `atTop`, `L s` converges to
`canonicalExpectation N g φ n`.  The radius subtype is the actual eventual
source domain `R ≥ 1`; it is not a finite-window limit.  The outer filter is
also the unrestricted real limit, not merely a limit along a hand-picked
subsequence.

The definitions make every scale and functional explicit:

* `scaledClusterMeasure M R ζ ω` is `ζ⁻¹` times the pushforward of counting
  measure restricted to `cluster ω 0`, under `x ↦ R⁻¹ • toVec x`.
* `cutoffExpectation` integrates against the actual loop-safe law
  `M.cutLaw (σInv (s * R))` and multiplies by `(η R)⁻¹`.
* The untruncated observable is literally
  `g (totalMass μ) * (pairing μ φ)^n`.
* The `k`th truncation is
  `g (pairing μ (ψ k)) * (pairing μ (fun x => φ x * ψ k x))^n`;
  both its mass test and spatial test have the compact-support form required
  by I.5.37.
* `canonicalExpectation` and `truncatedCanonicalExpectation` integrate exactly
  those observables against the supplied canonical measure `N`.

Two additional proved identities check the source normalization rather than
relying on the names: `integral_scaledClusterMeasure` gives the exact `ζ⁻¹`
factor for every continuous test, and `totalMass_scaledClusterMeasure` proves
`totalMass μ_R = ζ⁻¹ |K|` for every finite cluster.  Thus, under the existing
critical-extinction/finite-cluster input used to interpret the ordinary source
expectation, there is no silent change of mass or cutoff law.

The theorem is universally quantified over the displayed functions because
its explicit conditional hypotheses already refer to them.  Source-instantiation
uses the paper's compactly supported `g` vanishing near zero, bounded
nonnegative continuous `φ`, and an increasing compactly supported bump sequence
`ψ_k` equal to one on radius-`k` balls.  No extra assumption about those test
functions is needed by the analytic interchange itself.  Degree zero is not
omitted: Lean's `x ^ 0 = 1` covers it uniformly.  Supplying the truncated
I.5.37 input at `n=0` still requires the existing sharp-level division input;
this packet does not pretend that moment tightness alone supplies it.

## Exact remaining inputs (nothing is hidden)

The capstone has the following named hypotheses.

1. **`hWeightedUniform`.**  The truncated cutoff expectations tend uniformly
   to the untruncated expectation on the product `s,R ≥ 1`.  In metric form,
   for every `ε>0` there is `K` such that for all `k≥K` and all `s,R≥1`, the
   untruncated/truncated distance is `<ε`.  The threshold is independent of
   both `s` and `R`.  This is the actual weighted uniform-truncation interface,
   not probability tightness alone.

   Discharging it from I.5.32 still requires normalized-expectation control of
   the change in both the mass weight and the spatial monomial, including the
   necessary moment control on escape/bad events and the source's total-mass
   cap.  No such derivation or numerical rate is claimed here.

2. **`hWeightedFixed`.**  For each fixed `s>0`, truncation is uniform in
   `R≥1`.  Its threshold may depend on that fixed `s` and on `ε`.  This narrower
   radius-only interface is needed for the source's parenthetical assertion
   when `0<s<1`; the global estimate at `s≥1` alone would not prove it.
   Conversely, no uniform-in-`s` estimate on all of `(0,∞)` is assumed.

3. **`hTruncatedI537Inner` and `hTruncatedI537Outer`.**  For every `k`, the
   actual truncated percolation expectations have fixed-scale inner limits
   `A k s` for every `s>0`, and those limits tend on `s≥1` to the exact
   `k`th canonical truncation.  These are the truncated I.5.36/I.5.37 inputs,
   including arbitrary `n`, all denominator/moment requirements, and the `n=0`
   sharp-level case; they are not replaced by generic weak convergence.

4. **`hCanonicalN`.**  The canonical-`N` integrals of the displayed truncated
   observables converge to the displayed untruncated canonical integral.  This
   keeps canonical identification and integrability on the other side of the
   limit visible.  Canonical tightness or a generic dominated-convergence claim
   is not treated as a proof of this input.

No hypothesis is the final untruncated iterated limit, and no structure packs
that conclusion into a field.

## What is newly proved

`exists_limit_of_radius_uniform_truncation` supplies each radius-only limit.
`exists_innerLimits_and_iteratedLimit_on_sourceDomain` performs the actual
domain assembly:

* on `s,R≥1`, the retained uniform-truncation core constructs `Lc`;
* at every positive `s`, the radius-only result constructs the internal limit
  `L s`;
* uniqueness of limits proves `L s = Lc s` for `s≥1`;
* the cofinal map `s ↦ max s 1`, from real `atTop` to the subtype `Ici 1`,
  transfers the outer limit back to real `atTop`.

There is no diagonal subsequence, product-filter strengthening, finite-window
replacement, or assertion of uniform truncation through `s=0`.  The source
capstone is then obtained by instantiating this result with the actual
percolation and canonical functionals above.

## Verification

`./build.sh` runs only the focused command below from the current production
Lake environment (Lean 4.35.0), with private `-R` and import-matched output;
it performs no package-wide build and writes only inside this member
directory.

```bash
lake env lean -R "$OWN/src" \
  -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true \
  -o "$OWN/out/PercLib/CriticalLRP/LevyAnalysis/I533/Basic.olean" \
  -i "$OWN/out/PercLib/CriticalLRP/LevyAnalysis/I533/Basic.ilean" \
  "$OWN/src/PercLib/CriticalLRP/LevyAnalysis/I533/Basic.lean"
```

The reproducible exact output is `out/strict-source-assembly.log`, and the
complete console transcript is `out/build-console.log`.  The final strict run
succeeded with no warnings or errors.  It prints six `#print axioms` audits:
the retained core and all five new substantial theorems.  Every audit contains
only `propext`, `Classical.choice`, and `Quot.sound`.  The source contains no
`sorry`, `admit`, `native_decide`, global axiom, or custom axiom; the build
script checks the forbidden tokens and fails if any are found.

Production remained read-only.  Its base is still
`02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, and the unrelated
`.github/workflows/lean.yml` modification was not touched.  Current production
files, including the uncommitted integrated packages, were used.

After integration, the coordinator should retain this conditional FULL scope
in `docs/CRITICAL_LRP_COVERAGE.md`, linking this report for the four remaining
families of named inputs.  It should not rewrite that entry as unconditional
construction of canonical `N` or as a proof of weighted I.5.32 moment control.
