# I.5.22 conditional random-measure moment assembly — member m3

## Recommendation

**Recommend advancing I.5.22 from NOT FORMALIZED to PARTIAL, not FULL.** The packet proves a genuine weak-limit assembly and the chi-squared mass-moment identification. It does not construct the canonical cutoff empirical-measure laws, the chi-squared-mass CRT, or the integrated-superprocess law $\mathbb K$, and it does not derive the printed polynomial I.5.21 input at the bounded-continuous interface used here.

The main source-facing theorem is `PercLib.CriticalLRP.I522.corollary_I_5_22_of_moment_measure_inputs`. It concludes `Tendsto ν atTop (𝓝 K)` for laws on `FiniteMeasure E`; neither weak convergence nor a relabelled version of it occurs among its hypotheses.

## Actual source statement and direction correction

PDF p.81 / production `.scratch/source/paper-tex.txt`, lines 2407–2413 and 2461–2474, states
$$
\hat{\mathbb P}_{\beta_c,r}\!\left(
 \frac1{\hat{\mathbb E}_{\beta_c,r}|K|}
 \sum_{x\in K}\delta_{x/\sigma(r)}\in\cdot\right)
 \longrightarrow \mathbb K
$$
weakly as $r\to\infty$. The genealogy is a CRT whose mass is $\chi^2_1$; the motion is the Gaussian or truncated stable process according to $\alpha\ge2$ or $\alpha<2$. Theorem I.5.21 supplies the moment asymptotics and I.5.24 identifies the CRT distance-array moments in (I.5.33).

Thus the abbreviated assignment's sequence-indexed finite-cluster **tree distance-array** target is not the printed I.5.22. That distance-array statement belongs to I.5.24. This packet follows the PDF and keeps the random-measure/source-tree roles separate. Also, I.5.22 uses $\sigma(r)$ and the inverse size-biased first moment; a separate $\zeta^{-1}$ scaling does not occur in this corollary.

## Proved mathematical content

1. `integrable_and_integral_eq_of_tendsto_of_sq_bound` transfers a continuous, potentially unbounded first moment to a weak limit under a uniform second-moment bound. It pushes the probability laws forward by the functional and applies the checked `SwarmM4.integral_pow_eq_of_tendsto` clamping argument. This requires no boundedness or compactness of the functional.

2. `tendsto_of_tight_of_continuous_moment_tendsto` proves the noncompact moment method. Prokhorov compactness gives a further weakly convergent subsequence. For each finite monomial `f`, `Fin.append f f` supplies exactly its square. Convergence of that appended-square moment gives a finite uniform second-moment bound; the preceding theorem transfers every first moment to the subsequential limit. Moment determinacy identifies that limit, and the subsequence criterion proves weak convergence of the original sequence.

3. `tendsto_real_of_tight_of_continuous_moment_tendsto` implements the same argument for a real radius tending to infinity, with the tightness premise shown explicitly rather than inferred from one-dimensional marginals.

4. `corollary_I_5_22_of_moment_measure_inputs` specializes these steps to random finite spatial measures using `randomMeasureEvaluation`. Finite products of bounded-continuous spatial evaluations include mixed moments, and the constant test includes every total-mass moment.

5. `map_mass_eq_chiSquare_of_moments` identifies the mapped total-mass law as `gammaMeasure (1/2) (1/2)` from the exact `(2n-1)!!` moments. It uses production's proved chi-square moment determinacy, including nonnegativity after the map. Hence this is the square-of-a-standard-Gaussian mass process, not the scalar CRT length density.

## All extra premises, at their actual scope

The source-facing capstone exposes each of the following separately:

- **Outer carrier regularity:** `PseudoMetrizableSpace (FiniteMeasure E)`, `BorelSpace (FiniteMeasure E)`, and `FirstCountableTopology (ProbabilityMeasure (FiniteMeasure E))`, together with the inner Borel/outer-approximation assumptions. These are necessary for the particular Mathlib Prokhorov/Giry-topology interface. No claim is made that they are automatically synthesized for the canonical Euclidean carrier.
- **`hI524_moment_determinacy`:** every outer probability law with the same bounded-continuous mixed moments as `K` equals `K`. This is determinacy only, not weak convergence.
- **`hMomentTightness`:** tightness of the entire radius-indexed family of outer laws. No global tightness proof is supplied.
- **`hI521_integrability`:** every bounded-continuous mixed moment is integrable at every radius. Bochner's zero-on-nonintegrable convention is therefore not being used to fake moment convergence.
- **`hI521_moment_convergence`:** those moments converge to the corresponding moments of `K` as $r\to\infty$.
- The independent mass identification additionally takes **`hMassMoments`**, the exact odd-double-factorial moments of `K`'s total mass.

There are no input structures, global/custom axioms, hidden existential CRT data, or assumptions stating the target weak limit. No `sorry`, `admit`, or `native_decide` occurs in the source.

## Why this is not canonical FULL

Three bridges remain explicit and are not silently discharged:

1. **Polynomial-to-bounded-continuous localization:** the printed proof invokes polynomial tests in I.5.21 and standard moment-measure theory. The capstone consumes the bounded-continuous mixed-moment interface. That interface is sufficient and mathematically standard for this proof, but it is not presently derived from production's still-PARTIAL polynomial I.5.21 theorem on noncompact Euclidean space.
2. **Canonical data and CRT identification:** the theorem works for a candidate law `K`. It does not package or assert CRT existence as a theorem. The actual $\mathbb K$, formula (I.5.33), and its I.5.24 proof remain external to this packet. Nor is `ν` constructed from `SourceModelData`, the true cutoff size bias, clusters, or $\sigma(r)$; those normalizations must be preserved by the eventual model adapter.
3. **Regularity and tightness:** the explicit outer topological/Borel requirements and global tightness remain hypotheses. They are not replaced by scalar length results, a generic diagonal argument, or an unproved canonical instantiation.

Accordingly this is substantive conditional source machinery, not unconditional FULL and not a canonical-model instantiation. No source correction to the displayed constant or scaling is asserted here.

## Verification

Run:

```bash
bash /workspace/nucleus/work/projects/p-80652143d93744198f28e95ad14b4477/repo/.ultramath/smx9q905o/m3/build.sh
```

`build.sh` uses current production through `CRITICAL_LRP_PRODUCTION`, an own `-R`, import-matched `.olean`/`.ilean` outputs, and no package-wide build or production writes. Every file was checked under Lean 4.35.0 with:

```text
-DwarningAsError=true -DautoImplicit=false -Dweak.linter.mathlibStandardSet=true
```

The exact successful end-to-end output is `logs/rebuild.log`; per-file output is in `logs/Defs.log`, `logs/Main.log`, and `logs/Assembly.log`. Six principal declarations, including the capstone and chi-square mass theorem, have `#print axioms` output containing only `propext`, `Classical.choice`, and `Quot.sound`. `logs/source-sha256.txt` records the final source hashes.
