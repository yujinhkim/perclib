# I.5.33 uniform truncation core — PARTIAL, not FULL

## Scope

This packet proves the analytic truncation/limit-interchange step in the proof
of Hutchcroft's Lemma I.5.33 (arXiv:2508.18807v1, statement at
`paper-tex.txt` lines 2799–2809; proof at lines 2997–3003).
It does **not** construct the canonical excursion measure, instantiate the
percolation laws, or claim a FULL numbered row.

The exported theorem is

`PercLib.CriticalLRP.LevyAnalysis.I533.exists_innerLimits_and_iteratedLimit_of_uniform_truncation`.

For real-valued `U s r` and truncations `T k s r`, it assumes:

1. `T k → U` uniformly in `(s,r)`;
2. for each `k,s`, the inner limit `T k s r → a k s` exists;
3. for each `k`, the outer limit `a k s → b k` exists;
4. `b k → c`.

It constructs `L s` and proves both `U s r → L s` for every fixed `s` and
`L s → c`. Thus it includes the source's parenthetical existence assertion for
all internal limits, rather than only the final iterated-limit display.
The scale/radius types and filters are arbitrary (with `NeBot lR`), so eventual
source domains and positive-real subtypes can be used without extending the
hypotheses to small radii.

## Proof

Uniform approximation makes `T k` uniformly Cauchy. For fixed `m,n,s`, choose
a radius at which both `T m s` and `T n s` are close to their respective inner
limits. The four-term distance estimate shows that the inner limits `a k` are
uniformly Cauchy. Completeness of `ℝ` constructs their pointwise limit `L`.
`UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto` upgrades this to uniform
convergence in `s`. Two applications of
`TendstoUniformly.tendsto_of_eventually_tendsto` then give respectively the
untruncated inner limits and the final outer limit. No diagonal subsequence or
extra product-filter convergence is assumed.

## Exact remaining clauses to FULL I.5.33

The following are **not** supplied or renamed as new source conclusions:

1. **Actual functionals.** Identify `U` and `T` with the source's
   `η(R)⁻¹`-normalized expectations for
   `g(μ_R(ℝ^d))(μ_R[φ])^n` and rigorously chosen `ψ_k` truncations, including
   the fact that `φ` in I.5.33 is only bounded, not compactly supported.
2. **Uniform expectation truncation.** Derive the uniform distance estimate
   from genuine I.5.32 tightness together with the necessary weighted
   bad-event/moment control. Probability tightness alone does not bound every
   product occurring when `g(μ_R[ψ_k])` is supported but the untruncated mass
   is large. No additional rate is asserted here.
3. **Truncated percolation limits.** Supply the actual fixed-scale inner and
   outer limits from I.5.37/I.5.36, including arbitrary-`n` coding, all
   normalizing-moment identities, and their finite-moment hypotheses.
4. **Canonical side.** Construct or identify canonical `N`, prove convergence
   of its `ψ_k`-truncated functionals to the displayed untruncated canonical
   functional, and use the support-away-from-zero hypothesis to exclude the
   infinite mass of `N` at the zero measure.
5. **Source domain.** Assemble these estimates uniformly on every eventual
   domain needed for all fixed `s>0`, with the exact source normalization and
   no finite-window replacement of the uncut law.

Accordingly this is a compiled conditional analytic component, **not a FULL
I.5.33** and not a ledger promotion. No source error or counterexample is
claimed.

## Verification

Run `./build.sh` in this directory. It writes only under this member directory
and performs no package-wide build. The main check is the required focused
command with production Lean 4.35.0, private `-R`, strict options, and the
import-matched `out/PercLib/CriticalLRP/LevyAnalysis/I533/Basic.olean` output.
The audit uses the same flags in a Lake environment with the member output put
first on `LEAN_PATH`, so it does not require prior production integration.

`out/strict-basic.log` is empty on success. `out/axioms-audit.log` reports only
`propext`, `Classical.choice`, and `Quot.sound`. The source contains no `sorry`,
`admit`, `native_decide`, or custom axiom.
