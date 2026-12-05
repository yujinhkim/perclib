# I.5.18 gap report — PARTIAL

## Result

`PercLib/CriticalLRP/Analysis/GyrationMoments/I518/MomentComparison.lean`
proves a new source-faithful component of the deferred Case-2/Case-3 argument,
at the actual normalized cutoff law `M.cutLaw r`.  Writing

```
A_j = (M2.displacementMoment M j r u).toReal
  = I518.SourceModelData.higherMoment M j r u,
```

the main exports are:

- `tsum_weighted_first_pow_le`: arbitrary nonnegative weighted lattice sums
  satisfy `A_1^(n+1) ≤ A_(n+1) * A_0^n`, assuming summability of the
  zeroth and top weighted sums.  The proof is infinite weighted Hölder, with
  an explicit proof that these two summability assumptions give summability
  of the first moment.
- `SourceModelData.higherMoment_first_pow_le`: the same inequality for the
  exact cutoff two-point weighted sums, assuming
  `M.cutMoment 1 r ≠ ⊤` and
  `M2.displacementMoment M (n+1) r u ≠ ⊤`.
- `SourceModelData.normalized_higherMoment_le`: under the additional
  assumption `0 < A_0`, proves
  `A_0 * (A_1 / A_0)^(n+1) ≤ A_(n+1)`.

This is exactly the first, deterministic Hölder inequality in source display
(I.5.28), for every integer order.  No finite-window law replaces `M.cutLaw`;
no total-volume moment is substituted for a displacement moment; no I.4.20 or
I.5.18 asymptotic is used as an input.

## What is not proved

I.5.18 remains **PARTIAL**.  In particular, this submission does not prove
`Lemma_I_5_18_statement M p u`, namely the ratio-one asymptotic between the
`p`-th directional-moment derivative and `higherODERhs` for every `p ≥ 1`,
`HDplus M`, and `u ≠ 0`.

The remaining clauses are:

1. Finiteness of arbitrary directional cutoff moments from the source
   hypotheses.  The main comparison retains the necessary top-moment
   finiteness hypothesis; ordinary I.4.20 volume moments do not discharge it.
2. Genuine arbitrary-order spatial Russo differentiation and exchange for the
   infinite cutoff expectation, followed by mass-transport conversion to the
   source's two-cluster expression.  Existing truncated spatial Russo results
   do not supply this under `HDplus M` alone.
3. The Cases-1/4 mixed-window and odd-remainder estimates, including the
   required `o(|B_r| A_0 max(A_p, r^(2p) A_0))` bound and a valid treatment of
   the critical dimension.  The accepted counterexample to the literal
   two-alternative I.5.10 is not used.
4. The deferred Case-2/Case-3 signed error displays (I.5.25)–(I.5.27), their
   little-o convolution estimates, and the transfer from radial error control
   to every directional ratio.  This submission proves only the initial
   Hölder comparison in (I.5.28), not the subsequent asymptotic lower bounds
   `r^((p+1)α)` or `r^(2(p+1)) (log r)^p`.
5. Final assembly of the exact trinomial driver into the ratio-one ODE.  The
   existing parity/trinomial algebra and normalized lattice-ball Riemann
   asymptotic are separate components and do not close these percolative
   inputs.

## Checks

The final file was checked from production with its own root and
import-matched output paths using:

```
lake env lean -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true -R "$OWN" \
  -o "$OWN/PercLib/CriticalLRP/Analysis/GyrationMoments/I518/MomentComparison.olean" \
  -i "$OWN/PercLib/CriticalLRP/Analysis/GyrationMoments/I518/MomentComparison.ilean" \
  "$OWN/PercLib/CriticalLRP/Analysis/GyrationMoments/I518/MomentComparison.lean"
```

The check exited 0.  `moment-comparison-strict.log` and its copy
`moment-comparison-axioms.log` record `#print axioms` for all five substantial
exports.  Every report is exactly `propext`, `Classical.choice`, and
`Quot.sound`.

No package-wide build was run.  Production, siblings, the toolchain, and
workflow files were not modified.  No `sorry`, `admit`, `native_decide`, custom
axiom, dependency edit, commit, push, or PR was used.
