# Corollary I.4.14 — source comparison and FULL scope

## Source checked

The target is Corollary I.4.14 on supplied PDF page 42 of Tom Hutchcroft,
*Critical long-range percolation I: High effective dimension*, arXiv:2508.18807v1.
The statement and proof were checked against production `.scratch/source/paper-tex.txt`
lines 1141–1159 and the HD alternatives on PDF page 9. The supplied PDF has SHA256
`c6fa1e85ebe807d99d03417030eb6b6b8e153bd4b357b60c4e6538cc921e22a3`.
Production is read-only at HEAD `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, Lean 4.35.0.

## Main declaration: FULL Corollary I.4.14

`CriticalLRPI414.corollary_I_4_14` in `I414.lean` proves, for every arbitrary normalized
`SourceModelData M`,

```lean
M.SubcriticalFiniteMean → M.uncutMean M.betaCrit = ⊤ → HD M → Hydro M
```

`HD M` is the production disjunction containing exactly the three source alternatives:
`3α < d`; the `d > 6` power-law critical two-point estimate; and the `d = 6`, `α = 2`
log-corrected critical two-point estimate. `Hydro M` is the actual cutoff-median limit
`M_r / r^((d+α)/2) → 0`, not a finite-window or canonical-model substitute.

The two phase-transition inputs remain visible. They are not presented as extra HD
alternatives. Sharpness and critical-mean divergence are used only in the Case-1
analysis, through the completed arbitrary-source I.4.9 interface. No canonical witness,
special metric, `Case2HD` strengthening, triangle condition, critical-volume-tail input,
`hFtwo`, or normalized first-moment asymptotic is assumed by the corollary.

### All branches

* **HD(1).** `hydro_case1` consumes the normalized limit proved by
  `PercLib.CriticalLRP.PropositionI42Source.caseOne` (direction A, `../m2/Main.lean`).
  That limit is not a hypothesis of this file. It is passed to the cutoff median/
  union-bound capstone with the sharp constant `c = α / β_c`.
* **HD(2).** If `3α < d`, the preceding Case-1 route applies directly. Otherwise
  `6 < d ≤ 3α`, hence `2 < α`; in exactly this residual branch the production
  `M5.hydro_of_case2` applies to the literal critical two-point estimate. This covers
  the marginal `α = 2` case by Case 1 (`3α = 6 < d`), not by a false little-o estimate
  from the log-free median computation.
* **HD(3).** The literal `M.Case3HD` alternative is sent directly to
  `M5.hydro_of_case3HD`, including its logarithmic gain.

There is no separate `d = 3α + Hydro` premise hidden in this corollary. That distinct
Case 2 of Proposition I.4.2 is supplied by A's `caseTwo`, but is not needed to prove
`HD → Hydro` and is not relabelled as an I.4.14 branch.

## Literal all-natural-`n` cutoff tail

`AcceptedTail.lean` is the accepted `smx5uof8z/m2/I414.lean`, recompiled here without
changing its statement. `CriticalLRPI414Printed.cutLaw_printed_tail` proves from only
`M.cutMoment 1 r ≠ ⊤` and `1 ≤ n` the literal bound

```text
P_{β_c,r}(|K| ≥ n) ≤ (√2 · m / n) exp[-n/(4m²)],
m = (M.cutMoment 1 r).toReal.
```

It covers both `n ≤ m` and `m < n`; there is no finite-window replacement and no
`toReal ⊤ = 0` inference. The new `cutLaw_printed_tail_case1` uses A's normalized limit
to obtain finiteness at every radius and states the same display for every real radius
and every natural `n ≥ 1`, with `h1` discharged rather than retained. The older weaker
`sqrt(2*m/n)` prefactor is not substituted for the printed `sqrt 2 * m / n` prefactor.
The accepted tail is a supporting component, not a second FULL corollary claim.

## Median-normalization mismatch and valid alternative route

The printed I.4.14 reasoning display has `r^{-d}` multiplying the windowed first moment
and the two-point sum. This is not reproduced as a true inequality. Lemma I.2.6
(source lines 494–508) instead gives

```text
(M_{β,r} - 1)^(p+1) ≤ e |B_r| E_{β,r}|K ∩ B_{2r}|^p.
```

Thus at `p = 1` the required factor is the positive cardinality `|B_r|`, asymptotic to
`r^d`, not `r^{-d}`. The formal HD(2)/HD(3) proofs use production's valid windowed bound

```text
(M_r - 1)^2 ≤ e |B_r| E_{β_c,r}|K ∩ B_{2r}|
```

followed by cutoff-to-critical two-point domination and the respective ball-shell sums.
This establishes the source's `Hydro` conclusion by a valid route while recording the
printed display itself as defective. The Case-1 route uses the disjoint union-bound
argument and does not depend on this display.

## Exact exclusions (not hidden from the FULL claim)

No clause of Corollary I.4.14's `HD → Hydro` statement is excluded. This submission does
not claim Proposition I.4.2 Case 3, Proposition I.4.15, any higher-moment estimate, or a
proof of the critical two-point estimates from a lace expansion; those are separate
results and inputs explicitly named in HD(2)/HD(3). It does not assert the false printed
`r^{-d}` inequality. A's `p2H` log-error theorem is consumed as part of `caseOne` but is
not itself relabelled as an I.4.14 conclusion.

## Reproduction and proof audit

Run `./build.sh` from this directory. It checks the production HEAD, Lean pin and PDF
hash, then performs separate strict focused builds of A's `Main.lean`,
`AcceptedTail.lean`, and `I414.lean` with

```text
lake env lean --root=<module-root> -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true -o <private-staged-output> <module>
```

The script uses only this directory for outputs and reads A's independently compiled
interface through the private staged module path. `#print axioms` reports for all new
declarations and for the accepted tail contain only `propext`, `Classical.choice`, and
`Quot.sound`. There is no `sorry`, `admit`, `native_decide`, custom axiom, package-wide
build, production write, or dependency/toolchain edit.


## Production integration

The arbitrary-source interface is at `Analysis/Cutoff/I42/Cases12.lean`. The exact all-n tail is at `Analysis/Cutoff/I414/PrintedTail.lean`, and the full all-HD Hydro assembly is at `Analysis/Cutoff/I414/Main.lean`. Imports use production module paths; focused production builds check the same chain independently.
