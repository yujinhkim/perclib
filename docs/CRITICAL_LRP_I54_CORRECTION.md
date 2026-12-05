# I.5.4 — PARTIAL

## Source finding

The supplied arXiv PDF (2508.18807v1, p. 54) literally prints

  (1/r^2) sum_{x in B_r} P_{beta_c}(0 <-> x) asymp r^(-d+alpha),  alpha < 2.

Its proof cites I.2.13 (`sum_{B_r} tau <= C r^alpha`) and derives mass
concentration `sum_{B_{C r}} tau >= (1/2) E_{beta_c,r}|K|`. These inputs support
normalization by `r^d`, not `r^2`.

`not_literal_squaredSourceBallAverage_upper` proves that the literal upper
comparison is impossible when `d - alpha > 2`: the diagonal `tau(0) = 1` gives
an `r^-2` lower bound, which cannot be bounded by a constant times
`r^(-d+alpha)` for every large radius. The PDF was independently fetched and
checked with `pdftotext`; the local evidence is `.scratch/i54-source.txt`.

## New compiled results

`PercLib/CriticalLRP/Analysis/GyrationMoments/I54/Basic.lean` proves:

* a deterministic weighted-sum/Markov concentration lemma, with real
  summability made explicit rather than hidden;
* Case-1 (`3 alpha < d`, `hsub`, `htop`, `alpha < 2`) mass concentration from
  the completed `caseOne_lt_covariance_and_xi` and its positive limit for
  `xi_2^2(r) / r^2`, including eventual finiteness of the gyration numerator;
* uncut domination of cutoff two-point mass at the actual source law and the
  upper norm-comparison radius `2 * srcUpperConst * (C*r)`;
* an unconditional uniform lower bound at the uncut critical law:
  `exists_caseOne_sourceBallMass_lower` gives `a > 0` such that
  `a*r^alpha <= sourceBallMass M r` for every `r >= 1`;
* its proof-consistent `r^-d` normalized form;
* an upper/comparison wrapper whose sole upper input is exactly the named
  `M2I215.SpatialTwoPointAverage` (Theorem I.2.13), not a pointwise profile;
* the counterexample to the literal `r^-2` upper comparison.

All substantial exports have `#print axioms` output in
`logs/Basic.strict.log`: only `propext`, `Classical.choice`, and `Quot.sound`.
The file passes the required focused strict check. Run `./validate.sh` from
this directory; it writes only the import-matched local `.olean`/`.ilean` and
the log, and performs no package build.

## Exact remaining clauses

1. **General upper input:** the unconditional I.2.13 spatial upper bound is not
   derived here in the Case-1 `alpha < 2` regime. The corrected upper and
   two-sided comparison therefore retain `hupper` explicitly. Existing
   `I213Case2` requires `2 <= alpha` and does not close this input.
2. **Boundary regime:** the lower proof uses strict `3 alpha < d`. It covers
   Case 1, and the `alpha < 2` part of Case 2 reduces to strict `d > 3 alpha`,
   but it does not prove the remaining Case-4 hydrodynamic boundary
   `d = 3 alpha < 6`.
3. **Exponent gloss and literal statement:** the separate `eta = 2-alpha`
   spatial-exponent packaging is not added, and no FULL claim is made for the
   literally defective `r^-2` display.

Status: rigorous new Case-1 component and normalization counterexample;
**PARTIAL, not FULL I.5.4**.
