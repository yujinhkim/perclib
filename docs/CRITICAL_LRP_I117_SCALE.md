# Theorem I.1.17 — checked scale assembly and remaining spatial gap

The coordinator independently rebuilt the packet and checked all fifteen
standard-only axiom reports, retaining the **PARTIAL** recommendation. The
production modules are `Analysis/CriticalDimension/I117/{Defs,Main}.lean`.
They supply the exact scale and source-norm spatial law; they do not construct
the canonical excursion measure or prove the random-measure weak limit.

## Ledger recommendation

**PARTIAL, not FULL.** This packet proves the complete scale/normalization
clause of numbered Theorem I.1.17 at the source regime, constructs the exact
normalized stable spatial Levy measure, and proves the fixed-scale diagonal
argument used in the cutoff-to-uncut proof. It does **not** construct the
canonical integrated-superprocess excursion measure or prove the random-measure
weak limit. The row therefore must not be marked FULL on this packet alone.

No conditional FULL is claimed. In particular, the volume-tail display also
numbered (I.1.17), already covered under Theorem I.1.15 in production, is not
being relabelled as this superprocess theorem.

## Source review

Read `attachments/i-want-you-to-ljpx/tom1.pdf`, PDF pp.17–18, and the
production `.scratch/source/paper-tex.txt` lines 323–333 and 2774–2840. The
local PDF extracts are retained as `source-I117-p17.txt` and
`source-I117-p18.txt`.

The numbered theorem assumes `d = 3α < 6` and `Hydro` and defines

```
eta(r)  = 4 * (E_{beta_c,r}|K|)^2 / E_{beta_c,r}|K|^2
zeta(r) = (1/4) * E_{beta_c,r}|K|^2 / E_{beta_c,r}|K|.
```

It states the indices `2α` and `-α` respectively, followed by the
`eta(r)⁻¹`-normalized uncut law of the spatial cluster measure
`zeta(r)⁻¹ ∑_{x in K} δ_{x/r}` above the mass threshold `λ zeta(r)`. The
stable spatial density is `α/(α+d) * ‖x‖^(-d-α)`. These quantifiers and the
word order `zeta and eta` are retained exactly.

`d = 3α < 6` and `Hydro` are source hypotheses, not inferred consequences.
`alpha_lt_two_of_regime` derives `α < 2`; it is not an added premise.

## Existing named proof-gap inputs consumed

The model scale theorems use exactly:

* `hsub : M.SubcriticalFiniteMean` (the documented finite-mean gap), and
* `htop : M.uncutMean M.betaCrit = ⊤` (the documented critical-mean-divergence
  gap),

through production `PropositionI42Source.caseTwo` and
`HDRegime.zeta_eta_regularlyVarying_of_caseTwo`. These are explicit theorem
hypotheses, not global axioms, and no canonical-model instantiation is claimed.
There is no new `hTarget`, no definition structure carrying the desired weak
limit, and no target-shaped assumption.

The general diagonal theorem separately takes `hinner`, `houter`, and
`herror` as ordinary parameters. They are proved only in the abstract metric
statement; they are **not** asserted for percolation here. Its fixed-`s`
quantifier is deliberately explicit and does not substitute a sequence `s_R`.
Production `SESSION_CLOSEOUT.md` records precisely such an order issue in the
printed work around (I.5.49), so this distinction matters.

## Compiled content

### `I117/Defs.lean`

* `zeta` and `eta`: the exact cutoff moments and factors `1/4` and `4`.
* `stableSpatialDensity`: the uncut density at the arbitrary normalized source
  norm, transported by `sourceModelRadius`; it is not replaced by a Euclidean
  or ellipsoidal norm.
* `stableSpatialLevyMeasure`: `volume.withDensity stableSpatialDensity`.
* Measurability, Lebesgue absolute continuity, and reflection invariance.

These definitions construct the spatial Levy measure only. They do not pretend
to construct a cadlag stable process or an integrated-superprocess excursion.

### `I117/Main.lean`

* Strict positivity and global measurability of both scales under the actual
  normalized first-moment asymptotic.
* The exact identities `eta * zeta = E_r|K|` and `eta = E_r|K| / zeta`.
* `zeta_eta_regularlyVarying_of_regime`, with indices exactly `(2*M.α)` and
  `(-M.α)`.
* `tendsto_zeta_atTop_of_regime` and `tendsto_eta_zero_of_regime`, obtained
  from measurable regular variation rather than an additional asymptotic
  premise.
* `theorem_I_1_17_scale_package`: the conjunction of the two regular-variation
  statements, both radial limits, and the exact product identity at every
  radius.
* `tendsto_uncut_of_iterated_tendsto_of_eventually_error`: in an arbitrary
  pseudo-metric space, internal cutoff limits plus their outer limit and the
  fixed-scale eventual error estimate imply the uncut limit. The proof chooses
  one fixed scale after fixing `ε` and applies the triangle inequality; it
  contains no diagonal subsequence or hidden uniformity claim.

## Exact remaining obstacles to FULL I.1.17

The following are not supplied by this packet:

1. The normalized empirical cluster measure, its measurability, and the precise
   inner nonzero-finite-measure and outer excursion-carrier topologies.
2. A genuine canonical integrated-superprocess measure `N` with the source
   moment and total-mass characterization. Production `ExcursionMass` is only
   a Dirac mass projection, and `CanonicalMoment` only states the predicate on
   an arbitrary candidate.
3. The actual I.5.32 two-parameter tightness estimates, I.5.33 spatial
   iterated limits, and I.5.34 factorial moment bounds at canonical `N`.
4. The cutoff-to-uncut bounded-functional error derived from (I.5.49) with
   fixed `s`, followed by measure-valued moment determinacy, removal of the
   truncation in `g`, and the no-atom/Portmanteau step at every `λ > 0`.

The generic diagonal theorem addresses only the limit-order step after an
appropriate functional-error bound has been supplied. It is not represented
as discharging items 1–4.

## Validation

Run `./validate.sh` from this directory. It deletes only its own two `.olean`
outputs, invokes focused Lean checks from the current production Lake
worktree, uses the required warning flags and the member's own `-R`, and
writes import-matched `.build/I117/{Defs,Main}.olean`. It performs no
package-wide build and writes nothing to production.

The final run used

```
./validate.sh 2>&1 | tee strict-check.log
```

and exited successfully. Every substantial exported proof has a `#print
axioms` report in `strict-check.log`; all list only `propext`,
`Classical.choice`, and `Quot.sound`. No `sorry`, `admit`, `native_decide`, or
custom/global axiom is present.

Source SHA-256:

```
5954531512903441705141eeea4e0b3de37f01bfed624e73807d25cf8aac7fea  I117/Defs.lean
9639b4f2160ecc0076991a14df7ceec5a89e94bb61101edf2234466d9ebd351f  I117/Main.lean
```

Compiled-output hashes and the complete exact log are in `strict-check.log`.
