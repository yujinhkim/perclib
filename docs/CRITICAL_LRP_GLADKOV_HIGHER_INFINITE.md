# Native finite-to-infinite higher Gladkov

## Integration and scope

The reviewed `.ultramath/smx7w3hjd/m4/HigherGladkovInfinite` packet is
integrated at `Correlation/Gladkov/HigherGladkovInfinite/{Basic,Main,Audit}`.
All three modules are imported by `PercLib/CriticalLRP.lean`. The independent
strict build is `.scratch/ongoing-validation/higher-gladkov-infinite-review-focused-build.log`.
All 14 substantive axiom reports use only `propext`, `Classical.choice` and
`Quot.sound`.

This is the complete finite-to-infinite transport at the actual normalized
loop-safe cutoff law, not a FULL classification of printed I.5.10. It proves
the stronger general and four-terminal bounds over every ordered nonempty
three-partition, including the missing third shape. The printed two-alternative
display remains refuted. No attempt is made to claim I.5.10 merely by proving
that stronger partition bound; the immediately remaining obligation in the
current campaign is Case-2 gyration analysis using it. The FULL tally stays 43.
The production build and import closure reached 2,077 modules:
`.scratch/ongoing-validation/higher-gladkov-infinite-parent-build.log`.

## Completed scope

Production inspected read-only: `.scratch/critical-lrp-orchestration`, requested base
`02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, Lean 4.35.0. This packet lives entirely in
`.ultramath/smx7w3hjd/m4/`; no production file, pin, workflow, history, or sibling file was
modified. All Lean invocations are focused single-file checks with
`-DwarningAsError=true -DautoImplicit=false -Dweak.linter.mathlibStandardSet=true`.

## Completed scope

`HigherGladkovInfinite/Basic.lean` defines `internalJointConn S A`: all terminals in the finite
set `A` are connected by paths internal to `S`, with existentially quantified endpoint proofs so
the event is empty when a terminal is absent and is monotone in `S`.

`HigherGladkovInfinite/Main.lean` proves, with no unproved hypotheses beyond the displayed
terminal membership/cardinality data:

1. finite joint-connection measurability and loop-erasure invariance;
2. general native higher Gladkov on every finite vertex type (arbitrary bond profile, including
   diagonal parameters), via the completed finite-host theorem on the complete simple host;
3. the exact marginal identity
   `law_internalJointConn_map_eq_restrict`, using
   `prodBernoulli_preimage_preimage` for the native product law;
4. finite-witness monotonicity and the exhaustion identity
   `jointConn_eq_iUnion_internalJointConn` (a finite intersection/common-window argument), hence
   `tendsto_internalJointConn_probability` by continuity of measure from below;
5. `higherGladkovMajorant_restrict_le`, comparing every restricted split with the corresponding
   full split while retaining all three probability factors;
6. `higherGladkov_sq_le_majorant_of_finite_exhaustion` for an arbitrary increasing finite vertex
   exhaustion and every `3 ≤ A.card`;
7. `higherGladkov_sq_le_majorant_countable_native`, the canonical countable native form;
8. `higherGladkov_four_sq_le_54_majorant_countable_native` and
   `higherGladkov_four_sq_le_54_threePartitionMajorant_countable_native`, with the sharper
   finite-assembly constant 54 at four distinct terminals; and
9. `SourceModelData_higherGladkov_four_sq_le_54_threePartitionMajorant_cutLaw`, the same bound for
   the literal `M.cutLaw r` and its cutoff-kernel Bernoulli profile for every `SourceModelData`
   and every real `r`. This is the actual independent-edge cutoff law, not a replacement model;
   no nearest-neighbour restriction or extra phase hypothesis is introduced.

The limit argument does **not** interchange a window limit with a finite sum or supremum. Only
the left joint probability is passed to the limit. Each finite-window majorant is first dominated
by the fixed full majorant, so the right side is constant during `le_of_tendsto_of_tendsto`.
No cube exhaustion, arbitrary probability-sum limit, host-support premise, finite-radius model
replacement, or `toReal` step is used.

`HigherGladkovInfinite/Audit.lean` prints axioms for every substantive public result. The successful
run uses only `propext`, `Classical.choice`, and `Quot.sound`.

## Source fidelity, differences, and remaining gaps

Hutchcroft I, Lemma I.5.10 (paper text lines 1819–1826), prints two four-point alternatives.
The native finite theorem already retains the additional full split omitted there. This packet
does not use or reinstate that two-alternative statement and does not reproduce its known
finite-radius counterexample.

The exact deferred reference, Theorem II.3.1 of arXiv:2508.18808v1, bounds by a maximum over
**all partitions into three nonempty sets**. Its Remark II.3.2 restricts one block to a singleton.
At four distinct points this still permits six unordered pair shapes, not merely the two printed
shapes plus the recovered third. Accordingly, this packet proves the source-valid full partition
majorant and its rooted stronger majorant, **not** a three-alternative maximum. A three-term repair
would require an additional mathematical argument and is not claimed.

The general theorem is set-based and assumes `3 ≤ A.card`; the four-point theorem assumes
`A.card = 4`. Repeated raw quadruples are not promoted to a new all-tuples formula. Such cases
must separately be reduced to smaller terminal finsets or handled by their degenerate connection
identities. No I.5.7 Case-2 error estimate, third-shape Gladkov lower moment, Hydro/window-median
analysis, or numbered-ledger FULL promotion is claimed. The packet supplies the finite-to-infinite
probabilistic comparison only.

No external critical-volume-tail, susceptibility, higher-moment, or model-witness input is hidden
in the result. There are no `sorry`, `admit`, `native_decide`, custom axioms, or target-looking
probabilistic hypotheses.

## Outputs

- `HigherGladkovInfinite/{Basic,Main,Audit}.lean`: source and audit.
- `out/HigherGladkovInfinite/{Basic,Main}.{olean,ilean}`: focused compiled modules.
- `out/axioms.log`: successful axiom audit.
- `build.sh`: clean rebuild of exactly these three files; it performs no package-wide build.

## Rebuild

From this directory:

```bash
bash build.sh
```

Equivalently, with `PROD` set to the production checkout and `OWN` to this directory:

```bash
cd "$PROD"
mkdir -p "$OWN/out/HigherGladkovInfinite"
export LEAN_PATH="$OWN/out:$(lake env printenv LEAN_PATH)"
FLAGS=(-DwarningAsError=true -DautoImplicit=false -Dweak.linter.mathlibStandardSet=true)
lake env lean -R "$OWN" "${FLAGS[@]}" \
  -o "$OWN/out/HigherGladkovInfinite/Basic.olean" \
  -i "$OWN/out/HigherGladkovInfinite/Basic.ilean" \
  "$OWN/HigherGladkovInfinite/Basic.lean"
lake env lean -R "$OWN" "${FLAGS[@]}" \
  -o "$OWN/out/HigherGladkovInfinite/Main.olean" \
  -i "$OWN/out/HigherGladkovInfinite/Main.ilean" \
  "$OWN/HigherGladkovInfinite/Main.lean"
lake env lean -R "$OWN" "${FLAGS[@]}" \
  "$OWN/HigherGladkovInfinite/Audit.lean" > "$OWN/out/axioms.log" 2>&1
cat "$OWN/out/axioms.log"
```

## Current corrected all-quadruple source assembly

The subsequently accepted `SourceAssembly.lean` completes the raw ordered
quadruple and degenerate-cardinality interface left open by the earlier
finite-to-infinite packet. For arbitrary normalized source data, `NNReal`
intensity and real cutoff, it proves the full ordered three-nonempty-block
partition bound for terminal finsets of cardinality three or four, the exact
four-distinct specialization, and the universal second clause
`P² ≤ max (54Q) P`. The latter handles fewer than three distinct terminals by
`P² ≤ P`, without inventing an empty three-partition factor. No realization,
finite-window substitution or target-shaped hypothesis is used.

`SourceAudit.lean` retains the actual cutoff-law counterexample to the printed
two alternatives and checks all five new declarations with standard-only
foundational dependencies. The coordinator independently rebuilt the packet
and checked those reports, including the two I.5.6 exports, before accepting
the corrected all-quadruple I.5.10 scope as FULL. The literal two-alternative
statement is still not marked FULL; the earlier finite-to-infinite discussion
above is retained as component history. Integration uses the four source
modules described in `docs/CRITICAL_LRP_CORRECTED_I56_I510.md`.

