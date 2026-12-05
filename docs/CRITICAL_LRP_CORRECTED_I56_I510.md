# Corrected I.5.6 and I.5.10 — accepted integration

The coordinator independently reviewed and rebuilt the packet with all ten axiom
reports standard-only (seven new exports and three retained counterexamples).
It is integrated as:

- `Analysis/Lemma_I_5_6_Corrected/{SourceAssembly,SourceAudit}.lean` from the
  member's `CorrectedI56/{Assembly,Audit}.lean`;
- `Correlation/Gladkov/HigherGladkovInfinite/{SourceAssembly,SourceAudit}.lean`
  from the member's `CorrectedI510/{Assembly,Audit}.lean`.

Under the current explicit conditional-assembly policy, both rows are FULL at
the corrected scope below; the literal erroneous statements are not promoted.
The original member report is preserved below.

# Original packet report: corrected Hutchcroft I.5.6 and I.5.10 assembly

## Outcome

Two new production-shaped, focused Lean assemblies are complete and strictly checked.
No production file, workflow, pin, history, or sibling member directory was modified.  The
checks used the current production checkout at HEAD
`02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, including its uncommitted integrated sources,
with Lean 4.35.0.  No package-wide build was run.

### I.5.6 — recommend FULL at the explicitly corrected source scope

`CorrectedI56/Assembly.lean` exports:

* `I56Corrected.lemma_I_5_6_source_corrected`: for the original `f`, `h`, `δ₁`, `δ₂`
  and the exact displayed ODE, it assembles both alternatives of I.5.6 at one common
  sufficiently large `r₀`, together with the logarithmic corollary for every `A`
  satisfying `h r / (A r^a) → 1`.  Its only source repair is
  `Measurable δ₂` and `Tendsto δ₂ atTop (𝓝 0)`.  In the integrable branch the limit
  constant is proved positive.  In the logarithmic corollary, positivity of `A` is also
  derived rather than added as a premise.
* `I56Corrected.lemma_I_5_6_of_logErrors_source`: the intended downstream version in
  which both errors are `IsLogErrorFunction`.  It extracts measurability and convergence
  of `δ₂` from that definition and obtains the same full pair of conclusions without any
  additional replacement-driver or target-asymptotic hypothesis.

This is the complete corrected numbered statement and its stated logarithmic
specialization, not a statement about only one branch or only a replacement driver.
The logarithmic-error adapter matches the later source invocation around
`paper-tex.txt:1691–1693`.

**Erratum remains mandatory.**  The unrestricted printed statement is false.  The audit
also imports and checks `literal_unconstrained_delta_two_false` and
`literal_unconstrained_delta_two_log_false`; those counterexamples are not removed or
weakened.  FULL is recommended only with the existing project erratum adding measurable
vanishing `δ₂` (or the equivalent unit driver ratio).  There is no remaining analytic gap
at that corrected scope.  This says nothing by itself about the remaining probabilistic
inputs of I.5.2/I.5.7.

### I.5.10 — recommend FULL at the stated corrected all-quadruple source-family scope

For a normalized `M : SourceModelData`, arbitrary `β : ℝ≥0`, arbitrary real `r`, and raw
ordered lattice points `x,y,z,w`, let `A={x,y,z,w}`, let `p` be the literal Bernoulli
profile of `M.cutKernel r` at intensity `β`, put `P=law p (jointConn A)`, and let `Q` be
`threePartitionMajorant p A`.  The new
`SourceModelData_higherGladkov_orderedFour_corrected` proves both:

1. `3 ≤ A.card → P² ≤ 54*Q`;
2. `P² ≤ max (54*Q) P`.

The first clause is the full ordered three-nonempty-block partition correction.  At
`A.card=3` it comes from general higher Gladkov (whose coefficient is `8`, hence at most
`54`); at `A.card=4` it uses the sharper native infinite-volume `54` theorem.  The second
clause covers all remaining coincidence patterns by the elementary `P² ≤ P`, avoiding a
vacuous empty three-partition majorant when fewer than three terminals are distinct.
`SourceModelData_higherGladkov_four_distinct_corrected` separately exposes the exact
four-distinct, arbitrary-intensity full-partition statement.

No partition factor is discarded: `Q` retains every ordered partition into three nonempty
blocks, including all six unordered pair shapes at four distinct points.  This is neither
the refuted two-alternative display nor an unproved three-alternative simplification.
The existing production theorem at `β=M.betaCrit` is the critical-intensity special case;
the new assembly supplies arbitrary source intensity and resolves the previously explicit
raw-tuple/degenerate-quantifier omission.

**Erratum remains mandatory.**  The audit retains
`I510Cutoff.exists_lattice_cutoff_display_counterexample`, the actual source-cutoff-law
refutation of the literal two alternatives.  FULL is recommended only for the two-clause
corrected statement above (and its four-distinct specialization), never for the printed
literal statement.  No I.5.7 Hydro/window estimate is claimed as a consequence here.

There are no added named proof-gap inputs in either packet: the theorems are universal
over the displayed function/model data.  In particular, I.5.10 is already an arbitrary
`SourceModelData` theorem and does not depend on a canonical witness instantiation.

## Source fidelity checked

The local source was read directly: `paper-tex.txt:1638–1650` (I.5.6), its replacement
argument at `1652–1670`, its downstream use at `1691–1693`, and `1819–1826` (I.5.10).
The existing reports `CRITICAL_LRP_I56_ERRATUM.md`,
`CRITICAL_LRP_I56_LITERAL_COUNTEREXAMPLE.md`,
`CRITICAL_LRP_GLADKOV_HIGHER_INFINITE.md`, and
`CRITICAL_LRP_I510_SOURCE_COUNTEREXAMPLE.md` were checked against the implementation.
The I.5.6 correction is necessary because equal regular-variation index and
log-integrability class do not give the required unit driver ratio.  The I.5.10 correction
is necessary because the actual-law nearest-neighbour calculation defeats every universal
constant in the two-alternative display.

## Files and exact verification

* `CorrectedI56/{Assembly,Audit}.lean` and `CorrectedI510/{Assembly,Audit}.lean` contain
  only theorems and axiom reports (no new definitions, custom axioms, `sorry`, `admit`, or
  `native_decide`).
* `build.sh` reproduces exactly the four focused checks.  It invokes, from production,
  `lake env lean -R "$OWN" -DwarningAsError=true -DautoImplicit=false
  -Dweak.linter.mathlibStandardSet=true`, with import-matched `.olean` and `.ilean` outputs
  in `out/` and with `out/` prepended to `LEAN_PATH`.  It never calls a package build.
* `out/build.log` is the complete successful final rebuild log.  Individual exact logs are
  beside the corresponding build products under `out/CorrectedI56/` and
  `out/CorrectedI510/`.  Empty assembly logs followed by `PASS` are successful checks.
* All seven new substantial exports and all three re-audited counterexample declarations
  report exactly `propext`, `Classical.choice`, and `Quot.sound`.  The complete axiom output
  is in the two audit logs and in `out/build.log`.
* `out/SHA256SUMS` records hashes of the sources, script, and final log.

Run `bash build.sh` from this member directory.  Set `PROD` to override the production
checkout path; otherwise the script resolves the stated current checkout relative to this
directory.
