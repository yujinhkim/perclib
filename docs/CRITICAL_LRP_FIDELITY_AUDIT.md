# Independent fidelity and normalization audit

## Current last-inputs review

The five accepted `smxa3x7g7` packets and the three directions without accepted
submissions are scoped in `CRITICAL_LRP_SMXA3X7G7.md`. Two fidelity findings need
to remain visible beside the conditional assemblies:

* The fixed-`B` I.5.29 `hA` hypothesis cannot be instantiated at
  `H = (M.cutMoment 1 r).toReal` for the one-element constant monomial family:
  its constant splitting makes the leading term the squared cutoff mean. The
  formal theorem is `I529.no_uniform_hA_at_firstMoment_scale`. This is an
  obstruction to the current Lean proof interface, not a counterexample to the
  paper's Lemma I.5.29. No replacement by `r^α H` is asserted without the
  missing two-cluster estimate and a recomputation of the complete capstone.
* The one-sided slab printed in the proof of Proposition I.5.2 near (I.5.14)
  must be read as `|⟨x,u⟩| ≤ εR`. The negative half-space in the literal
  one-sided set invalidates both steps for which the set is used. The new
  `Analysis/GyrationMoments/I514Slab` packet uses the absolute slab and records
  the correction; its remaining radial calibration prevents a completion claim.

## Late conditional-assembly reviews

The fourth and fifth campaign reports and targeted joint proof are reviewed separately in `CRITICAL_LRP_SMX9U3MR3.md`, `CRITICAL_LRP_SMX9XHKMX.md` and `CRITICAL_LRP_SMX9YMOO4.md`. The joined I.5.14 really identifies its leading constants with `stableCoeff (sourceBallPow)` and its local reciprocal analytic EGF. I.5.29 still lacks its actual restored/mixed-cluster leading estimates; its new flip identity is only a finite-component predecessor. Other named gaps---the hierarchical block producer, canonical measures/moment formulae, restored Russo/HD+ estimates, true spatial L1 derivatives and topological/moment-determinacy inputs---remain unproved rather than being inferred from closure counts.

`Orchestration/SourceFidelity/{Defs,Audit}` and this note record the m8 source
review of the Case-1/2, HD, tail and corner packages. It checks exact
constants and quantifiers, not merely elaboration.

## Kernel-checked supporting facts

The new statements verify the `(2p−3)!! = 945` instance and its admissible
exponent; that `SixthMomentMixed` with finite second moment yields finite sixth
moment; the Case-2 exponent identity; `1 < ρ` where the literal HD(3) has
positive two-point value; and `C ≥ 1` for either the uncut or radius-uniform
critical-tail leaf. All 54 representative production theorems in `Audit.lean`
independently report only the standard axioms.

`hgm_of_volumeTail` calls the tail's optimization at the exact consumer
interface, preserving first-moment finiteness assumptions. That is proof of the
conditional edge, not proof of the cited tail.

## Normalization finding N1

The printed Theorem I.1.6 and Proposition I.4.20 use a common factor `α/β_c` in
`I16rhs`. Proposition I.4.15 instead uses a power of its normalized second
moment's leading constant. These constants are related, not identical:

```text
E|K|^p ∼ (2p−3)!! A_{4.15}^{p−1} (α/β_c)^{2−p} r^(2p−1)α,
```

so the leading constant called `A` in the frozen I.1.6 statement is
`A_{4.15}/(α/β_c)`. `I16rhs_eq_scaled` verifies this algebra with the nonzero
normalizing premise. Existential quantification makes the formula consistent,
but a future assembly must not substitute Case-1's `A` directly into `I16rhs`.
The critical-dimension mutual-inverse quantities require equal care.

## Packaging defect R1: fixed

The Case-2 provenance header violated the strict long-line limit. After wrapping
it and supplying the missing module docstring, `SecondMomentCase2.Source.Defs`
passes the strict focused check with all its proof axioms standard. No theorem
was altered. `SecondMomentCase2.RegularVariation` is independently integrated
and passes the full production build.

## Large-distance defect F1: repaired

The original HD(3) closures used literal `Case3HD` everywhere, including the
I.4.21/direct-ratio consumers. That literal formula is refutable at a short
normalized distance in a model whose nearest-neighbour connectivity is
positive—even though only its far-distance part is used.

`I420Case3.HDClosure.LargeDistance` now proves
`exists_case3_i421_cutPoly_source_of_case3HDLarge`, its all-index counterpart,
and `case3_hAend_hAmid_cutPoly_source_of_case3HDLarge`. These use
`hTri_of_case3HDLarge`, `hTail_of_case3HDLarge` and
`case3TriangleTailData_of_case3HDLarge`. The critical-tail, sharpness,
continuity, defect, and derivative inputs remain unchanged. Older literal-only
conditional wrappers remain legacy and are not called unconditional.

## Findings not repaired by compilation

* The AE corner theorem does not itself imply a pointwise continuity premise,
  and local Weierstrass still needs pivotal continuity plus a summable
  dominator. The corrected coefficient result is not yet a summed-flux
  discontinuity proof; see the separate `CornerFlux` module for that conditional
  step.
* `hHlog` for Case 1 is still an explicit premise of its sharp second-moment
  asymptotic and cube comparison. The source proves it in that case; the
  Case-1 producer is not supplied here.
* `hK`, `hex`, `hcontinf`, and `h0` remain extra analytic data, not automatic
  consequences of the model's measurable error function. No global continuity
  transfer into radial identities is inferred.
* Case 3 uses the cited uncut tail with full content, not a zero-constant
  approximation or an unsupported Gaussian substitute.
* The off-diagonal covariance remains unproved: only the sharp diagonal
  instantiation and the sufficient two-point-weighted star constraint are
  established.

## I.1.14 definition correction and the tail boundary

A direct comparison of the supplied PDF with `Orchestration/Defs.lean` verifies
that `SourceModelData.Mr` is the natural-number infimum of exactly the source
median event under the normalized cutoff window, and `SourceModelData.Hydro`
formalizes its $o(r^{(d+\alpha)/2})$ predicate. The definition is FULL; proving
it for the canonical model in every case remains separate.

The newer `Analysis/ClusterVolumeTail/I17` packet computes the I.3.2 constant
only at $a=2$ and for the chi-square limit. Its first/second moment hypotheses,
weak convergence, restoration, finite-cluster and probability/normalization
assumptions remain explicit. In particular, it does not supply a missing
moment-to-weak-convergence theorem or the slowly varying inverse needed for
the critical-dimensional tail. The tail coefficient uses the same `A` as the
frozen I.1.6 normalizer, consistent with finding N1.

## Current I.1.15 update

The subsequent exact-pair campaign has now discharged the I.1.15 assembly described in the next
(historical) paragraph. `I115Final.exists_exact_pair_moments_tail_caseTwo` constructs the bounded
measurable slowly varying pair, proves literal mutual inversion and all real/ENN moments, and derives
the actual uncut tail. Named `hsub/htop`, genuine critical extinction, `d = 3α` and Hydro remain
explicit. See `CRITICAL_LRP_I115_EXACT_PAIR.md`; the ledger is now 50 FULL / 20 PARTIAL / 5 NOT
FORMALIZED. The earlier comparison is retained below as development history.

## Next distinct paper segment (historical)

The most illuminating genuine next assembly is the moment-to-uncut-tail route
through I.3.2/Theorems I.1.6 and I.1.15. The Tauberian machinery and the Case-1
and conditional Case-2/3 moment analyses are separate today; the model
moment-to-tail application is not in production. The N1 normalization is a hard
constraint on that assembly. Superprocess limits and full random-measure
convergence remain distinct work and are not claimed here.

## Decision-tree orientation finding, current finite-frontier layer

The source proof of arXiv:2106.06400v3, Theorem 3.1 (3.5)–(3.7), fixes the input
$D(P_{\beta_1}\Vert P_{\beta_2})$, not its reverse. Its first answer stream $X$ is sampled at
$\beta_1$, and the conditional expectations are integrated at $\beta_1$. The older generic
`twoIntensity_tail_le_sum` and related wrappers are written with a $\beta_2$-first logarithmic sum;
they must not be relabeled as proof of the source's revealment-weighted budget. The two-point
counterexample already documented in `SharpFiniteBox` shows the direction is material.

The migrated finite-frontier package (`CRITICAL_LRP_FINITE_FRONTIER.md`) supplies finite support and
event data processing in a separately stated $\beta_2$-first direction. That does not close this
source gap. Per-edge estimates in both directions do not imply a transcript-level budget in both
directions. The faithful adaptive-plan `klDiv_ans_eq_klPath` retains the source direction throughout.

## Finite word-to-revealment audit

The subsequent finite word-to-revealment bridge is an integral identity. `ofReal_sum_nextWeight`
identifies the canonical answer-fibre masses with the queried-edge step events under the same
`longRangeMeasure`, respecting the halted/dead `Option` semantics. With nonrepetition, this becomes
`ofReal_budget_eq_tsum_revSet`. `ofReal_klStream_le_revealment` preserves the source orientation
$D(P_{\beta_1}\Vert P_{\beta_2})$ throughout. These conventions were checked directly in the
new declarations; the axiom checks establish proof status, not source fidelity.

Two premises must not be hidden in the claimed scope. The replay-to-cluster-tail consumer requires
uniform `weightAtE = A`, and its positive-weight premise `hJpos : ∀ e, 0 < J e` includes loop
pairs. `SourceNormData.radialSym` sets those weights to zero, so the present theorem does not
instantiate the paper's radial model. The positivity premise must be removed or localized to
actually queried nonzero edges before claiming that application; this is not repaired by the fact
that the abstract witness admits strictly positive kernels. The all-time conversion also retains
real summability, with an explicit counterexample rather than an unjustified conclusion.

The independently rebuilt `IncidentSum.weightAtE_eq_tsum_mk` proves that the canonical endpoint
weight is exactly $\sum'_x ENNReal.ofReal(J(s(v,x)))$, with one loop contribution. Its converse
counting premise is reconstruction of the unordered pair by the endpoint maps, not symmetry alone.
That closes the endpoint-convention ambiguity, not the model's summable real row-sum calculation.

The subsequent `AdaptivePlan/NonnegKL` module discharges the separate positivity obstruction rather
than weakening the model. It proves the exact zero set of a one-edge Bernoulli law, so zero-weight
edges have the same conditional law at both intensities and vanish from the divergence bound. Its
source-model application needs only nonnegative weights. Translation invariance passes the real
summable incident total from the origin to every vertex without claiming this summability in
general dimension. The concrete `W = sourceModelWitness 1` application proves summability and a
positive incident total. Even here the result is a capped, finite-depth inequality, not an
untruncated or critical-tail comparison.

## Row summation and the charging/clipping boundaries

The subsequent `Orchestration/SourceModelRowSum` derives summability of every source-model row
from the actual fields of `SourceModelData`. It does not infer this from a cutoff calculation or a
positive-loop kernel. Derivative decay is used only eventually, the non-integrable branch of Lean's
integral convention is explicit, and the short-range antitonicity argument is confined to radii
bounded away from zero. Translation produces one common nonnegative incident total, and
`kernel_clusterTail_nonneg` instantiates the finite replay inequality without a separate
summability premise. Its coefficient is model-dependent: the general theorem does not force the
unit total used by the two-intensity paper, nor does it produce a critical mean or an infinite
answer-stream bound.

`ModelWitness/IncidentRowSum` evaluates the normalized power-law witness explicitly, with a
positive lattice mass in every positive dimension. It is a model-specific evaluation, not a generic
calculation of the coefficient in the general structure.

The audited matching model in `Models/MatchingRevenue/Defs.lean` verifies unit incident total by
exact computation. `SourceRevenue.revenue_bound_fails` then gives a non-repeating two-edge tree
whose revealment is two while its cap-one tail product is one, at a real long-range law. Thus the
source's inequality cannot be justified just by source-style normalization and non-repetition:
framing matters, since queries must meet a discovered set bounded by the cap. The existing budget
uses that charging condition and does not assert its deletion. This is consistent with Hutchcroft's
proof of Theorem 1.3 (v3, after (3.9)): source normalization and structural exploratoriness are
separate obligations.

`UnboundedTail` correctly has `j ≤ min n |K| ↔ j ≤ |K|` only for `j ≤ n`. It removes this
truncation on the revenue side and derives the capped answer stream's KL summability from
nonnegative increments and the uniform revenue majorant. It keeps tail finiteness as a separate
premise, does not call the supremum of capped KLs an infinite-exploration KL, and does not pretend
that cap nesting is itself data processing. These are important limits on what has been proved.
## Infinite answer-stream and event-coding audit

`BorelComputes` is a genuine event-level bridge: halting occurs exactly when the ternary answer
stream contains `none`, and the countable union of these cylinder events pulls back along the
already measurable stream map. This supplies the Borel-computability condition, not merely a finite
prefix approximation. The late-open-star example rules out a uniform finite-depth replacement.

`StreamKLLimit` uses a nontrivial conversion of finite ratio-density integrals into `klStream`,
including the zero-reference-weight cases, then applies the accepted projective marginal theorem to
the actual full `streamLaw`. In particular, it does not define the infinite divergence by copying a
finite tsum, and nonnegative weights are admitted. No event probability comparison is inferred
from this alone.

`EventComparison.abs_sub_le_of_klDiv_le` establishes the source's exact two-point Pinsker bound
with the maximum event probability, using the complement for the other probabilistic orientation.
The `Q(s)=0` and `Q(sᶜ)=0` branches use support from finite divergence, not an invented
positive-weight assumption.

The remaining distinction is finite versus infinite **revealed weight**, which is not the same as
finite versus infinite index in an entropy series. A general comparison with finite revealed weight
must convert that bound into a real bound on finite prefixes; infinite revealed weight is a
separate extended-right-hand-side case. Event and model instantiation must retain this separation.

## Final conditional coverage boundary

All 75 numbered rows are classified FULL only at the exact corrected/conditional scopes shown in `docs/CRITICAL_LRP_COVERAGE.md`. The I.5.29 assembly is not an unconditional HD+ proof: its restored residual and two-cluster/leading moment bounds are explicit hypotheses, and its derivative scope is off-corner. Actual source data define its restored contribution and the two products being compared, avoiding earlier scalar/splitting aliases. Other named high-dimensional, canonical-measure, spatial-L1, and topological inputs likewise remain outside unconditional coverage. The validator includes intentional open-input fixtures; those are not conflated with canonical-model proofs.
