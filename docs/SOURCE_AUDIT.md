# Baseline source audit and coverage method

**Initial planning audit, 12 November 2026.** This is a first-pass review and a reproducible mechanical inventory, not a completed assertion census or a verification of the mathematics. The notes are a coverage baseline; the library and wiki will be organised independently of their chapters.

## 1. The immutable notes snapshot

The [source snapshot](../sources/notes/book_draft.tex) is byte-identical to the uploaded `book_draft.tex`.

| Property | Value |
|---|---|
| Title | Critical Percolation, Scaling, and Long-Range Models: A Detailed Expository Draft |
| Author in source | Tom Hutchcroft |
| Bytes / physical lines | 286,293 / 6,307 |
| SHA-256 | `61c11fcbd2d4ac600e9b96b6b1a81c399b6e049dd208e8790d5f06e1b02b5fd4` |
| Numbered chapters / sections | 10 / 56 |
| Named statement environments | 45: 20 theorems, 11 propositions, 8 lemmas, 3 corollaries, 3 definitions |
| Explicit proof environments | 22 |
| Outer displayed-math blocks | 698 |
| Explicit labels | 7 |
| Paragraphs selected by a liberal mechanical screen | 363, of which 260 overlap neither a named statement nor an explicit proof environment |

The [inventory documentation](sources/notes/README.md) explains the method and limitations. The [summary](sources/notes/summary.json), [heading index](sources/notes/headings.tsv), [named-statement index](sources/notes/named_statements.tsv), [candidate paragraphs](sources/notes/candidate_paragraphs.tsv), and [full mechanical inventory](sources/notes/inventory.json) preserve source positions for review.

Reproduce the scan from the repository root:

```sh
python3 scripts/inventory_source.py \
  --source sources/notes/book_draft.tex \
  --output-dir docs/sources/notes
```

The provisional `S...` and `P...` labels in these outputs identify mechanical records in this snapshot. They are not permanent mathematical assertion IDs. The parser does not expand arbitrary TeX, infer all standing hypotheses, or decide whether a sentence asserts a theorem.

## 2. Why the named-statement count is inadequate

Chapter 3 has no named statement environments but 45 displayed-math blocks and substantial precise content. Chapter 10 has no named statements but several implication diagrams. Elsewhere, tree calculations, transform identities, definitions, conditional limits, and proof-local inequalities occur in prose or displays.

An equation is not automatically a separate theorem, and a paragraph may contain several assertions. A complete inventory needs semantic reading of all source regions, including regions missed by a keyword screen. The first-pass reading across the draft has identified useful claim families and issues, but it has not yet classified every assertion and its complete quantified context.

## 3. Concrete correction cases

The following examples illustrate what the project must track. They are mathematical observations from the draft, not compiled Lean counterexamples. They do not authorise silent edits to the source.

### N-ERR-01: the susceptibility tail-sum index

In Chapter 3, Scaling relations, the displayed equality sums `P(|K| >= n)` starting at `n = 0`. For a nonnegative integer-valued variable `X`, the tail identity starts at one:

$$\mathbb E X=\sum_{n\ge1}\mathbb P(X\ge n).$$

Starting at zero adds one in the finite-expectation case. The singleton cluster gives the immediate check: its expectation is one, while the displayed zero-based sum is two. The scaling heuristic can survive this correction, but the exact equality is a separate assertion and must be repaired explicitly.

### N-ERR-02: the endpoint of the exponential cluster-tail bound

Chapter 4's sharpness theorem states `P_beta(|K| >= n) <= exp(-c_beta*n)` for every `n >= 1`, with `c_beta > 0`. At `n = 1`, the left side is one because the cluster contains its root, while the right side is strictly less than one.

The source contract needs a prefactor, a shifted threshold, or an eventual range. The actual corrected form must be chosen against the proof and the intended source theorem, then reviewed. This is not evidence against sharpness itself.

### N-ERR-03: the deterministic critical branching process

Chapter 2 says a Galton–Watson process with mean at most one dies out almost surely. The deterministic offspring law `xi = 1` has mean one and survives forever. The usual extinction conclusion requires excluding this degenerate case at criticality. The later finite, nonzero variance assumption in the discussion of critical asymptotics should not be silently imported into every preceding sentence.

### N-ERR-04: local total-progeny asymptotics need support conditions

Chapter 2 moves from a critical generating-function singularity to both a tail estimate and `P(T = n)` of order `n^(-3/2)`. For critical offspring taking values zero and two with equal probabilities, total progeny is odd, so the point probability vanishes at every even integer.

The local asymptotic needs the appropriate lattice/support qualification and hypotheses; it does not follow in the stated all-integer form merely from the tail asymptotic. Separate the tail theorem, transform theorem, and local limit theorem in the registry.

### N-ERR-05: monotonicity in the OSSS covariance statement

The Chapter 6 covariance proposition uses a right side containing coordinate covariances with an event `A`, without stating that `A` is increasing. For one fair bit and `A = B = {bit = 0}`, the absolute covariance of the two indicators is `1/4`, while the covariance of `A` with the bit is `-1/4` and the revealment is one.

Thus the proposition as printed cannot hold without a correction. Match the intended covariance theorem and its exact assumptions before choosing the formal statement; a later discussion of increasing events does not repair the missing hypothesis in the displayed contract automatically.

### N-ERR-06: zero ghost field is not its positive-field limit

Source: [pinned notes, Chapter 2, Ghost fields, lines 532–570](https://github.com/tomhutchcroft/lrp/blob/7a303901b9e4708259bf74ca2333c0515a784af8/sources/notes/book_draft.tex#L532).
Tracked in [issue #238](https://github.com/tomhutchcroft/lrp/issues/238).
SCOUT independently read this passage following WIKI's report.

The source defines the observable by independently marking each vertex with
probability `1-exp(-h)` and asking whether the root cluster hits a mark. At
literal `h=0`, on this countable tree every vertex is unmarked almost surely,
so the observable is zero for every bond parameter. At `p=1`, the source's
later displayed zero-field formula instead returns one. This is a mathematical
counterexample, not a compiled Lean counterexample.

Recommended reading: retain the literal marking observable `M_p(0)=0` and
write `M_p(0+)` for its positive-field limit. For `h>0`, condition on the
cluster size `T`: the conditional hit probability is `1-exp(-h*T)` for
finite `T`, and one for infinite `T`. Countable independence gives the latter
by taking larger finite subsets of the cluster. As `h` decreases to zero,
these probabilities converge to the indicator of `T=infinity`; bounded
convergence gives `M_p(0+)=P_p(T=infinity)`. No finite susceptibility assumption
is needed. The expression at `h=0,T=infinity` must not be assigned by silently
extending the positive-field exponential convention.

For the rooted binary tree, setting `h=0` in the recursion gives
`theta = 2*p*theta - p^2*theta^2`. When `p>1/2`, both zero and
`(2*p-1)/p^2` solve it. The recursion alone does not select the positive root:
literal ghost connection selects zero, whereas the right-hand limit selects
the survival probability. At `p=0`, avoid the quotient entirely and use the
zero value. An alternative is to define a right-continuous extension at zero,
but that value is then not the literal marking event.

Disposition: correction needed in the source notation; recommended interpretation
recorded, with the original snapshot unchanged. This record does not approve a
source amendment or assert a formal proof. WIKI's tag `8B62` in PR #252
distinguishes the positive-field limit from literal zero; its separate
susceptibility-ratio claim and any compiled correspondence require their own
verification.

### N-ERR-07: the boundary numerator needs a positive part

SCOUT independently checked WIKI's [report on issue 34](https://github.com/tomhutchcroft/lrp/issues/34#issuecomment-6891883565)
against the pinned notes S011 (lines 1712–1734) and
[arXiv:2106.06400v3, Lemma 2.1, (2.2)](https://arxiv.org/html/2106.06400v3#S2).
Both display the unsigned square. Keep this distinct from the transitive specialization.

A connected three-vertex path suffices: beta=1, edge weights 0.99 and 0.01,
and S the first two vertices. Put p=1-exp(-0.99), t=1-exp(-0.01).
Then chi_min=1+t+pt, chi_max=1+p+t, Q(S)=2(1+p)^2, and Phi(S)=0.01.
The proposed right side equals
2[p-t(1+p)]^2/[(1+p+t)(1+p)^2], approximately 0.172543.
For a non-numerical contradiction, p>3/5 and 0<t<1/100 imply that
this right side exceeds 841/10050, which exceeds 1/100.

The proof only bounds the signed expression
a=chi_min*|S|-sum_{u,v in S}T(u,v) by the nonnegative outgoing mass L.
One may conclude a_+^2 <= L^2, not a^2 <= L^2.
Recommended contract: nonempty finite S, beta>0, finite chi_max, and the
positive-part square; alternatively use L^2 directly. For constant susceptibility,
a=L>=0, so this defect disappears. No source text or formal theorem is amended.

### N-ERR-08: the stronger triangle derivative numerator fails near zero

The pinned notes S010 (lines 1690–1698) state the lower bound
chi*(chi-Delta)/(3*beta^2*Delta^2). SCOUT independently checked WIKI's
normalized-line counterexample.

On Z with nearest-neighbour intensity 1/2, the row sum is one.
For p=1-exp(-beta/2), unique paths give T(x,y)=p^|x-y|,
chi=2 exp(beta/2)-1, chi'=exp(beta/2), and
Delta=1+6p^2/(1-p^2)^2. The triangle formula follows by counting
6n ordered pairs with range n and summing 6 sum_{n>=1} n p^(2n).
Thus chi=1+beta+O(beta^2), Delta=1+O(beta^2):
the proposed lower bound diverges as 1/(3 beta), while chi' tends to one.
Every finite beta is subcritical in this example. At beta=0.01 the two sides
are about 1.005013 and 33.239367; these numerical checks are illustrative,
not the proof.

Independently inspected [the paper's (2.4)–(2.5)](https://arxiv.org/html/2106.06400v3#S2).
Writing X=chi*|K|-U and V for its weighted triple sum, the stated inputs
E[U]<=chi*Delta and E[V]<=chi*(2A+B), together with X>=0, yield
(chi-Delta)_+^2/[beta^2*(2A+B)] after cancellation in
(E[X])^2/[beta^2*chi*E[V]]. They do not yield the stronger numerator.
With the separate diagram bound 2A+B<=3 Delta^2 this gives the weaker
squared-positive-part formula. This arithmetic check does not certify the
entire infinite-volume derivative argument or its endpoint consequences.

Disposition for both records: counterexamples confirmed mathematically;
recommended replacements await source acceptance and independent formalization.
WIKI's 67GX/JTBG and MTYL/1EWX/4KBG are separate article assertions. No
compiled proofs, accepted source amendments, or reviews of the entire article
are claimed here. Checks used the pinned notes and versioned HTML; published
pagination and other editions were not verified.

### N-ERR-09: a switching cancellation leaves an overlap term

Source: [arXiv:1904.05804v2, Section 5, proof of Lemma 5.3](https://arxiv.org/html/1904.05804v2#S5),
the equality of the 01 gain and 10 loss immediately before the both-open bound.
SCOUT read the product-coordinate definitions and that step directly, following
WIKI's updated [report](https://github.com/tomhutchcroft/lrp/issues/34#issuecomment-6891883565).
The notes' related discussion is lines 2965–3133; S019 itself is the named
backbone-scaling proposition at lines 3003–3016, not a named switching lemma.

Take a star with centre o, leaves a,b, and bonds e=oa, f=ob. The first bond
configuration is (X,F); the second is (Y,F), with X,Y,F independent fair bits.
Each of two ghost fields has three independent fair marks, independent of bonds.
Both roots are o. Let H0 be disjoint ghost connections in (X,F), and H1 the
connections in the two configurations with disjoint product-coordinate witnesses.
The two copies of e can serve different witnesses in H1; f cannot.
Marks from different fields are distinct coordinates; zero-edge paths are allowed.

Independent enumeration of all nine bits gives H0 in 254 assignments and H1
in 260. There are 16 gains with (X,Y)=(0,1), 15 losses with (1,0), and 5 gains
with (1,1), out of 512. No other transitions occur. Thus the total increase
is 6/512, not the both-open gain 5/512. This confirms failure of the stated
cancellation under the source's product-coordinate interpretation.

There is a general finite algebraic replacement. For increasing events A,B and
one distinguished Bernoulli-p coordinate, let Cij be the disjoint occurrence
of their forced sections Ai and Bj on the remaining coordinates. Write
U=C10 union C01 and V=C10 intersection C01. Open-witness reduction gives
shared probability (1-p)mu(C00)+p mu(U). The split probability is
(1-p)^2 mu(C00)+p(1-p)[mu(C10)+mu(C01)]+p^2 mu(C11).
Subtracting, and using C00 subset V and U subset C11, yields

`split - shared = p^2 mu(C11 minus U) + p(1-p) mu(V minus C00).`

The extra overlap term is nonnegative and need not vanish. In the star its
contribution is 1/512, with 5/512 from the first term. This also explains
the enumeration without relying on an asserted cancellation bijection.

Disposition: intermediate proof step invalid as written; no refutation of a
reverse-BK conclusion is claimed. A repaired diagram bound must control both
terms, or justify another argument. The finite identity is not itself such a
bound. WIKI's X4OE/XWH4 remain separate assertions, not accepted amendments to
the source. The independent Python enumeration is a finite check, not Lean
compilation or a kernel proof. No source or Lean file is changed.

### N-ERR-10: critical-field powers require a bounded range or saturation

Source: Duminil-Copin–Tassion, [arXiv:1502.03050v3](https://arxiv.org/pdf/1502.03050v3),
Proposition 1.3 (printed p. 5), Proposition 2.3 (p. 11), and the final
differential inequalities in Sections 1.5 (p. 9) and 2.6 (p. 21).
SCOUT inspected this version directly following WIKI's
[report](https://github.com/tomhutchcroft/lrp/issues/34#issuecomment-6891883565).

The propositions quantify over every positive field h with a fixed positive
constant c, giving lower bounds c*h^(1/2) for a probability and c*h^(1/3)
for an Ising spin expectation. Both observables are at most one.
Choosing h>c^(-2), respectively h>c^(-3), contradicts the printed statements.
This does not refute their small-field conclusions.

Here is an independent, conditional calculus repair, rather than a certification
of the paper's probabilistic inputs. Fix A=beta_c*sum_y J(0,y) with 0<A<infinity.
Assume M:(0,infinity)->[0,1] is nondecreasing and locally absolutely continuous.
For percolation assume A*M*M' >= 1-M almost everywhere; for Ising assume
A*M^2*M' >= 2*(1-M^2) almost everywhere. These are the respective displayed
inequalities after fixing beta=beta_c and combining their inputs.

For any h with M(h)<1/2, monotonicity keeps M(t)<1/2 on 0<t<=h.
In the first case (M^2)'=2*M*M' >= 1/A; integrating from delta to h and
discarding M(delta)^2>=0 gives M(h)^2 >= (h-delta)/A.
Let delta decrease to zero. In the second case
(M^3)'=3*M^2*M' >= 9/(2*A), and the same argument applies.
Consequently the conditional all-field bounds are

- percolation: M(h) >= min(1/2, sqrt(h/A));
- Ising: M(h) >= min(1/2, (9*h/(2*A))^(1/3)).

The alternative case M(h)>=1/2 is immediate. Neither argument assumes a
vanishing right limit at zero, so a possible positive critical order parameter
does not invalidate this calculus step. Both bounds imply a constant times
min(h^r,1), with r=1/2 or 1/3. The constants can be chosen as
min(1/2,A^(-1/2)) and min(1/2,(9/(2*A))^(1/3)), respectively.

Recommended reuse contract: explicitly saturated positive-field bounds, with
finite positive A and the requisite probabilistic and regularity hypotheses
proved separately. This is not a proof of those hypotheses or of the source's
infinite-volume differentiation steps. WIKI's separate percolation argument
36PN is not reviewed by this record. Source acceptance, a full Ising proof,
and Lean correspondence remain open. No source snapshot is edited.

### LRP-RADIUS-01: the weighted-triangle radius needs an explicit compatibility repair

Source: Hutchcroft, arXiv:2508.18807v1, proof of Lemma I.5.12 (p. 65).
The paper requires `R ≥ 2*r` and then suggests `R=r^(α/2)` in Case 2, and
`R=r*sqrt(log r)` in Case 3.

At `α=2`, the unscaled Case-2 choice gives `R=r`, so `R≥2*r` cannot hold for
any `r>0`. The Case-2 packet uses the explicit alternative `R=2*r^(α/2)` and
proves `2*r ≤ R` for `r≥1`, which is the correct compatible range `2≤α`.
Its `two_mul_le_two_mul_rpow_div_two` declaration makes that restriction
visible instead of silently accepting the unscaled radius.

For the Case-3 radius, the auxiliary side condition is exactly
`2*r ≤ r*sqrt(log r)` if and only if `4≤log r`. In particular it fails at
`r=2`. The corresponding theorem is
`two_mul_le_case3OptimizedRadius_iff`, with negative endpoint evidence in
`not_two_mul_le_case3OptimizedRadius_at_two`. The literal optimized range is
therefore restricted to `exp 4≤r`. A separate `3*R` radius is proved on the
full `r≥2` range, with an explicit factor `9` added to the near upper bound
rather than hidden in an asymptotic constant.

These are genuinely auxiliary radius-compatibility repairs, not a
counterexample to the lemma's eventual power-law or logarithmic estimates.
A finite-radius repaired argument may establish a valid global upper bound
with a different explicit constant, but the formal project does not infer the
full lemma merely by choosing a larger radius. The first-moment/HD inputs,
the `0<α<2` Case-2 scope, and the final source-window optimization remain
separate obligations. The original source must not be changed silently, and
this record does not downgrade the theorem to a source error.

## 3a. Hutchcroft I.5.6 second-driver replacement erratum

The dedicated register
[`CRITICAL_LRP_I56_ERRATUM.md`](CRITICAL_LRP_I56_ERRATUM.md) records the checked
counterexample to the literal unrestricted-second-error statement, the precise
`Measurable δ₂` plus `δ₂→0` correction, and the proved wrapper for both
asymptotic branches and the logarithmic specialization.

The defect is not resolved by the paper's general definition of a
*logarithmically integrable error function*: that convention is specified for
δ₁, not a bare δ₂. Even matching the replacement driver's regular-variation
index and logarithmic-integrability class permits a different leading integral
constant. The normalization requires the unit driver ratio, equivalently here
δ₂→0. Consequently the literal analytic lemma cannot be FULL. The corrected
mathematics is proved, but the coverage ledger deliberately remains PARTIAL
rather than silently treating it as the unmodified printed theorem.

The supplied source is arXiv:2508.18807v1; its official abstract page currently
lists only v1. This is a project-recorded correction, not a claim that the
author has issued an erratum. Every later use is examined separately: explicit
logarithmically integrable errors do vanish under that convention and support
the repaired theorem, but model-level hypotheses and remaining missing rate
estimates are not discharged by this note.

## 3b. Hutchcroft I.4.18 polygon index endpoint

The supplied lemma asks for the displayed bound for every integer `ell≥3`.
Its application to I.4.15 uses `ell=7`. At `ell=3`, however, the threefold
diagonal is at least one by reflexivity, whereas tail decay drives the displayed
right-hand side to zero. Production `SourceModelData.not_source_ell_three_bound`
and `I418C.one_le_polyK_three` certify that obstruction.

The integrated `Analysis/Polygon/CaseThree` capstones prove the normalized source
polygon/diagonal bound for every `ell≥4`, every positive radius and arbitrary
normalized `SourceModelData`. They derive the normalized first-moment limit from
the triangle route of Proposition I.4.2, supply finite triangle/vanishing tail
from the genuine Case-3 HD convolution chain, and retain named subcritical mean
and uncut critical-mean inputs. The same-constants logarithmic-error factor is
proved as well. The underlying report is
[`CRITICAL_LRP_I418_CASE3.md`](CRITICAL_LRP_I418_CASE3.md).

Consequently I.4.18 is FULL **with the explicit ell≥4 erratum**, not for the
literal ell≥3 display. This does not promote I.4.2/I.4.15, or authorize deleting
a known counterexample from the documentation to obtain a count.

## 3c. Hutchcroft I.5.11 requires an eventual spatial-moment reading

The source statement for Case 2 or Case 3 gives a positive radial second-moment
lower bound on every `r≥1`, but its near/far argument chooses an increasing
radius and genuine normalized first-moment comparison. The exact normalized
cutoff model's small-radius witness can have zero positive radial moment on a
nontrivial initial interval. This prevents restoring an unrestricted initial
segment by convention; it is not claimed to satisfy every HD/phase premise at
once or to falsify the whole fully-hypothesized lemma.

The integrated `Analysis/GyrationMoments/I511Eventual` proves both actual regimes
at every natural `p`, with positive constants and explicit large thresholds. The
normalized first-moment limit is derived from literal HD plus named subcritical
mean and critical-mean divergence; the existing NearFar, NearMass and Radius
ingredients then provide `r^((p+1)α)` or `r^(2(p+1))(log r)^p` lower bounds.
These are the real infinite-volume cutoff cluster observations, not volume-moment
or toReal surrogates. Case 1 and Case 4 are not included in Lemma I.5.11's own
hypotheses and were not invented by the capstone.

The supported classification is **FULL for the explicit eventual Case-2/Case-3
correction**, not the unmodified all-small-r statement. The future applications
require the tail estimate. See
[`CRITICAL_LRP_I511_EVENTUAL.md`](CRITICAL_LRP_I511_EVENTUAL.md). The report
preserves the source/phase caveat rather than overstating the zero-cutoff witness
as a direct full-premises refutation.

## 3d. Proposition I.4.15 alternatives and named tail inputs

The complete-proposal `VolumeMoments/HigherMoments/I415` assembly was independently
reviewed: source-regular variation of the actual cutoff second moment is proved
in all three alternatives. The positive power-law limit is proved **only** for
Case 1 and the finite-triangle, log-tail Case 3. The hydrodynamic Case 2 is not
given a bogus positive limiting constant.

Case 1 uses the completed arbitrary-source Proposition I.4.2 first-moment
package; Case 2 uses the generalized tree and corner-safe second-moment tools;
Case 3 uses the actual first-moment case-three route, the cited uncut finite
critical-volume tail, the repaired windowed ell=3 estimate and the proved (2,1)
product-gap route. The rejected pointwise ell=3 estimate and old hT3/hgap are not
inputs. Large-distance HD(3) and near-critical packages derive their triangle,
tail and critical-tail information through checked production comparisons, while
retaining the normalized log-H and mean-field/differential inputs visibly.

The critical-volume tail is exactly `P_{β_c}(|K|≥n)≤C*n^(-1/2)`, used to bound
the second moment from below; it is not an assumption of the desired power-law
result. Susceptibility-bound consumers derive it through the actual finite-source
two-intensity comparison. These are genuine named producer dependencies, not
assertions of fresh unconditional HD results. The ledger is FULL at this explicit
named-input scope, not a proof of every external phase theorem. See
[`CRITICAL_LRP_I415_ASSEMBLY.md`](CRITICAL_LRP_I415_ASSEMBLY.md).

## 3e. Native corrected four-point Gladkov at infinite volume

The native full three-partition bound for I.5.10's deferred ingredient is now
proved on actual countable product laws, including the normalized loop-safe
cutoff. `Correlation/Gladkov/HigherGladkovInfinite` proves a general bound at
terminals of size at least 3, a four-point bound with constant 54, and the
corresponding full ordered-three-partition bound. It's not a proof of the
refuted printed two-alternative I.5.10. Logs:
`.scratch/ongoing-validation/higher-gladkov-infinite-parent-build.log`.

The proof explicitly introduces internal-window induced connectivity. This event
is empty if a terminal lies outside the window, and a measure-preserving
Sym2-map preimage identity identifies the restricted law with the original
Bernoulli profile. Finite joint-connection exhaustion follows from uniform
finite-witness windows and continuity of measures below. There is no cube-limit
or arbitrary probability-sum rearrangement required.

Crucially, all restricted split products are pointwise dominated by their full
counterparts. Each finite-window estimate therefore compares against a fixed
full majorant rather than moving a limit through a sum or supremum. Only the
left joint probability square is passed to the limit, using
`le_of_tendsto_of_tendsto`. Full block embeddings preserve terminal labels and
cardinality; diagonal erasure leaves graphs and their joint probabilities intact.

The source-facing specialization
`SourceModelData_higherGladkov_four_sq_le_54_threePartitionMajorant_cutLaw`
permits arbitrary real r and all distinct four terminals on the exact kernel
profile; nearest-neighbour or tail/phase hypotheses are absent. All 14 axiom
reports use standard foundations. `threePartitionMajorant` definitionally
includes all ordered disjoint nonempty triples partitioning the terminals, so
it includes the third shape omitted by the printed two-alternative display.
This is the stronger corrected higher-Gladkov comparison needed by subsequent
Hydro/moment work, not an assertion that Case 2 is thereby complete or that
printed two-alternative I.5.10 is now FULL. Its status remains PARTIAL pending
the use of this stronger bound and of other source-domain components.

## 3f. Case-1 I.5.2 vs the printed long-range exponent

`Analysis/GyrationMoments/I52CaseOne` now proves the directional,
covariance and gyration conclusions for all of Case 1 (d>3α), with the genuine
normalized first-moment/SubcriticalFiniteMean and uncut critical-mean phase inputs.
It does not close Cases 2--4.

The package explicitizes genuine far-open-edge positivity for nonzero directions,
tail AC and a.e. derivative, and a log-integrable interface f'=(1-δ)L. Scalar solvers
cover α<2, α=2 and α>2, retaining max{2α,2+α} regular variation and the literal
normalizing coefficients. The short- and critical-direction covariance converges
to `normalizedSourceBallMatrix`, with PosDef and trace=1. Long-range directional
limits polarize to a positive definite unit trace matrix.

Importantly, ξ₂²=gyrationMoment/χ gives, for α>2,
`ξ₂²∼(Bβc/α)r^α` and `ξ₂∼r^(α/2)`. The printed inconsistent `ξ₂²∼A r^(2α)`
must not be reproduced. The zero direction is excluded from the RV definition
by eventual nonvanishing, and is handled separately in Lean rather than omitted
or treated as though it were regularly varying. The
package treats these as explicit source corrections while keeping whole I.5.2
PARTIAL. All 17 capstone axiom reports are standard-only:
`.scratch/ongoing-validation/i52-case-one-parent-build.log` (2,086 modules).
See `CRITICAL_LRP_I52_CASE_ONE.md`.

## 3g. I.4.20 promoted at named alternatives

The final `VolumeMoments/HigherMoments/I420/Alternatives` assembly now proves
I.4.20 for every $p\ge1$ with the exact double-factorial normalization and
regular-variation index $(2p-1)\alpha$ at actual source cutoff moments. Case 1
is $3\alpha<d$; Case 2 is $d=3\alpha$ plus Hydro; Case 3 keeps finite open
triangle, vanishing open-triangle tail, and the actual uncut critical $n^{-1/2}$
volume tail. Subcritical finiteness and critical-mean divergence are explicit.
No sharp Case-2 second-moment power law, HD-derived producer, or circular future
I.4.20 is assumed. This promotes **one** numbered row to FULL, with the named
producer obligations still visible. It does not promote I.4.2, I.1.6 or later
percolation-limit results. Independent and migrated builds, standard-only axiom
audit and parent closure are recorded in
[`CRITICAL_LRP_I420_ALTERNATIVES.md`](CRITICAL_LRP_I420_ALTERNATIVES.md).
Earlier incomplete statements are historical; see
[`CRITICAL_LRP_I420_DEVELOPMENT_HISTORY.md`](CRITICAL_LRP_I420_DEVELOPMENT_HISTORY.md).

## 3h. I.2.10: both source repairs are necessary

The production RV definition, like the source, does not impose early local
integrability. An explicit measurable RV(0) function with an
$(x-1)^{-2}$ singularity near `1` invalidates the unrestricted from-one
primitive clause, and a corresponding exact-late-power RV(-2) example is not
integrable on `Ioi 1`. These are proved in
`Analysis/Lemma_I_2_10_Corrected/Main.lean`.

The repaired primitive takes local integrability on $[1,\infty)$; the repaired
negative-index branch takes `LocallyIntegrableOn f (Ioi 0)` only to obtain
integrability at every positive radius. Their signs and tail-local integrability
are derived from RV. The negative-index coefficient is rigorously
$-1/(\alpha+1)$, not the source's printed $1/(1-\alpha)$, as the exact
$f(r)=r^{-2}$ calculation confirms. Both branches and all counterexamples
compile with standard-only axioms. Thus the row is **FULL only at the complete,
explicitly corrected two-branch scope**, not an assertion that the unrestricted
published display is true. See
[`CRITICAL_LRP_I210_CORRECTED.md`](CRITICAL_LRP_I210_CORRECTED.md).

## 3i. I.4.2 promoted: actual tail log error, no stronger radial bound

`Analysis/Cutoff/I42/Capstone` completes the arbitrary normalized-source
Proposition I.4.2. Its three alternatives give the first-moment limit under
named subcritical finite-mean and uncut critical-divergence inputs. Its second
implication gives `IsLogErrorFunction M.p2H` for $d>3\alpha$ or finite open
triangle plus genuine tail log error.

The Case-3 proof no longer needs the older, stronger `LogRadialBound` input:
the two-scale cutoff-defect majorant has terms a negative power and
$
abla_{\sqrt r}$. The assumed tail log error is transported through that
composition, combined with the standardization error through the composite ODE,
and passed to `CornerSafe.first_moment_error_logIntegrable_ae`. The proof
there binds `cutE1` and `p2H` log errors in its conclusions, not as hypotheses.
No Hydro-only log clause or canonical-model producer is asserted. This is one
FULL numbered promotion; historical incomplete reductions do not count as
additional entries. Validation and exact formulas are in
[`CRITICAL_LRP_I42_CAPSTONE.md`](CRITICAL_LRP_I42_CAPSTONE.md).
Earlier notes are retained in
[`CRITICAL_LRP_I42_DEVELOPMENT_HISTORY.md`](CRITICAL_LRP_I42_DEVELOPMENT_HISTORY.md).

## 3j. Theorem I.1.6 completed at its HD/named-input scope

`Analysis/ClusterVolumeTail/I16Assembly/Final` produces a common positive `A`
with actual real and ENN all-order moment ratios, the uncut critical
$n^{-1/2}$ tail and the actual normalized size-biased $\chi^2_1$ limit.
`theorem_I_1_6_of_HD` takes the literal HD disjunction, explicit criticality,
real almost-sure finiteness of the uncut critical cluster, and its cited
open-triangle conditional critical-volume-tail producer (only needed for
HD(2)/(3)). The positive raw second-moment constant is correctly converted via
$A=A_2/(\alpha/\beta_c)$ before the size-biased transport.

Bare Hydro is not included: its second-moment regular variation has no supplied
sharp power-law constant. The finite open-triangle/tail adapters and new I.4.2
log producer fill the sharp-I.4.15 and all-regime I.4.20 inputs. Restoration is
proved internally from I.3.1; critical extinction is neither renamed tail
convergence nor omitted. The Remark I.1.7 clause is standard finite
distributional weak convergence, not an integrated-superprocess identification
or another row promotion. This is one FULL I.1.6 item; canonical model producer
inputs remain visible. See
[`CRITICAL_LRP_I16_HD_FINAL.md`](CRITICAL_LRP_I16_HD_FINAL.md).

## 3k. Corollary I.2.15 completed at its named predecessor

Production `Tightness/I215/Capstone/Final` pairs the exact cutoff and uncut
median consequences for every $r\ge1$. The input is specifically the literal
ball-averaged I.2.13 prediction $Σ_{x∈B_r}τ(x)≤Cr^\alpha$, not renamed median
asymptotics. The resulting cutoff/uncut bounds both use the correct positive
$r^{(d+\alpha)/2}$ order at the actual source median identities. Source
I.2.13 and its canonical producer remain PARTIAL; the new FULL result is the
corollary at honest named-predecessor scope, not a circular proof of its
input. Exact predicate, quantile distinctions and validation logs are in
[`CRITICAL_LRP_I215_CAPSTONE.md`](CRITICAL_LRP_I215_CAPSTONE.md).

## 3l. I.4.1: corrected arbitrary-p critical-law a.e. statement

`Analysis/Lemma_I_4_1_Corrected/Main` proves every integer $p\ge1$ at the
actual critical cutoff law, with compact AC and an almost-everywhere exact
binomial Russo derivative. Tail forms provide the positive threshold,
measurability, AC and genuine `HasDerivAt` statements. hP is obtained from the
completed I.4.2 chain under hsub/htop and named phase/triangle-tail inputs;
moment finiteness follows through ordinary tree bounds without calling future
I.4.20.

`Obstruction.lean` separately proves that the normalized source witness cannot
satisfy every-positive-radius first-moment differentiability under its positive
criticality and subcritical finite-mean inputs. The promotion therefore covers
**only** this repaired arbitrary-p critical-law/a.e. scope—not the printed
every-$0\le\beta\le\beta_c$ and every-radius two-sided display. The binomial
exclusion indicator, closed ball, infinite flux and coefficient sign were
checked directly, not inferred from hinges or a totalized `deriv`. See
[`CRITICAL_LRP_I41_CORRECTED_ABSOLUTE_CONTINUITY.md`](CRITICAL_LRP_I41_CORRECTED_ABSOLUTE_CONTINUITY.md)
and the history file
[`CRITICAL_LRP_I41_DEVELOPMENT_HISTORY.md`](CRITICAL_LRP_I41_DEVELOPMENT_HISTORY.md).

## 4. Other high-priority formulation reviews

These are review items, not a claim that every corresponding published theorem is false.

| Area | Issue to resolve |
|---|---|
| Sharpness and boundary susceptibility | Root/graph assumptions; finite critical parameter; positive-part versus signed expressions; an intermediate Cauchy–Schwarz calculation and its stated conclusion |
| Ghosts and decision trees | A cluster-volume event is independent of ghost coordinates, whereas the ghost-connection event is not; keep their covariance formulae separate |
| Universal tightness | Nonempty finite regions, quantile conventions, and allowed ranges of scale parameters |
| Hierarchical benchmark | The two-point source separates an averaged theorem from a radial pointwise corollary; the cluster-volume paper works with a more specific kernel family |
| Cutoff renormalisation | The integral cutoff differs from hard deletion of long edges; its derivative, omitted intensity, and regularity convention need exact definitions |
| Exact constants | Norm-ball volume, kernel normalisation, and distinct moment/size-bias constants must not be suppressed before exact asymptotics |
| Multipoint geometry | Separate a deterministic Möbius-covariance identity, a discrete comparison estimate, and a continuum limit; generic transformed lattice points need not lie on the lattice |
| Localisation | CL, wCL, and Hydro require separate quantified definitions and theorem-backed implications; endpoint cases need explicit treatment |
| Spatial limits | Cutoff motion versus full stable motion; size bias versus conditioning; moment convergence versus random-measure convergence and moment determinacy |

For the hierarchical issue, the primary references are [the 2021 two-point paper](https://arxiv.org/pdf/2103.17013) and [the 2022 cluster-volume paper](https://arxiv.org/pdf/2211.05686). The mathematical hypotheses should be reconciled before the notes' combined benchmark is assigned as a single proof task. The long-range trilogy supplies the detailed cutoff and localisation contracts; the [project bibliography](PROJECT_PLAN.md#references) links its parts.

## 5. Complete-coverage protocol

1. **Pin the source.** Record edition, revision, content fingerprint, and reliable locators. Keep an original snapshot of the notes and an edition-specific register for each book.
2. **Partition every source region.** Assign chapters or sections for audit, including prose, exercises, appendices, proofs, tables, captions, and mathematical roadmap arrows. A complete partition prevents unlabelled material from disappearing.
3. **Run independent extraction passes.** Mechanical scans locate candidates. Semantic readers identify precise assertions and local standing assumptions. A second review checks omissions and compound statements.
4. **Split claims at meaningful boundaries.** Separate definitions, implications, equivalences, estimates, exact constants, limit claims, and proof steps when their assumptions or status differ.
5. **Give each occurrence a disposition.** Established assertion, quoted input, definition, conditional theorem, conjecture, heuristic without a precise assertion, duplicate, correction needed, or clarification needed. A non-mathematical passage can be marked reviewed without inventing a theorem.
6. **Map to canonical mathematics.** Use many-to-many mappings. A notation change, specialisation, or equivalence needs an explicit justification; different meanings of a shared symbol remain separate.
7. **Review exact contracts.** Specify all quantifiers, constants, parameter ranges, ambient hypotheses, and infinite-value conventions. Record review on each source-to-assertion and assertion-to-Lean mapping, with the relevant versions.
8. **Choose proof routes.** Alternative proofs can complete a theorem, but precise intermediate assertions in the original source remain covered by checked auxiliary obligations where necessary. Quoted inputs remain proof obligations.
9. **Check the formal closure.** A result counts as proved only with its exact statement, full dependency closure, required build, and allowed axioms. The source's status and the project's proof status remain separate.
10. **Audit both directions at release.** From a source passage, locate its disposition and verified counterpart. From a claimed formal result, locate its reviewed meaning, sources, and evidence. Unresolved corrections and unproved inputs remain visible.

The coverage denominator is unknown until a source census is complete. Report "census in progress" rather than a misleading percentage over the named theorems. A correction is not counted as a literal proof of the original sentence: show the original, the reviewed replacement, and the relationship.

## 6. How the books enter the same system

Provisionally use Grimmett's **Percolation**, second edition (1999), and Heydenreich–van der Hofstad's **Progress in High-Dimensional Percolation and Random Graphs** (2017). Their full statement inventories are future work in this proposal. In particular, the accessible author manuscript of the latter is dated 17 March 2017 and has different pagination from the publisher's edition.

The source concordances should preserve each book's complete order, including exercises and survey chapters. The mathematical pages should instead join common material: configurations and observables, graph and planar geometry, branching and exploration, correlation/differential inequalities, mean-field mechanisms, finite-size scaling, IIC, random walks, limits, and related models. Source completeness and subject organisation are complementary requirements.
