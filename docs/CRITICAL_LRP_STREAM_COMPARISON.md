# Infinite answer-stream KL and event comparison ingredients

These modules implement the distinct general ingredients needed for the two-intensity comparison in
Hutchcroft, [arXiv:2106.06400v3](https://arxiv.org/abs/2106.06400v3), Section 3. They do not
individually prove the complete model-tail comparison.

## What is now proved

**An actual Borel event on infinite answer streams.** `DecisionTree/BorelComputes` relates halting
of any decision tree to existence of `none` in its ternary answer stream. The event is the countable
union of finite-coordinate cylinders whose index is a `none`. Its preimage under the measurable
stream map has the same law as the tree's halting configuration set. Hence a canonical cap-`n`
replay Borel-computes `{|K_root| ≥ n}`, and `model_lawTailAt_eq_streamLaw` expresses the source
model's tail as that stream law. `UnboundedHalting` proves through an arbitrarily late open star
edge that this infinite event cannot be replaced by one uniform finite-depth cylinder.

**A genuine infinite-stream entropy estimate.** `AdaptivePlan/StreamKLLimit` identifies each finite
transcript marginal with the existing real `klStream`, including zero-mass entries. The ratio
density correctly loads the `β₁` mass against the `β₂` marginal, and its `klFun` integral equals
`klStream`. Applying the cylinder-projective marginal theorem then bounds the actual
`InformationTheory.klDiv` of the two infinite `streamLaw` objects. This is not an alias for a
finite sum or a finite-cap exploration. It works for nonnegative edge weights and absorbing
halting histories, with `FreshAlong` and positive intensities explicit. The unconditional
`klDiv_streamLaw_le_iSup` may of course have a trivial `⊤` right-hand side.

**Generalized Pinsker at the exact event coefficient.** `RelativeEntropy/BernoulliPinsker` and
`RelativeEntropy/EventComparison` use the two-point coding from
`RelativeEntropy/EventComparison/Defs.lean`. They establish
$$|P(s)-Q(s)|^2 \le 2\max\{P(s),Q(s)\}\,D(P\|Q).$$
The proof includes event probability zero and one via absolute continuity from finite divergence.
`AdaptivePlan/FiniteDepthComparison` composes this with the finite answer-law divergence and has
the exact `|β₂−β₁|²/β₁` coefficient in its finite scope. Its positive-weight, finite-vertex,
answer-pattern hypotheses are not relabeled as an infinite-depth model theorem.

**Positive incident total and division normalization.** `Orchestration/SourceModelPositivity`
uses eventual positivity of the radial profile to show some lattice point has positive kernel
weight, and thence strict positivity of every source model's common incident total. Division by
that total produces incident sum one. It also proves the corresponding rescaling identities for
open probabilities, revealment-weight constants, and the coefficient in the application. No claim
that every small-radius off-diagonal weight is positive is made.

## General comparison and the source-model tail

`AdaptivePlan/AllTimeRevealment` now identifies the all-time revealed weight with the supremum of
its finite-horizon versions, using monotone unions and the nonnegative edge-weight KL chain. It
does this without imposing a uniform halting time or silently interchanging two unrelated suprema.
`AdaptivePlan/SourceComparison` combines this with the genuine infinite-stream KL bound and
generalized Pinsker. In particular, `source_event_comparison` proves display (3.1) for every
measurable event on the ternary answer stream, with the real positive intensities ordered as in
the source and the exact coefficient; `source_event_comparison_min` gives the two-order form.
`MeasurableOnlyFailure` records why this cannot be promoted to an arbitrary measurable
configuration-space event.

`Orchestration/SourceNormTransport` upgrades the scalar rescaling calculations to an equality of
the actual configuration-space laws. It proves that the map $(\beta,J)\mapsto(c\beta,J/c)$, for
$c>0$ and nonnegative $J$, leaves the law fixed, with event and integral corollaries. It does not
claim that the rescaled profile retains the source's particular error-function shape.

`CriticalVolumeTail/ClusterTailNorm` supplies the explicit cap-$n$ cluster charge and the real
arithmetic giving
$$P_{\beta_2}(|K_0|\ge n)\le 2P_{\beta_1}(|K_0|\ge n)+
\frac{4A}{\beta_1}(\beta_2-\beta_1)^2\sum_{k=1}^nP_{\beta_1}(|K_0|\ge k),$$
not merely a quadratic event estimate. Its `theorem13_tail_comparison_at_source` discharges the
incident-total premise from `SourceModelRowSum`: $A=\sum'_x M.\mathrm{kernel}\,s(0,x)$ for an arbitrary `SourceModelData`.
Thus the **fixed-parameter, unnormalised** two-intensity cluster-tail comparison is no longer an
abstract KL-chain wrapper, and no extra one-arm summability or common-total hypothesis is
introduced.

## Still distinct from the near-critical conclusions

The uncapped revealed-weight series can be `⊤`. That trivial extended-right-hand-side case needs
to be separated from a finite revealed-weight computation, not discarded. Finite-row weights do
not themselves give a finite cluster mean, and `klDiv_streamLaw_le_budget` needs a *real* budget
bound. The Borel identity pertains to probabilities, not to divergence. Therefore a full comparison
of two model-event probabilities still needs the correct conversion of all-time revealment into
the appropriate bound, with units and denominator conventions explicit.

The source's original general-infinite result uses a changed normalization, a Borel-computed
cluster event, and a finite cap on explored vertices. These structural items are now available,
and the two-intensity inequalities above preserve both their carriers and normalization factors.
The following theorem is **not** claimed here: a complete near-critical susceptibility bound, a
critical-volume $n^{-1/2}$ law, or an unconditioned finite first moment at the lower intensity.
The susceptibility corollary retains its layer-cake and Markov inputs explicitly.

The next `NearCriticalAdapters` module uses the **proved** infinite-volume layer-cake and Markov
inequalities instead of leaving them as hypotheses. It proves
`twoIntensityTailComparisonFinite_at_source`, with $A$ the explicit origin row sum, and a finite
lower-intensity susceptibility as the only first-moment input. Its unrestricted companion keeps
the stronger premise of finiteness at every positive intensity separate.

For the cited critical-tail application, `exists_criticalVolumeTail_at_source` retains precisely
`K ≥ 0`, `β_c > 0`, and the mean-field `SusceptibilityBound K`. The near-critical lower intensity
used in the proof is always strictly below criticality, so the bound supplies both local
finiteness and the required $K/\sqrt{n}$ estimate; no finite critical susceptibility is invented.
`exists_case3_hgm_at_source` separately retains finiteness of the cutoff second moments.

`Analysis/NearCritical/AnalyticBound` also formalizes a relevant scalar mean-field integration
step: from a differentiable real $\chi$, its monotonicity and divergence at criticality, a uniform
envelope $1\le\Delta\le D$, and the stated differential lower bound, it obtains a constant times
$(\beta_c-\beta)^{-1}$. A nonconstant example verifies the whole analytic hypothesis package.
This is not yet an instantiation to the canonical lattice: the actual differential inequality,
normalized triangle envelope, finite real first moment, monotonicity/smoothness and divergence
remain to be proved there. It is analytic support, not a substitute for classical sharpness.

## Source-model finite moments and left regularity

`Analysis/HighTemperature/Basic` supplies a genuine model-side instance: for every
`SourceModelData` with common incident mass $A$, `β A < 1` implies finiteness of every natural
cluster-volume moment at every root of the actual uncut source law. It also constructs a positive
finite-intensity interval $(A.toNNReal+1)^{-1}$, using only summability, translation invariance, and
$1-\exp(-βJ)\le βJ$. This is not a claim of finiteness throughout subcriticality.

`Analysis/NearCritical/Regularity` proves left continuity of the actual uncut susceptibility in the
intensity, including an infinite endpoint. From the named `SubcriticalFiniteMean` and an infinite
critical mean, it derives real left-critical divergence and monotonicity, exposing the actual
function consumed by `AnalyticBound`. A two-point lower specialization derives infinite critical
mean from that explicit input. Conversion to reals requires finite values everywhere relevant;
`toReal ⊤ = 0` is never used as a substitute for finiteness.

The final analytic bound still keeps $β_c>0$, `SubcriticalFiniteMean`, the derivative
representative and continuity, the differential estimate, the triangle envelope and an infinite
critical mean as separate premises. We therefore have more of the interface genuinely assembled,
but not model-level sharpness or the source differential/triangle inputs.
