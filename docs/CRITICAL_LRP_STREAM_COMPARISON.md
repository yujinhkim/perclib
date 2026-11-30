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

## Still distinct from event comparison

The uncapped revealed-weight series can be `⊤`. That trivial extended-right-hand-side case needs
to be separated from a finite revealed-weight computation, not discarded. Finite-row weights do
not themselves give a finite cluster mean, and `klDiv_streamLaw_le_budget` needs a *real* budget
bound. The Borel identity pertains to probabilities, not to divergence. Therefore a full comparison
of two model-event probabilities still needs the correct conversion of all-time revealment into
the appropriate bound, with units and denominator conventions explicit.

The source's original general-infinite result uses a changed normalization, a Borel-computed
cluster event, and a finite cap on explored vertices. These structural items are now available.
The following theorem is **not** claimed here: a complete near-critical susceptibility bound, a
critical-volume $n^{-1/2}$ law, or an unconditioned finite first moment at the lower intensity.
The next assembly work has to use the finite revealed-weight cases without smuggling in those
missing probabilistic inputs.
