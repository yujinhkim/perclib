# Source comparison: Proposition I.3.1

## Source and reviewed production

- Tom Hutchcroft, *Critical long-range percolation I: High effective dimension*,
  arXiv:2508.18807v1, Proposition I.3.1, supplied PDF pp. 28--29.
- Source text: `.scratch/source/paper-tex.txt`, lines 649--735 of the reviewed
  extraction, through the end of the proof (the restoration estimate is display
  (I.3.1)).
- Supplied PDF SHA256:
  `c6fa1e85ebe807d99d03417030eb6b6b8e153bd4b357b60c4e6538cc921e22a3`.
- Production: `.scratch/critical-lrp-orchestration`, commit
  `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, Lean 4.35.0.

The accepted private packet was integrated without changing its mathematical
statements into `PercLib/CriticalLRP/Analysis/I31/Basic.lean` and
`PercLib/CriticalLRP/Analysis/I31/Main.lean`. The report below records the
source audit of that packet; its references to the two private files name their
contents before integration.

## Exact printed statement

The common hypotheses are
$\mathbb E_{\beta_c,r}|K|\asymp r^\alpha$ as $r\to\infty$ and an increasing
$f:(0,\infty)\to(0,\infty)$ whose inverse is doubling.

1. If positive $c,C$ satisfy
   $$\hat{\mathbb P}_{\beta_c,r}(cf(r)\le |K|\le Cf(r))\ge c
     \quad(r\ge1),$$
   then $\mathbb P_{\beta_c}(|K|\ge n)\succeq f^{-1}(n)^\alpha/n$ for every
   $n\ge1$.
2. If for each $\varepsilon>0$ there is $\delta>0$ such that
   $$\hat{\mathbb P}_{\beta_c,r}(|K|\le\delta f(r))\le\varepsilon
     \quad(r\ge1),$$
   then $\mathbb P_{\beta_c}(|K|\ge n)\preceq f^{-1}(n)^\alpha/n$ for every
   $n\ge1$.

The source also mentions, but does not make part of either item's hypotheses,
regular variation as a sufficient condition for inverse doubling and tightness
of normalized size-biased laws as a sufficient condition for the two displayed
probabilistic hypotheses. Those remarks are not needed for this proposition.

## Exact model and tail carrier

For `M : SourceModelData`, the implementation uses the project-owned definitions
in `Orchestration/Defs.lean` and `Analysis/Cutoff/Defs.lean`:

- `M.cutProb r` is
  `bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit`.
- The uncut law is
  `bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit`.
- `M.cutLaw r = edgeMeasure (M.cutProb r)` and
  `M.criticalLaw = edgeMeasure (bernoulliEdgeProb M.kernel … M.betaCrit)`.
- `M.cutMoment 1 r` is the extended-nonnegative first cluster moment, not a
  mean fabricated by first mapping infinity to a real number.
- `M.tailProb n` is
  `M.criticalLaw.real {ω | (n : ℝ≥0∞) ≤ clusterVol ω 0}`.
  Thus an infinite cluster is in every positive natural tail, exactly as in
  the printed statement. The conclusions do **not** use `volumeLaw ... |>.toReal`
  on the uncut law; that older carrier loses the infinite-cluster event.

The upper and lower real thresholds use the same event with
`ENNReal.ofReal n` in place of the natural cast. Constants are existential and
independent of $n$, which is precisely the printed $\preceq,\succeq$ notation.
The radius convention is exactly $r\ge1$, the event is $|K|\ge n$, and both
size-biased hypotheses range over every $r\ge1$.

## Public results and their actual premises

### Item 1: `proposition_I_3_1_lower_nat_sourceModelData`

Inputs, in addition to `M`, `f`, `g`, and real constants `c,C,a,q,Dbl`, are:

- `0 < c`, `c ≤ C`, `0 < a`, `0 < q`, and `0 < Dbl`;
- for every $r\ge1$,
  `a * r^M.α ≤ (M.cutMoment 1 r).toReal`;
- for every $r\ge1$, the literal band lower bound
  `q ≤ (sizeBiasedBaseLaw (volumeLaw (M.cutProb r) 0)
    (Icc (c*f r) (C*f r))).toReal`;
- `Monotone g`, positivity of `g` on `(0,∞)`, the inverse-doubling estimate
  `g(2x) ≤ Dbl*g(x)` for `x≥1`, `Tendsto g atTop atTop`, and
  `f(g(x)) = x` for `x>0`.

Its conclusion is exactly `∃K>0, ∀n≥1, K*g(n)^M.α/n ≤ M.tailProb n`.
No small-lower-tail hypothesis is present. A separate positivity premise on
`f` is unnecessary: `f(g(x))=x` supplies positivity at the selected radii.

### Item 2: `proposition_I_3_1_upper_nat_sourceModelData`

Inputs are `0 < B`, `0 < a`, `0 < Dbl`, both printed two-sided first-moment
bounds (the lower bound with `a`, the upper with `B`), and:

- the exact small-lower-tail hypothesis for every positive `η`, with a positive
  `δ`, using `Iic (δ*f r)` at every `r≥1`;
- positivity of `f` at every `r≥1`, and the same monotone, positive, doubling,
  unbounded-inverse interface for `g` and identity `f(g(x))=x`.

Its conclusion is exactly `∃K>0, ∀n≥1, M.tailProb n ≤ K*g(n)^M.α/n`.
No size-biased band interval hypothesis is present.

### Combined natural and real forms

- `proposition_I_3_1_nat_sourceModelData` combines the preceding independent
  results and returns `Kl,Ku>0` with both inequalities for every natural `n≥1`.
- `proposition_I_3_1_real_sourceModelData` returns thresholds `Nl,Nu` and
  positive constants `Kl,Ku`, with the lower bound for real `n≥Nl` and the upper
  bound for real `n≥Nu`, on the direct extended-cardinality tail.
  Its enlarged band endpoint is `max C C₀`, where `C₀` is the proved restoration
  constant; probability and `ofReal` are monotone, so no source content is lost.

The real form intentionally combines both item hypotheses. The separate natural
forms are the statements proving that Item 1 does not need Item 2's hypothesis
and Item 2 does not need Item 1's hypothesis.

## Restoration and lattice specialization, not additional hypotheses

The old wrapper left the following unproved: full-law finiteness `hfin`, degree
`hD`, ghost root-maximality `hG`, tail positivity `hTailPos`, and positive
intensity. They are not premises of any final theorem above.

- `exists_source_restoredDegree` proves, for every source model, a positive `C`
  such that the actual `shiftProb` row at every vertex and every `r≥1` is at most
  `ENNReal.ofReal (C*r^(-M.α))`.
- The pointwise estimate is `q_e ≤ β_c (J_e-J_{r,e})`. Within the cutoff ball the
  kernel gap is `K(r)`, and outside it is `K(ρ(x-y))`. The near term uses a finite
  support sum over the actual source-norm ball and `NearBall.exists_card_const`.
  The far term uses the unbounded `tsum_Wt_tail_le_srcNorm`, with the model's
  proved kernel power bound. This is an infinite-lattice estimate, not a
  finite-window surrogate.
- `ghostHits_shift` and `ghostHits_eq_origin` prove equality of ghost-hit
  probabilities under translation, by reindexing the actual ghost-avoidance
  product and using `edgeMeasure_shift_invariant`.
- `ghostHits_le_add_of_degree_real` proves the restoration correction with
  finiteness required only at the cutoff law. `ghostHits_le_two_mul_mean_of_restoration`
  then supplies the ghost bootstrap without any full-law finiteness premise.
- `one_sub_exp_neg_one_mul_configTail_le_ghostHits` proves the direct tail/ghost
  comparison. Infinite clusters have ghost-avoidance mass zero and remain in
  the tail event.
- The first-moment lower bound forces each finite cutoff moment to be finite
  (otherwise its `toReal` would be zero), and `betaCrit_pos_of_cutMoment_lower`
  proves `β_c>0` by comparing the moment at zero intensity, which is one, with an
  unbounded power lower bound. `tailProb_nat_pos_of_beta` proves positivity at
  all positive natural levels by opening a repeated nonzero-step lattice path.

These results specialize to `SourceModelData` itself: they are not assertions
about an abstract `lrKernel` with cutoff as a free assumption.

## Comparison with the printed proof and disclosed source slips

The mathematical steps follow the printed lower-band argument and the upper
ghost/restoration argument. Two obvious slips in the printed proof were audited:

- after choosing `r=f^{-1}(1/(δh))`, a later displayed condition reads
  `r ≥ f^{-1}(h/δ)`; the used scale and preceding argument require the reciprocal
  form `1/(δh)`;
- the final ghost-to-tail display writes `|K| ≥ m` while all the ghost and
  resulting inverse-scale estimates are at level `n`.

The formal proof uses the coherent `1/(δh)` and `n` conventions. These slips do
not change the proposition's printed hypotheses or either conclusion. No source
hypothesis has been silently strengthened to accommodate them, and no corrected
variant of the proposition itself is being asserted.

## Exclusions / scope

This work does not prove or claim:

- the HD two-point estimates, high-dimensional moment asymptotics, tightness of
  normalized size-biased laws, or regular variation/inverse-doubling as a general
  implication;
- Proposition I.3.2, first-order asymptotics, weak convergence, or scaling limits;
- a concrete high-dimensional model instantiation of the moment, band, or tail
  inputs, or that all those inputs hold simultaneously in a named regime;
- infinite-lattice results by identifying a finite window with the infinite
  cluster, `toReal`-infinity control, `cutoffPiFamily`, `disjSet` substitutions,
  or any weakening of the source's cutoff/restoration carrier.

The proposition is conditional: its moment and item-specific band/tail displays
remain hypotheses exactly as printed. FULL here means the printed conditional
proposition at its actual source model, including both items, the real-threshold
argument, every positive natural level, and the lattice/restoration proof steps.

## Promotion and axiom audit

The evidence supports promoting ledger row **I.3.1 to FULL**, not merely adding a
helper theorem. The old blockers `hfin`, `hD`, `hG`, `hTailPos`, and positive
intensity have all been eliminated or derived. There is no residual premise that
is not either the source model structure, a printed probabilistic hypothesis, or
the analytic inverse/doubling interface consumed by the source proof.

`build.sh` compiled the private `Basic.lean` and then `I31.lean` against the
validated production with `warningAsError`, `autoImplicit=false`, and the
standard linter. Integration repeats those strict checks on the two production
modules.
Every target below prints exactly the permitted axioms
`[propext, Classical.choice, Quot.sound]`:

- `proposition_I_3_1_lower_nat_sourceModelData`;
- `proposition_I_3_1_upper_nat_sourceModelData`;
- `proposition_I_3_1_nat_sourceModelData`;
- `proposition_I_3_1_real_sourceModelData`;
- `exists_source_restoredDegree`;
- the supporting direct-tail and ghost/restoration results.

There is no `sorry`, `admit`, `native_decide`, custom axiom, or
conclusion-shaped source input in the private overlay.
