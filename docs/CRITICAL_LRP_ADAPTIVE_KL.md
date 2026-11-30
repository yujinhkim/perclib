# The finite-depth adaptive conditional KL chain

`AdaptivePlan/StreamKL.lean` is the independently rebuilt `smx2xm106/m3` package with
production/public module headers. It formalizes the source orientation $D(P_{\beta_1}\Vert
P_{\beta_2})$ over finite adaptive answer words, using the three values open, closed and halted.

## Correct stopped-stream semantics

`xOf` reconstructs from an answer word an optional recorded history. An inconsistent prefix may be
dead. A halted run is absorbing, carries `δ_none` afterwards, and contributes no new Bernoulli
factor. A `none` answer while querying kills the run. A pattern whose symbols contradict a frozen
prefix has an empty event, not an invented continued run.

`FreshAlong` is the accurate freshness condition at histories that the tree actually records. It is
implied by production `NonRepeating`, but does not require freshness on arbitrary, unreachable
lists. Lawful history/product-cylinder proofs then apply with no finite edge set or global halting
assumption.

## Conditional weights and the chain

`mass_snoc` factors the next answer word's canonical prefix mass by the conditional one-step
weight. The abstract `kl_chain` states the finite conditional chain with explicit absolute
continuity hypotheses. `Mass` and the pattern probabilities prove those hypotheses at positive
edge weights and positive intensities.

The principal results are:

* `klStream_eq_chain`, the exact expected conditional-divergence chain, with `stepKL = 0` at
  dead/halted nodes;
* `klStream_le_budget`, bounding this finite-depth divergence by
  $((β₂-β₁)^2/(2β₁))$ times the expected query weight, in the source-oriented `budget`;
* `enumTree_klStream_le`, a non-vacuity witness on a never-halting infinite-edge tree.

The witness tree does not choose its next query from answers, and it is not the cluster exploration.
They are deliberately not confused: the general theorems cover arbitrary trees satisfying
`FreshAlong`, including the genuinely adaptive case.

`klStream` is presently a real finite sum using `Real.log`, not a new statement of
`InformationTheory.klDiv` on `ℕ → Option Bool`. Many finite answer words may be empty. Their
zero-mass/support analysis is part of the proof, not an asserted Boolean surjectivity claim.

## Canonical revealment and horizon conversions

`AdaptivePlan/KLRev.lean` converts the depth-finite real budget into canonical measured
revealment, bounds `klStream` by that budget, and instantiates the result at the cluster replay
tree. `AdaptivePlan/KLRevLE.lean` requires only a uniform incident-weight upper bound, and also
supplies an incident-supremum form; the concrete radial normalization calculation remains open. The replay application assumes `hJpos : ∀ e, 0 < J e`. The paper's
radial kernel is zero on loop pairs, so the original positive-weight theorem cannot be instantiated
at its model. The subsequent `AdaptivePlan/NonnegKL` module removes that premise by computing the
conditional law at a zero-weight edge. Its radial-model form and a concrete summable one-dimensional
witness are documented in [the nonnegative KL note](CRITICAL_LRP_NONNEGATIVE_KL.md).

`Revealment/BudgetFibre.lean` identifies both sides of the finite-word/per-edge bridge with the
integral of the actual next-query weight. Dead and halted patterns contribute zero; freshness or
halting is not assumed. `Revealment/BudgetHorizon.lean` also gives a finite-horizon identity and an
all-time identity under an explicit real-summability hypothesis. A compiled counterexample in
`AllTimeObstruction.lean` shows why this hypothesis cannot be dropped when `ENNReal.ofReal` is
pulled through a real `tsum`.

`Revealment/IncidentWeight.lean` identifies the incident weight with a vertex-indexed sum, and
its real-normalization wrapper keeps summability and the common real total explicit. This supplies
the conversion at any model satisfying those inputs; it does not evaluate them for the radial
model. See [the incident-normalization note](CRITICAL_LRP_INCIDENT_NORMALIZATION.md).

## Remaining gaps

The depth-finite word budget and canonical measured budget are now identified, rather than left as
a missing conversion. The depth-infinite KL bound, infinite-volume critical comparison, concrete
incident-weight normalization, and critical tail remain open. Finite-depth work, or an all-time
identity with a summability premise, is not relabeled as the source's complete divergence
comparison.
