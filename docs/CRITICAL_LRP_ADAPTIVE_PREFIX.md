# Exact adaptive prefix laws on the canonical product measure

`CriticalVolumeTail/Window/Adaptive` proves finite-time probability statements for adaptive
decision trees on an arbitrary edge set, including all of `Sym2 V`. There is no `Fintype E`,
vertex window, finite support, or halting assumption.

`LRP.Tree.DecisionTree` has a next-edge map `step : List (E × Bool) → Option E`, with `none` for
halting. Transcript recursion records each observed edge and bit and stops changing after halt.
`Lawful` identifies prefixes that follow the tree; `NonRepeating` is an explicit hypothesis on
valid histories rather than an impossible structural demand for every arbitrary list. Its fresh
histories satisfy the needed `Nodup` property.

## Exact masses and measurability

For a configuration `ω`, `bitOf ω` reads open membership as a Boolean. The exact-prefix event is
precisely the cylinder supported on the finitely many edges chosen by the transcript, with the
recorded bits. For lawful `x` with distinct queried edges, the product measure obeys

$$P\{\mathrm{transcript}(x.\mathrm{length})=x\}
 =\prod_{q\in x}\operatorname{propWeight}(\pi q_1,q_2).$$

At the long-range Bernoulli law this product is written with `bem J β q.1 q.2`. Crucially, there is
no induced vertex box: every cylindrical restriction is on the edges the adaptive tree itself
queried, including edges leaving every finite vertex window. Exterior coordinates are
unconstrained.

`longRangeMeasure_transcript_snoc` gives the one-step factor: the mass after adding `(e,b)` equals
the old prefix mass times `bem J β e b`, provided the new lawful choice is fresh. The conditional
one-edge divergence bound `bkl_openProb_le_min` retains the source orientation, with the bound
$(β_2-β_1)^2J_e/(2β_1)$ for $0<β_1≤β_2$.

The theorem `tsum_edgeMeasure_transcript` proves that at each fixed depth, the countable family
of prefix events partitions the whole configuration space and has total mass one. This is an
honest depth-`k` law, not a sum over `#E + 1` overlapping atom events. Prefix events and
revealment events are measurable. Revealment is monotone in time, and `tsum_revSet_eq_lintegral`
justifies the exchange of the edge sum with the configuration integral by Tonelli.

## A genuinely adaptive infinite-edge example

The example on `Sym2 ℕ` chooses between two disjoint infinite families of edges according to the
previous revealed bit. `adapt_is_adaptive` proves that two histories with the same length but
different final bits lead to different next queries, and `adapt_spec` computes lengths and fresh
nonrepeating trajectories. `adapt_mass_one` computes an actual prefix mass.

This witness is deliberately not identified with the cluster exploration: it demonstrates
adaptivity and an infinite edge type, not the source's cluster-stopping rule.

## Still open

The file does **not** prove the depth-`k` KL chain rule, the identification of total query weight
with `∑_{i<k}J(T_i)`, or the `k → ∞` passage. The one-step weight and per-edge divergence estimate
are inputs to, not a substitute for, those steps. It also does not specialize the general product
law to the actual cluster rule, formalize Borel-computability, prove source Theorem 3.1, or infer
a critical volume tail or susceptibility bound. See
[the cluster exploration](CRITICAL_LRP_INFINITE_EXPLORATION.md) and
[the independent generalized transcript object](CRITICAL_LRP_INFINITE_TRANSCRIPT.md) for the
other ingredients that remain to be joined.

## Coordinator-constructed replay and first mass

`Analysis/DecisionTree/{History,Replay,AnswerStream,OneStepMass}` now proves exact state replay
between `LRP.Tree.DecisionTree` and `Inf.istate`, with freshness from the concrete next-edge rule.
The reconstructed `AdaptiveSequence.seq` uses the next adaptive prefix to identify the selected
edge and bit; it does not force adaptive queries into a fixed enumeration. `seq_of_step_some` and
`seq_of_step_none` give the two single-step cases.

`OneStepMass` then computes the canonical mass of each possible first answer. The subsequent
`PrefixIdentity`, `PrefixLaw`, `AdaptiveStream`, and `AdaptiveCheck` modules extend this to exact
answer/history event identities at each finite depth, canonical adaptive product masses, and total
mass one for the adaptive example's answer-word partition.

`ExactInterface`, `ExactPrefix`, and `ExactPrefixLaw` retain the independently checked padded-list
formulation in the nested `AdaptiveSequence.ExactPrefix` namespace. `HaltingDomain` analyzes the
first halt and proves the open-/closed-star distinction without assuming that finite discovered size
forces termination. `StreamLaw` supplies the measurable `ℕ → Option Bool` pushforward probability
law, exact lawful-prefix marginals and normalization over the $3^n$ coordinate cylinders. This is
not an arbitrary-tree Boolean-word surjectivity claim or a separate projective-limit construction.

These prefix layers do not themselves discharge the conditional KL chain, infinite-time divergence
passage, canonical revealment budget or ambient cluster-tail estimate. The subsequent
[query-plan bridge](CRITICAL_LRP_ADAPTIVE_PLAN.md) supplies the exact finite-dimensional canonical
KL identity and its finite-vertex bound. It leaves the weighted-infinite-edge budget and all later
critical comparison steps open. See [the reconstruction note](CRITICAL_LRP_CLUSTER_REPLAY.md).

## Canonical cluster-event compatibility

The later [cluster-decision layer](CRITICAL_LRP_CLUSTER_DECISION.md) identifies the actual model
tail `M.lawTailAt β n` with the canonical replay tree's halting probability and constructs finite
simple open-path witnesses for it. This closes the event/decreteness problem, but does not replace
the remaining stopping-time conditioning, revealment budget or entropy comparison.
