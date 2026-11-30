# Replayed cluster history and adaptive first answers

`Analysis/DecisionTree/{History,Replay,AnswerStream,OneStepMass}` connects the canonical
next-edge exploration to the adaptive decision-tree API without assuming a finite edge set or
almost-sure halting. The reconstruction is not a finite-box approximation: the histories may be
any finite prefixes of an infinite-edge exploration.

## Replayed state and freshness

For a transcript entry `q = (e,b)`, `LRP.ClusterReplay.replayUpdate` applies
`LRP.Reveal.Inf.istepAux` at that recorded bit, rather than inventing a second update rule.
The fold is `historyState`, starting with the root and no queries.

Two exact identities describe the finite queried set:

* for arbitrary initial state `st`, `foldQuery_quer` gives
  `(L.foldl replayUpdate st).quer = st.quer ∪ L.toFinset.image Prod.fst`;
* from the root's empty queried set, `historyState_quer` identifies the result with the set of
  all edge labels appearing in the recorded history.

`replayTree` selects the canonical `Inf.nextEdge` from the reconstructed discovered set and
queried set, stopping if the discovered-set cap has already been reached. At `nextEdge = none`
the decision-tree step also returns `none`; no claim is made that this occurs for every root or
trajectory. The first closed star remains an explicit non-halting example.

`replayTree_nonRepeating` proves freshness on arbitrary recorded histories: the selected edge
cannot already occur among the history's labels. `historyState_append` identifies appending one
entry with the corresponding replay update, and `historyState_transcript` proves that running
this decision tree gives exactly the canonical `Inf.istate`. This is an exact operational
compatibility statement, not just a renaming of the source's stopping-time hypothesis.

## Adaptive answers without a fixed edge enumeration

`LRP.ClusterReplay.AdaptiveSequence.seq T u k` returns

$$(T.\mathrm{transcript}(u,k+1))[k]?\; .$$

where `.map Prod.snd` is applied to that optional history entry. The selected edge is therefore
the genuinely adaptive one chosen by the decision tree, not an edge predetermined by one global
`ℕ → E` enumeration. Looking beyond the current transcript naturally gives `none`, so halted
prefixes acquire the required empty padding without inventing support on other trajectories.

`seq_of_step_some` computes that when the next step chooses `e`, the answer is `some (u e)`.
`seq_of_step_none` computes that at a step returning `none`, the answer is `none` as well.
These are genuine next-prefix semantics, not an assertion that the empty symbol denotes a
configuration-independent halting time.

## Concrete canonical mass witness

For the actual adaptive tree on the infinite edge set `Sym2 ℕ`, `OneStepMass` computes the
first answer's distribution under the canonical long-range law. For each Boolean `b`,

$$P_\beta\{\omega \mid \mathrm{seq}(\mathrm{adaptTree},\mathrm{bitOf}(\omega),0)=b\}
 =\operatorname{ofReal}(\mathrm{bem}(J,\beta,\mathrm{natEdge}(0,\mathrm{true}),b)).$$

Here `natEdge(0,true)` is the first edge chosen by that adaptive tree. The singleton-history
proof of lawfulness and duplicate-freedom feeds the existing exact product-cylinder theorem. This
is a real canonical product-measure instance, not a symbolic wrapper about boxed weights.

## Exact finite prefixes and their probability law

The continuing modules `PrefixIdentity`, `PrefixLaw`, `AdaptiveStream`, and `AdaptiveCheck` prove
this bridge at every finite depth. Equal answer prefixes determine equal histories. Conversely,
when the time-$k$ history has length $k$, equal histories determine the same answer prefix. For
lawful `x`, the answer-prefix event equals the transcript event, so distinct queried edges give
exactly the canonical product mass. This requires no finite-edge, finite-window, or halting premise.

`ExactInterface`, `ExactPrefix`, and `ExactPrefixLaw` provide an independently proved per-step and
list-valued interface in the nested namespace `AdaptiveSequence.ExactPrefix`. Its `ansPrefix_eq`
equation maps the actual transcript to `some` answers and appends exactly the required `none`s after
halting; padding arbitrary prefixes is neither needed nor asserted. Overlapping theorems are kept in
separate intentional namespaces rather than colliding with the general prefix API.

On the genuinely adaptive example, every answer word reconstructs a lawful, nonrepeating history.
Its finite answer-word events have the resulting adaptive product masses, are pairwise disjoint,
cover configuration space, and have total mass one.

## Halting domain and measurable infinite answer stream

`HaltingDomain` characterizes the first halting time `haltTime?`, the frozen transcript length
$\\min(k,j)$, and finite-coordinate locality. It identifies replay-tree halting with the
exploration's actual `Stalled` predicate. The open star eventually pauses; the closed star keeps
querying fresh closed edges forever even though its root cluster is a singleton. A finite candidate
cover does imply a halting bound, but no global halting claim is made. Its answer-specific additions
live in `ClusterReplay.HaltingDomain.AdaptiveSequence` to distinguish them from the general API.

`StreamLaw` defines the honest measurable map from configurations to `ℕ → Option Bool`, using a
local discrete measurable structure on `Option Bool`, and its pushforward probability law under the
canonical product measure. It computes precise finite-dimensional product masses on realized lawful
histories and proves normalization over all $3^n$ coordinate patterns. Never-halting trees assign
zero mass to every `none` pattern. Arbitrary-tree realizability of every Boolean word is not claimed.

## Remaining work

The package now proves the general finite-prefix identity at every depth, but not the adaptive KL
chain rule or the averaging over previously revealed histories. It does not construct a full
divergence budget or prove the limit as the depth tends to infinity. The pushforward stream law is
not a separate projective-limit construction. It also does not establish a canonical revealment
budget, prove Borel-computability of the critical event, lift the result to an infinite-volume
two-intensity comparison, supply `SusceptibilityBound`, or prove a critical $n^{-1/2}$ volume tail.

Those steps remain separate: combine the replay equivalence with adaptive product-fibre identities,
then the resulting revealment charging and event assembly. The first canonical mass computation
is a foundation and non-vacuity witness, not the completed Hutchcroft argument.
