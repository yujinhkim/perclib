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

## Remaining work

The package does not yet prove the general finite-prefix identity at every depth or the adaptive
KL chain rule. It does not construct a full divergence budget or prove the limit as the depth tends
to infinity. It also does not identify every halting index with every possible adaptive rule, prove
Borel-computability of the critical event, lift it to an infinite-volume two-intensity comparison,
or supply `SusceptibilityBound` and a critical $n^{-1/2}$ volume tail.

Those steps remain separate: combine the replay equivalence with adaptive product-fibre identities,
then the resulting revealment charging and event assembly. The first canonical mass computation
is a foundation and non-vacuity witness, not the completed Hutchcroft argument.
