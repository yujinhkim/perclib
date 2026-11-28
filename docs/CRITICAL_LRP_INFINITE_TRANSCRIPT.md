# Honest generalized transcript laws and the capped-marginal boundary

`Analysis/RelativeEntropy/InfiniteTranscript` constructs a full transcript law from an arbitrary
measurable ambient configuration law, measurable edge-read maps `X : E → Ω → Bool`, an edge sequence
`e : ℕ → E`, and a measurable halting index `h : Ω → ℕ∞`. It does not require `Fintype E`,
`Countable E`, finite support, or almost-sure halting.

At coordinate `k`, `transcript X e h ω` returns `some (X (e k) ω)` if `k < h ω`, and `none`
otherwise. The resulting measure on `ℕ → Option Bool` is a pushforward, so normalization, support,
and nonhalting mass are accounted for directly rather than by a fictitious limit of halted atoms.

## Exact probability and marginal identities

For ambient probability `mu`, the transcript law has total mass one. The proved identities include

$$P_{\mathrm{transcript}}(CappedFrom\ m)=\mu(h≤m),\qquad
P_{\mathrm{transcript}}(t_k\neq none)=\mu(k<h).$$

`EvNone` means eventually having no answers; its mass is exactly `mu (h < ∞)`. The total mass
splits into this eventually-padded part plus explicit ambient nonhalting mass `μ(h=∞)`.
`tsum_haltAtoms` and `halt_mass_split` account separately for finite halting indices and the
infinite branch. `map_proj_transcript` identifies the finite-depth law with the pushforward of the
actual finite prefix of the exploration, and data processing gives `klDiv_proj_le`.

The generalized `klDiv_transcript_le_of_prefix_budget` constructs a full-depth bound from absolute
continuity and a uniform bound at every finite depth, using the general accepted marginal-budget
theorem. These marginal premises are named inputs, not the source's per-edge divergence estimate
already discharged by this file.

## Capped transport is exact—and where it cannot occur

`klDiv_eq_of_capped` proves that if both transcript laws give mass one to the same cap event
`CappedFrom m`, then the full KL divergence equals its depth-`m` marginal divergence. The proof
uses padding as an almost-everywhere inverse to projection, not an unproved limiting interchange.

For the important boundary inequality, suppose `kap` is a probability law supported on
`CappedFrom M`, `M ≤ k < n`, and its depth-`n` marginal matches another probability law `lam`.
Then `lam` must give probability one to no answer at `k`. Because the honest transcript law gives
this coordinate-`k` answer event exactly mass `μ(k<h)`, a fixed cap-`M` law cannot match an honest
law still answering at `k` with positive probability. Consequently a fixed finite-box halting law
does not automatically represent the infinite-edge transcript through a projective construction.

`halt_stop_of_match` makes the necessary zero-mass condition explicit.

`cappedFrom_of_forall_marginal_eq` proves the converse level: if one fixed capped law agrees at
some observable depth beyond *every* coordinate after the cap, then the comparing law is itself
capped there. The sharp `cappedLaw` / `neverHaltLaw` example agrees below its cap but assigns zero
mass to eventual padding, showing why `M ≤ k < n` cannot be removed.

The included two-atom instance on infinite `E = ℕ` has an adaptive halting index and positive mass
one half on both finite halting and nonhalting branches. Its `instLaw_incompatible` is a concrete
instance of the marginal obstruction, not a construction of Hutchcroft's canonical model law.

## Remaining work

The halting index and marginal divergence budgets are data here. One must still derive them for the
canonical cluster rule from
[the infinite exploration](CRITICAL_LRP_INFINITE_EXPLORATION.md) and
[the adaptive prefix law](CRITICAL_LRP_ADAPTIVE_PREFIX.md), establish the charge budget using
[the infinite-edge Tonelli module](CRITICAL_LRP_INFINITE_REVEALMENT.md), and specialize to the
actual long-range law. The generalized object is therefore a genuine law at arbitrary edge type,
but not the completed canonical KL chain rule, source Theorem 3.1, susceptibility bound, or
critical $n^{-1/2}$ cluster-volume tail.
