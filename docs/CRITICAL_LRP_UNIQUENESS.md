# B — PARTIAL: finite-multiplicity exclusion and finite-deletion geometry

## Integration note

Production modules: `Uniqueness/{Defs,Basic,Merger,Count,ModelFacts,FiniteMultiplicity,FiniteDeletionGeometry,SourceFiniteDeletion}.lean`, independently rebuilt with the original accepted precursor dependencies. This note now describes those precursors. The formerly missing top-multiplicity exclusion is completed by `Uniqueness/EncounterPartitions`, which proves `ae_giantCount_ne_top` and `ae_giantCount_le_one` at positive critical intensity; see `docs/CRITICAL_LRP_BURTON_KEANE_PARTITIONS.md`. These statements mean at most one infinite cluster, not existence, finite clusters or a tail bound.


## Scope

This packet proves two real pieces of the infinite-cluster uniqueness route for
ordinary, uncut, arbitrary normalized `SourceModelData`. It does **not** prove
uniqueness, almost-sure finite clusters, open-triangle far-tail decay, or any
I.4.15/I.4.20 consequence. No ledger status is promoted.

The production source passage (`.scratch/source/paper-tex.txt`, immediately
before Proposition I.4.2) defines the open triangle and states that its tail
vanishes under the triangle condition, citing [83, 12]. The supplied proof does
not give an infinite-cluster uniqueness argument. The accepted conditional
Kozma chain therefore remains conditional here.

## 1. Newman–Schulman finite-multiplicity exclusion

`FiniteMultiplicity.lean` imports the checked duplicate-free `giants` family,
its `Set.encard`-valued `giantCount`, and the deterministic estimate
`giantCount_add_one_le_of_merged` from `smx6ltml9/m6`. It proves:

```lean
theorem ae_giantCount_trichotomy
    {G : Type*} [AddGroup G] [Infinite G] [Countable G]
    (q : Sym2 G → unitInterval)
    (hq : ∀ x y g : G, q s(x + g, y + g) = q s(x, y))
    (hp : ∀ {x y : G}, x ≠ y → 0 < q s(x, y) ∧ q s(x, y) < 1) :
    ∃ c : ℕ∞, (∀ᵐ ω ∂law q, giantCount ω = c) ∧
      (c = 0 ∨ c = 1 ∨ c = ⊤)

theorem SourceModelData.ae_giantCount_trichotomy (M : SourceModelData) :
    ∃ c : ℕ∞, (∀ᵐ ω ∂M.criticalLaw, giantCount ω = c) ∧
      (c = 0 ∨ c = 1 ∨ c = ⊤)
```

The finite case `c = n ≥ 2` is excluded, not merely named. Countability selects
a fixed pair `x,y` having positive probability of lying in separated infinite
clusters. The proof then forces the single direct edge `s(x,y)` open using
finite energy and applies the genuine finite-merger cardinality drop. The
selection is a countable union over pairs, not a finite choice among all
possible cross-edges. This also avoids confusing an infinite family of roots
with the numerical number of distinct infinite components: the root-witness
characterization used is `hasManyGiants_iff` for the duplicate-free `encard`.

At the actual source law, positive off-diagonal probabilities follow from
`M.K_pos`, and all probabilities are strictly below one by
`bernoulliEdgeProb_lt_one`. Translation invariance uses the actual normalized
radial kernel. The `βc = 0` branch is computed directly at the empty law and
gives count zero; it is not passed off as positive-intensity insertion.

## 2. Finite-deletion survival through graph ends

`FiniteDeletionGeometry.lean` uses Mathlib's inverse-system graph-end theorem
`nonempty_ends_of_infinite`. It proves that every infinite locally finite
preconnected graph has an infinite connected component outside any finite
vertex set, with induced-subset and literal open-cluster corollaries. Induced
local finiteness is proved by injecting induced neighbours into the finite
ambient neighbour set. The source lattice lies in the universe-zero scope of
this Mathlib theorem.

`SourceFiniteDeletion.lean` instantiates the geometry at every arbitrary
normalized `SourceModelData`. The source's finite critical edge row supplies
simultaneous a.s. local finiteness, yielding:

```lean
∀ᵐ ω ∂M.criticalLaw, ∀ (x : M.V), (cluster ω x).Infinite →
  ∀ K : Finset M.V, ∃ D : ..., D.supp.Infinite ∧ D.toSimpleGraph.Connected
```

Here `D` is a component of the cluster induced away from the pulled-back finite
set. This is the finite-deletion survival input needed to construct genuine
trifurcations; it is not itself a trifurcation or an encounter-point result.

## Historical obstruction, now discharged

The next source-model input required at this earlier stage was

```lean
∀ᵐ ω ∂M.criticalLaw, giantCount ω ≠ ⊤
```

It is now proved, for `0 < M.betaCrit`, by
`Uniqueness/EncounterPartitions/Exclusion`. Positive-density trifurcations are
combined with a complete compatible-partition ordered-boundary comparison and
the vanishing amenable escape intensity. The direct companion
`ae_giantCount_le_one` therefore permits only zero or one giant almost surely.
The graph-end survival lemma above was only a predecessor and is not mistaken
for that probabilistic argument.

The remaining downstream finite-cluster and tail reductions are not supplied
by this precursor packet or by the top-exclusion corollary alone. No new
conditional wrapper is relabelled as a FULL theorem. See
`docs/CRITICAL_LRP_BURTON_KEANE_PARTITIONS.md`.

## Reproduction and audit

Run `./build.sh`. It performs three sequential focused checks in production,
with explicit sibling roots and `LEAN_PATH`, using exactly
`-DwarningAsError=true -DautoImplicit=false
-Dweak.linter.mathlibStandardSet=true`. Each check writes an importable
`.olean`; there is no package-wide build. Every resulting log reports only
`propext`, `Classical.choice`, and `Quot.sound` for every exported theorem.

There is no `sorry`, `admit`, `native_decide`, custom axiom, finite-window
replacement, redefined source carrier, fake finite-cluster assumption, or
`toReal ⊤ = 0` argument in this packet.
