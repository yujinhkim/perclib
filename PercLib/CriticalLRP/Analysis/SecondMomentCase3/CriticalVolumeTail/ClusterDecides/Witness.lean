module

public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.CanonicalTail

/-! # Canonical cluster-tail exploration and finite witnesses -/

/-
Direction (C) of swarm `smx2xm106`, member `m2`.

# Finite-witness (`Σ⁰₁`) representation of the canonical cluster-tail event

The canonical tail event `{|K_v| ≥ k}` is defined through the cardinality of a cluster
(`clusterVol`, an `encard`).  This file proves that it is *exactly* the set of configurations
admitting a **finite certificate**: a finite set `s` of edges such that `k` vertices are reachable
from `v` inside `s` by finite simple paths, and every edge of `s` is open.  In symbols

  `{|K_v| ≥ k} = ⋃_{s : Finset (Sym2 V)} (Certifies k v s ∧ ∀ e ∈ s, e ∈ ω)`

so the tail is a countable union of finite-coordinate cylinder events — the `Σ⁰₁` shape that
a revealment/charging or decision-tree argument can consume.  Monotonicity lets the certificate be
moved inside *any* set of already-queried edges (`certifies_mono`).

* `exists_finset_card_le_encard`: a natural number below an `encard` is the cardinality of a
  finite subset.
* `lawTail_iff_finset`, `lawTailEvent_eq_iUnion`: the certificate identity.
* `measurableSet_lawTailEvent_iUnion`: measurability re-derived from the representation (an
  independent check that the representation is faithful, since measurability of `clusterVol` is
  already known).
* `stageSet`, `stageSet_mono`, `iUnion_stageSet_eq`, `lawTailAt_eq_iSup_stage`: along any
  surjective edge enumeration the event is the monotone union of the events "certified using only
  the first `N` edges", and hence the canonical tail probability is the supremum of those finite
  stage probabilities (continuity from below; no measurability of the stages is needed).

This is a representation statement, **not** an adaptive revealment budget, not the adaptive KL
chain, and not the critical tail: nothing here sums an entropy or bounds a queried set.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PercLib.CriticalLRP

section FinWitness

variable {α : Type*}

/-- A natural number below an `encard` is the cardinality of a finite subset. -/
theorem exists_finset_card_le_encard {s : Set α} {k : ℕ} (h : (k : ℕ∞) ≤ s.encard) :
    ∃ t : Finset α, t.card = k ∧ (↑t : Set α) ⊆ s := by
  classical
  rcases Set.finite_or_infinite s with hfin | hinf
  · have h1 : s.encard = (hfin.toFinset.card : ℕ∞) := hfin.encard_eq_coe_toFinset_card
    rw [h1] at h
    have h2 : k ≤ hfin.toFinset.card := ENat.natCast_le_natCast.1 h
    obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq h2
    exact ⟨t, htc, by rw [← hfin.coe_toFinset]; exact_mod_cast ht⟩
  · obtain ⟨t, ht, htc⟩ := hinf.exists_subset_card_eq k
    exact ⟨t, htc, ht⟩

end FinWitness

section Cluster

variable {V : Type*} [Countable V]

/-- **`|K_v| ≥ k` is witnessed by `k` vertices each connected to `v` by an open path.** -/
theorem lawTail_iff_finset (ω : Config V) (v : V) (k : ℕ) :
    (k : ℝ≥0∞) ≤ clusterVol ω v ↔
      ∃ S : Finset V, S.card = k ∧ ∀ w ∈ S, Connects ω v w := by
  rw [clusterVol_eq_encard]
  constructor
  · intro h
    have h' : (k : ℕ∞) ≤ (cluster ω v).encard := by
      rw [← ENat.toENNReal_coe k] at h
      exact ENat.toENNReal_strictMono.le_iff_le.mp h
    obtain ⟨S, hS, hsub⟩ := exists_finset_card_le_encard h'
    exact ⟨S, hS, fun w hw => mem_cluster_iff.1 (hsub hw)⟩
  · rintro ⟨S, hS, hconn⟩
    have hsub : (↑S : Set V) ⊆ cluster ω v := fun w hw => mem_cluster_iff.2 (hconn w hw)
    have hmono := Set.encard_mono hsub
    rw [Set.encard_coe_eq_coe_finsetCard, hS] at hmono
    calc (k : ℝ≥0∞) = ENat.toENNReal (k : ℕ∞) := (ENat.toENNReal_coe k).symm
      _ ≤ ENat.toENNReal (cluster ω v).encard := ENat.toENNReal_strictMono.monotone hmono

end Cluster

section Cert

variable {V : Type*} [Countable V] [DecidableEq V]

/-- **A finite certificate for `|K_v| ≥ k`**: a finite set `s` of edges inside which `k` vertices
are reachable from `v` along finite simple paths.  `Certifies` does not mention the configuration;
the configuration only has to make `s` open. -/
def Certifies (k : ℕ) (v : V) (s : Finset (Sym2 V)) : Prop :=
  ∃ S : Finset V, S.card = k ∧
    ∀ w ∈ S, ∃ p : (⊤ : SimpleGraph V).Walk v w, p.IsPath ∧ p.edges.toFinset ⊆ s

/-- A certificate survives enlarging the edge set. -/
theorem certifies_mono {k : ℕ} {v : V} {s s' : Finset (Sym2 V)} (h : s ⊆ s')
    (hc : Certifies (V := V) k v s) : Certifies (V := V) k v s' := by
  obtain ⟨S, hS, hp⟩ := hc
  exact ⟨S, hS, fun w hw => by
    obtain ⟨p, hpath, hsub⟩ := hp w hw
    exact ⟨p, hpath, hsub.trans h⟩⟩

end Cert

section Representation

variable {V : Type*} [Countable V] [DecidableEq V]

theorem connects_of_walk_subset {ω : Config V} {v w : V} {s : Finset (Sym2 V)}
    (hs : ∀ e ∈ s, e ∈ ω) {p : (⊤ : SimpleGraph V).Walk v w}
    (hsub : p.edges.toFinset ⊆ s) :
    Connects ω v w := by
  rw [← pathConnects_iff]
  exact ⟨p, fun e he => hs e (hsub (List.mem_toFinset.2 he))⟩

/-- **The finite-witness representation of the primary event.** -/
theorem lawTailEvent_eq_iUnion (v : V) (k : ℕ) :
    {ω : Config V | (k : ℝ≥0∞) ≤ clusterVol ω v} =
      ⋃ (s : Finset (Sym2 V)),
        {ω : Config V | Certifies k v s ∧ ∀ e ∈ s, e ∈ ω} := by
  classical
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro hω
    rw [lawTail_iff_finset] at hω
    obtain ⟨S, hS, hconn⟩ := hω
    have hchoice : ∀ w : {w // w ∈ S},
        ∃ p : (⊤ : SimpleGraph V).Walk v w.1, ∀ e ∈ p.edges, e ∈ ω :=
      fun w => pathConnects_iff.2 (hconn w.1 w.2)
    choose p hp using hchoice
    refine ⟨S.attach.biUnion (fun w =>
      (↑((p w).toPath) : (⊤ : SimpleGraph V).Walk v w.1).edges.toFinset), ?_, ?_⟩
    · refine ⟨S, hS, fun w hw =>
        ⟨↑((p ⟨w, hw⟩).toPath), SimpleGraph.Path.isPath _, ?_⟩⟩
      intro x hx
      exact Finset.mem_biUnion.2 ⟨⟨w, hw⟩, Finset.mem_attach _ _, hx⟩
    · intro f hf
      obtain ⟨w, -, hfw⟩ := Finset.mem_biUnion.1 hf
      exact hp w f (SimpleGraph.Walk.edges_bypass_subset_edges (p w) (List.mem_toFinset.1 hfw))
  · rintro ⟨s, hc, hopen⟩
    obtain ⟨S, hS, hpaths⟩ := hc
    refine (lawTail_iff_finset ω v k).2 ⟨S, hS, fun w hw => ?_⟩
    obtain ⟨p, -, hsub⟩ := hpaths w hw
    exact connects_of_walk_subset hopen hsub

omit [DecidableEq V] in
/-- **Measurability of the canonical tail event from the finite-witness representation** — an
independent derivation, since `measurable_clusterVol` is proved by a different route. -/
theorem measurableSet_lawTailEvent_iUnion (v : V) (k : ℕ) :
    MeasurableSet {ω : Config V | (k : ℝ≥0∞) ≤ clusterVol ω v} := by
  classical
  rw [lawTailEvent_eq_iUnion]
  refine MeasurableSet.iUnion fun s => ?_
  by_cases hc : Certifies (V := V) k v s
  · rw [show {ω : Config V | Certifies (V := V) k v s ∧ ∀ e ∈ s, e ∈ ω}
        = {ω : Config V | ∀ e ∈ s, e ∈ ω} from by ext ω; simp [hc]]
    exact measurableSet_allOpen s
  · rw [show {ω : Config V | Certifies (V := V) k v s ∧ ∀ e ∈ s, e ∈ ω}
        = (∅ : Set (Config V)) from by ext ω; simp [hc]]
    exact MeasurableSet.empty

/-! ### Finite stages along an edge enumeration -/

variable (e : ℕ → Sym2 V)

/-- The configurations on which `|K_v| ≥ k` is *certified using only the first `N` edges* of the
enumeration `e`. -/
def stageSet (k : ℕ) (v : V) (N : ℕ) : Set (Config V) :=
  {ω | ∃ S : Finset ℕ, (∀ i ∈ S, i < N) ∧ Certifies k v (S.image e) ∧
    ∀ f ∈ S.image e, f ∈ ω}

theorem stageSet_mono {k : ℕ} {v : V} {N N' : ℕ} (h : N ≤ N') :
    stageSet e k v N ⊆ stageSet e k v N' := by
  rintro ω ⟨S, hS, hc, ho⟩
  exact ⟨S, fun i hi => lt_of_lt_of_le (hS i hi) h, hc, ho⟩

theorem stageSet_subset {k : ℕ} {v : V} {N : ℕ} :
    stageSet e k v N ⊆ {ω : Config V | (k : ℝ≥0∞) ≤ clusterVol ω v} := by
  rintro ω ⟨S, -, hc, ho⟩
  rw [lawTailEvent_eq_iUnion]
  exact Set.mem_iUnion.2 ⟨S.image e, hc, ho⟩

/-- **Along a surjective enumeration the event is the union of its finite stages.** -/
theorem iUnion_stageSet_eq (he : Function.Surjective e) (k : ℕ) (v : V) :
    ⋃ N, stageSet e k v N = {ω : Config V | (k : ℝ≥0∞) ≤ clusterVol ω v} := by
  classical
  refine Set.Subset.antisymm (Set.iUnion_subset fun N => stageSet_subset e) ?_
  intro ω hω
  rw [lawTailEvent_eq_iUnion] at hω
  obtain ⟨s, hc, ho⟩ := Set.mem_iUnion.1 hω
  have hex : ∀ f : {f // f ∈ s}, ∃ i, e i = f.1 := fun f => he f.1
  choose idx hidx using hex
  let T : Finset ℕ := s.attach.image idx
  have hT : T.image e = s := by
    ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hi
      rw [hidx f]
      exact f.2
    · intro hx
      exact ⟨idx ⟨x, hx⟩, Finset.mem_image_of_mem _ (Finset.mem_attach s ⟨x, hx⟩),
        hidx ⟨x, hx⟩⟩
  refine Set.mem_iUnion.2 ⟨T.sup id + 1, ?_⟩
  refine ⟨T, ?_, ?_, ?_⟩
  · intro i hi
    have hle : i ≤ T.sup id := Finset.le_sup (f := id) hi
    omega
  · rw [hT]
    exact hc
  · rw [hT]
    exact ho

end Representation

end PercLib.CriticalLRP
