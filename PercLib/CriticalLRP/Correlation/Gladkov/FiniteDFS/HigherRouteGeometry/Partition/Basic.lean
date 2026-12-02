/-
New work in Ultramath `smx5its8m`, member `m3`, direction `d4`.
Read-only production base `4a97f6679c333f484d245d983c36fbbb032dd829`.
Source: arXiv:2508.18808v1, Theorem II.3.1, route decomposition.
Original formalization; no third-party source code is copied.
-/
module

public import
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.HigherRouteGeometry.Assembly.Basic
public import
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.HigherRouteGeometry.HostSplit.Basic

/-!
# Exact partition by the last discovered terminal

The several stopped higher-DFS runs execute the same concrete `step` function.
Comparing their stopping predicates, rather than identifying their fuel levels
by fiat, proves that the routes are disjoint and exhaust the joint connection
event on host-supported configurations.  Exhaustion requires at least two
terminals: for a singleton terminal set the indexed route family is empty.
-/

set_option autoImplicit false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set
open scoped ENNReal BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One concrete DFS transition never removes a visited vertex. -/
theorem visited_subset_step (G : SimpleGraph V) (ω : Config V) (st : State V) :
    st.visited ⊆ (step G ω ∅ st).visited := by
  classical
  by_cases hh : st.halted
  · simp [step, hh]
  · cases hstack : st.stack with
    | nil => simp [step, hh, hstack]
    | cons fr rest =>
        obtain ⟨v, remaining⟩ := fr
        cases remaining with
        | nil => simp [step, hh, hstack]
        | cons w ws =>
            by_cases he : s(v, w) ∈ st.revealed
            · simp [step, hh, hstack, he]
            · by_cases hnew : s(v, w) ∈ ω ∧ w ∉ st.visited
              · simp [step, hh, hstack, he, hnew]
              · simp [step, hh, hstack, he, hnew]

/-- A stopped higher-DFS run only enlarges its visited set. -/
theorem visited_subset_higherRun (G : SimpleGraph V) (ω : Config V)
    (A : Finset V) (missing : V) (fuel : ℕ) (st : State V) :
    st.visited ⊆ (higherRun G ω A missing fuel st).visited := by
  induction fuel generalizing st with
  | zero => exact fun _ h => h
  | succ fuel ih =>
      rw [higherRun]
      by_cases ht : retainedFound A missing st ∨ st.halted ∨ st.stack = []
      · simp [ht]
      · simp only [ht, ↓reduceIte]
        push Not at ht
        exact fun x hx => ih (step G ω ∅ st)
          (visited_subset_step G ω st hx)

/-- If the `c`-run finishes in a state where the `b`-run's retained terminals
have all been found, then the `b`-run stopped no later in the common concrete
DFS execution, as witnessed by visited-set inclusion. -/
theorem visited_higherRun_subset_of_retainedFound (G : SimpleGraph V)
    (ω : Config V) (A : Finset V) (b c : V) (fuel : ℕ) :
    ∀ st : State V,
      retainedFound A b (higherRun G ω A c fuel st) →
      (higherRun G ω A b fuel st).visited ⊆
        (higherRun G ω A c fuel st).visited := by
  induction fuel with
  | zero => intro st _; exact fun _ h => h
  | succ fuel ih =>
      intro st hbc
      by_cases htb : retainedFound A b st ∨ st.halted ∨ st.stack = []
      · by_cases htc : retainedFound A c st ∨ st.halted ∨ st.stack = []
        · simp [higherRun, htb, htc]
        · simp only [higherRun, htb, htc, ↓reduceIte]
          exact fun x hx => visited_subset_higherRun G ω A c fuel
            (step G ω ∅ st) (visited_subset_step G ω st hx)
      · by_cases htc : retainedFound A c st ∨ st.halted ∨ st.stack = []
        · simp only [higherRun, htc, ↓reduceIte] at hbc
          exact (htb (Or.inl hbc)).elim
        · simp only [higherRun, htb, htc, ↓reduceIte] at hbc ⊢
          exact ih _ hbc

/-- If the `c`-run finishes in a state where the `b`-run still has an
undiscovered retained terminal, the inclusion between the two stopped runs is
reversed. -/
theorem visited_higherRun_subset_of_not_retainedFound (G : SimpleGraph V)
    (ω : Config V) (A : Finset V) (b c : V) (fuel : ℕ) :
    ∀ st : State V,
      ¬retainedFound A b (higherRun G ω A c fuel st) →
      (higherRun G ω A c fuel st).visited ⊆
        (higherRun G ω A b fuel st).visited := by
  induction fuel with
  | zero => intro st _; exact fun _ h => h
  | succ fuel ih =>
      intro st hbc
      by_cases htb : retainedFound A b st ∨ st.halted ∨ st.stack = []
      · by_cases htc : retainedFound A c st ∨ st.halted ∨ st.stack = []
        · simp [higherRun, htb, htc]
        · exfalso
          apply hbc
          simp only [higherRun, htc, ↓reduceIte]
          rcases htb with hb | hh | hs
          · intro x hx
            exact visited_subset_higherRun G ω A c fuel (step G ω ∅ st)
              (visited_subset_step G ω st (hb hx))
          · exact (htc (Or.inr (Or.inl hh))).elim
          · exact (htc (Or.inr (Or.inr hs))).elim
      · by_cases htc : retainedFound A c st ∨ st.halted ∨ st.stack = []
        · simp only [higherRun, htb, htc, ↓reduceIte]
          exact fun x hx => visited_subset_higherRun G ω A b fuel
            (step G ω ∅ st) (visited_subset_step G ω st hx)
        · simp only [higherRun, htb, htc, ↓reduceIte] at hbc ⊢
          exact ih _ hbc

/-- Two stopped higher-DFS runs have exactly the same final state whenever
each final state contains the other run's retained terminals.  This is a
statement about two executions of `step`, not an equality assumed between
independent stopping times. -/
theorem higherRun_eq_of_mutual_retainedFound (G : SimpleGraph V) (ω : Config V)
    (A : Finset V) (b c : V) (fuel : ℕ) :
    ∀ st : State V,
      retainedFound A b (higherRun G ω A c fuel st) →
      retainedFound A c (higherRun G ω A b fuel st) →
      higherRun G ω A b fuel st = higherRun G ω A c fuel st := by
  induction fuel with
  | zero => intro st _ _; rfl
  | succ fuel ih =>
      intro st hbc hcb
      by_cases htb : retainedFound A b st ∨ st.halted ∨ st.stack = []
      · by_cases htc : retainedFound A c st ∨ st.halted ∨ st.stack = []
        · simp [higherRun, htb, htc]
        · simp only [higherRun, htb, ↓reduceIte] at hcb
          exact (htc (Or.inl hcb)).elim
      · by_cases htc : retainedFound A c st ∨ st.halted ∨ st.stack = []
        · simp only [higherRun, htc, ↓reduceIte] at hbc
          exact (htb (Or.inl hbc)).elim
        · simp only [higherRun, htb, htc, ↓reduceIte] at hbc hcb ⊢
          exact ih _ hbc hcb

/-- Different missing terminals index disjoint higher-DFS routes.  The proof
uses the two actual stopped executions and their retained-terminal witnesses. -/
theorem disjoint_higherRouteAt (G : SimpleGraph V) (root : V) (A : Finset V)
    {b c : V} (hbc : b ≠ c) :
    Disjoint (higherRouteAt G root A b) (higherRouteAt G root A c) := by
  rw [Set.disjoint_left]
  intro σ hb hc
  have hbA : b ∈ A := (Finset.mem_erase.1 hb.1).2
  have hcA : c ∈ A := (Finset.mem_erase.1 hc.1).2
  have hbAc : b ∈ A.erase c := Finset.mem_erase.2 ⟨hbc, hbA⟩
  have hcAb : c ∈ A.erase b := Finset.mem_erase.2 ⟨Ne.symm hbc, hcA⟩
  have hnot : ¬retainedFound A c (higherDfs G root A b σ) := by
    intro hf
    exact hb.2.2 (hf hbAc)
  have hsub : (higherDfs G root A b σ).visited ⊆
      (higherDfs G root A c σ).visited := by
    exact visited_higherRun_subset_of_not_retainedFound G σ A c b _ _ hnot
  exact hc.2.2 (hsub (hb.2.1 hcAb))

/-- On a host-supported joint connection of at least two terminals, the last
active retained terminal of the common run is a genuine route witness. -/
theorem exists_lastDiscovered_mem_higherRouteAt_of_jointConn {G : SimpleGraph V}
    {σ : Config V} {root : V} {A : Finset V} (hσ : σ ⊆ G.edgeSet)
    (hrootA : root ∈ A) (hcard : 2 ≤ A.card) (hAσ : σ ∈ jointConn (↑A : Set V)) :
    ∃ missing ∈ A.erase root,
      (finalPath (higherDfs G root A root σ)).getLast? = some missing ∧
        σ ∈ higherRouteAt G root A missing := by
  classical
  have hRcard : 0 < (A.erase root).card := by
    rw [Finset.card_erase_of_mem hrootA]
    omega
  obtain ⟨m, hm⟩ := Finset.card_pos.1 hRcard
  have hinitRoot : ¬retainedFound A root (initial G root ∅) := by
    intro hf
    have hmvis := hf (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hm).1,
      (Finset.mem_erase.1 hm).2⟩)
    have hmne : m ≠ root := (Finset.mem_erase.1 hm).1
    simp [initial, hmne] at hmvis
  obtain ⟨x, hx, hlast⟩ := exists_retained_getLast_higherRun G σ A root
    (work (initial G root ∅) + 1) (initial G root ∅) hinitRoot
    (retainedFound_higherDfs_of_jointConn (missing := root) hσ hrootA hAσ)
  change (finalPath (higherDfs G root A root σ)).getLast? = some x at hlast
  have hxne : x ≠ root := (Finset.mem_erase.1 hx).1
  have hxroute : σ ∈ higherRouteAt G root A x := by
    apply (mem_higherRouteAt_iff_of_jointConn hσ hrootA hAσ).2
    refine ⟨hx, ?_⟩
    by_contra hxvis
    have hretRootX : retainedFound A root (higherDfs G root A x σ) := by
      intro y hy
      by_cases hyx : y = x
      · subst y
        exact hxvis
      · exact retainedFound_higherDfs_of_jointConn
          (missing := x) hσ hrootA hAσ (Finset.mem_erase.2 ⟨hyx,
            Finset.mem_of_mem_erase hy⟩)
    have hretXRoot : retainedFound A x (higherDfs G root A root σ) := by
      intro y hy
      by_cases hyr : y = root
      · subst y
        exact (snapshotValid_higherDfs G root A root σ).routeValid.valid.root_mem
      · exact retainedFound_higherDfs_of_jointConn
          (missing := root) hσ hrootA hAσ (Finset.mem_erase.2 ⟨hyr,
            Finset.mem_of_mem_erase hy⟩)
    have hstate : higherDfs G root A root σ = higherDfs G root A x σ := by
      apply higherRun_eq_of_mutual_retainedFound G σ A root x
        (work (initial G root ∅) + 1) (initial G root ∅)
      · exact hretRootX
      · exact hretXRoot
    have hinitX : ¬retainedFound A x (initial G root ∅) := by
      intro hf
      have heq : higherDfs G root A x σ = initial G root ∅ := by
        simp [higherDfs, higherRun, hf]
      rw [heq] at hxvis
      simp [initial, hxne] at hxvis
    obtain ⟨y, hy, hlastX⟩ := exists_retained_getLast_higherRun G σ A x
      (work (initial G root ∅) + 1) (initial G root ∅) hinitX
      (retainedFound_higherDfs_of_jointConn (missing := x) hσ hrootA hAσ)
    change (finalPath (higherDfs G root A x σ)).getLast? = some y at hlastX
    rw [← hstate] at hlastX
    have hxy : x = y := Option.some.inj (hlast.symm.trans hlastX)
    exact (Finset.mem_erase.1 hy).1 hxy.symm
  exact ⟨x, hx, hlast, hxroute⟩

/-- On a host-supported joint connection of at least two terminals, exactly
one non-root terminal indexes a route. -/
theorem exists_mem_higherRouteAt_of_jointConn {G : SimpleGraph V} {σ : Config V}
    {root : V} {A : Finset V} (hσ : σ ⊆ G.edgeSet) (hrootA : root ∈ A)
    (hcard : 2 ≤ A.card) (hAσ : σ ∈ jointConn (↑A : Set V)) :
    ∃ missing ∈ A.erase root, σ ∈ higherRouteAt G root A missing := by
  obtain ⟨missing, hmissing, _, hroute⟩ :=
    exists_lastDiscovered_mem_higherRouteAt_of_jointConn hσ hrootA hcard hAσ
  exact ⟨missing, hmissing, hroute⟩

/-- The route indexed by `missing` is equivalent to `missing` being the last
active retained terminal of the common run that discovers every non-root
terminal. -/
theorem mem_higherRouteAt_iff_lastDiscovered_of_jointConn {G : SimpleGraph V}
    {σ : Config V} {root missing : V} {A : Finset V} (hσ : σ ⊆ G.edgeSet)
    (hrootA : root ∈ A) (hcard : 2 ≤ A.card) (hAσ : σ ∈ jointConn (↑A : Set V)) :
    σ ∈ higherRouteAt G root A missing ↔ missing ∈ A.erase root ∧
      (finalPath (higherDfs G root A root σ)).getLast? = some missing := by
  obtain ⟨x, hx, hlastx, hroutex⟩ :=
    exists_lastDiscovered_mem_higherRouteAt_of_jointConn hσ hrootA hcard hAσ
  constructor
  · intro hroute
    have hmx : missing = x := by
      by_contra hne
      exact Set.disjoint_left.1 (disjoint_higherRouteAt G root A hne) hroute hroutex
    subst x
    exact ⟨hx, hlastx⟩
  · rintro ⟨hmissing, hlast⟩
    have hmx : missing = x := Option.some.inj (hlast.symm.trans hlastx)
    subst x
    exact hroutex

/-- Almost surely under a host-supported law, joint connection is the disjoint
union of its route restrictions indexed by all non-root terminals. -/
theorem jointConn_ae_eq_iUnion_higherRouteAt (G : SimpleGraph V) (root : V)
    (A : Finset V) (hrootA : root ∈ A) (hcard : 2 ≤ A.card)
    (q : Sym2 V → unitInterval) (hq : ∀ e, e ∉ G.edgeSet → q e = 0) :
    jointConn (↑A : Set V) =ᵐ[law q]
      ⋃ missing ∈ A.erase root,
        higherRouteAt G root A missing ∩ jointConn (↑A : Set V) := by
  filter_upwards [ae_config_subset_host G q hq] with σ hσ
  apply propext
  constructor
  · intro hAσ
    obtain ⟨missing, hmissing, hroute⟩ :=
      exists_mem_higherRouteAt_of_jointConn hσ hrootA hcard hAσ
    exact Set.mem_iUnion.2 ⟨missing, Set.mem_iUnion.2
      ⟨hmissing, hroute, hAσ⟩⟩
  · intro hmem
    obtain ⟨missing, hmem⟩ := Set.mem_iUnion.1 hmem
    obtain ⟨hmissing, hmem⟩ := Set.mem_iUnion.1 hmem
    exact hmem.2

/-- **Exact finite-host higher-route partition.**  This is precisely the
`hsplit` input of Assembly, with the necessary non-singleton and host-support
hypotheses made explicit. -/
theorem measure_jointConn_eq_sum_higherRouteAt (G : SimpleGraph V) (root : V)
    (A : Finset V) (hrootA : root ∈ A) (hcard : 2 ≤ A.card)
    (q : Sym2 V → unitInterval) (hq : ∀ e, e ∉ G.edgeSet → q e = 0) :
    law q (jointConn (↑A : Set V)) =
      ∑ missing ∈ A.erase root,
        law q (higherRouteAt G root A missing ∩ jointConn (↑A : Set V)) := by
  have hd : PairwiseDisjoint (↑(A.erase root) : Set V)
      (fun missing => higherRouteAt G root A missing ∩ jointConn (↑A : Set V)) := by
    intro b _ c _ hbc
    change Disjoint (higherRouteAt G root A b ∩ jointConn (↑A : Set V))
      (higherRouteAt G root A c ∩ jointConn (↑A : Set V))
    rw [Set.disjoint_left]
    rintro σ ⟨hb, _⟩ ⟨hc, _⟩
    exact Set.disjoint_left.1 (disjoint_higherRouteAt G root A hbc) hb hc
  calc
    law q (jointConn (↑A : Set V)) = law q (⋃ missing ∈ A.erase root,
        higherRouteAt G root A missing ∩ jointConn (↑A : Set V)) :=
      measure_congr (jointConn_ae_eq_iUnion_higherRouteAt G root A hrootA hcard q hq)
    _ = ∑ missing ∈ A.erase root,
        law q (higherRouteAt G root A missing ∩ jointConn (↑A : Set V)) :=
      measure_biUnion_finset hd (fun _ _ => MeasurableSet.of_discrete)

omit [Fintype V] [DecidableEq V] in
/-- The joint connection event of a singleton terminal set is trivial. -/
theorem jointConn_singleton (root : V) : jointConn ({root} : Set V) = Set.univ := by
  ext σ
  simp only [jointConn, Set.mem_singleton_iff, forall_eq, Set.mem_univ, iff_true]
  exact SimpleGraph.Reachable.refl root

/-- No non-root route exists for a singleton terminal set. -/
theorem higherRouteAt_singleton (G : SimpleGraph V) (root missing : V) :
    higherRouteAt G root {root} missing = ∅ := by
  ext σ
  simp [higherRouteAt]


end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

set_option linter.hashCommand false

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS
#print axioms visited_subset_step
#print axioms visited_subset_higherRun
#print axioms visited_higherRun_subset_of_retainedFound
#print axioms visited_higherRun_subset_of_not_retainedFound
#print axioms higherRun_eq_of_mutual_retainedFound
#print axioms disjoint_higherRouteAt
#print axioms exists_lastDiscovered_mem_higherRouteAt_of_jointConn
#print axioms exists_mem_higherRouteAt_of_jointConn
#print axioms mem_higherRouteAt_iff_lastDiscovered_of_jointConn
#print axioms jointConn_ae_eq_iUnion_higherRouteAt
#print axioms measure_jointConn_eq_sum_higherRouteAt
#print axioms jointConn_singleton
#print axioms higherRouteAt_singleton
end FiniteDFS
end Gladkov
end Correlation
end CriticalLRP
end PercLib
