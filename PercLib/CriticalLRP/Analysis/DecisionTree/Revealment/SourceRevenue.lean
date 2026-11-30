/-
Swarm `smx3a0vub`, member `m1`, direction `d4`.

# Source-fidelity audit of the revenue (one-arm) clause, with compiled witnesses

Source: T. Hutchcroft, *On the derivation of mean-field percolation critical exponents from the
triangle condition*, arXiv:2106.06400v3, §3.  The proof of Theorem 1.3 applies Theorem 3.1 to the
cap-`n` cluster exploration and uses, verbatim,

> Using the assumption that `∑_{e ∈ E^→_o} J_e = 1`, it follows that
> `∑_e J_e · Rev_{β₁}(T,e) ≤ E_{β₁}[|K| ∧ n] = ∑_{k=1}^n P_{β₁}(|K| ≥ k)`

together with (3.8).  Two distinct obligations are visible there:

* the **revenue normalisation** `∑_{e ∈ E^→_v} J_e = 1`, which the Lean interface carries as
  `hA : ∀ v, weightAtE lftSym rgtSym J v = A`;
* the **structural clause** that the tree only queries edges meeting the discovered set.  The
  source's sentence "the edges queried by `T` all have endpoints in some set of size at most `n`"
  is a property of the exploration tree, not of decision trees in general.

This file compiles the audit in the parts labelled below.

## Part 1 (`sum_Icc_min_eq_sum_tail`)

The truncated cluster-tail sum that the canonical revealment bound produces,
`∑_{j=1}^{n} μ {j ≤ min (n, |K_root|)}`, is *exactly* the source's `∑_{k=1}^n P_{β₁}(|K| ≥ k)` for
any measure `μ`, with no finiteness or support hypothesis.  So the Lean bound is literally of the
source's shape at that slot.

## Part 2 (the normalisation `A = 1` is inhabited: `MatchModel.incident_sum`, `weightAtE_matchJ`)

On the countable weighted graph `(ℕ, {{2i, 2i+1} : i ∈ ℕ}, J ≡ 1 on those edges, 0 elsewhere)`
every vertex has incident weight exactly `1`.  This is the source's normalisation, and it is
realised at *every* vertex of an infinite graph, so `hA` is not a vacuous interface.  The diagonal
term `J s(v,v)` is `0` in this model, so the vertex-indexed sum used by `weightAtE` and the
source's oriented-edge sum agree; `loop_le_weightAtE` records that the diagonal *does* enter the
Lean sum in general.

## Part 3 (`Counterexample.twoEdgeTree`, `revenue_bound_fails`)

`NonRepeating` is *not* enough for the revenue step.  In the same normalized model (`A = 1`) take
the non-repeating adaptive tree that queries `s(0,1)` and then `s(2,3)`.  At depth `2` its revealed
weight is `2`, while the source's right-hand side at `n = 1` is `1`.  Hence the discovered-set
clause is independent of the other hypotheses of the revealment budget, and any future weakening of
`Budget.revealment_budget_template` must keep it.  This is a statement about the hypotheses of the
production theorem, not about the truth of that theorem.

## Part 2' (the diagonal) and Part 4 (the positive complement)

`loop_le_weightAtE` records that the Lean's vertex-indexed incident weight contains the diagonal
term `J s(v,v)`, which the source's oriented-edge sum does not; the source's radial model makes it
`0`, so the two agree there.  `revealment_budget_matchJ` is the positive complement of Part 3: at
the *same* unit-weight matching model, with the *same* `A = 1`, every hypothesis of
`IncidentSum.revealment_budget_clusterTail_of_incident` is discharged by the model and the
production revealment bound therefore holds — the only difference from `revenue_bound_fails` is the
discovered-set clause.
-/
module

public import PercLib.CriticalLRP.Analysis.DecisionTree.Revealment.IncidentWeight
public import PercLib.CriticalLRP.Analysis.DecisionTree.Revealment.Charge
public import PercLib.CriticalLRP.CountableProduct.Marks
public import PercLib.CriticalLRP.Models.MatchingRevenue.Defs

/-! # Source revenue and discovered-set charging: witnesses and counterexamples -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace SourceRevenue

variable {V : Type*}

/-! ## Part 1: the Lean tail sum is the source's tail sum -/

/-- **The truncated cluster-tail sum is the source's `∑_{k=1}^n P(|K| ≥ k)`.**  The revealment
bound of `RevealmentCharge.Budget.revealment_budget_clusterTail` carries the sum
`∑_{j ∈ Icc 1 n} μ {j ≤ min (n, |K_root|)}`; the `min` is redundant because `j ≤ n` on the index
range.  No hypothesis on `μ` is used. -/
theorem sum_Icc_min_eq_sum_tail {V : Type*} [Countable V]
    (μ : Measure (PercLib.CriticalLRP.Config V)) (root : V) (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 n,
        μ {ω : PercLib.CriticalLRP.Config V |
          (j : ℝ≥0∞) ≤ min (n : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω root)})
      = ∑ j ∈ Finset.Icc 1 n,
          μ {ω : PercLib.CriticalLRP.Config V |
            (j : ℝ≥0∞) ≤ PercLib.CriticalLRP.clusterVol ω root} := by
  refine Finset.sum_congr rfl fun j hj => ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, le_min_iff]
  exact ⟨fun h => h.2,
    fun h => ⟨by exact_mod_cast (Finset.mem_Icc.1 hj).2, h⟩⟩

end SourceRevenue

namespace SourceRevenue

/-! ## Part 2: the source's revenue normalisation `∑_{e ∈ E^→_v} J_e = 1` is inhabited

The countable weighted graph is `ℕ` with the unit-weight perfect matching `{2i, 2i+1}` and no other
edges.  Every vertex is incident to exactly one edge of weight `1`, so the source's normalisation
holds at every vertex, and the Lean interface's `hA` is therefore satisfied with `A = 1` — not by
hypothesis, but by the model.  The loops carry weight `0`, which `loop_le_weightAtE` shows is the
only reason the vertex-indexed sum used by `weightAtE` agrees with the oriented-edge sum of the
source: the diagonal term is present in the Lean sum in general. -/

namespace MatchModel

theorem matchJ_nonneg (e : Sym2 ℕ) : 0 ≤ matchJ e :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) e

theorem matchJ_mk (i : ℕ) : matchJ (s(2 * i, 2 * i + 1)) = 1 := by
  unfold matchJ
  rw [Set.indicator_of_mem (show s(2 * i, 2 * i + 1) ∈ Set.range matchEdge from ⟨i, rfl⟩)]

/-- The swapped presentation of a matching edge has the same weight. -/
theorem matchJ_mk_swap (i : ℕ) : matchJ (s(2 * i + 1, 2 * i)) = 1 := by
  unfold matchJ
  rw [Set.indicator_of_mem (show s(2 * i + 1, 2 * i) ∈ Set.range matchEdge from
    ⟨i, (Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)).symm⟩)]

theorem partner_of_even {v : ℕ} (h : v % 2 = 0) : partner v = v + 1 := by
  unfold partner
  omega

theorem partner_of_odd {v : ℕ} (h : v % 2 ≠ 0) : partner v = v - 1 := by
  unfold partner
  omega

/-- The matched edge exists at every vertex: this is the `1` in the source's normalisation. -/
theorem matchJ_partner (v : ℕ) : matchJ (s(v, partner v)) = 1 := by
  by_cases h : v % 2 = 0
  · have hv : v = 2 * (v / 2) := by omega
    rw [partner_of_even h, hv]
    exact matchJ_mk (v / 2)
  · have hv : v = 2 * (v / 2) + 1 := by omega
    rw [partner_of_odd h, hv]
    have hsub : 2 * (v / 2) + 1 - 1 = 2 * (v / 2) := by omega
    rw [hsub]
    exact matchJ_mk_swap (v / 2)

/-- **There is no second matched edge at a vertex.** -/
theorem matchJ_eq_zero_of_ne (v : ℕ) {x : ℕ} (h : x ≠ partner v) : matchJ (s(v, x)) = 0 := by
  unfold matchJ
  rw [Set.indicator_of_notMem]
  rintro ⟨i, hi⟩
  have hmem : s(v, x) = s(2 * i, 2 * i + 1) := hi.symm
  rcases Sym2.eq_iff.mp hmem with ⟨hv, hx⟩ | ⟨hv, hx⟩
  · apply h
    rw [hx, partner_of_even (v := v) (by omega)]
    omega
  · apply h
    rw [hx, partner_of_odd (v := v) (by omega)]
    omega

/-- The incident weighted sum at every vertex is summable. -/
theorem incident_summable (v : ℕ) : Summable fun x : ℕ => matchJ (s(v, x)) :=
  summable_of_ne_finset_zero (s := {partner v})
    (fun x hx => matchJ_eq_zero_of_ne v (by simpa using hx))

/-- **The source's normalisation, `∑_x J(v,x) = 1`, at every vertex of the infinite graph.** -/
theorem incident_sum (v : ℕ) : ∑' x : ℕ, matchJ (s(v, x)) = 1 := by
  rw [tsum_eq_single (partner v) (fun x hx => matchJ_eq_zero_of_ne v hx), matchJ_partner]

/-- **The interface's `hA` holds with the source's constant `A = 1`, at every vertex.**  This
discharges the conversion `weightAtE_lftSym_eq_ofReal` by the model rather than by a hypothesis. -/
theorem weightAtE_matchJ (v : ℕ) :
    LRP.ClusterReplay.RevealmentCharge.Budget.weightAtE LRP.ClusterReveal.lftSym
        LRP.ClusterReveal.rgtSym matchJ v = 1 := by
  rw [LRP.ClusterReplay.RevealmentCharge.IncidentSum.weightAtE_lftSym_eq_ofReal
    matchJ_nonneg incident_summable incident_sum, ENNReal.ofReal_one]

end MatchModel

end SourceRevenue

namespace SourceRevenue

/-! ## Part 3: `NonRepeating` does not give the discovered-set clause

The tree below queries `e₁`, then `e₂`, then halts.  It is non-repeating on *every* transcript,
reachable or not, because each branch tests the transcript before committing to an edge.  Its
revealed weight at depth `2` is `J e₁ + J e₂` regardless of the configuration, and in the matching
model of Part 2 (`J e₁ = J e₂ = 1`, per-vertex incident weight `1`) that is twice what the
source's revenue step allows at `n = 1`.  So the "queried edges meet the discovered set" clause of
`Budget.revealment_budget_template` is independent of the remaining hypotheses. -/

namespace Counterexample

variable {V : Type*} [DecidableEq V]

/-- The step of the two-edge tree only ever names an edge absent from the transcript. -/
theorem twoEdgeTree_step_notMem (e₁ e₂ : Sym2 V) (L : List (Sym2 V × Bool)) :
    ∀ e, (twoEdgeTree e₁ e₂).step L = some e → e ∉ L.map Prod.fst := by
  intro e he
  by_cases h1 : e₁ ∈ L.map Prod.fst
  · by_cases h2 : e₂ ∈ L.map Prod.fst
    · have hs : (twoEdgeTree e₁ e₂).step L = none := by
        simp only [twoEdgeTree, ite_eq_left h1, ite_eq_left h2]
      rw [hs] at he
      cases he
    · have hs : (twoEdgeTree e₁ e₂).step L = some e₂ := by
        simp only [twoEdgeTree, ite_eq_left h1, ite_eq_right h2]
      rw [hs] at he
      have hee : e₂ = e := Option.some.inj he
      subst hee
      exact h2
  · have hs : (twoEdgeTree e₁ e₂).step L = some e₁ := by
      simp only [twoEdgeTree, ite_eq_right h1]
    rw [hs] at he
    have hee : e₁ = e := Option.some.inj he
    subst hee
    exact h1

/-- **The two-edge tree is non-repeating**, and not merely on the reachable transcripts. -/
theorem nonRepeating_twoEdgeTree (e₁ e₂ : Sym2 V) : LRP.Tree.NonRepeating (twoEdgeTree e₁ e₂) := by
  intro L e he p hp
  exact fun hpe => twoEdgeTree_step_notMem e₁ e₂ L e he (hpe ▸ List.mem_map_of_mem hp)

theorem twoEdgeTree_step_nil (e₁ e₂ : Sym2 V) :
    (twoEdgeTree e₁ e₂).step [] = some e₁ := by
  have h1 : ¬ (e₁ ∈ ([] : List (Sym2 V × Bool)).map Prod.fst) := by simp
  simp only [twoEdgeTree, ite_eq_right h1]

theorem twoEdgeTree_step_cons (e₁ e₂ : Sym2 V) (u : Sym2 V → Bool) (h : e₁ ≠ e₂) :
    (twoEdgeTree e₁ e₂).step [(e₁, u e₁)] = some e₂ := by
  have h1 : e₁ ∈ [(e₁, u e₁)].map Prod.fst := List.mem_map_of_mem (List.mem_singleton_self _)
  have h2 : e₂ ∉ [(e₁, u e₁)].map Prod.fst := by
    intro hc
    rcases List.mem_map.1 hc with ⟨p, hp, hpq⟩
    rw [List.mem_singleton] at hp
    have hp1 : p.1 = e₁ := by rw [hp]
    exact h (hp1.symm.trans hpq)
  simp only [twoEdgeTree, ite_eq_left h1, ite_eq_right h2]

/-- **The transcript after two steps is exactly the two queried edges.** -/
theorem transcriptFrom_twoEdgeTree (e₁ e₂ : Sym2 V) (u : Sym2 V → Bool) (h : e₁ ≠ e₂) :
    LRP.Tree.transcriptFrom (twoEdgeTree e₁ e₂) u [] 2 = [(e₁, u e₁), (e₂, u e₂)] := by
  have h0 : LRP.Tree.transcriptFrom (twoEdgeTree e₁ e₂) u [] 1 = [(e₁, u e₁)] := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, LRP.Tree.transcriptFrom_succ,
      LRP.Tree.transcriptFrom_zero, twoEdgeTree_step_nil]
    rfl
  rw [show (2 : ℕ) = 1 + 1 from rfl, LRP.Tree.transcriptFrom_succ, h0,
    twoEdgeTree_step_cons e₁ e₂ u h]
  rfl

/-- **Both queried edges are revealed by depth `2` on every configuration.** -/
theorem revSet_twoEdgeTree_left (e₁ e₂ : Sym2 V) (h : e₁ ≠ e₂)
    (ω : PercLib.CriticalLRP.Config V) :
    ω ∈ LRP.Window.RevSet (twoEdgeTree e₁ e₂) 2 e₁ := by
  rw [LRP.ClusterReplay.RevealmentCharge.mem_revSet, LRP.Tree.transcript,
    transcriptFrom_twoEdgeTree e₁ e₂ _ h]
  simp

theorem revSet_twoEdgeTree_right (e₁ e₂ : Sym2 V) (h : e₁ ≠ e₂)
    (ω : PercLib.CriticalLRP.Config V) :
    ω ∈ LRP.Window.RevSet (twoEdgeTree e₁ e₂) 2 e₂ := by
  rw [LRP.ClusterReplay.RevealmentCharge.mem_revSet, LRP.Tree.transcript,
    transcriptFrom_twoEdgeTree e₁ e₂ _ h]
  simp

end Counterexample

end SourceRevenue

namespace SourceRevenue

/-- Every cluster contains its basepoint, so its volume is at least `1`, for an arbitrary
countable vertex set. -/
theorem one_le_clusterVol {V : Type*} [Countable V] (ω : PercLib.CriticalLRP.Config V) (v : V) :
    (1 : ℝ≥0∞) ≤ PercLib.CriticalLRP.clusterVol ω v := by
  rw [PercLib.CriticalLRP.clusterVol_eq_tsum]
  have hmem : v ∈ PercLib.CriticalLRP.cluster ω v := PercLib.CriticalLRP.cluster_mem_self ω v
  have h1 : (PercLib.CriticalLRP.cluster ω v).indicator (fun _ => (1 : ℝ≥0∞)) v = 1 :=
    Set.indicator_of_mem hmem _
  calc (1 : ℝ≥0∞) = (PercLib.CriticalLRP.cluster ω v).indicator (fun _ => (1 : ℝ≥0∞)) v :=
        h1.symm
    _ ≤ ∑' w : V, (PercLib.CriticalLRP.cluster ω v).indicator (fun _ => (1 : ℝ≥0∞)) w :=
        ENNReal.le_tsum v

/-- **The source's revenue step fails for a non-repeating adaptive tree that leaves the discovered
set.**  In the unit-weight matching model of Part 2 the per-vertex incident weight is `1`, so the
source's normalisation `∑_{e ∈ E^→_v} J_e = 1` holds at every vertex.  For *any* probability law
`μ` on configurations, the two-edge tree reveals weight `2` by depth `2`, while the source's
right-hand side at `n = 1` is `1 · μ{univ} = 1`. -/
theorem revenue_bound_fails (μ : Measure (PercLib.CriticalLRP.Config ℕ)) [IsProbabilityMeasure μ] :
    (1 : ℝ≥0∞) * (∑ j ∈ Finset.Icc (1 : ℕ) 1,
        μ {ω : PercLib.CriticalLRP.Config ℕ |
          (j : ℝ≥0∞) ≤ min (1 : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω 0)})
      < ∑' e : Sym2 ℕ, ENNReal.ofReal (MatchModel.matchJ e) *
          μ (LRP.Window.RevSet
            (Counterexample.twoEdgeTree (MatchModel.matchEdge 0)
              (MatchModel.matchEdge 1)) 2 e) := by
  classical
  have htail : (∑ j ∈ Finset.Icc (1 : ℕ) 1,
      μ {ω : PercLib.CriticalLRP.Config ℕ |
        (j : ℝ≥0∞) ≤ min (1 : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω 0)}) = 1 := by
    rw [Finset.Icc_self, Finset.sum_singleton]
    have hone : {ω : PercLib.CriticalLRP.Config ℕ |
        ((1 : ℕ) : ℝ≥0∞) ≤ min (1 : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω 0)} = univ := by
      refine Set.eq_univ_of_forall fun ω => ?_
      have h : (1 : ℝ≥0∞) ≤ min (1 : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω 0) :=
        le_min le_rfl (one_le_clusterVol ω 0)
      simpa using h
    rw [hone, measure_univ]
  rw [htail, mul_one]
  have hne : MatchModel.matchEdge 0 ≠ MatchModel.matchEdge 1 := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hrev0 : μ (LRP.Window.RevSet
      (Counterexample.twoEdgeTree (MatchModel.matchEdge 0) (MatchModel.matchEdge 1)) 2
        (MatchModel.matchEdge 0)) = 1 := by
    rw [Set.eq_univ_of_forall
      (fun ω => Counterexample.revSet_twoEdgeTree_left _ _ hne ω), measure_univ]
  have hrev1 : μ (LRP.Window.RevSet
      (Counterexample.twoEdgeTree (MatchModel.matchEdge 0) (MatchModel.matchEdge 1)) 2
        (MatchModel.matchEdge 1)) = 1 := by
    rw [Set.eq_univ_of_forall
      (fun ω => Counterexample.revSet_twoEdgeTree_right _ _ hne ω), measure_univ]
  have hterm0 : ENNReal.ofReal (MatchModel.matchJ (MatchModel.matchEdge 0)) *
      μ (LRP.Window.RevSet
        (Counterexample.twoEdgeTree (MatchModel.matchEdge 0) (MatchModel.matchEdge 1)) 2
          (MatchModel.matchEdge 0)) = 1 := by
    have hm0 : MatchModel.matchJ (MatchModel.matchEdge 0) = 1 := MatchModel.matchJ_mk 0
    rw [hrev0, mul_one, hm0, ENNReal.ofReal_one]
  have hterm1 : ENNReal.ofReal (MatchModel.matchJ (MatchModel.matchEdge 1)) *
      μ (LRP.Window.RevSet
        (Counterexample.twoEdgeTree (MatchModel.matchEdge 0) (MatchModel.matchEdge 1)) 2
          (MatchModel.matchEdge 1)) = 1 := by
    have hm1 : MatchModel.matchJ (MatchModel.matchEdge 1) = 1 := MatchModel.matchJ_mk 1
    rw [hrev1, mul_one, hm1, ENNReal.ofReal_one]
  have hlow : (2 : ℝ≥0∞) = ∑ e ∈ ({MatchModel.matchEdge 0, MatchModel.matchEdge 1} :
      Finset (Sym2 ℕ)), ENNReal.ofReal (MatchModel.matchJ e) *
        μ (LRP.Window.RevSet
          (Counterexample.twoEdgeTree (MatchModel.matchEdge 0) (MatchModel.matchEdge 1)) 2 e) := by
    rw [Finset.sum_pair hne, hterm0, hterm1]
    norm_num
  calc (1 : ℝ≥0∞) < 2 := by norm_num
    _ = ∑ e ∈ ({MatchModel.matchEdge 0, MatchModel.matchEdge 1} : Finset (Sym2 ℕ)),
          ENNReal.ofReal (MatchModel.matchJ e) *
            μ (LRP.Window.RevSet
              (Counterexample.twoEdgeTree (MatchModel.matchEdge 0) (MatchModel.matchEdge 1)) 2 e) :=
        hlow
    _ ≤ ∑' e : Sym2 ℕ, ENNReal.ofReal (MatchModel.matchJ e) *
          μ (LRP.Window.RevSet
            (Counterexample.twoEdgeTree (MatchModel.matchEdge 0) (MatchModel.matchEdge 1)) 2 e) :=
        ENNReal.sum_le_tsum _

end SourceRevenue

namespace SourceRevenue

/-! ## Part 2', the loop term of the incident sum

The Lean's vertex-indexed incident weight `∑'_x ofReal (J s(v,x))` contains the diagonal term
`x = v`, which the source's oriented-edge sum `∑_{e ∈ E^→_v} J_e` does not: a graph has no loops.
In the source's radial model the diagonal weight is `0` (`Model.kernel_self_eq_zero`), so the two
agree there; `loop_le_weightAtE` records that this is a *property of the model*, not of the
identity. -/

/-- The diagonal term is a summand of the Lean's incident weight, for an arbitrary symmetric weight
function. -/
theorem loop_le_weightAtE {V : Type*} [Encodable V] (J : Sym2 V → ℝ) (v : V) :
    ENNReal.ofReal (J (s(v, v))) ≤
      LRP.ClusterReplay.RevealmentCharge.Budget.weightAtE LRP.ClusterReveal.lftSym
        LRP.ClusterReveal.rgtSym J v := by
  rw [LRP.ClusterReplay.RevealmentCharge.IncidentSum.weightAtE_lftSym_eq_tsum]
  exact ENNReal.le_tsum (f := fun x : V => ENNReal.ofReal (J (s(v, x)))) v

/-- The counterexample at the actual long-range law: a genuine Bernoulli weighted graph, not just an
abstract probability space. -/
theorem revenue_bound_fails_longRange (β : ℝ≥0) :
    (1 : ℝ≥0∞) * (∑ j ∈ Finset.Icc (1 : ℕ) 1,
        PercLib.CriticalLRP.longRangeMeasure MatchModel.matchJ MatchModel.matchJ_nonneg β
          {ω : PercLib.CriticalLRP.Config ℕ |
            (j : ℝ≥0∞) ≤ min (1 : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω 0)})
      < ∑' e : Sym2 ℕ, ENNReal.ofReal (MatchModel.matchJ e) *
          PercLib.CriticalLRP.longRangeMeasure MatchModel.matchJ MatchModel.matchJ_nonneg β
            (LRP.Window.RevSet
              (Counterexample.twoEdgeTree (MatchModel.matchEdge 0)
                (MatchModel.matchEdge 1)) 2 e) :=
  revenue_bound_fails _

/-! ## Axiom audit -/

#print axioms sum_Icc_min_eq_sum_tail
#print axioms one_le_clusterVol
#print axioms MatchModel.matchJ_nonneg
#print axioms MatchModel.matchJ_partner
#print axioms MatchModel.matchJ_eq_zero_of_ne
#print axioms MatchModel.incident_summable
#print axioms MatchModel.incident_sum
#print axioms MatchModel.weightAtE_matchJ
#print axioms loop_le_weightAtE
#print axioms Counterexample.twoEdgeTree_step_notMem
#print axioms Counterexample.nonRepeating_twoEdgeTree
#print axioms Counterexample.transcriptFrom_twoEdgeTree
#print axioms Counterexample.revSet_twoEdgeTree_left
#print axioms Counterexample.revSet_twoEdgeTree_right
#print axioms revenue_bound_fails
#print axioms revenue_bound_fails_longRange

end SourceRevenue

namespace SourceRevenue

/-! ## Part 4: the same model satisfies the production budget bound for the cap-`n` exploration

The counterexample of Part 3 is not a statement that the interface is unusable: at the *same*
model, with the *same* revenue constant `A = 1`, the production revealment bound is non-vacuous.
All three hypotheses of `revealment_budget_clusterTail_of_incident` — nonnegativity, per-vertex
summability and the common total — are discharged by the matching model rather than assumed, and
the conclusion is the source's `1 · ∑_{j=1}^n μ{j ≤ min (n, |K_root|)}`.  The contrast between this
and `revenue_bound_fails` is exactly the discovered-set clause. -/

noncomputable section MatchBudget

/-- `edgeMeasure` needs an encoding of the edge set; `Sym2 ℕ` is countable, so the instance is
available and is supplied locally rather than assumed. -/
local instance instEncodableSym2Nat : Encodable (Sym2 ℕ) := Encodable.ofCountable (Sym2 ℕ)

/-- **The production revealment budget at the unit-weight matching model**, with the source's
normalisation discharged by the model. -/
theorem revealment_budget_matchJ (π : Sym2 ℕ → unitInterval) (n : ℕ) (hn : 1 ≤ n) (root : ℕ)
    (k : ℕ) :
    (∑' e : Sym2 ℕ, ENNReal.ofReal (MatchModel.matchJ e) *
        PercLib.CriticalLRP.edgeMeasure π
          (LRP.Window.RevSet
            (LRP.ClusterReplay.replayTree LRP.ClusterReveal.lftSym LRP.ClusterReveal.rgtSym n root)
              k e))
      ≤ 1 * ∑ j ∈ Finset.Icc 1 n, PercLib.CriticalLRP.edgeMeasure π
          {ω : PercLib.CriticalLRP.Config ℕ |
            (j : ℝ≥0∞) ≤ min (n : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω root)} := by
  have h := LRP.ClusterReplay.RevealmentCharge.IncidentSum.revealment_budget_clusterTail_of_incident
    (A := (1 : ℝ)) π MatchModel.matchJ_nonneg MatchModel.incident_summable
      MatchModel.incident_sum (root := root) n k hn
  rwa [ENNReal.ofReal_one] at h

#print axioms revealment_budget_matchJ

end MatchBudget

end SourceRevenue

namespace SourceRevenue

/-! ## Part 3': no small discovered set meets both queried edges

For the counterexample tree the queried edges at depth `2` are the two matching edges `{0,1}` and
`{2,3}` (`Counterexample.transcriptFrom_twoEdgeTree`).  A discovered set that meets both of them
therefore has at least two elements, so the template's clause `hinc` together with the cap
`|D| ≤ n = 1` is *unsatisfiable* for this tree — which is exactly why the budget inequality of
Part 3 has no chance of holding with the source's revenue constant. -/

/-- **No set of at most one vertex meets both `{0,1}` and `{2,3}`.** -/
theorem no_card_one_meets_matching_edges :
    ¬ ∃ D : Finset ℕ, D.card ≤ 1 ∧ (0 ∈ D ∨ 1 ∈ D) ∧ (2 ∈ D ∨ 3 ∈ D) := by
  rintro ⟨D, hcard, h1, h2⟩
  rcases h1 with h | h <;> rcases h2 with h' | h' <;>
    · have hlt : 1 < D.card :=
        Finset.one_lt_card.mpr ⟨_, h, _, h', by omega⟩
      omega

#print axioms no_card_one_meets_matching_edges

end SourceRevenue
