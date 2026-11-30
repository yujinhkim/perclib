/-
Ultramath swarm `smx36qlwx`, member `m3`, direction (A).

# The incident-weight identity for the adaptive revealment budget

The revealment budget of the adaptive KL packet is stated with the hypothesis

`hA : ∀ v, weightAtE lftSym rgtSym J v = A`,

where `weightAtE` is the `J`-weight of the edges *incident* to `v`, summed over the whole
infinite edge set `Sym2 V` through an indicator of "one of the canonical endpoints is `v`"
(`Analysis/DecisionTree/Revealment/Charge.lean`).  The source's normalisation is instead the
per-vertex incident sum `∑_{x} J({v,x}) = A` over the vertices `x`.  The two must be identified
before `hA` can be discharged from the model, and that is what this file does.

The identity is a genuinely combinatorial statement about `Sym2 V` and the endpoint pair, so it is
proved here for *any* endpoint pair `lft rgt` that reconstructs the edge
(`hlt : ∀ e, s(lft e, rgt e) = e`), and then specialised to the canonical `lftSym`/`rgtSym` of
`ClusterDecides/Endpoints.lean`, for which `mk_lftSym_rgtSym` supplies exactly `hlt`.

Points checked:

* **No factor of two and no missing diagonal.**  `weightAtE` puts the *indicator* of
  `{e | lft e = v ∨ rgt e = v}` inside the sum and `x ↦ s(v, x)` is injective on all of `V`
  (`mk_left_injective`), so the loop `s(v, v)` contributes exactly once on both sides.  Nothing
  has to be corrected, and no `2` appears — as it must not, since the paper's normalisation counts
  each incident edge once.
* **`hlt` is the exact hypothesis needed.**  It identifies `{e | lft e = v ∨ rgt e = v}` with the
  intrinsic set `{e | v ∈ e}` (`mem_iff_lft_eq_or_rgt_eq`); an arbitrary pair of maps into `V`
  does not see all incident edges.  The identity is orientation-independent: swapping `lft` and
  `rgt` changes nothing (`weightAtE_lftSym_eq_tsum_swap`), so no endpoint convention enters the
  normalisation.
* **Exactness in `ℝ≥0∞`.**  `weightAtE` is `ℝ≥0∞`-valued, so there is no summability side
  condition in the identity itself.  Summability appears only when converting the real
  per-vertex series `∑' x, J s(v,x)` into the `ℝ≥0∞` sum, which is done separately
  (`weightAtE_lftSym_eq_ofReal`).

Results:

* `mem_iff_lft_eq_or_rgt_eq`, `mk_left_injective`, `sym2MemEquiv`, `tsum_ite_mem_eq_tsum_mk`,
  `weightAtE_eq_tsum_ite`, `weightAtE_eq_tsum_mk` — the general identity for a reconstructing
  endpoint pair;
* `weightAtE_lftSym_eq_tsum`, `weightAtE_lftSym_eq_tsum_swap` — the canonical instance and its
  orientation independence;
* `weightAtE_lftSym_eq_ofReal` — the paper's real per-vertex normalisation
  `∀ v, ∑' x, J s(v,x) = A` implies `hA` at `A = ENNReal.ofReal A`;
* `revealment_budget_clusterTail_of_incident`,
  `ofReal_replay_klStream_le_clusterTail_of_incident` — the existing budget and adaptive KL
  interfaces restated with the paper's real normalisation.

Only the identity and its immediate instantiations are claimed; no untruncated (infinite-lattice)
statement is derived, and the `n`-truncation of the budget is untouched.
-/
module

public import PercLib.CriticalLRP.Analysis.DecisionTree.Revealment.Charge
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.ClusterDecides.Endpoints
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.ClusterDecides.RevealmentBound
public import PercLib.CriticalLRP.Analysis.DecisionTree.AdaptivePlan.KLRev
public import PercLib.CriticalLRP.Orchestration.Defs
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Entropy.InfiniteRevealment
public import PercLib.CriticalLRP.Analysis.DecisionTree.Revealment.IncidentWeight.Defs

/-! # Incident unordered pairs, normalization, and the finite cluster-replay budget -/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace LRP
namespace ClusterReplay
namespace RevealmentCharge
namespace IncidentSum

/-! ## Endpoint bookkeeping -/

/-- **The endpoint set of a reconstructing pair is the intrinsic incident set.**  If the endpoint
maps recover the edge (`hlt`), then "one of the endpoints of `e` is `v`" is the same as
"`v` belongs to `e`".  This is what makes `weightAtE` independent of the endpoint convention. -/
theorem mem_iff_lft_eq_or_rgt_eq {V : Type*} {lft rgt : Sym2 V → V}
    (hlt : ∀ e : Sym2 V, s(lft e, rgt e) = e) (v : V) (e : Sym2 V) :
    v ∈ e ↔ lft e = v ∨ rgt e = v := by
  constructor
  · intro h
    have h' : v ∈ s(lft e, rgt e) := by rw [hlt e]; exact h
    rw [Sym2.mem_iff] at h'
    exact h'.imp Eq.symm Eq.symm
  · rintro (h | h)
    · rw [← hlt e, h]
      exact Sym2.mem_mk_left _ _
    · rw [← hlt e, h]
      exact Sym2.mem_mk_right _ _

theorem sym2MemEquiv_symm_coe {V : Type*} [DecidableEq V] (v : V) (x : V) :
    ((sym2MemEquiv v).symm x : Sym2 V) = s(v, x) := rfl

/-- **Reindexing an incident sum.**  A sum over all edges of `Sym2 V` of a function supported on
the edges through `v` is a sum over the vertices `x` of the value at `s(v, x)`. -/
theorem tsum_ite_mem_eq_tsum_mk {V : Type*} [DecidableEq V] (v : V) (g : Sym2 V → ℝ≥0∞) :
    (∑' e : Sym2 V, if v ∈ e then g e else 0) = ∑' x : V, g s(v, x) := by
  classical
  have h1 : (∑' e : Sym2 V, if v ∈ e then g e else 0)
      = ∑' e : ↥{e : Sym2 V | v ∈ e}, g ↑e := by
    rw [tsum_subtype]
    exact tsum_congr fun e => by rw [Set.indicator_apply]; simp
  calc (∑' e : Sym2 V, if v ∈ e then g e else 0)
      = ∑' e : ↥{e : Sym2 V | v ∈ e}, g ↑e := h1
    _ = ∑' x : V, g ↑((sym2MemEquiv v).symm x) :=
        (Equiv.tsum_eq (sym2MemEquiv v).symm (fun e : ↥{e : Sym2 V | v ∈ e} => g ↑e)).symm
    _ = ∑' x : V, g s(v, x) := tsum_congr fun x => by rw [sym2MemEquiv_symm_coe]

/-! ## The incident weight as a vertex sum -/

/-- `weightAtE` as an indicator sum over all edges of the intrinsic incident set. -/
theorem weightAtE_eq_tsum_ite {V : Type*} [DecidableEq V] {lft rgt : Sym2 V → V}
    (hlt : ∀ e : Sym2 V, s(lft e, rgt e) = e) (J : Sym2 V → ℝ) (v : V) :
    Budget.weightAtE lft rgt J v
      = ∑' e : Sym2 V, if v ∈ e then ENNReal.ofReal (J e) else 0 := by
  rw [Budget.weightAtE]
  refine tsum_congr fun e => ?_
  by_cases h : v ∈ e
  · have h' : e ∈ {e' : Sym2 V | lft e' = v ∨ rgt e' = v} :=
      (mem_iff_lft_eq_or_rgt_eq hlt v e).1 h
    rw [Set.indicator_of_mem h' (fun _ => (1 : ℝ≥0∞)), ite_eq_left h, mul_one]
  · have h' : e ∉ {e' : Sym2 V | lft e' = v ∨ rgt e' = v} :=
      fun hh => h ((mem_iff_lft_eq_or_rgt_eq hlt v e).2 hh)
    rw [Set.indicator_of_notMem h' (fun _ => (1 : ℝ≥0∞)), ite_eq_right h, mul_zero]

/-- **The incident-weight identity.**  For any endpoint pair that reconstructs the edge, the
revealment weight incident to `v` is the paper's per-vertex sum `∑_{x} J({v,x})`. -/
theorem weightAtE_eq_tsum_mk {V : Type*} {lft rgt : Sym2 V → V}
    (hlt : ∀ e : Sym2 V, s(lft e, rgt e) = e) (J : Sym2 V → ℝ) (v : V) :
    Budget.weightAtE lft rgt J v = ∑' x : V, ENNReal.ofReal (J s(v, x)) := by
  classical
  exact (weightAtE_eq_tsum_ite hlt J v).trans
    (tsum_ite_mem_eq_tsum_mk v fun e => ENNReal.ofReal (J e))

/-! ## The canonical endpoint pair -/

/-- **The incident-weight identity at the canonical endpoints.**  `lftSym`/`rgtSym` are the
least/greatest enumerative-index endpoint pair of `ClusterDecides/Endpoints.lean`, and
`mk_lftSym_rgtSym` is exactly the reconstruction hypothesis. -/
theorem weightAtE_lftSym_eq_tsum {V : Type*} [Encodable V] (J : Sym2 V → ℝ) (v : V) :
    Budget.weightAtE ClusterReveal.lftSym ClusterReveal.rgtSym J v
      = ∑' x : V, ENNReal.ofReal (J s(v, x)) :=
  weightAtE_eq_tsum_mk (fun e => ClusterReveal.mk_lftSym_rgtSym e) J v

/-- The identity does not depend on which canonical endpoint is called `lft`: swapping the pair
also reconstructs the edge and gives the same incident weight.  So no orientation convention
enters the normalisation. -/
theorem weightAtE_lftSym_eq_tsum_swap {V : Type*} [Encodable V] (J : Sym2 V → ℝ) (v : V) :
    Budget.weightAtE ClusterReveal.rgtSym ClusterReveal.lftSym J v
      = ∑' x : V, ENNReal.ofReal (J s(v, x)) :=
  weightAtE_eq_tsum_mk
    (fun e => by rw [Sym2.eq_swap]; exact ClusterReveal.mk_lftSym_rgtSym e) J v

/-! ## From the paper's real per-vertex normalisation to `hA` -/

/-- **The paper's normalisation gives the budget's `hA`.**  If the per-vertex incident sum of the
real weights is the constant `A` and each incident series is summable, then the `ℝ≥0∞`-valued
`weightAtE` is the constant `ENNReal.ofReal A`.  This is the exact form in which the adaptive KL
packet consumes the model's one-arm normalisation. -/
theorem weightAtE_lftSym_eq_ofReal {V : Type*} [Encodable V] {J : Sym2 V → ℝ}
    (hJ : ∀ e, 0 ≤ J e) {A : ℝ} (hsum : ∀ v : V, Summable fun x : V => J s(v, x))
    (hA : ∀ v : V, ∑' x : V, J s(v, x) = A) :
    ∀ v : V, Budget.weightAtE ClusterReveal.lftSym ClusterReveal.rgtSym J v
      = ENNReal.ofReal A := by
  intro v
  rw [weightAtE_lftSym_eq_tsum J v,
    ← ENNReal.ofReal_tsum_of_nonneg (fun x => hJ _) (hsum v), hA v]

/-- The `≤` form of the same conversion, i.e. the shape matching the uniform budget interface
`∀ v, weightAtE … v ≤ A` (the equality above implies it, since `≤` is `le_of_eq`). -/
theorem weightAtE_lftSym_le_ofReal {V : Type*} [Encodable V] {J : Sym2 V → ℝ}
    (hJ : ∀ e, 0 ≤ J e) {A : ℝ} (hsum : ∀ v : V, Summable fun x : V => J s(v, x))
    (hA : ∀ v : V, ∑' x : V, J s(v, x) = A) :
    ∀ v : V, Budget.weightAtE ClusterReveal.lftSym ClusterReveal.rgtSym J v
      ≤ ENNReal.ofReal A :=
  fun v => (weightAtE_lftSym_eq_ofReal hJ hsum hA v).le

/-- The same conversion for the swapped endpoint pair. -/
theorem weightAtE_rgtSym_eq_ofReal {V : Type*} [Encodable V] {J : Sym2 V → ℝ}
    (hJ : ∀ e, 0 ≤ J e) {A : ℝ} (hsum : ∀ v : V, Summable fun x : V => J s(v, x))
    (hA : ∀ v : V, ∑' x : V, J s(v, x) = A) :
    ∀ v : V, Budget.weightAtE ClusterReveal.rgtSym ClusterReveal.lftSym J v
      = ENNReal.ofReal A := by
  intro v
  rw [weightAtE_lftSym_eq_tsum_swap J v,
    ← ENNReal.ofReal_tsum_of_nonneg (fun x => hJ _) (hsum v), hA v]

/-! ## The existing interfaces under the paper's normalisation -/

/-- **The revealment budget under the paper's per-vertex normalisation.**  A restatement of
`Budget.revealment_budget_clusterTail` with `hA` discharged from the real incident sums,
keeping the `ℝ`-to-`ℝ≥0∞` conversion explicit (`A ↦ ENNReal.ofReal A`) and the cap `n`
untouched. -/
theorem revealment_budget_clusterTail_of_incident {V : Type*} [Countable V] [Encodable V]
    [DecidableEq V] [Encodable (Sym2 V)] [Infinite V] (π : Sym2 V → unitInterval)
    {J : Sym2 V → ℝ} (hJ : ∀ e, 0 ≤ J e) {A : ℝ}
    (hsum : ∀ v : V, Summable fun x : V => J s(v, x))
    (hA : ∀ v : V, ∑' x : V, J s(v, x) = A) (n : ℕ) (root : V) (k : ℕ) (hn : 1 ≤ n) :
    (∑' e : Sym2 V, ENNReal.ofReal (J e) *
        PercLib.CriticalLRP.edgeMeasure π
          (LRP.Window.RevSet (replayTree ClusterReveal.lftSym ClusterReveal.rgtSym n root)
            k e))
      ≤ ENNReal.ofReal A * ∑ j ∈ Finset.Icc 1 n, PercLib.CriticalLRP.edgeMeasure π
        {ω : PercLib.CriticalLRP.Config V |
          (j : ℝ≥0∞) ≤ min (n : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω root)} :=
  Budget.revealment_budget_clusterTail π n root k J
    (weightAtE_lftSym_eq_ofReal hJ hsum hA) hn

/-- **The adaptive KL bound under the paper's per-vertex normalisation.**  The final step of the
adaptive-prefix chain (`StreamKL.ofReal_replay_klStream_le_clusterTail`) with the `ℝ≥0∞`
normalisation constant supplied by the real incident sums. -/
theorem ofReal_replay_klStream_le_clusterTail_of_incident {V : Type*} [Countable V]
    [Encodable V] [DecidableEq V] [Encodable (Sym2 V)] [Infinite V] (J : Sym2 V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hJpos : ∀ e, 0 < J e) {β₁ β₂ : ℝ≥0} {A : ℝ}
    (hsum : ∀ v : V, Summable fun x : V => J s(v, x))
    (hA : ∀ v : V, ∑' x : V, J s(v, x) = A)
    (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂) {n : ℕ} (hn : 1 ≤ n) (root : V) (k : ℕ) :
    ENNReal.ofReal (AdaptiveSequence.StreamKL.klStream
        (replayTree ClusterReveal.lftSym ClusterReveal.rgtSym n root) J hJ β₁ β₂ k)
      ≤ ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) * ENNReal.ofReal A *
        ∑ j ∈ Finset.Icc 1 n, PercLib.CriticalLRP.longRangeMeasure J hJ β₁
          {ω : PercLib.CriticalLRP.Config V |
            (j : ℝ≥0∞) ≤ min (n : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω root)} :=
  AdaptiveSequence.StreamKL.ofReal_replay_klStream_le_clusterTail J hJ hJpos
    (weightAtE_lftSym_eq_ofReal hJ hsum hA) hβ₁ hβ hn root k

/-! ## The identity does not depend on the endpoint convention -/

/-- **The incident weight is intrinsic.**  Any two endpoint pairs that reconstruct the edge give
the same `weightAtE`.  So the budget's normalisation constant `A` is a property of the edge weights
and the vertex, not of the `lft`/`rgt` bookkeeping. -/
theorem weightAtE_eq_of_forall_mk_eq {V : Type*} {lft rgt lft' rgt' : Sym2 V → V}
    (h1 : ∀ e : Sym2 V, s(lft e, rgt e) = e) (h2 : ∀ e : Sym2 V, s(lft' e, rgt' e) = e)
    (J : Sym2 V → ℝ) (v : V) :
    Budget.weightAtE lft rgt J v = Budget.weightAtE lft' rgt' J v :=
  (weightAtE_eq_tsum_mk h1 J v).trans (weightAtE_eq_tsum_mk h2 J v).symm

/-! ## Dictionary with the existing `ℝ≥0∞` incident bound

`Entropy/InfiniteRevealment.lean` states the paper's normalisation as
`Sym2Model.IncidentBound J A : ∀ v, ∑'_e [v ∈ e] J_e ≤ A`.  The identity above says this is the
same statement as the bound on `weightAtE` used by the adaptive packet, so the two formulations of
the normalisation already in the repository agree.  This is a dictionary, not a new estimate. -/

/-- **The two incident formulations coincide.**  `Sym2Model.IncidentBound` at
`e ↦ ENNReal.ofReal (J e)` holds exactly when every vertex has `weightAtE ≤ A`. -/
theorem incidentBound_iff_weightAtE_le {V : Type*} {lft rgt : Sym2 V → V}
    (hlt : ∀ e : Sym2 V, s(lft e, rgt e) = e) (J : Sym2 V → ℝ) (A : ℝ≥0∞) :
    LRP.Reveal.Inf.Sym2Model.IncidentBound (fun e => ENNReal.ofReal (J e)) A ↔
      ∀ v : V, Budget.weightAtE lft rgt J v ≤ A := by
  classical
  simp only [LRP.Reveal.Inf.Sym2Model.IncidentBound, weightAtE_eq_tsum_ite hlt J]

/-! ## The diagonal at the source's normalised radial model

`PercLib.CriticalLRP.Orchestration.SourceModelData` is the paper's normalised radial lattice
model: `M.kernel` is `radialSym M.S M.K`, the radial profile evaluated at the `ρ`-distance of the
two lattice sites, with the loop of a site set to `0` by definition.  So in this model the
diagonal term of the incident identity contributes nothing, and the incident sum is a sum over
the *other* endpoint.  Nothing here asserts the model's normalisation `∑' x, M.kernel s(v,x) = A`;
that is the paper's input and stays a hypothesis. -/

namespace Model

/-- The radial kernel vanishes on loops: `M.kernel {v,v} = 0`. -/
theorem kernel_self_eq_zero (M : PercLib.CriticalLRP.Orchestration.SourceModelData) (v : M.V) :
    M.kernel s(v, v) = 0 := by
  change PercLib.CriticalLRP.Orchestration.radialSym M.S M.K s(v, v) = 0
  rw [PercLib.CriticalLRP.Orchestration.radialSym_mk, ite_eq_left rfl]

/-- **The incident identity at the source's radial model, loop removed.**  Because the diagonal
weight is `0`, the per-vertex incident sum can be written over the vertices `x ≠ v` without
changing it.  This is the only place where the loop could have entered, and it does not. -/
theorem weightAtE_kernel_eq_tsum_ne (M : PercLib.CriticalLRP.Orchestration.SourceModelData)
    (v : M.V) :
    Budget.weightAtE ClusterReveal.lftSym ClusterReveal.rgtSym M.kernel v
      = ∑' x : M.V, if x = v then 0 else ENNReal.ofReal (M.kernel s(v, x)) := by
  classical
  rw [weightAtE_lftSym_eq_tsum]
  refine tsum_congr fun x => ?_
  by_cases h : x = v
  · rw [h, kernel_self_eq_zero, ENNReal.ofReal_zero, ite_eq_left rfl]
  · rw [ite_eq_right h]

/-- **The budget's `hA` at the source model.**  The paper's per-vertex normalisation of the radial
kernel, `∑' x, M.kernel s(v,x) = A`, gives `hA` at `A = ENNReal.ofReal A`.  Nonnegativity of the
kernel is the model's own `M.kernel_nonneg`, not an extra assumption. -/
theorem weightAtE_kernel_eq_ofReal (M : PercLib.CriticalLRP.Orchestration.SourceModelData)
    {A : ℝ} (hsum : ∀ v : M.V, Summable fun x : M.V => M.kernel s(v, x))
    (hA : ∀ v : M.V, ∑' x : M.V, M.kernel s(v, x) = A) :
    ∀ v : M.V, Budget.weightAtE ClusterReveal.lftSym ClusterReveal.rgtSym M.kernel v
      = ENNReal.ofReal A :=
  weightAtE_lftSym_eq_ofReal M.kernel_nonneg hsum hA

end Model

/-! ## Axiom audit -/

#print axioms mem_iff_lft_eq_or_rgt_eq
#print axioms mk_left_injective
#print axioms sym2MemEquiv_symm_coe
#print axioms tsum_ite_mem_eq_tsum_mk
#print axioms weightAtE_eq_tsum_ite
#print axioms weightAtE_eq_tsum_mk
#print axioms weightAtE_lftSym_eq_tsum
#print axioms weightAtE_lftSym_eq_tsum_swap
#print axioms weightAtE_lftSym_eq_ofReal
#print axioms weightAtE_lftSym_le_ofReal
#print axioms weightAtE_rgtSym_eq_ofReal
#print axioms revealment_budget_clusterTail_of_incident
#print axioms ofReal_replay_klStream_le_clusterTail_of_incident
#print axioms incidentBound_iff_weightAtE_le
#print axioms weightAtE_eq_of_forall_mk_eq
#print axioms Model.kernel_self_eq_zero
#print axioms Model.weightAtE_kernel_eq_tsum_ne
#print axioms Model.weightAtE_kernel_eq_ofReal

end IncidentSum
end RevealmentCharge
end ClusterReplay
end LRP
