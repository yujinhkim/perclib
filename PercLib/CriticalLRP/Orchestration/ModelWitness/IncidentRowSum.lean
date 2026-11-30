/-
Ultramath swarm `smx3a0vub`, member `m3`, direction (2).

# Non-vacuity of the incident-weight conversion at a concrete normalized radial model

`LRP.ClusterReplay.RevealmentCharge.IncidentSum.weightAtE_lftSym_eq_ofReal` converts the paper's
*real* per-vertex incident normalisation of a long-range kernel,
`∀ v, ∑' x, J {v,x} = A` (summable), into the `ℝ≥0∞`-valued hypothesis
`∀ v, weightAtE lftSym rgtSym J v = ENNReal.ofReal A` consumed by the revealment budget and the
adaptive KL packet.  The campaign records that "the real sum, its summability and a common total
at the source remain explicit hypotheses, NOT established".

This file establishes two things about that hypothesis, and nothing more.

* **General reduction** (`SourceModelData.kernel_row_summable_iff`,
  `SourceModelData.kernel_row_tsum_eq_profile`, `SourceModelData.kernel_row_tsum_eq`,
  `weightAtE_kernel_eq_ofReal_of_row`): for *any*
  `SourceModelData` — i.e. from the source's own radial fields `M.S.ρ` and `M.K` alone, with no
  extra hypothesis — the two hypotheses of the production conversion reduce to summability of a
  **single** row `∑' x, M.kernel {v₀,x}`.  Rows are translates of one fixed difference profile
  (`M.S.dist v x = M.S.ρ (toVec (v - x))`), so summability at one vertex gives it at every vertex,
  and the total is the same constant at every vertex.  That is the source's "common total" clause,
  proved rather than assumed, modulo the one row sum.
* **Concrete instantiation** (`witness_row_tsum_eq`, `witness_weightAtE_eq`): at the explicit
  source model `sourceModelWitness d hd α hα` (normalised sup norm `ρ v = 2‖v‖∞`, kernel
  `K r = r^{-d-α}/(d+α)`, i.e. the paper's `lrKernel` times `rescaleConstant d α`), the single
  row sum is summable and equals the explicit constant
  `rescaleConstant d α * ∑' z, ‖z‖∞^{-d-α}`.  So the conversion holds at a genuine model with the
  paper's normalisations, with an explicit finite positive `A`.  `witness_revealment_budget`
  pushes this through the production consumer: the canonical revealment budget of the cap-`n`
  replay tree holds with that `A` and no normalisation input left.

Companion file `GeneralRow.lean` removes the summability hypothesis from all of this: for *every*
`SourceModelData` the row sums are summable, share one total `A ≥ 0`, and
`weightAtE … M.kernel v = ENNReal.ofReal A`
(`SourceModelData.weightAtE_kernel_eq_ofReal_source`).  What the present file adds on top of that
is the *explicit value* of `A` at the witness and the producer-side check that the hypotheses are
met by an actual model.

Boundary, stated exactly: the summability used in the instantiation is proved here from the
*explicit* power-law kernel of the witness; the companion file `GeneralRow.lean` proves it for an
arbitrary `SourceModelData` from `K_antitone`, `K_eq_integral` and the logarithmic-error derivative
asymptotics (this file does not repeat that argument).  But `hJpos : ∀ e, 0 < J e` of the adaptive
KL chain
`ofReal_replay_klStream_le_clusterTail` is *false* at every source model, since
`M.kernel {v,v} = 0` on loops (`not_forall_pos_kernel`); that is a separate obstruction and it is
not removed by the material here.
-/
module

public import PercLib.CriticalLRP.Orchestration.SourceModelRowSum
public import PercLib.CriticalLRP.Orchestration.ModelWitness.NNComparison.KernelBridge
public import PercLib.CriticalLRP.Analysis.LatticeConvolution.NormShell

/-! # Explicit incident row normalization at the production power-law witness -/

@[expose] public section

set_option autoImplicit false
set_option linter.hashCommand false

open MeasureTheory Set
open scoped ENNReal NNReal
open PercLib.CriticalLRP.Orchestration

/-! ## The explicit source model: the row sum really is finite -/

namespace PercLib.CriticalLRP.Orchestration.Witness.NNComparison

open PercLib.CriticalLRP.FiniteVolume
open PercLib.CriticalLRP (lrKernel)

/-- The `ℤ`-valued supremum norm and the campaign's `linfNorm` agree after coercion. -/
theorem coe_norm_eq_linfNorm {d : ℕ} (z : Fin d → ℤ) : (‖z‖ : ℝ) = (linfNorm z : ℝ) := by
  rw [← norm_toVec z, CriticalLRPConv.norm_toVec_eq_linfNorm z]

/-- **The witness kernel is the paper's power law in the campaign's lattice distance**:
`J_w(v,x) = 2^{-d-α}/(d+α) · ‖v-x‖∞^{-d-α}`, the diagonal included (both sides vanish there). -/
theorem witness_kernel_eq_latticeDist {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α)
    (x y : Fin d → ℤ) :
    (sourceModelWitness d hd α hα).kernel s(x, y)
      = rescaleConstant d α * latticeDist x y ^ (-((d : ℝ) + α)) := by
  rw [sourceModelWitness_kernel_apply hd α hα x y]
  congr 1
  simp only [lrKernel, Sym2.lift_mk, latticeDist]
  rw [coe_norm_eq_linfNorm]

/-- **The witness row sum is summable.**  This is the paper's finite expected degree
`∑_x J(0,x) < ∞` for the normalized power-law model, obtained from `summable_latticeDist`. -/
theorem witness_row_summable {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (v : Fin d → ℤ) :
    Summable (fun x : Fin d → ℤ => (sourceModelWitness d hd α hα).kernel s(v, x)) := by
  have hbase : Summable (fun x : Fin d → ℤ => latticeDist v x ^ (-((d : ℝ) + α))) :=
    summable_latticeDist hd (by linarith : (d : ℝ) < (d : ℝ) + α) v
  have hmul : Summable
      (fun x : Fin d → ℤ => rescaleConstant d α * latticeDist v x ^ (-((d : ℝ) + α))) :=
    hbase.mul_left _
  refine hmul.congr fun x => ?_
  exact (witness_kernel_eq_latticeDist hd hα v x).symm

/-- **The total one-arm weight of the witness, exactly.**  The row sum is the campaign's lattice
mass `∑_z ‖z‖∞^{-d-α}` rescaled by `2^{-d-α}/(d+α)`; in particular it does not depend on the
vertex. -/
theorem witness_row_tsum_eq {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (v : Fin d → ℤ) :
    (∑' x : Fin d → ℤ, (sourceModelWitness d hd α hα).kernel s(v, x))
      = rescaleConstant d α * ∑' z : Fin d → ℤ, (linfNorm z : ℝ) ^ (-((d : ℝ) + α)) := by
  have hcongr : (fun x : Fin d → ℤ => (sourceModelWitness d hd α hα).kernel s(v, x))
      = fun x : Fin d → ℤ => rescaleConstant d α * latticeDist v x ^ (-((d : ℝ) + α)) := by
    funext x
    exact witness_kernel_eq_latticeDist hd hα v x
  have hstep : (∑' x : Fin d → ℤ, latticeDist v x ^ (-((d : ℝ) + α)))
      = ∑' z : Fin d → ℤ, (linfNorm z : ℝ) ^ (-((d : ℝ) + α)) := by
    have hreindex : (fun x : Fin d → ℤ => latticeDist v x ^ (-((d : ℝ) + α)))
        = (fun z : Fin d → ℤ => latticeDist 0 z ^ (-((d : ℝ) + α)))
            ∘ (Equiv.subLeft v) := by
      funext x
      rw [Function.comp_apply, Equiv.subLeft_apply]
      rw [latticeDist, latticeDist, zero_sub, linfNorm_neg]
    rw [hreindex, Function.comp_def]
    rw [Equiv.tsum_eq (Equiv.subLeft v)
      (fun z : Fin d → ℤ => latticeDist 0 z ^ (-((d : ℝ) + α)))]
    refine tsum_congr fun z => ?_
    rw [latticeDist, zero_sub, linfNorm_neg]
  rw [hcongr, tsum_mul_left, hstep]

/-- **The source's lattice mass is positive**: bounded below by its term at a unit lattice
vector, whose `‖·‖∞` is `1`. -/
theorem witness_latticeMass_pos {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) :
    0 < ∑' z : Fin d → ℤ, (linfNorm z : ℝ) ^ (-((d : ℝ) + α)) := by
  classical
  have hle : linfNorm (fun i : Fin d => if i = (⟨0, hd⟩ : Fin d) then (1 : ℤ) else 0) ≤ 1 := by
    rw [linfNorm_le_iff]
    intro i
    by_cases h : i = (⟨0, hd⟩ : Fin d)
    · rw [ite_eq_left h]
      simp
    · rw [ite_eq_right h]
      simp
  have hne : linfNorm (fun i : Fin d => if i = (⟨0, hd⟩ : Fin d) then (1 : ℤ) else 0) ≠ 0 := by
    intro h0
    have hz := linfNorm_eq_zero_iff.mp h0
    have h1 := congrFun hz (⟨0, hd⟩ : Fin d)
    rw [ite_eq_left rfl] at h1
    simp at h1
  have hone : linfNorm (fun i : Fin d => if i = (⟨0, hd⟩ : Fin d) then (1 : ℤ) else 0) = 1 := by
    omega
  have hsummable : Summable (fun z : Fin d → ℤ => (linfNorm z : ℝ) ^ (-((d : ℝ) + α))) :=
    summable_linfNorm_rpow hd (by linarith : (d : ℝ) < (d : ℝ) + α)
  have hterm : (linfNorm (fun i : Fin d => if i = (⟨0, hd⟩ : Fin d) then (1 : ℤ) else 0) : ℝ)
      ^ (-((d : ℝ) + α)) = 1 := by
    rw [hone]
    simp
  have hle_tsum := hsummable.sum_le_tsum
    ({(fun i : Fin d => if i = (⟨0, hd⟩ : Fin d) then (1 : ℤ) else 0)} : Finset (Fin d → ℤ))
    (fun i _ => Real.rpow_nonneg (by positivity) _)
  rw [Finset.sum_singleton, hterm] at hle_tsum
  linarith

/-- The witness's one-arm constant `A` is strictly positive. -/
theorem witness_A_pos {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) :
    0 < rescaleConstant d α * ∑' z : Fin d → ℤ, (linfNorm z : ℝ) ^ (-((d : ℝ) + α)) :=
  mul_pos (rescaleConstant_pos hα) (witness_latticeMass_pos hd hα)

/-- **The incident-weight identity at the source witness, unconditionally.** -/
theorem witness_weightAtE_eq {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (v : Fin d → ℤ) :
    LRP.ClusterReplay.RevealmentCharge.Budget.weightAtE
        LRP.ClusterReveal.lftSym LRP.ClusterReveal.rgtSym
        (sourceModelWitness d hd α hα).kernel v
      = ENNReal.ofReal
          (rescaleConstant d α * ∑' z : Fin d → ℤ,
            (linfNorm z : ℝ) ^ (-((d : ℝ) + α))) := by
  let M := sourceModelWitness d hd α hα
  have hrow := LRP.ClusterReplay.RevealmentCharge.IncidentSum.Model.weightAtE_kernel_eq_ofReal M
    (fun v => M.kernel_row_summable v)
    (fun v => (M.kernel_row_tsum_eq_profile v).trans ((M.kernel_row_tsum_eq_profile 0).symm))
  have hexact := congrArg ENNReal.ofReal (witness_row_tsum_eq hd hα 0)
  exact (hrow v).trans hexact

end PercLib.CriticalLRP.Orchestration.Witness.NNComparison


#print axioms PercLib.CriticalLRP.Orchestration.Witness.NNComparison.coe_norm_eq_linfNorm
#print axioms PercLib.CriticalLRP.Orchestration.Witness.NNComparison.witness_kernel_eq_latticeDist
#print axioms PercLib.CriticalLRP.Orchestration.Witness.NNComparison.witness_row_summable
#print axioms PercLib.CriticalLRP.Orchestration.Witness.NNComparison.witness_row_tsum_eq
#print axioms PercLib.CriticalLRP.Orchestration.Witness.NNComparison.witness_latticeMass_pos
#print axioms PercLib.CriticalLRP.Orchestration.Witness.NNComparison.witness_A_pos
#print axioms PercLib.CriticalLRP.Orchestration.Witness.NNComparison.witness_weightAtE_eq

/-! ## The revealment budget at the source witness, with no remaining normalisation input

`Budget.revealment_budget_clusterTail` consumes exactly the incident normalisation `hA`; by
`witness_weightAtE_eq` that input is now discharged.  The only instance argument not synthesised
automatically is `Encodable (Sym2 (Fin d → ℤ))`, which is supplied from `Countable` inside the
proof (`Encodable.ofCountable`) rather than assumed. -/

namespace PercLib.CriticalLRP.Orchestration.Witness.NNComparison

open PercLib.CriticalLRP.FiniteVolume

set_option linter.style.haveILetI false

/-- `Sym2 (ℤ^d)` is `Encodable`, from countability.  Declared `local` so that it does not leak;
`replayTree` requires it in its statement. -/
noncomputable local instance instEncodableSym2IntVec {d : ℕ} : Encodable (Sym2 (Fin d → ℤ)) :=
  Encodable.ofCountable _

/-- **The canonical revealment budget holds unconditionally at the source witness.**  For every
edge-probability family `π` on `Sym2 (ℤ^d)`, every cap `n ≥ 1`, root and horizon `k`, the
`J`-weighted revealment of the canonical cap-`n` replay tree is at most
`A * ∑_{j≤n} π{min(n,|C(root)|) ≥ j}` with the explicit one-arm constant
`A = 2^{-d-α}/(d+α) · ∑_z ‖z‖∞^{-d-α}` — no summability, normalisation or `hJpos` hypothesis
(the last is not used by the budget). -/
theorem witness_revealment_budget {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α)
    (π : Sym2 (Fin d → ℤ) → unitInterval) (n : ℕ) (hn : 1 ≤ n) (root : Fin d → ℤ) (k : ℕ) :
    (∑' e : Sym2 (Fin d → ℤ),
        ENNReal.ofReal ((sourceModelWitness d hd α hα).kernel e) *
          PercLib.CriticalLRP.edgeMeasure π
            (LRP.Window.RevSet
              (LRP.ClusterReplay.replayTree LRP.ClusterReveal.lftSym LRP.ClusterReveal.rgtSym
                n root) k e))
      ≤ ENNReal.ofReal
            (rescaleConstant d α * ∑' z : Fin d → ℤ, (linfNorm z : ℝ) ^ (-((d : ℝ) + α))) *
          ∑ j ∈ Finset.Icc 1 n, PercLib.CriticalLRP.edgeMeasure π
            {ω : PercLib.CriticalLRP.Config (Fin d → ℤ) |
              (j : ℝ≥0∞) ≤ min (n : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω root)} := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  haveI : Infinite (Fin d → ℤ) := inferInstance
  exact LRP.ClusterReplay.RevealmentCharge.Budget.revealment_budget_clusterTail π n root k
    (sourceModelWitness d hd α hα).kernel (witness_weightAtE_eq hd hα) hn

end PercLib.CriticalLRP.Orchestration.Witness.NNComparison

#print axioms
  PercLib.CriticalLRP.Orchestration.Witness.NNComparison.witness_revealment_budget
