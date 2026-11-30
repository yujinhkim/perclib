/-
Ultramath swarm `smx3a0vub`, member `m3`, direction (2).

# Summability of the source's per-vertex incident weights, from the source's own fields

`SourceModelData` is the paper's normalised radial lattice model (Hutchcroft, arXiv:2508.18807v1,
Definition I.1.3): a homogeneous additive profile `S.ρ` with unit-ball volume `1`, and a kernel
profile `K` with `K r = ∫_r^∞ |K'|`, `K` antitone and nonnegative on `(0,∞)`, and the
logarithmic-error derivative asymptotics `|K' r| = (1 + δ r) r^{-d-α-1}`, `δ` log-integrable and
`δ r → 0` as `r → ∞`.

It is recorded in the campaign that "the real sum, its summability, and a common total at the
source remain explicit hypotheses, NOT established".  This file establishes all three, for every
`SourceModelData`, with no extra hypothesis:

* `eventually_deriv_le` — `|K' r| ≤ 2 r^{-d-α-1}` for all large `r`, from `δ r → 0`;
* `exists_tail_bound` — `K r ≤ (2/(d+α)) r^{-d-α}` for all large `r`, by comparing the defining
  integral `K r = ∫_r^∞ |K'|` with the exact power integral `∫_r^∞ s^{-d-α-1} = r^{-d-α}/(d+α)`.
  The case where `|K'|` is not integrable needs no separate hypothesis: the integral is then `0`
  (`MeasureTheory.integral_undef`) and the bound holds trivially;
* `exists_rpow_bound` — one constant `C > 0` with `K r ≤ C r^{-d-α}` for all
  `r ≥ srcLowerUnit S`; this only uses antitonicity of `K` on the compact stretch
  `[srcLowerUnit S, R]`.  Note that lattice radii are bounded below by `srcLowerUnit S > 0`
  (`srcLowerUnit_mul_linfNorm_le` and `linfNorm z ≥ 1` for `z ≠ 0`), so the behaviour of `K` near
  `0` — which the fields do not constrain — is irrelevant to the lattice sum;
* `kernel_row_summable` — `∑'_x M.kernel {v,x}` is summable for every vertex `v`, by dominating the
  row with `(linfNorm z)^{-d-α}`, whose summability is `summable_linfNorm_rpow`;
* `exists_incidentTotal`, `weightAtE_kernel_eq_ofReal_source` — the total is a *common*
  nonnegative real `A` at every vertex, and hence the incident weight is `ENNReal.ofReal A`.

The general common total is proved nonnegative, while no numerical value is assigned without
specializing the model. The strictly positive value at the power-law witness is proved separately
in `Orchestration/ModelWitness/IncidentRowSum`. The integrated application,
`kernel_clusterTail_nonneg`, uses the nonnegative-weight adaptive chain, not the superseded `hJpos`
interface. It is a finite, cap-explicit replay inequality, not an infinite-exploration comparison
or a critical-tail theorem. The real summability proof is completely inside this module.
-/
module

public import PercLib.CriticalLRP.Analysis.DecisionTree.AdaptivePlan.NonnegKL
public import PercLib.CriticalLRP.Analysis.LatticeConvolution.NormShell

/-! # Source-model row summability, normalization and finite replay KL -/

@[expose] public section

set_option autoImplicit false
set_option linter.hashCommand false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open PercLib.CriticalLRP.Orchestration

namespace PercLib.CriticalLRP.Orchestration.SourceModelData

variable (M : SourceModelData)

/-- The source's error function is eventually below `1` in absolute value, so the derivative
satisfies the pure power bound from some radius on. -/
theorem eventually_deriv_le :
    ∀ᶠ r in atTop, |deriv M.K r| ≤ 2 * r ^ (-(M.d : ℝ) - M.α - 1) := by
  obtain ⟨δ, hδeq, hlog⟩ := M.exists_error
  obtain ⟨-, htend⟩ := hlog
  have hlt : ∀ᶠ r in atTop, δ r < 1 := (tendsto_order.1 htend).2 1 one_pos
  have hgt : ∀ᶠ r in atTop, -1 < δ r := (tendsto_order.1 htend).1 (-1) (by norm_num)
  filter_upwards [hlt, hgt, eventually_gt_atTop (0 : ℝ)] with r hr1 hr2 hr0
  have hpow : 0 < r ^ (-(M.d : ℝ) - M.α - 1) := Real.rpow_pos_of_pos hr0 _
  have heq := hδeq r hr0
  have hnn : 0 ≤ 1 + δ r := by
    have h0 : (0 : ℝ) ≤ |deriv M.K r| := abs_nonneg _
    rw [heq] at h0
    rcases lt_or_ge (1 + δ r) 0 with hneg | hge
    · have hlt : (1 + δ r) * r ^ (-(M.d : ℝ) - M.α - 1) < 0 :=
        mul_neg_of_neg_of_pos hneg hpow
      linarith
    · exact hge
  calc |deriv M.K r| = (1 + δ r) * r ^ (-(M.d : ℝ) - M.α - 1) := heq
    _ ≤ 2 * r ^ (-(M.d : ℝ) - M.α - 1) := by
        refine mul_le_mul_of_nonneg_right ?_ hpow.le
        linarith

/-- **Decay of the kernel at infinity**, from its defining integral and the eventual derivative
bound.  No integrability of `|K'|` is assumed as a hypothesis: if `|K'|` is not integrable on
`(r,∞)` the defining integral is `0` and the bound is trivial. -/
theorem exists_tail_bound :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, R ≤ r →
      M.K r ≤ (2 / ((M.d : ℝ) + M.α)) * r ^ (-((M.d : ℝ) + M.α)) := by
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 M.eventually_deriv_le
  refine ⟨max R₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro r hr
  have hR₀le : R₀ ≤ r := le_trans (le_max_left _ _) hr
  have hrpos : 0 < r := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_right _ _)) hr
  set a : ℝ := -(M.d : ℝ) - M.α - 1 with ha
  have hdpos : (0 : ℝ) < (M.d : ℝ) := by exact_mod_cast M.hd
  have hspos : (0 : ℝ) < (M.d : ℝ) + M.α := by linarith [M.hα]
  have ha_lt : a < -1 := by rw [ha]; linarith
  have hgint : IntegrableOn (fun s : ℝ => s ^ a) (Set.Ioi r) :=
    integrableOn_Ioi_rpow_of_lt ha_lt hrpos
  have hgint2 : IntegrableOn (fun s : ℝ => 2 * s ^ a) (Set.Ioi r) := hgint.const_mul 2
  have hae : ∀ᵐ s ∂(volume.restrict (Set.Ioi r)), |deriv M.K s| ≤ 2 * s ^ a := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall ?_
    intro s hs
    exact hR₀ s (le_trans hR₀le (le_of_lt hs))
  have hmono : (∫ s in Set.Ioi r, |deriv M.K s|) ≤ ∫ s in Set.Ioi r, 2 * s ^ a := by
    by_cases hInt : IntegrableOn (fun s : ℝ => |deriv M.K s|) (Set.Ioi r)
    · exact integral_mono_ae hInt hgint2 hae
    · rw [integral_undef hInt]
      refine setIntegral_nonneg measurableSet_Ioi (fun s hs => ?_)
      exact mul_nonneg (by norm_num) (Real.rpow_pos_of_pos (lt_trans hrpos hs) a).le
  rw [M.K_eq_integral r hrpos]
  refine hmono.trans ?_
  rw [integral_const_mul, integral_Ioi_rpow_of_lt ha_lt hrpos]
  have ha1 : a + 1 = -((M.d : ℝ) + M.α) := by rw [ha]; ring
  rw [ha1]
  have hne : ((M.d : ℝ) + M.α) ≠ 0 := ne_of_gt hspos
  have hfold : 2 * (-r ^ (-((M.d : ℝ) + M.α)) / (-((M.d : ℝ) + M.α)))
      = (2 / ((M.d : ℝ) + M.α)) * r ^ (-((M.d : ℝ) + M.α)) := by
    field_simp
  rw [hfold]

/-- **A single power bound for `K` on the range of lattice radii.**  Lattice radii are at least
`srcLowerUnit S > 0`, so no control of `K` near `0` is needed: below the tail threshold `R` we use
antitonicity (`K r ≤ K (srcLowerUnit S)`), above it `exists_tail_bound`. -/
theorem exists_rpow_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, CriticalLRPConv.srcLowerUnit M.S ≤ r →
      M.K r ≤ C * r ^ (-((M.d : ℝ) + M.α)) := by
  obtain ⟨R, hR, htail⟩ := M.exists_tail_bound
  set c : ℝ := CriticalLRPConv.srcLowerUnit M.S with hcdef
  have hc : 0 < c := CriticalLRPConv.srcLowerUnit_pos M.S M.hd
  have hdpos : (0 : ℝ) < (M.d : ℝ) := by exact_mod_cast M.hd
  have hspos : (0 : ℝ) < (M.d : ℝ) + M.α := by linarith [M.hα]
  have hcR : 0 < c * R ^ ((M.d : ℝ) + M.α) :=
    mul_pos hc (Real.rpow_pos_of_pos hR _)
  refine ⟨max (2 / ((M.d : ℝ) + M.α)) (M.K c * R ^ ((M.d : ℝ) + M.α)), ?_, ?_⟩
  · have h1 : 0 < 2 / ((M.d : ℝ) + M.α) := by positivity
    have h2 : 0 ≤ M.K c * R ^ ((M.d : ℝ) + M.α) :=
      mul_nonneg (M.K_nonneg c hc) (Real.rpow_nonneg hR.le _)
    exact lt_of_lt_of_le h1 (le_max_left _ _)
  intro r hcr
  have hrpos : 0 < r := lt_of_lt_of_le hc hcr
  rcases le_or_gt R r with hRr | hrR
  · refine (htail r hRr).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hrpos.le _)
  · have hKr : M.K r ≤ M.K c :=
      M.K_antitone (Set.mem_Ioi.mpr hc) (Set.mem_Ioi.mpr hrpos) hcr
    have hRrle : r ≤ R := le_of_lt hrR
    have hlow : R ^ (-((M.d : ℝ) + M.α)) ≤ r ^ (-((M.d : ℝ) + M.α)) :=
      Real.rpow_le_rpow_of_nonpos hrpos hRrle (by linarith : -((M.d : ℝ) + M.α) ≤ 0)
    have hkey : M.K c * R ^ ((M.d : ℝ) + M.α) * R ^ (-((M.d : ℝ) + M.α)) = M.K c := by
      rw [mul_assoc, ← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero, mul_one]
    calc M.K r ≤ M.K c := hKr
      _ ≤ M.K c * R ^ ((M.d : ℝ) + M.α) * R ^ (-((M.d : ℝ) + M.α)) := le_of_eq hkey.symm
      _ ≤ M.K c * R ^ ((M.d : ℝ) + M.α) * r ^ (-((M.d : ℝ) + M.α)) := by
          refine mul_le_mul_of_nonneg_left hlow ?_
          exact mul_nonneg (M.K_nonneg c hc) (Real.rpow_nonneg hR.le _)
      _ ≤ max (2 / ((M.d : ℝ) + M.α)) (M.K c * R ^ ((M.d : ℝ) + M.α))
            * r ^ (-((M.d : ℝ) + M.α)) := by
          refine mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hrpos.le _)


open PercLib.CriticalLRP.FiniteVolume

/-- The row of the radial kernel through `v` is a translate of the origin profile. -/
theorem kernel_row_eq' (M : SourceModelData) (v x : M.V) :
    M.kernel s(v, x) = if v - x = 0 then (0 : ℝ) else M.K (M.S.ρ (toVec (v - x))) := by
  rw [SourceModelData.kernel, radialSym_mk]
  by_cases h : v = x
  · rw [ite_eq_left h, ite_eq_left (sub_eq_zero.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (sub_ne_zero.mpr h)]
    rfl

/-- The origin profile is nonnegative. -/
theorem profile_nonneg (M : SourceModelData) (z : M.V) :
    0 ≤ (if z = 0 then (0 : ℝ) else M.K (M.S.ρ (toVec z))) := by
  by_cases hz : z = 0
  · rw [ite_eq_left hz]
  · rw [ite_eq_right hz]
    refine M.K_nonneg _ (M.S.ρ_pos _ ?_)
    intro h
    apply hz
    funext i
    have hi := congrFun h i
    simpa [toVec] using hi

/-- **The origin profile is summable.**  Lattice radii are bounded below by
`srcLowerUnit S > 0`, and on that range `K` is dominated by `C r^{-d-α}`
(`exists_rpow_bound`); the resulting majorant is `(linfNorm ·)^{-d-α}`. -/
theorem profile_summable (M : SourceModelData) :
    Summable (fun z : M.V => if z = 0 then (0 : ℝ) else M.K (M.S.ρ (toVec z))) := by
  obtain ⟨C, hC, hbound⟩ := M.exists_rpow_bound
  have hdpos : (0 : ℝ) < (M.d : ℝ) := by exact_mod_cast M.hd
  have hspos : (0 : ℝ) < (M.d : ℝ) + M.α := by linarith [M.hα]
  have hc : 0 < CriticalLRPConv.srcLowerUnit M.S := CriticalLRPConv.srcLowerUnit_pos M.S M.hd
  have hbase : Summable (fun z : M.V => (linfNorm z : ℝ) ^ (-((M.d : ℝ) + M.α))) :=
    summable_linfNorm_rpow M.hd (by linarith [M.hα])
  have hdom : Summable (fun z : M.V =>
      (C * CriticalLRPConv.srcLowerUnit M.S ^ (-((M.d : ℝ) + M.α)))
        * (linfNorm z : ℝ) ^ (-((M.d : ℝ) + M.α))) := hbase.mul_left _
  refine Summable.of_nonneg_of_le (fun z => M.profile_nonneg z) ?_ hdom
  intro z
  by_cases hz : z = 0
  · rw [ite_eq_left hz]
    refine mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hc.le _)) ?_
    exact Real.rpow_nonneg (by positivity) _
  · rw [ite_eq_right hz]
    have hz0 : linfNorm z ≠ 0 := fun h => hz (linfNorm_eq_zero_iff.mp h)
    have hz1 : (1 : ℝ) ≤ (linfNorm z : ℝ) := by
      have h : 0 < linfNorm z := Nat.pos_of_ne_zero hz0
      exact_mod_cast h
    have hzpos : (0 : ℝ) < (linfNorm z : ℝ) := lt_of_lt_of_le one_pos hz1
    have hlow : CriticalLRPConv.srcLowerUnit M.S * (linfNorm z : ℝ) ≤ M.S.ρ (toVec z) :=
      CriticalLRPConv.srcLowerUnit_mul_linfNorm_le M.S M.hd z
    have hc1 : CriticalLRPConv.srcLowerUnit M.S ≤ M.S.ρ (toVec z) := by
      refine le_trans ?_ hlow
      conv_lhs => rw [← mul_one (CriticalLRPConv.srcLowerUnit M.S)]
      exact mul_le_mul_of_nonneg_left hz1 hc.le
    have hK := hbound _ hc1
    have hstep : (M.S.ρ (toVec z)) ^ (-((M.d : ℝ) + M.α))
        ≤ CriticalLRPConv.srcLowerUnit M.S ^ (-((M.d : ℝ) + M.α))
            * (linfNorm z : ℝ) ^ (-((M.d : ℝ) + M.α)) := by
      have h1 : (M.S.ρ (toVec z)) ^ (-((M.d : ℝ) + M.α))
          ≤ (CriticalLRPConv.srcLowerUnit M.S * (linfNorm z : ℝ)) ^ (-((M.d : ℝ) + M.α)) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hc hzpos) hlow
          (by linarith : -((M.d : ℝ) + M.α) ≤ 0)
      rwa [Real.mul_rpow hc.le hzpos.le] at h1
    calc M.K (M.S.ρ (toVec z))
        ≤ C * (M.S.ρ (toVec z)) ^ (-((M.d : ℝ) + M.α)) := hK
      _ ≤ C * (CriticalLRPConv.srcLowerUnit M.S ^ (-((M.d : ℝ) + M.α))
            * (linfNorm z : ℝ) ^ (-((M.d : ℝ) + M.α))) :=
          mul_le_mul_of_nonneg_left hstep hC.le
      _ = (C * CriticalLRPConv.srcLowerUnit M.S ^ (-((M.d : ℝ) + M.α)))
            * (linfNorm z : ℝ) ^ (-((M.d : ℝ) + M.α)) := by ring

/-- **The incident row of every source model is summable.** -/
theorem kernel_row_summable (M : SourceModelData) (v : M.V) :
    Summable (fun x : M.V => M.kernel s(v, x)) := by
  have hcongr : (fun x : M.V => M.kernel s(v, x))
      = fun x : M.V =>
        (fun z : M.V => if z = 0 then (0 : ℝ) else M.K (M.S.ρ (toVec z))) (v - x) := by
    funext x
    exact kernel_row_eq' M v x
  rw [hcongr]
  exact (Equiv.summable_iff (Equiv.subLeft v)
    (f := fun z : M.V => if z = 0 then (0 : ℝ) else M.K (M.S.ρ (toVec z)))).mpr
    M.profile_summable

/-- **The per-vertex incident total is the origin profile's mass**, for every vertex. -/
theorem kernel_row_tsum_eq_profile (M : SourceModelData) (v : M.V) :
    (∑' x : M.V, M.kernel s(v, x))
      = ∑' z : M.V, (if z = 0 then (0 : ℝ) else M.K (M.S.ρ (toVec z))) := by
  have hcongr : (fun x : M.V => M.kernel s(v, x))
      = fun x : M.V =>
        if v - x = 0 then (0 : ℝ) else M.K (M.S.ρ (toVec (v - x))) := by
    funext x
    exact kernel_row_eq' M v x
  have hcomp : (fun x : M.V => if v - x = 0 then (0 : ℝ) else M.K (M.S.ρ (toVec (v - x))))
      = (fun z : M.V => if z = 0 then (0 : ℝ) else M.K (M.S.ρ (toVec z)))
        ∘ (Equiv.subLeft v) := by
    funext x
    rw [Function.comp_apply, Equiv.subLeft_apply]
  rw [hcongr, hcomp, Function.comp_def]
  exact Equiv.tsum_eq (Equiv.subLeft v)
    (fun z : M.V => if z = 0 then (0 : ℝ) else M.K (M.S.ρ (toVec z)))

/-- **The source's one-arm total exists, is finite and nonnegative, and does not depend on the
vertex** — for every `SourceModelData`, with no summability or normalisation hypothesis. -/
theorem exists_incidentTotal (M : SourceModelData) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ v : M.V, (∑' x : M.V, M.kernel s(v, x)) = A :=
  ⟨_, tsum_nonneg (fun z => M.profile_nonneg z), fun v => M.kernel_row_tsum_eq_profile v⟩

/-- **The paper's per-vertex incident normalisation of the source model, established**:
`weightAtE lftSym rgtSym M.kernel v = ENNReal.ofReal A` at one common real `A ≥ 0`, for every
`SourceModelData`.  This discharges the `hsum`/`hA` hypotheses of
`IncidentSum.weightAtE_lftSym_eq_ofReal` and of `Model.weightAtE_kernel_eq_ofReal` at the source
itself (the numerical value of `A` remains model-dependent). -/
theorem weightAtE_kernel_eq_ofReal_source (M : SourceModelData) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ v : M.V,
      LRP.ClusterReplay.RevealmentCharge.Budget.weightAtE
          LRP.ClusterReveal.lftSym LRP.ClusterReveal.rgtSym M.kernel v = ENNReal.ofReal A := by
  obtain ⟨A, hA, hrow⟩ := M.exists_incidentTotal
  refine ⟨A, hA, fun v => ?_⟩
  exact LRP.ClusterReplay.RevealmentCharge.IncidentSum.Model.weightAtE_kernel_eq_ofReal M
    (fun v => M.kernel_row_summable v) (fun v => hrow v) v

/-- **The finite adaptive cluster-replay bound, directly from every source model's fields.**
Incident summability and the common real total are proved in this module, and positivity on loops
is not needed by `AdaptivePlan/NonnegKL`. The cap and finite answer depth remain explicit. -/
theorem kernel_clusterTail_nonneg (M : SourceModelData) [NeZero M.d]
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂) {n : ℕ} (hn : 1 ≤ n)
    (root : M.V) (k : ℕ) :
    ENNReal.ofReal (LRP.ClusterReplay.AdaptiveSequence.StreamKL.klStream
      (LRP.ClusterReplay.replayTree
        LRP.ClusterReveal.lftSym LRP.ClusterReveal.rgtSym n root) M.kernel M.kernel_nonneg
        β₁ β₂ k) ≤
      ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) *
        ENNReal.ofReal (∑' y : M.V, M.kernel s((0 : M.V), y)) *
        ∑ j ∈ Finset.Icc 1 n,
          PercLib.CriticalLRP.longRangeMeasure M.kernel M.kernel_nonneg β₁
            {ω : PercLib.CriticalLRP.Config M.V |
              (j : ℝ≥0∞) ≤ min (n : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω root)} :=
  LRP.ClusterReplay.AdaptiveSequence.StreamKL.SourceModelData.kernel_clusterTail_of_base M
    (M.kernel_row_summable 0) hβ₁ hβ hn root k

end PercLib.CriticalLRP.Orchestration.SourceModelData

#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.kernel_clusterTail_nonneg

#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.eventually_deriv_le
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.exists_tail_bound
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.exists_rpow_bound
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.profile_nonneg
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.profile_summable
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.kernel_row_summable
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.kernel_row_tsum_eq_profile
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.exists_incidentTotal
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.weightAtE_kernel_eq_ofReal_source
