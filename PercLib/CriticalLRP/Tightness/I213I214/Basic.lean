/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Conditional source assemblies for Hutchcroft I.2.13 and I.2.14.
-/
module

public import PercLib.CriticalLRP.Tightness.I213Case2
public import PercLib.CriticalLRP.Tightness.I214Lower
public import PercLib.CriticalLRP.Analysis.Case3Hydro
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.TriangleFromHD.Pointwise
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.AmbientParameters
public import PercLib.CriticalLRP.Uniqueness.ModelFacts
public import PercLib.Percolation.Bond.RootIndependence

/-!
# I.2.13 and I.2.14: conditional two-point assemblies

The I.2.13 layer proves the actual source-ball estimate from pointwise upper
bounds, from the two HD pointwise regimes, and in the vacuous `d ≤ α` case.
The remaining large-distance averaging input is not assumed as a hypothesis.

The I.2.14 layer below extends large-distance upper and lower estimates to all
off-diagonal pairs. Positive critical intensity is an explicit inherited phase
hypothesis. No global pointwise comparison is assumed.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I213I214

open PercLib.CriticalLRP Orchestration
open PercLib.Percolation.Bond

noncomputable section

/-- A uniform large-ball estimate at the doubled radius, together with the
probability bound on one fixed ball, gives I.2.13 at every `r ≥ 1`. -/
theorem spatialTwoPointAverage_of_large_ball (M : SourceModelData)
    (N K : ℝ) (_hN : 1 ≤ N) (hK : 0 < K)
    (hsum : ∀ r : ℝ, N ≤ r →
      ∑ x ∈ (M.finite_ball (2 * r)).toFinset, M.tau x ≤ K * r ^ M.α) :
    M2I215.SpatialTwoPointAverage M := by
  classical
  let A : ℝ := ((M.ball N).ncard : ℝ)
  have hA : 0 ≤ A := by positivity
  have hcard : ∑ x ∈ (M.finite_ball N).toFinset, M.tau x ≤ A := by
    have h₁ : ∑ _x ∈ (M.finite_ball N).toFinset, (1 : ℝ) = A := by
      dsimp [A]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (Set.ncard_eq_toFinset_card (M.ball N) (M.finite_ball N)).symm
    rw [← h₁]
    exact Finset.sum_le_sum fun x _ => M2I215.tau_le_one M x
  refine ⟨K + A, by positivity, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have hrpow : 0 ≤ r ^ M.α := Real.rpow_nonneg hr0.le _
  by_cases hrN : N ≤ r
  · have hsub : (M.finite_ball r).toFinset ⊆ (M.finite_ball (2 * r)).toFinset := by
      intro x hx
      rw [Set.Finite.mem_toFinset] at hx ⊢
      change M.S.ρ (toVec x) ≤ r at hx
      change M.S.ρ (toVec x) ≤ 2 * r
      exact hx.trans (by linarith)
    calc
      ∑ x ∈ (M.finite_ball r).toFinset, M.tau x
          ≤ ∑ x ∈ (M.finite_ball (2 * r)).toFinset, M.tau x := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro x _ _
            exact M.tau_nonneg x
      _ ≤ K * r ^ M.α := hsum r hrN
      _ ≤ (K + A) * r ^ M.α :=
        mul_le_mul_of_nonneg_right (by linarith) hrpow
  · have hrle : r ≤ N := le_of_not_ge hrN
    have hsub : (M.finite_ball r).toFinset ⊆ (M.finite_ball N).toFinset := by
      intro x hx
      rw [Set.Finite.mem_toFinset] at hx ⊢
      change M.S.ρ (toVec x) ≤ r at hx
      change M.S.ρ (toVec x) ≤ N
      exact hx.trans hrle
    have hone : 1 ≤ r ^ M.α := Real.one_le_rpow hr M.hα.le
    calc
      ∑ x ∈ (M.finite_ball r).toFinset, M.tau x
          ≤ ∑ x ∈ (M.finite_ball N).toFinset, M.tau x := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro x _ _
            exact M.tau_nonneg x
      _ ≤ A := hcard
      _ ≤ A * r ^ M.α := by nlinarith
      _ ≤ (K + A) * r ^ M.α :=
        mul_le_mul_of_nonneg_right (by linarith) hrpow

/-- The pointwise power law is dominated, at all lattice points including the
origin and the short-range points, by the log-free shell profile. -/
theorem exists_tau_le_wt_of_pointwiseUpper (M : SourceModelData)
    (hαd : M.α < (M.d : ℝ)) {C : ℝ} (hC : 0 < C)
    (hb : ∀ z : M.V, z ≠ 0 → M.tau z ≤
      C * (M.S.ρ (toVec z)) ^ (-(M.d : ℝ) + M.α)) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : M.V, M.tau z ≤
      K * CriticalLRPConv.Wt ((M.d : ℝ) - M.α) 0 (M.S.ρ (toVec z)) := by
  let a : ℝ := (M.d : ℝ) - M.α
  have ha : 0 < a := by dsimp [a]; linarith
  have hA : 0 < (2 : ℝ) ^ a := Real.rpow_pos_of_pos (by norm_num) _
  have hAinv : (2 : ℝ) ^ a * (2 : ℝ) ^ (-a) = 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_inv_cancel₀ (ne_of_gt hA)
  refine ⟨(C + 1) * (2 : ℝ) ^ a + 1, by positivity, fun z => ?_⟩
  have hr : 0 ≤ M.S.ρ (toVec z) := M.sρ_nonneg z
  have hWt : CriticalLRPConv.Wt a 0 (M.S.ρ (toVec z)) =
      (1 + M.S.ρ (toVec z)) ^ (-a) := M5.Wt_zero_log _ _
  rw [hWt]
  by_cases hz : 1 ≤ M.S.ρ (toVec z)
  · have hz0 : z ≠ 0 := by
      intro hzero
      subst z
      have hto : toVec (0 : M.V) = 0 := by funext i; simp [toVec]
      rw [hto, M.S.ρ_zero] at hz
      linarith
    have he : -(M.d : ℝ) + M.α = -a := by dsimp [a]; ring
    have hmono : 1 + M.S.ρ (toVec z) ≤ 2 * M.S.ρ (toVec z) := by linarith
    have hp : (2 * M.S.ρ (toVec z)) ^ (-a) ≤
        (1 + M.S.ρ (toVec z)) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hmono (by linarith)
    have hsplit : (2 * M.S.ρ (toVec z)) ^ (-a) =
        (2 : ℝ) ^ (-a) * (M.S.ρ (toVec z)) ^ (-a) :=
      Real.mul_rpow (by norm_num) (by linarith)
    have hpow : (M.S.ρ (toVec z)) ^ (-a) ≤
        (2 : ℝ) ^ a * (1 + M.S.ρ (toVec z)) ^ (-a) := by
      calc
        (M.S.ρ (toVec z)) ^ (-a) =
            (2 : ℝ) ^ a * (2 * M.S.ρ (toVec z)) ^ (-a) := by
          rw [hsplit, ← mul_assoc, hAinv, one_mul]
        _ ≤ (2 : ℝ) ^ a * (1 + M.S.ρ (toVec z)) ^ (-a) :=
          mul_le_mul_of_nonneg_left hp hA.le
    have hcoef : C * (2 : ℝ) ^ a ≤ (C + 1) * (2 : ℝ) ^ a + 1 := by
      nlinarith
    calc
      M.tau z ≤ C * (M.S.ρ (toVec z)) ^ (-(M.d : ℝ) + M.α) := hb z hz0
      _ = C * (M.S.ρ (toVec z)) ^ (-a) := by rw [he]
      _ ≤ C * ((2 : ℝ) ^ a * (1 + M.S.ρ (toVec z)) ^ (-a)) :=
        mul_le_mul_of_nonneg_left hpow hC.le
      _ = (C * (2 : ℝ) ^ a) * (1 + M.S.ρ (toVec z)) ^ (-a) := by ring
      _ ≤ ((C + 1) * (2 : ℝ) ^ a + 1) * (1 + M.S.ρ (toVec z)) ^ (-a) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
  · have hzle : M.S.ρ (toVec z) ≤ 1 := le_of_not_ge hz
    have hmono : 1 + M.S.ρ (toVec z) ≤ 2 := by linarith
    have hp : (2 : ℝ) ^ (-a) ≤ (1 + M.S.ρ (toVec z)) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hmono (by linarith)
    have hone : 1 ≤ (2 : ℝ) ^ a * (1 + M.S.ρ (toVec z)) ^ (-a) := by
      calc
        1 = (2 : ℝ) ^ a * (2 : ℝ) ^ (-a) := hAinv.symm
        _ ≤ (2 : ℝ) ^ a * (1 + M.S.ρ (toVec z)) ^ (-a) :=
          mul_le_mul_of_nonneg_left hp hA.le
    have hcoef : (2 : ℝ) ^ a ≤ (C + 1) * (2 : ℝ) ^ a + 1 := by
      nlinarith
    exact (M.tau_le_one z).trans <| hone.trans <|
      mul_le_mul_of_nonneg_right hcoef (by positivity)

/-- I.2.13 from the upper half of the source's pointwise power law. The proof
uses the actual normalized source norm and the production shell-sum theorem. -/
theorem spatialTwoPointAverage_of_pointwiseUpper (M : SourceModelData)
    (hαd : M.α < (M.d : ℝ)) {C : ℝ} (hC : 0 < C)
    (hb : ∀ z : M.V, z ≠ 0 → M.tau z ≤
      C * (M.S.ρ (toVec z)) ^ (-(M.d : ℝ) + M.α)) :
    M2I215.SpatialTwoPointAverage M := by
  classical
  obtain ⟨K, hK, hτ⟩ := exists_tau_le_wt_of_pointwiseUpper M hαd hC hb
  let B : ℝ := 2 ^ M.α * (CriticalLRPConv.srcCountConst M.S *
    (1 + ((M.d : ℝ) - M.α + 2 * ((0 : ℝ) + 1)) *
      CriticalLRPConv.coreConst M.α 0))
  have hcount : 0 < CriticalLRPConv.srcCountConst M.S := by
    rw [CriticalLRPConv.srcCountConst]
    apply Real.rpow_pos_of_pos
    have hu := CriticalLRPConv.srcLowerUnit_pos M.S M.hd
    positivity
  have hB : 0 < B := by
    dsimp [B]
    have hc := CriticalLRPConv.coreConst_pos M.α 0
    have hp : 0 < (2 : ℝ) ^ M.α := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  refine ⟨K * B * 2 ^ M.α, by positivity, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have hstep1 : ∑ x ∈ (M.finite_ball r).toFinset, M.tau x ≤
      K * ∑ x ∈ (M.finite_ball r).toFinset,
        CriticalLRPConv.Wt ((M.d : ℝ) - M.α) 0 (M.S.ρ (toVec x)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => hτ x
  have hshell : ∑ x ∈ (M.finite_ball r).toFinset,
        CriticalLRPConv.Wt ((M.d : ℝ) - M.α) 0 (M.S.ρ (toVec x)) ≤
      B * (1 + r) ^ M.α := by
    have h := CriticalLRPConv.srcNorm_ball_shell_bound M.S M.hd
      (a := M.α) (c := 0) (S₀ := r) (F := (M.finite_ball r).toFinset)
      M.hα hαd (by norm_num) hr0.le (fun y hy => by
        have hymem : y ∈ M.ball r := by
          rw [← (M.finite_ball r).coe_toFinset]
          exact hy
        exact hymem)
    dsimp [B]
    simpa only [neg_zero, Real.rpow_zero, mul_one, mul_assoc] using h
  have hpow : (1 + r) ^ M.α ≤ 2 ^ M.α * r ^ M.α := by
    have hle : 1 + r ≤ 2 * r := by linarith
    have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ 1 + r) hle M.hα.le
    rw [Real.mul_rpow (by norm_num) hr0.le] at h
    exact h
  calc
    ∑ x ∈ (M.finite_ball r).toFinset, M.tau x
        ≤ K * ∑ x ∈ (M.finite_ball r).toFinset,
          CriticalLRPConv.Wt ((M.d : ℝ) - M.α) 0 (M.S.ρ (toVec x)) := hstep1
    _ ≤ K * (B * (1 + r) ^ M.α) := mul_le_mul_of_nonneg_left hshell hK.le
    _ ≤ K * (B * (2 ^ M.α * r ^ M.α)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hB.le) hK.le
    _ = (K * B * 2 ^ M.α) * r ^ M.α := by ring

/-- The upper half of I.2.14 implies the whole spatial upper estimate of
I.2.13 when `α < 1`. -/
theorem spatialTwoPointAverage_of_i214_upper (M : SourceModelData)
    (hα1 : M.α < 1) {C : ℝ} (hC : 0 < C)
    (hb : ∀ z : M.V, z ≠ 0 → M.tau z ≤
      C * (M.S.ρ (toVec z)) ^ (-(M.d : ℝ) + M.α)) :
    M2I215.SpatialTwoPointAverage M := by
  have hd1 : (1 : ℝ) ≤ (M.d : ℝ) := by exact_mod_cast M.hd
  exact spatialTwoPointAverage_of_pointwiseUpper M (lt_of_lt_of_le hα1 hd1) hC hb

/-- I.2.13 in HD Case 3, including its logarithmic gain. -/
theorem spatialTwoPointAverage_of_caseThree (M : SourceModelData)
    (h : M.Case3HD) : M2I215.SpatialTwoPointAverage M := by
  obtain ⟨K, hK, hsum⟩ := M5.sum_tau_ball_le_of_case3 M h
  refine spatialTwoPointAverage_of_large_ball M 3 K (by norm_num) hK ?_
  intro r hr
  have hr2 : 2 ≤ r := by linarith
  have hlog : 1 ≤ Real.log r := by
    have hlog3 : 1 < Real.log 3 := by
      rw [show (1 : ℝ) = Real.log (Real.exp 1) by simp]
      exact Real.log_lt_log (Real.exp_pos 1) (by
        have := Real.exp_one_lt_d9
        linarith)
    have hmono : Real.log 3 ≤ Real.log r :=
      Real.log_le_log (by norm_num) (by linarith)
    exact hlog3.le.trans hmono
  have hinv : (Real.log r)⁻¹ ≤ 1 := by
    exact inv_le_one_of_one_le₀ hlog
  calc
    ∑ x ∈ (M.finite_ball (2 * r)).toFinset, M.tau x
        ≤ K * r ^ 2 * (Real.log r)⁻¹ := hsum r hr2
    _ ≤ K * r ^ 2 * 1 := by
      apply mul_le_mul_of_nonneg_left hinv
      positivity
    _ = K * r ^ M.α := by simp only [h.2.1, Real.rpow_two, mul_one]

/-- The four proved external regimes, kept disjunctive so no unresolved
spatial-average statement is inserted as a hypothesis. -/
theorem spatialTwoPointAverage_of_externalRegimes (M : SourceModelData)
    (hreg : ((M.d : ℝ) ≤ M.α) ∨
      (M.α < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ z : M.V, z ≠ 0 → M.tau z ≤
        C * (M.S.ρ (toVec z)) ^ (-(M.d : ℝ) + M.α)) ∨
      (6 < M.d ∧ 2 ≤ M.α ∧ ∃ C : ℝ, 0 < C ∧ ∀ x y : M.V, x ≠ y →
        M.twoPoint M.betaCrit x y ≤
          C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2)) ∨
      M.Case3HD) : M2I215.SpatialTwoPointAverage M := by
  rcases hreg with hd | hα | h2 | h3
  · exact M2I215.spatialTwoPointAverage_of_le_d M hd
  · obtain ⟨C, hC, hb⟩ := hα.2
    exact spatialTwoPointAverage_of_i214_upper M hα.1 hC hb
  · obtain ⟨C, hC, hb⟩ := h2.2.2
    exact I213Case2.spatialTwoPointAverage_of_caseTwo M h2.1 h2.2.1 C hC hb
  · exact spatialTwoPointAverage_of_caseThree M h3

end

end PercLib.CriticalLRP.I213I214

set_option linter.hashCommand false
#print axioms PercLib.CriticalLRP.I213I214.spatialTwoPointAverage_of_large_ball
#print axioms PercLib.CriticalLRP.I213I214.exists_tau_le_wt_of_pointwiseUpper
#print axioms PercLib.CriticalLRP.I213I214.spatialTwoPointAverage_of_pointwiseUpper
#print axioms PercLib.CriticalLRP.I213I214.spatialTwoPointAverage_of_i214_upper
#print axioms PercLib.CriticalLRP.I213I214.spatialTwoPointAverage_of_caseThree
#print axioms PercLib.CriticalLRP.I213I214.spatialTwoPointAverage_of_externalRegimes


namespace PercLib.CriticalLRP.I213I214

open PercLib.CriticalLRP Orchestration
open PercLib.Percolation.Bond

noncomputable section

/-- On a finite set, positive functions have a single positive multiplicative
comparison constant. This is the finite short-distance argument, not a
probabilistic two-point hypothesis. -/
theorem exists_pos_mul_le_of_finite {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) (hg : ∀ i ∈ s, 0 < g i) :
    ∃ c : ℝ, 0 < c ∧ ∀ i ∈ s, c * f i ≤ g i := by
  classical
  by_cases hs : s.Nonempty
  · let t : Finset ℝ := s.image (fun i => g i / f i)
    have ht : t.Nonempty := by
      dsimp [t]
      exact hs.image _
    let c : ℝ := t.min' ht
    have hcmem : c ∈ t := Finset.min'_mem t ht
    have hc : 0 < c := by
      obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hcmem
      rw [← heq]
      exact div_pos (hg i hi) (hf i hi)
    refine ⟨c, hc, fun i hi => ?_⟩
    have hici : c ≤ g i / f i := by
      apply Finset.min'_le t
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
    exact (le_div_iff₀ (hf i hi)).mp hici
  · refine ⟨1, zero_lt_one, fun i hi => ?_⟩
    exact False.elim (hs ⟨i, hi⟩)

/-- At positive critical intensity every off-diagonal two-point probability is
strictly positive: a single open edge is enough. -/
theorem twoPoint_pos_of_betaCrit (M : SourceModelData)
    (hβ : 0 < (M.betaCrit : ℝ)) {z : M.V} (hz : z ≠ 0) :
    0 < M.twoPoint M.betaCrit 0 z := by
  let q : Sym2 M.V → unitInterval :=
    bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit
  have hq : 0 < q s(0, z) := by
    have h := Uniqueness.SourceModelData.criticalProb_pos_of_ne M hβ (Ne.symm hz)
    exact_mod_cast h
  have hadj : (SimpleGraph.fromEdgeSet {e | 0 < q e}).Adj 0 z := by
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨hq, Ne.symm hz⟩
  have htau : 0 < tau q 0 z := tau_pos_of_reachable q hadj.reachable
  rw [M.twoPointFunction_toReal, KernelPower.twoPointFunction_eq_tau]
  exact ENNReal.toReal_pos htau.ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (tau_le_one _ _ _))

/-- The origin is the centre in the source norm. -/
theorem dist_zero_apply (M : SourceModelData) (z : M.V) :
    M.S.dist 0 z = M.S.ρ (toVec z) := by
  rw [SourceNormData.dist]
  have hvec : toVec ((0 : M.V) - z) = -(toVec z) := by
    funext i
    simp [toVec]
  rw [hvec, M.S.ρ_neg]

/-- Large-distance lower and upper estimates extend to every nonzero vertex.
The only short-distance inputs are finiteness of the lattice ball and strict
positivity at positive critical intensity. -/
theorem exists_twoPoint_comparison_of_large_anchored (M : SourceModelData)
    (hβ : 0 < (M.betaCrit : ℝ)) {R c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hlow : ∀ z : M.V, R ≤ M.S.dist 0 z →
      c * (M.S.dist 0 z) ^ (-(M.d : ℝ) + M.α) ≤ M.twoPoint M.betaCrit 0 z)
    (hupp : ∀ z : M.V, R ≤ M.S.dist 0 z →
      M.twoPoint M.betaCrit 0 z ≤
        C * (M.S.dist 0 z) ^ (-(M.d : ℝ) + M.α)) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ z : M.V, z ≠ 0 →
      a * (M.S.dist 0 z) ^ (-(M.d : ℝ) + M.α) ≤ M.twoPoint M.betaCrit 0 z ∧
      M.twoPoint M.betaCrit 0 z ≤
        A * (M.S.dist 0 z) ^ (-(M.d : ℝ) + M.α) := by
  classical
  let S : Finset M.V := (M.finite_ball R).toFinset.erase 0
  have hpowpos : ∀ z ∈ S,
      0 < (M.S.dist 0 z) ^ (-(M.d : ℝ) + M.α) := by
    intro z hz
    have hz0 : z ≠ 0 := Finset.ne_of_mem_erase hz
    exact Real.rpow_pos_of_pos (M.S.dist_pos (Ne.symm hz0)) _
  have hτpos : ∀ z ∈ S, 0 < M.twoPoint M.betaCrit 0 z := by
    intro z hz
    exact twoPoint_pos_of_betaCrit M hβ (Finset.ne_of_mem_erase hz)
  obtain ⟨a₀, ha₀, hlowS⟩ := exists_pos_mul_le_of_finite S
    (fun z => (M.S.dist 0 z) ^ (-(M.d : ℝ) + M.α))
    (fun z => M.twoPoint M.betaCrit 0 z) hpowpos hτpos
  obtain ⟨k, hk, huppS⟩ := exists_pos_mul_le_of_finite S
    (fun z => M.twoPoint M.betaCrit 0 z)
    (fun z => (M.S.dist 0 z) ^ (-(M.d : ℝ) + M.α)) hτpos hpowpos
  refine ⟨min c a₀, max C k⁻¹, lt_min hc ha₀,
    lt_of_lt_of_le hC (le_max_left _ _), fun z hz => ?_⟩
  have hdist : 0 < M.S.dist 0 z := M.S.dist_pos (Ne.symm hz)
  have hpow : 0 < (M.S.dist 0 z) ^ (-(M.d : ℝ) + M.α) :=
    Real.rpow_pos_of_pos hdist _
  by_cases hzfar : R ≤ M.S.dist 0 z
  · constructor
    · calc
        min c a₀ * (M.S.dist 0 z) ^ (-(M.d : ℝ) + M.α)
            ≤ c * (M.S.dist 0 z) ^ (-(M.d : ℝ) + M.α) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hpow.le
        _ ≤ M.twoPoint M.betaCrit 0 z := hlow z hzfar
    · calc
        M.twoPoint M.betaCrit 0 z
            ≤ C * (M.S.dist 0 z) ^ (-(M.d : ℝ) + M.α) := hupp z hzfar
        _ ≤ max C k⁻¹ * (M.S.dist 0 z) ^ (-(M.d : ℝ) + M.α) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hpow.le
  · have hzS : z ∈ S := by
      change z ∈ (M.finite_ball R).toFinset.erase 0
      rw [Finset.mem_erase]
      refine ⟨hz, ?_⟩
      rw [Set.Finite.mem_toFinset]
      change M.S.ρ (toVec z) ≤ R
      rw [← dist_zero_apply]
      exact le_of_not_ge hzfar
    constructor
    · calc
        min c a₀ * (M.S.dist 0 z) ^ (-(M.d : ℝ) + M.α)
            ≤ a₀ * (M.S.dist 0 z) ^ (-(M.d : ℝ) + M.α) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hpow.le
        _ ≤ M.twoPoint M.betaCrit 0 z := hlowS z hzS
    · have hu : M.twoPoint M.betaCrit 0 z ≤
          k⁻¹ * (M.S.dist 0 z) ^ (-(M.d : ℝ) + M.α) := by
        rw [inv_mul_eq_div, le_div_iff₀ hk]
        simpa only [mul_comm] using huppS z hzS
      exact hu.trans <| mul_le_mul_of_nonneg_right (le_max_right _ _) hpow.le

/-- Translation invariance turns the anchored comparison into the full
quantified I.2.14 conclusion for every `x ≠ y`. -/
theorem exists_twoPoint_comparison_of_large (M : SourceModelData)
    (hβ : 0 < (M.betaCrit : ℝ)) {R c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hlow : ∀ z : M.V, R ≤ M.S.dist 0 z →
      c * (M.S.dist 0 z) ^ (-(M.d : ℝ) + M.α) ≤ M.twoPoint M.betaCrit 0 z)
    (hupp : ∀ z : M.V, R ≤ M.S.dist 0 z →
      M.twoPoint M.betaCrit 0 z ≤
        C * (M.S.dist 0 z) ^ (-(M.d : ℝ) + M.α)) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ x y : M.V, x ≠ y →
      a * (M.S.dist x y) ^ (-(M.d : ℝ) + M.α) ≤ M.twoPoint M.betaCrit x y ∧
      M.twoPoint M.betaCrit x y ≤
        A * (M.S.dist x y) ^ (-(M.d : ℝ) + M.α) := by
  obtain ⟨a, A, ha, hA, h⟩ := exists_twoPoint_comparison_of_large_anchored
    M hβ hc hC hlow hupp
  refine ⟨a, A, ha, hA, fun x y hxy => ?_⟩
  have hzy : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have hdist : M.S.dist 0 (y - x) = M.S.dist x y := by
    rw [SourceNormData.dist, SourceNormData.dist]
    congr 2
    abel
  have hz := h (y - x) hzy
  rw [← M.tau_eq_twoPoint (y - x), M.tau_eq_twoPoint_sub, hdist] at hz
  exact hz

/-- Conditional I.2.14 from large-distance two-sided estimates, together with
its I.2.13 spatial consequence when `α < 1`. -/
theorem i214_and_i213_of_large (M : SourceModelData) (hα1 : M.α < 1)
    (hβ : 0 < (M.betaCrit : ℝ)) {R c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hlow : ∀ z : M.V, R ≤ M.S.dist 0 z →
      c * (M.S.dist 0 z) ^ (-(M.d : ℝ) + M.α) ≤ M.twoPoint M.betaCrit 0 z)
    (hupp : ∀ z : M.V, R ≤ M.S.dist 0 z →
      M.twoPoint M.betaCrit 0 z ≤
        C * (M.S.dist 0 z) ^ (-(M.d : ℝ) + M.α)) :
    (∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ x y : M.V, x ≠ y →
      a * (M.S.dist x y) ^ (-(M.d : ℝ) + M.α) ≤ M.twoPoint M.betaCrit x y ∧
      M.twoPoint M.betaCrit x y ≤
        A * (M.S.dist x y) ^ (-(M.d : ℝ) + M.α)) ∧
      M2I215.SpatialTwoPointAverage M := by
  obtain ⟨a, A, ha, hA, h⟩ := exists_twoPoint_comparison_of_large M hβ hc hC hlow hupp
  refine ⟨⟨a, A, ha, hA, h⟩, ?_⟩
  apply spatialTwoPointAverage_of_i214_upper M hα1 hA
  intro z hz
  have hu := (h 0 z (Ne.symm hz)).2
  rw [dist_zero_apply] at hu
  rw [M.tau_eq_twoPoint]
  exact hu

end

end PercLib.CriticalLRP.I213I214

set_option linter.hashCommand false
#print axioms PercLib.CriticalLRP.I213I214.exists_pos_mul_le_of_finite
#print axioms PercLib.CriticalLRP.I213I214.twoPoint_pos_of_betaCrit
#print axioms PercLib.CriticalLRP.I213I214.dist_zero_apply
#print axioms PercLib.CriticalLRP.I213I214.exists_twoPoint_comparison_of_large_anchored
#print axioms PercLib.CriticalLRP.I213I214.exists_twoPoint_comparison_of_large


namespace PercLib.CriticalLRP.I213I214

open PercLib.CriticalLRP Orchestration

noncomputable section

/-- The source lattice is unbounded in its normalized norm, with a nonzero
vertex beyond every prescribed radius. -/
theorem exists_nonzero_dist_ge (M : SourceModelData) (R : ℝ) :
    ∃ z : M.V, z ≠ 0 ∧ R ≤ M.S.dist 0 z := by
  let i₀ : Fin M.d := ⟨0, M.hd⟩
  let z₁ : M.V := fun i => if i = i₀ then 1 else 0
  have hz₁ : z₁ ≠ 0 := by
    intro h
    have hi := congrFun h i₀
    simp [z₁] at hi
  have hv : toVec z₁ ≠ 0 := by
    intro h
    apply hz₁
    funext i
    have hi := congrFun h i
    simpa [toVec] using hi
  have hρ : 0 < M.S.ρ (toVec z₁) := M.S.ρ_pos _ hv
  obtain ⟨n : ℕ, hn⟩ := exists_nat_ge (R / M.S.ρ (toVec z₁))
  let k : ℕ := n + 1
  have hkR : R ≤ (k : ℝ) * M.S.ρ (toVec z₁) := by
    calc
      R ≤ (n : ℝ) * M.S.ρ (toVec z₁) := (div_le_iff₀ hρ).mp hn
      _ ≤ (k : ℝ) * M.S.ρ (toVec z₁) := by
        apply mul_le_mul_of_nonneg_right _ hρ.le
        exact_mod_cast Nat.le_succ n
  refine ⟨k • z₁, ?_, ?_⟩
  · intro h
    have hi := congrFun h i₀
    have hki : (k : ℤ) = 0 := by simp [z₁] at hi
    have hk0 : k = 0 := by exact_mod_cast hki
    simp [k] at hk0
  · rw [dist_zero_apply]
    have hto : toVec (k • z₁) = (k : ℝ) • toVec z₁ := by
      funext i
      simp [toVec, smul_eq_mul]
    rw [hto, M.S.ρ_smul]
    have hk0 : 0 ≤ (k : ℝ) := by positivity
    simpa only [Nat.abs_cast, abs_of_nonneg hk0] using hkR

/-- A positive large-distance lower bound itself rules out `β_c = 0`. -/
theorem betaCrit_pos_of_large_lower (M : SourceModelData)
    {R c : ℝ} (hc : 0 < c)
    (hlow : ∀ z : M.V, R ≤ M.S.dist 0 z →
      c * (M.S.dist 0 z) ^ (-(M.d : ℝ) + M.α) ≤ M.twoPoint M.betaCrit 0 z) :
    0 < (M.betaCrit : ℝ) := by
  obtain ⟨z, hz, hzR⟩ := exists_nonzero_dist_ge M R
  exact M.betaCrit_pos_of_twoPoint_lower hc hz (hlow z hzR)

/-- **Conditional I.2.14, with I.2.13 and its matching spatial lower bound.**
Only the two one-sided large-distance estimates remain external. Their lower
half proves `β_c > 0`; the finite short-distance completion and translation
invariance are proved here. -/
theorem i214_and_i213_of_largeDistanceBounds (M : SourceModelData)
    (hα1 : M.α < 1) {R c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hLargeLower : ∀ z : M.V, R ≤ M.S.dist 0 z →
      c * (M.S.dist 0 z) ^ (-(M.d : ℝ) + M.α) ≤ M.twoPoint M.betaCrit 0 z)
    (hLargeUpper : ∀ z : M.V, R ≤ M.S.dist 0 z →
      M.twoPoint M.betaCrit 0 z ≤
        C * (M.S.dist 0 z) ^ (-(M.d : ℝ) + M.α)) :
    ((∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ x y : M.V, x ≠ y →
      a * (M.S.dist x y) ^ (-(M.d : ℝ) + M.α) ≤ M.twoPoint M.betaCrit x y ∧
      M.twoPoint M.betaCrit x y ≤
        A * (M.S.dist x y) ^ (-(M.d : ℝ) + M.α)) ∧
      M2I215.SpatialTwoPointAverage M) ∧
    ∃ a : ℝ, 0 < a ∧ ∀ r : ℝ, 1 ≤ r →
      a * r ^ M.α ≤ ∑ x ∈ (M.finite_ball r).toFinset, M.tau x := by
  have hβ : 0 < (M.betaCrit : ℝ) := betaCrit_pos_of_large_lower M hc hLargeLower
  obtain ⟨hpoint, hupper⟩ := i214_and_i213_of_large M hα1 hβ hc hC hLargeLower hLargeUpper
  refine ⟨⟨hpoint, hupper⟩, ?_⟩
  obtain ⟨a, _, ha, _, h⟩ := hpoint
  apply I214.exists_sum_tau_lower_of_i214_lower M ha hα1
  intro z hz
  exact (h 0 z (Ne.symm hz)).1

end

end PercLib.CriticalLRP.I213I214

set_option linter.hashCommand false
#print axioms PercLib.CriticalLRP.I213I214.i214_and_i213_of_large
#print axioms PercLib.CriticalLRP.I213I214.exists_nonzero_dist_ge
#print axioms PercLib.CriticalLRP.I213I214.betaCrit_pos_of_large_lower
#print axioms PercLib.CriticalLRP.I213I214.i214_and_i213_of_largeDistanceBounds
