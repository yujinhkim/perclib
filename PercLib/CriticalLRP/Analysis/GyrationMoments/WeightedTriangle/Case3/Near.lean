/-
Accepted and independently rebuilt from Ultramath `smx51hdph`, member `m7`.
Production review base `7cb7e74ecf271737aeb21510df6ae318d6428f53`;
reviewed scratch source `.ultramath/smx51hdph/m7/NearCase3.lean`.
Case 3 of Lemma I.5.12, arXiv:2508.18807v1, p. 65.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.Case3.Main
public import PercLib.CriticalLRP.Analysis.LatticeConvolution.WeightLp

/-!
# The dimension-six near-kernel estimate

Cauchy--Schwarz and the weighted lattice ball-shell theorem give a finite-R
bound.  The two logarithmic radii are retained separately; no infinite-window
or asymptotic assertion is made.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false

@[expose] public section

open scoped ENNReal BigOperators

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv

/-- Finite-window Case-3 near estimate.  Cauchy--Schwarz contributes one
factor `(1+‖z‖+R)(log(2+‖z‖+R))⁻¹` and one factor
`(1+R)(log(2+R))⁻²`. -/
theorem sum_case3NearProduct_le (z : Fin 6 → ℤ) {R : ℝ} (hR : 0 ≤ R)
    (F : Finset (Fin 6 → ℤ)) (hF : ∀ x ∈ F, 1 + ‖z - x‖ ≤ R) :
    (∑ x ∈ F, Wt 2 1 ‖x‖ * Wt 2 2 ‖z - x‖) ≤
      (1 + CriticalLRPConv.ballShellConst 6 2 2 *
        CriticalLRPConv.ballShellConst 6 2 4) *
        ((1 + (‖z‖ + R)) * (1 + R) * LamR (‖z‖ + R) ^ (-1 : ℝ) *
          LamR R ^ (-2 : ℝ)) := by
  classical
  let K₁ := CriticalLRPConv.ballShellConst 6 2 2
  let K₂ := CriticalLRPConv.ballShellConst 6 2 4
  let T := ‖z‖ + R
  let B := (1 + T) * (1 + R) * LamR T ^ (-1 : ℝ) * LamR R ^ (-2 : ℝ)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hK₁ : 0 ≤ K₁ := CriticalLRPConv.ballShellConst_nonneg
    (by norm_num) (by norm_num) (by norm_num)
  have hK₂ : 0 ≤ K₂ := CriticalLRPConv.ballShellConst_nonneg
    (by norm_num) (by norm_num) (by norm_num)
  have hB : 0 ≤ B := by
    dsimp [B]
    have hLT := LamR_nonneg hT
    have hLR := LamR_nonneg hR
    positivity
  have hsq (x : Fin 6 → ℤ) : (Wt 2 1 ‖x‖) ^ 2 = Wt 4 2 ‖x‖ := by
    rw [CriticalLRPConv.Wt_sq (norm_nonneg _)]
    norm_num
  have hsqR (u : Fin 6 → ℤ) : (Wt 2 2 ‖u‖) ^ 2 = Wt 4 4 ‖u‖ := by
    rw [CriticalLRPConv.Wt_sq (norm_nonneg _)]
    norm_num
  have hrad1 : ∀ x ∈ F, ‖x‖ ≤ T := by
    intro x hx
    have hnear := hF x hx
    have htri : ‖x‖ ≤ ‖z‖ + ‖z - x‖ := by
      simpa using norm_sub_le z (z - x)
    dsimp [T]
    linarith
  have h1raw := CriticalLRPConv.ball_shell_bound_latticeInt 6
    (a := 2) (c := 2) (S := T) (F := F)
    (by norm_num) (by norm_num) (by norm_num) hT hrad1
  have h1 : (∑ x ∈ F, (Wt 2 1 ‖x‖) ^ 2) ≤
      K₁ * ((1 + T) ^ (2 : ℝ) * LamR T ^ (-2 : ℝ)) := by
    simp_rw [hsq]
    simpa only [K₁, CriticalLRPConv.ballShellConst, Nat.cast_ofNat,
      show (6 : ℝ) - 2 = 4 by norm_num] using h1raw
  let G := F.image (fun x : Fin 6 → ℤ => z - x)
  have hinj : Set.InjOn (fun x : Fin 6 → ℤ => z - x) (F : Set (Fin 6 → ℤ)) := by
    intro x _ y _ hxy
    have h := congrArg (fun u : Fin 6 → ℤ => z - u) hxy
    simpa using h
  have hrad2 : ∀ u ∈ G, ‖u‖ ≤ R := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    have hnear := hF x hx
    linarith
  have h2raw := CriticalLRPConv.ball_shell_bound_latticeInt 6
    (a := 2) (c := 4) (S := R) (F := G)
    (by norm_num) (by norm_num) (by norm_num) hR hrad2
  have h2 : (∑ x ∈ F, (Wt 2 2 ‖z - x‖) ^ 2) ≤
      K₂ * ((1 + R) ^ (2 : ℝ) * LamR R ^ (-4 : ℝ)) := by
    rw [show (∑ x ∈ F, (Wt 2 2 ‖z - x‖) ^ 2) =
      ∑ u ∈ G, (Wt 2 2 ‖u‖) ^ 2 from
        (Finset.sum_image (f := fun u : Fin 6 → ℤ => (Wt 2 2 ‖u‖) ^ 2) hinj).symm]
    simp_rw [hsqR]
    simpa only [K₂, CriticalLRPConv.ballShellConst, Nat.cast_ofNat,
      show (6 : ℝ) - 2 = 4 by norm_num] using h2raw
  have hsq1nonneg : 0 ≤ ∑ x ∈ F, (Wt 2 1 ‖x‖) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq2nonneg : 0 ≤ ∑ x ∈ F, (Wt 2 2 ‖z - x‖) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq F
    (fun x : Fin 6 → ℤ => Wt 2 1 ‖x‖) (fun x : Fin 6 → ℤ => Wt 2 2 ‖z - x‖)
  have hL1 : (LamR T ^ (-1 : ℝ)) ^ ((2 : ℕ) : ℝ) = LamR T ^ (-2 : ℝ) := by
    rw [← Real.rpow_mul (LamR_nonneg hT)]
    norm_num
  have hL2 : (LamR R ^ (-2 : ℝ)) ^ ((2 : ℕ) : ℝ) = LamR R ^ (-4 : ℝ) := by
    rw [← Real.rpow_mul (LamR_nonneg hR)]
    norm_num
  have hsquare0 : (∑ x ∈ F, Wt 2 1 ‖x‖ * Wt 2 2 ‖z - x‖) ^ 2 ≤
      (K₁ * K₂) * B ^ 2 := by
    calc
      (∑ x ∈ F, Wt 2 1 ‖x‖ * Wt 2 2 ‖z - x‖) ^ 2 ≤
          (∑ x ∈ F, (Wt 2 1 ‖x‖) ^ 2) * ∑ x ∈ F, (Wt 2 2 ‖z - x‖) ^ 2 := hcs
      _ ≤ (K₁ * ((1 + T) ^ (2 : ℝ) * LamR T ^ (-2 : ℝ))) *
          (K₂ * ((1 + R) ^ (2 : ℝ) * LamR R ^ (-4 : ℝ))) :=
        mul_le_mul h1 h2 hsq2nonneg
          (mul_nonneg hK₁ (mul_nonneg (Real.rpow_nonneg (by linarith) _)
            (Real.rpow_nonneg (LamR_nonneg hT) _)))
      _ = (K₁ * K₂) * B ^ 2 := by
        dsimp [B]
        simp only [mul_pow, ← Real.rpow_natCast]
        rw [hL1, hL2]
        ring_nf
  have hsum : 0 ≤ ∑ x ∈ F, Wt 2 1 ‖x‖ * Wt 2 2 ‖z - x‖ :=
    Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Wt_nonneg (norm_nonneg _)) (Wt_nonneg (norm_nonneg _))
  have hsquare : (∑ x ∈ F, Wt 2 1 ‖x‖ * Wt 2 2 ‖z - x‖) ^ 2 ≤
      ((1 + K₁ * K₂) * B) ^ 2 := by
    calc
      _ ≤ (K₁ * K₂) * B ^ 2 := hsquare0
      _ ≤ ((1 + K₁ * K₂) * B) ^ 2 := by
        nlinarith [sq_nonneg B, sq_nonneg (K₁ * K₂)]
  have hmain := (sq_le_sq₀ hsum (mul_nonneg (by positivity) hB)).mp hsquare
  simpa only [K₁, K₂, B, T] using hmain

/-- Exact indicator-sum form of the finite Case-3 estimate. -/
theorem case3NearProduct_indicator_le (z : Fin 6 → ℤ) {R : ℝ} (hR : 0 ≤ R) :
    (∑' x : Fin 6 → ℤ, if 1 + ‖z - x‖ ≤ R then ENNReal.ofReal
      (Wt 2 1 ‖x‖ * Wt 2 2 ‖z - x‖) else 0) ≤ ENNReal.ofReal
        ((1 + CriticalLRPConv.ballShellConst 6 2 2 *
          CriticalLRPConv.ballShellConst 6 2 4) *
          ((1 + (‖z‖ + R)) * (1 + R) * LamR (‖z‖ + R) ^ (-1 : ℝ) *
            LamR R ^ (-2 : ℝ))) := by
  classical
  let N : ℕ := ⌊R⌋₊ + 1
  let B : Finset (Fin 6 → ℤ) :=
    (Finset.Icc (fun _ => -(N : ℤ)) (fun _ => (N : ℤ))).filter
      (fun u => 1 + ‖u‖ ≤ R)
  let F : Finset (Fin 6 → ℤ) := B.image (fun u : Fin 6 → ℤ => z - u)
  have hF : ∀ x ∈ F, 1 + ‖z - x‖ ≤ R := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    have huB := (Finset.mem_filter.mp hu).2
    simpa using huB
  have hmem_of_near : ∀ x : Fin 6 → ℤ, 1 + ‖z - x‖ ≤ R → x ∈ F := by
    intro x hx
    have hRN : R ≤ (N : ℝ) := by
      simpa [N] using (Nat.lt_floor_add_one R).le
    have hnorm : ‖z - x‖ ≤ (N : ℝ) := by linarith
    have huIcc : z - x ∈ Finset.Icc (fun _ => -(N : ℤ)) (fun _ => (N : ℤ)) :=
      (PercLib.Models.LongRange.mem_Icc_iff_norm_le (z - x) N).2 hnorm
    have huB : z - x ∈ B := Finset.mem_filter.2 ⟨huIcc, hx⟩
    apply Finset.mem_image.2
    exact ⟨z - x, huB, by simp⟩
  have hreal := sum_case3NearProduct_le z hR F hF
  calc
    (∑' x : Fin 6 → ℤ, if 1 + ‖z - x‖ ≤ R then ENNReal.ofReal
        (Wt 2 1 ‖x‖ * Wt 2 2 ‖z - x‖) else 0) =
      ∑' x : Fin 6 → ℤ, if x ∈ F then ENNReal.ofReal
        (Wt 2 1 ‖x‖ * Wt 2 2 ‖z - x‖) else 0 := by
      apply tsum_congr
      intro x
      by_cases hxF : x ∈ F
      · have hnear := hF x hxF
        norm_num [hxF, hnear]
      · have hnot : ¬ 1 + ‖z - x‖ ≤ R := by
          intro hnear
          exact hxF (hmem_of_near x hnear)
        norm_num [hxF, hnot]
    _ = ∑ x ∈ F, (if x ∈ F then ENNReal.ofReal
        (Wt 2 1 ‖x‖ * Wt 2 2 ‖z - x‖) else 0) := by
      exact tsum_eq_sum
        (f := fun x : Fin 6 → ℤ => if x ∈ F then ENNReal.ofReal
          (Wt 2 1 ‖x‖ * Wt 2 2 ‖z - x‖) else 0)
        (s := F) (fun x hx => by simp only [hx, ite_false])
    _ = ∑ x ∈ F, ENNReal.ofReal (Wt 2 1 ‖x‖ * Wt 2 2 ‖z - x‖) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp only [hx, ite_true]
    _ = ENNReal.ofReal (∑ x ∈ F, Wt 2 1 ‖x‖ * Wt 2 2 ‖z - x‖) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro x _
      exact mul_nonneg (Wt_nonneg (norm_nonneg _)) (Wt_nonneg (norm_nonneg _))
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

/-- General-model adapter: the vertex type is definitionally `Fin M.d → ℤ`. -/
theorem case3Near_le_ofReal (M : SourceModelData) (hd6 : M.d = 6)
    (z : M.V) {R : ℝ} (hR : 0 ≤ R) :
    case3Near M z R ≤ ENNReal.ofReal
      ((1 + CriticalLRPConv.ballShellConst 6 2 2 *
        CriticalLRPConv.ballShellConst 6 2 4) *
        ((1 + (‖z‖ + R)) * (1 + R) * LamR (‖z‖ + R) ^ (-1 : ℝ) *
          LamR R ^ (-2 : ℝ))) := by
  rcases M with ⟨d, hd1, α, hα, S, K, hK, hKa, hKd, hKi, he⟩
  dsimp only at hd6 z ⊢
  subst d
  rw [case3Near]
  exact case3NearProduct_indicator_le z hR

/-- Source-radius near/far estimate with the actual finite near sum evaluated.
The exact far coefficient and cutoff first moment are unchanged. -/
theorem weightedTriangleX_le_case3_near_eval_add_far_sourceBall
    (M : SourceModelData) (hd6 : M.d = 6) {C : ℝ} (hC : 0 ≤ C)
    (hHD : ∀ z : M.V, 2 ≤ ‖z‖ →
      twoPointFunction M.kernel M.kernel_nonneg M.betaCrit 0 z ≤
        ENNReal.ofReal (C * ‖z‖ ^ (-(6 : ℝ) + 2) * (Real.log ‖z‖)⁻¹))
    (r R : ℝ) (z : M.V) (hr : 2 ≤ r) (hR : 2 * r ≤ R) (hz : z ∈ M.ball r) :
    weightedTriangleX M r z ≤
      ENNReal.ofReal (case3NearConst M C) * ENNReal.ofReal
        ((1 + CriticalLRPConv.ballShellConst 6 2 2 *
          CriticalLRPConv.ballShellConst 6 2 4) *
          ((1 + (‖z‖ + R)) * (1 + R) * LamR (‖z‖ + R) ^ (-1 : ℝ) *
            LamR R ^ (-2 : ℝ))) +
        ENNReal.ofReal (case3FarConst M C (1 / (2 * srcLowerUnit M.S)) R) *
          M.cutMoment 1 r := by
  refine (weightedTriangleX_le_case3Near_add_far_sourceBall M hd6 hC hHD
    r R z hr hR hz).trans ?_
  exact add_le_add
    (mul_le_mul le_rfl (case3Near_le_ofReal M hd6 z (by linarith)) bot_le bot_le) le_rfl

/-- The evaluated near/far estimate from the paper's original source-norm
HD(3) premise. -/
theorem weightedTriangleX_le_case3_near_eval_add_far_sourceBall_of_HD3
    (M : SourceModelData) (hd6 : M.d = 6) {C : ℝ} (hC : 0 < C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (Real.log (M.S.ρ (toVec (x - y))))⁻¹ *
        (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (r R : ℝ) (z : M.V) (hr : 2 ≤ r) (hR : 2 * r ≤ R) (hz : z ∈ M.ball r) :
    weightedTriangleX M r z ≤
      ENNReal.ofReal (case3NearConst M (case3SrcConst M.d C M.S)) * ENNReal.ofReal
        ((1 + CriticalLRPConv.ballShellConst 6 2 2 *
          CriticalLRPConv.ballShellConst 6 2 4) *
          ((1 + (‖z‖ + R)) * (1 + R) * LamR (‖z‖ + R) ^ (-1 : ℝ) *
            LamR R ^ (-2 : ℝ))) +
        ENNReal.ofReal (case3FarConst M (case3SrcConst M.d C M.S)
          (1 / (2 * srcLowerUnit M.S)) R) * M.cutMoment 1 r := by
  refine (weightedTriangleX_le_case3Near_add_far_sourceBall_of_HD3 M hd6 hC hHD
    r R z hr hR hz).trans ?_
  exact add_le_add
    (mul_le_mul le_rfl (case3Near_le_ofReal M hd6 z (by linarith)) bot_le bot_le) le_rfl

/-- Relative-scale form `‖z‖ ≤ q R`: the exact near sum is bounded by an
explicit constant times `R² (log (2+R))⁻³`. -/
theorem case3NearProduct_indicator_le_of_norm_le (z : Fin 6 → ℤ)
    {q R : ℝ} (hq : 0 ≤ q) (hR : 1 ≤ R) (hz : ‖z‖ ≤ q * R) :
    (∑' x : Fin 6 → ℤ, if 1 + ‖z - x‖ ≤ R then ENNReal.ofReal
      (Wt 2 1 ‖x‖ * Wt 2 2 ‖z - x‖) else 0) ≤ ENNReal.ofReal
        (2 * (1 + CriticalLRPConv.ballShellConst 6 2 2 *
          CriticalLRPConv.ballShellConst 6 2 4) * (q + 2) * R ^ 2 *
            LamR R ^ (-3 : ℝ)) := by
  let K := 1 + CriticalLRPConv.ballShellConst 6 2 2 *
    CriticalLRPConv.ballShellConst 6 2 4
  let T := ‖z‖ + R
  let B := (1 + T) * (1 + R) * LamR T ^ (-1 : ℝ) * LamR R ^ (-2 : ℝ)
  have hR0 : 0 ≤ R := by linarith
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hRT : R ≤ T := by dsimp [T]; linarith [norm_nonneg z]
  have hK : 0 ≤ K := by
    dsimp [K]
    have h1 := CriticalLRPConv.ballShellConst_nonneg
      (d := 6) (a := 2) (c := 2) (by norm_num) (by norm_num) (by norm_num)
    have h2 := CriticalLRPConv.ballShellConst_nonneg
      (d := 6) (a := 2) (c := 4) (by norm_num) (by norm_num) (by norm_num)
    positivity
  have hlog : LamR T ^ (-1 : ℝ) ≤ LamR R ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (LamR_pos hR0) (LamR_mono hR0 hRT) (by norm_num)
  have hpoly : (1 + T) * (1 + R) ≤ 2 * (q + 2) * R ^ 2 := by
    have hTupper : T ≤ (q + 1) * R := by
      dsimp [T]
      linarith
    have h1 : 1 + T ≤ (q + 2) * R := by nlinarith
    have h2 : 1 + R ≤ 2 * R := by linarith
    have hprod := mul_le_mul h1 h2 (by positivity)
      (mul_nonneg (by linarith) hR0)
    calc
      (1 + T) * (1 + R) ≤ ((q + 2) * R) * (2 * R) := hprod
      _ = 2 * (q + 2) * R ^ 2 := by ring
  have hB : B ≤ 2 * (q + 2) * R ^ 2 * LamR R ^ (-3 : ℝ) := by
    have hlogR : 0 ≤ LamR R := LamR_nonneg hR0
    have hstep :
        ((1 + T) * (1 + R)) * LamR T ^ (-1 : ℝ) ≤
          (2 * (q + 2) * R ^ 2) * LamR R ^ (-1 : ℝ) := by
      exact mul_le_mul hpoly hlog (Real.rpow_nonneg (LamR_nonneg hT0) _)
        (by positivity)
    calc
      B = ((1 + T) * (1 + R)) * LamR T ^ (-1 : ℝ) * LamR R ^ (-2 : ℝ) := by
        rfl
      _ ≤ (2 * (q + 2) * R ^ 2) * LamR R ^ (-1 : ℝ) * LamR R ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_right hstep (Real.rpow_nonneg hlogR _)
      _ = 2 * (q + 2) * R ^ 2 * LamR R ^ (-3 : ℝ) := by
        have hlogs : LamR R ^ (-1 : ℝ) * LamR R ^ (-2 : ℝ) =
            LamR R ^ (-3 : ℝ) := by
          rw [← Real.rpow_add (LamR_pos hR0)]
          norm_num
        calc
          _ = (2 * (q + 2) * R ^ 2) *
              (LamR R ^ (-1 : ℝ) * LamR R ^ (-2 : ℝ)) := by ring
          _ = _ := by rw [hlogs]
  refine (case3NearProduct_indicator_le z hR0).trans
    (ENNReal.ofReal_le_ofReal ?_)
  calc
    K * B ≤ K * (2 * (q + 2) * R ^ 2 * LamR R ^ (-3 : ℝ)) :=
      mul_le_mul_of_nonneg_left hB hK
    _ = 2 * (1 + CriticalLRPConv.ballShellConst 6 2 2 *
        CriticalLRPConv.ballShellConst 6 2 4) * (q + 2) * R ^ 2 *
          LamR R ^ (-3 : ℝ) := by dsimp [K]; ring

/-- General-model relative-scale Case-3 near estimate. -/
theorem case3Near_le_ofReal_of_norm_le (M : SourceModelData) (hd6 : M.d = 6)
    (z : M.V) {q R : ℝ} (hq : 0 ≤ q) (hR : 1 ≤ R) (hz : ‖z‖ ≤ q * R) :
    case3Near M z R ≤ ENNReal.ofReal
      (2 * (1 + CriticalLRPConv.ballShellConst 6 2 2 *
        CriticalLRPConv.ballShellConst 6 2 4) * (q + 2) * R ^ 2 *
          LamR R ^ (-3 : ℝ)) := by
  rcases M with ⟨d, hd1, α, hα, S, K, hK, hKa, hKd, hKi, he⟩
  dsimp only at hd6 z ⊢
  subst d
  rw [case3Near]
  exact case3NearProduct_indicator_le_of_norm_le z hq hR hz

/-- Near estimate at the actual source-ball scale. -/
theorem case3Near_le_ofReal_sourceBall (M : SourceModelData) (hd6 : M.d = 6)
    {r R : ℝ} (hr : 2 ≤ r) (hR : 2 * r ≤ R) (z : M.V) (hz : z ∈ M.ball r) :
    case3Near M z R ≤ ENNReal.ofReal
      (2 * (1 + CriticalLRPConv.ballShellConst 6 2 2 *
        CriticalLRPConv.ballShellConst 6 2 4) *
          (1 / (2 * srcLowerUnit M.S) + 2) * R ^ 2 * LamR R ^ (-3 : ℝ)) := by
  have hc : 0 < srcLowerUnit M.S := srcLowerUnit_pos M.S M.hd
  have hR1 : 1 ≤ R := by linarith
  have hzS : M.S.ρ (toVec z) ≤ r := hz
  have hlow := srcLowerUnit_mul_linfNorm_le M.S M.hd z
  rw [← coe_norm_eq_linfNorm] at hlow
  have hn : srcLowerUnit M.S * ‖z‖ ≤ r := hlow.trans hzS
  have hznorm : ‖z‖ ≤ (1 / (2 * srcLowerUnit M.S)) * R := by
    have hdiv : ‖z‖ ≤ R / (2 * srcLowerUnit M.S) := by
      apply (le_div_iff₀ (show 0 < 2 * srcLowerUnit M.S by positivity)).2
      nlinarith
    calc
      ‖z‖ ≤ R / (2 * srcLowerUnit M.S) := hdiv
      _ = (1 / (2 * srcLowerUnit M.S)) * R := by field_simp
  exact case3Near_le_ofReal_of_norm_le M hd6 z
    (q := 1 / (2 * srcLowerUnit M.S)) (by positivity) hR1 hznorm

/-- Source-radius weighted-triangle estimate with the explicit
`R²(log(2+R))⁻³` near bound, the logarithmic far coefficient and the exact
cutoff first moment. -/
theorem weightedTriangleX_le_case3_near_scale_add_far_sourceBall_of_HD3
    (M : SourceModelData) (hd6 : M.d = 6) {C : ℝ} (hC : 0 < C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (Real.log (M.S.ρ (toVec (x - y))))⁻¹ *
        (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (r R : ℝ) (z : M.V) (hr : 2 ≤ r) (hR : 2 * r ≤ R) (hz : z ∈ M.ball r) :
    weightedTriangleX M r z ≤
      ENNReal.ofReal (case3NearConst M (case3SrcConst M.d C M.S)) * ENNReal.ofReal
        (2 * (1 + CriticalLRPConv.ballShellConst 6 2 2 *
          CriticalLRPConv.ballShellConst 6 2 4) *
            (1 / (2 * srcLowerUnit M.S) + 2) * R ^ 2 * LamR R ^ (-3 : ℝ)) +
        ENNReal.ofReal (case3FarConst M (case3SrcConst M.d C M.S)
          (1 / (2 * srcLowerUnit M.S)) R) * M.cutMoment 1 r := by
  refine (weightedTriangleX_le_case3Near_add_far_sourceBall_of_HD3 M hd6 hC hHD
    r R z hr hR hz).trans ?_
  exact add_le_add
    (mul_le_mul le_rfl (case3Near_le_ofReal_sourceBall M hd6 hr hR z hz)
      bot_le bot_le) le_rfl

end PercLib.CriticalLRP.Orchestration.I512

#print axioms PercLib.CriticalLRP.Orchestration.I512.sum_case3NearProduct_le

#print axioms PercLib.CriticalLRP.Orchestration.I512.case3NearProduct_indicator_le
#print axioms PercLib.CriticalLRP.Orchestration.I512.case3Near_le_ofReal
#print axioms PercLib.CriticalLRP.Orchestration.I512.weightedTriangleX_le_case3_near_eval_add_far_sourceBall
#print axioms PercLib.CriticalLRP.Orchestration.I512.weightedTriangleX_le_case3_near_eval_add_far_sourceBall_of_HD3

#print axioms PercLib.CriticalLRP.Orchestration.I512.case3NearProduct_indicator_le_of_norm_le
#print axioms PercLib.CriticalLRP.Orchestration.I512.case3Near_le_ofReal_of_norm_le
#print axioms PercLib.CriticalLRP.Orchestration.I512.case3Near_le_ofReal_sourceBall
#print axioms PercLib.CriticalLRP.Orchestration.I512.weightedTriangleX_le_case3_near_scale_add_far_sourceBall_of_HD3
