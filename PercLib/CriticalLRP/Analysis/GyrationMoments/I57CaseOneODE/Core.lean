module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57CaseOneODE.Main

/-!
# Pointwise normalized derivative assembly for Case 1 of I.5.7
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section

noncomputable section

open MeasureTheory Measure Finset Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I57CaseOneODE

open PercLib.CriticalLRP Orchestration
open I513.CoefficientAssembly
open PercLib.CriticalLRP.I58FluxTransport I58Covariance

namespace SourceModelData

variable (M : SourceModelData)

set_option maxHeartbeats 1000000 in
-- The source-model algebra has many dependent integrals and local normalizations.
/-- At a positive radius, the completed I.5.8 bracket estimate and the explicit
ball/Riemann bounds imply the normalized Case-1 second-moment ODE estimate. -/
theorem normalized_derivative_error_bound_aux
    (hβ : 0 < (M.betaCrit : ℝ)) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    {u : Fin M.d → ℝ} (hu : u ≠ 0)
    (h1 : M.cutMoment 1 r ≠ ⊤)
    (hκ : 0 < (M.betaCrit : ℝ) * |deriv M.K r|)
    (hder : HasDerivAt (fun s => (M2.displacementMoment M 1 s u).toReal)
      ((M.betaCrit : ℝ) * |deriv M.K r| * fourTermBracket M u r) r)
    (hrem : |deriv (fun s => (M2.displacementMoment M 1 s u).toReal) r /
        ((M.betaCrit : ℝ) * |deriv M.K r|) - rawLeading M u r| ≤
      3 * (C * r ^ 2) * (E1Sign.connMass M r).toReal +
        6 * (∫⁻ ω, clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) (M.ball r) *
          spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
          ∂(M.cutLaw r)).toReal)
    (hQlow : 1 / 2 < (∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2) /
      (r ^ (M.d + 2) * M2.DirectionalCovariance.sourceBallMoment M.S u))
    (hQhigh : (∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2) /
      (r ^ (M.d + 2) * M2.DirectionalCovariance.sourceBallMoment M.S u) < 2)
    (hball : r ^ M.d / ((M.ball r).ncard : ℝ) ≤ (2 : ℝ) ^ M.d)
    (he1 : |firstCoefficientError M r| < 1)
    (he2 : |secondCoefficientError M u r| < 1) :
    |deriv (fun s => (M2.displacementMoment M 1 s u).toReal) r - sourceLeading M u r| ≤
      i57CaseOneODEError M C u r * sourceLeading M u r := by
  let F : ℝ := (M2.displacementMoment M 1 r u).toReal
  let χ : ℝ := (M.cutMoment 1 r).toReal
  let I : ℝ := M2.DirectionalCovariance.sourceBallMoment M.S u
  let Q : ℝ := ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2
  let H : ℝ := (E1Sign.connMass M r).toReal
  let G : ℝ := (∫⁻ ω, clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) (M.ball r) *
    spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω ∂(M.cutLaw r)).toReal
  let κ : ℝ := (M.betaCrit : ℝ) * |deriv M.K r|
  let A : ℝ := (2 * M.α / r) * F
  let B : ℝ := (M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) * I
  let D : ℝ := κ * χ ^ 2 * Q
  let e1 : ℝ := firstCoefficientError M r
  let e2 : ℝ := secondCoefficientError M u r
  let s1 : ℝ := r ^ M.d / (2 * ((M.ball r).ncard : ℝ))
  let s2 : ℝ := r ^ (M.d + 2) / Q
  let w1 : ℝ := s1 * (1 + e1)
  let w2 : ℝ := s2 * (1 + e2)
  let R1 : ℝ := M.i57FirstVolumeWindowError r
  let R2 : ℝ := I57Case1Mixed.Orchestration.SourceModelData.mixedSpatialRatio M u r
  have hχ : 0 < χ := by
    dsimp [χ]
    exact lt_of_lt_of_le one_pos (M.one_le_cutMoment_one_toReal r h1)
  have hI : 0 < I := by
    dsimp [I]
    exact M2.DirectionalCovariance.sourceBallMoment_pos M.S (by have hd := M.hd; omega) hu
  have hQpos : 0 < Q := by
    have hden : 0 < r ^ (M.d + 2) * I := mul_pos (pow_pos hr _) hI
    have hrat : 0 < Q / (r ^ (M.d + 2) * I) := by
      change 1 / 2 < Q / (r ^ (M.d + 2) * I) at hQlow
      linarith
    exact (div_pos_iff_of_pos_right hden).mp hrat
  have hF : 0 ≤ F := by exact ENNReal.toReal_nonneg
  have hH : 0 ≤ H := by exact ENNReal.toReal_nonneg
  have hG : 0 ≤ G := by exact ENNReal.toReal_nonneg
  have hQ : 0 ≤ Q := by exact hQpos.le
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) M.hα.le) hr.le) hF
  have hB : 0 < B := by
    dsimp [B]
    exact mul_pos (mul_pos (div_pos (sq_pos_of_pos M.hα) hβ)
      (Real.rpow_pos_of_pos hr _)) hI
  have hL : 0 < A + B := add_pos_of_nonneg_of_pos hA hB
  have hball0 : 0 < ((M.ball r).ncard : ℝ) := by
    exact_mod_cast M.ball_ncard_pos r hr.le
  have hdenMix : 0 < r ^ M.d * χ * max F (r ^ 2 * χ) := by
    have hs : 0 < r ^ 2 * χ := mul_pos (pow_pos hr _) hχ
    exact mul_pos (mul_pos (pow_pos hr _) hχ) (lt_of_lt_of_le hs (le_max_right _ _))
  have hR1 : 0 ≤ R1 := by
    dsimp [R1, SourceModelData.i57FirstVolumeWindowError]
    exact div_nonneg (mul_nonneg (sq_nonneg r) ENNReal.toReal_nonneg)
      (mul_nonneg (Real.rpow_pos_of_pos hr _).le (sq_nonneg χ))
  have hR2 : 0 ≤ R2 := by
    exact I57Case1Mixed.Orchestration.SourceModelData.mixedSpatialRatio_nonneg_of_pos M u hr
  have hfac1 := I513.CoefficientAssembly.SourceModelData.first_rawCoefficient_factorization M hr hβ
  have hfac2 := I513.CoefficientAssembly.SourceModelData.second_rawCoefficient_factorization M hr hβ hu
  change κ * (2 * ((M.ball r).ncard : ℝ) * χ) = (2 * M.α / r) * (1 + e1) at hfac1
  have hfac2' : κ * χ ^ 2 * Q = B * (1 + e2) := by
    dsimp [B, e2, κ, χ, Q, I]
    simpa only [mul_assoc] using hfac2
  have hcoefeq : κ * rawLeading M u r - sourceLeading M u r = A * e1 + B * e2 := by
    dsimp [A, B]
    simp only [rawLeading, sourceLeading]
    change κ * (2 * ((M.ball r).ncard : ℝ) * χ * F + χ ^ 2 * Q) -
      ((2 * M.α / r) * F + B) = (2 * M.α / r) * F * e1 + B * e2
    linear_combination F * hfac1 + hfac2'
  have hcoef : |κ * rawLeading M u r - sourceLeading M u r| ≤ A * |e1| + B * |e2| := by
    rw [hcoefeq]
    calc
      |A * e1 + B * e2| ≤ |A * e1| + |B * e2| := abs_add_le _ _
      _ = A * |e1| + B * |e2| := by
        have hleft : |A * e1| = A * |e1| := by
          calc
            |A * e1| = |A| * |e1| := abs_mul _ _
            _ = A * |e1| := by rw [abs_of_nonneg hA]
        have hright : |B * e2| = B * |e2| := by
          calc
            |B * e2| = |B| * |e2| := abs_mul _ _
            _ = B * |e2| := by rw [abs_of_nonneg hB.le]
        rw [hleft, hright]
  have hKnontrivial : deriv M.K r ≠ 0 := by
    intro hkzero
    apply hκ.ne'
    simp [hkzero]
  have habsrem : |deriv (fun s => (M2.displacementMoment M 1 s u).toReal) r -
      κ * rawLeading M u r| = κ * |deriv (fun s => (M2.displacementMoment M 1 s u).toReal) r /
        ((M.betaCrit : ℝ) * |deriv M.K r|) - rawLeading M u r| := by
    calc
      |deriv (fun s => (M2.displacementMoment M 1 s u).toReal) r - κ * rawLeading M u r| =
          |κ * (deriv (fun s => (M2.displacementMoment M 1 s u).toReal) r /
            ((M.betaCrit : ℝ) * |deriv M.K r|) - rawLeading M u r)| := by
        congr 1
        field_simp [hβ.ne', hKnontrivial]
        ring
      _ = κ * |deriv (fun s => (M2.displacementMoment M 1 s u).toReal) r /
            ((M.betaCrit : ℝ) * |deriv M.K r|) - rawLeading M u r| := by
        rw [abs_mul, abs_of_pos hκ]
  have hmain : |deriv (fun s => (M2.displacementMoment M 1 s u).toReal) r - sourceLeading M u r| ≤
      κ * (3 * (C * r ^ 2) * H + 6 * G) + A * |e1| + B * |e2| := by
    calc
      |deriv (fun s => (M2.displacementMoment M 1 s u).toReal) r - sourceLeading M u r| =
          |(deriv (fun s => (M2.displacementMoment M 1 s u).toReal) r -
            κ * rawLeading M u r) +
            (κ * rawLeading M u r - sourceLeading M u r)| := by congr 1; ring
      _ ≤ |deriv (fun s => (M2.displacementMoment M 1 s u).toReal) r -
            κ * rawLeading M u r| + |κ * rawLeading M u r - sourceLeading M u r| :=
        abs_add_le _ _
      _ ≤ κ * (3 * (C * r ^ 2) * H + 6 * G) + (A * |e1| + B * |e2|) := by
        rw [habsrem]
        exact add_le_add (mul_le_mul_of_nonneg_left hrem hκ.le) hcoef
      _ = κ * (3 * (C * r ^ 2) * H + 6 * G) + A * |e1| + B * |e2| := by ring
  have hs1 : 0 ≤ s1 := by
    dsimp [s1]
    positivity
  have hs2 : 0 ≤ s2 := by
    dsimp [s2]
    positivity
  have he1fac : 0 ≤ 1 + e1 := by
    have hlo : -1 < e1 := by linarith [neg_abs_le e1, he1]
    linarith
  have he2fac : 0 ≤ 1 + e2 := by
    have hlo : -1 < e2 := by linarith [neg_abs_le e2, he2]
    linarith
  have he1up : 1 + e1 ≤ 2 := by
    have hup : e1 < 1 := by linarith [le_abs_self e1, he1]
    linarith
  have he2up : 1 + e2 ≤ 2 := by
    have hup : e2 < 1 := by linarith [le_abs_self e2, he2]
    linarith
  have hw1 : 0 ≤ w1 := mul_nonneg hs1 he1fac
  have hw2 : 0 ≤ w2 := mul_nonneg hs2 he2fac
  have hs1up : s1 ≤ (2 : ℝ) ^ M.d := by
    dsimp [s1]
    apply (div_le_iff₀ (mul_pos (by norm_num) hball0)).2
    have hb := (div_le_iff₀ hball0).1 hball
    calc
      r ^ M.d ≤ (2 : ℝ) ^ M.d * ((M.ball r).ncard : ℝ) := hb
      _ ≤ (2 : ℝ) ^ M.d * (2 * ((M.ball r).ncard : ℝ)) := by
        have hp : 0 ≤ (2 : ℝ) ^ M.d := by positivity
        nlinarith
  have hw1up : w1 ≤ (2 : ℝ) ^ (M.d + 1) := by
    calc
      w1 ≤ (2 : ℝ) ^ M.d * 2 := mul_le_mul hs1up he1up he1fac (by positivity)
      _ = (2 : ℝ) ^ (M.d + 1) := by rw [pow_succ]
  have hs2up : s2 ≤ 2 / I := by
    apply (div_le_iff₀ hQpos).2
    have hden : 0 < r ^ (M.d + 2) * I := mul_pos (pow_pos hr _) hI
    have hlow : (1 / 2) * (r ^ (M.d + 2) * I) < Q := by
      exact (lt_div_iff₀ hden).1 hQlow
    have hgoal : r ^ (M.d + 2) * I ≤ 2 * Q := by
      nlinarith
    field_simp [hI.ne']
    nlinarith
  have hw2up : w2 ≤ 4 / I := by
    calc
      w2 ≤ (2 / I) * 2 := mul_le_mul hs2up he2up he2fac (by positivity)
      _ = 4 / I := by ring
  have hD2 : B * w2 = D * s2 := by
    calc
      B * w2 = B * (s2 * (1 + e2)) := rfl
      _ = (B * (1 + e2)) * s2 := by ring
      _ = (κ * χ ^ 2 * Q) * s2 := by rw [← hfac2']
      _ = D * s2 := rfl
  have hs2id : D * s2 = κ * (r ^ (M.d + 2) * χ ^ 2) := by
    dsimp [D, s2]
    field_simp [hQpos.ne']
  have hvolid : κ * (C * r ^ 2 * H) = C * R1 * B * w2 := by
    have hpow : r ^ ((M.d : ℝ) + 2) = r ^ (M.d + 2) := by
      rw [show ((M.d : ℝ) + 2) = ((M.d + 2 : ℕ) : ℝ) by norm_num]
      exact Real.rpow_natCast r (M.d + 2)
    have hRid : R1 * (r ^ (M.d + 2) * χ ^ 2) = r ^ 2 * H := by
      dsimp [R1, SourceModelData.i57FirstVolumeWindowError, χ, H]
      rw [hpow]
      field_simp [hχ.ne', pow_ne_zero _ hr.ne']
      exact mul_div_cancel_right₀ _ hχ.ne'
    have hid : κ * (C * r ^ 2 * H) = C * R1 * D * s2 := by
      calc
        κ * (C * r ^ 2 * H) = κ * C * (R1 * (r ^ (M.d + 2) * χ ^ 2)) := by rw [hRid]; ring
        _ = C * R1 * (D * s2) := by rw [hs2id]; ring
        _ = C * R1 * D * s2 := by ring
    calc
      κ * (C * r ^ 2 * H) = C * R1 * D * s2 := hid
      _ = C * R1 * (D * s2) := by ring
      _ = C * R1 * (B * w2) := by rw [hD2]
      _ = C * R1 * B * w2 := by ring
  have hw1id : κ * (r ^ M.d * χ * F) = A * w1 := by
    calc
      κ * (r ^ M.d * χ * F) = (r ^ M.d / (2 * ((M.ball r).ncard : ℝ))) * F *
          (κ * (2 * ((M.ball r).ncard : ℝ) * χ)) := by
        field_simp [hball0.ne']
      _ = (r ^ M.d / (2 * ((M.ball r).ncard : ℝ))) * F *
          ((2 * M.α / r) * (1 + e1)) := by rw [hfac1]
      _ = A * w1 := by dsimp [A, w1, s1]; ring
  have hmax : κ * (r ^ M.d * χ * max F (r ^ 2 * χ)) ≤ A * w1 + B * w2 := by
    have hnon : 0 ≤ κ * (r ^ M.d * χ) := by positivity
    have hm : max F (r ^ 2 * χ) ≤ F + r ^ 2 * χ := by
      have hr2χ : 0 ≤ r ^ 2 * χ := by positivity
      exact max_le (le_add_of_nonneg_right hr2χ) (le_add_of_nonneg_left hF)
    have hstep := mul_le_mul_of_nonneg_left hm hnon
    calc
      κ * (r ^ M.d * χ * max F (r ^ 2 * χ)) =
          κ * (r ^ M.d * χ) * max F (r ^ 2 * χ) := by ring
      _ ≤ κ * (r ^ M.d * χ) * (F + r ^ 2 * χ) := hstep
      _ = κ * (r ^ M.d * χ * F) + D * s2 := by rw [hs2id]; ring
      _ = A * w1 + B * w2 := by rw [hw1id, hD2]
  have hGid : κ * G = R2 * (κ * (r ^ M.d * χ * max F (r ^ 2 * χ))) := by
    have hcancel : R2 * (r ^ M.d * χ * max F (r ^ 2 * χ)) = G := by
      dsimp [R2, I57Case1Mixed.Orchestration.SourceModelData.mixedSpatialRatio]
      exact div_mul_cancel₀ G hdenMix.ne'
    calc
      κ * G = κ * (R2 * (r ^ M.d * χ * max F (r ^ 2 * χ))) := by rw [hcancel]
      _ = R2 * (κ * (r ^ M.d * χ * max F (r ^ 2 * χ))) := by ring
  have hvold : κ * (C * r ^ 2 * H) ≤
      C * (4 / I) * R1 * (A + B) := by
    rw [hvolid]
    have hcoef0 : 0 ≤ C * R1 * B := mul_nonneg (mul_nonneg hC hR1) hB.le
    calc
      C * R1 * B * w2 ≤ C * R1 * B * (4 / I) := by
        exact mul_le_mul_of_nonneg_left hw2up hcoef0
      _ ≤ C * (4 / I) * R1 * (A + B) := by
        have hI0 : 0 ≤ 4 / I := by positivity
        have hc0 : 0 ≤ C * (4 / I) * R1 :=
          mul_nonneg (mul_nonneg hC hI0) hR1
        have hBle : B ≤ A + B := le_add_of_nonneg_left hA
        calc
          C * R1 * B * (4 / I) = C * (4 / I) * R1 * B := by ring
          _ ≤ C * (4 / I) * R1 * (A + B) :=
            mul_le_mul_of_nonneg_left hBle hc0
  have hmix1 : R2 * (A * w1) ≤ R2 * ((2 : ℝ) ^ (M.d + 1)) * (A + B) := by
    have hnon : 0 ≤ R2 * A := mul_nonneg hR2 hA
    calc
      R2 * (A * w1) ≤ R2 * (A * ((2 : ℝ) ^ (M.d + 1))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw1up hA) hR2
      _ ≤ R2 * ((2 : ℝ) ^ (M.d + 1)) * (A + B) := by
        have hp0 : 0 ≤ R2 * ((2 : ℝ) ^ (M.d + 1)) := by positivity
        have hAle : A ≤ A + B := le_add_of_nonneg_right hB.le
        calc
          R2 * (A * ((2 : ℝ) ^ (M.d + 1))) = R2 * ((2 : ℝ) ^ (M.d + 1)) * A := by ring
          _ ≤ R2 * ((2 : ℝ) ^ (M.d + 1)) * (A + B) :=
            mul_le_mul_of_nonneg_left hAle hp0
  have hmix2 : R2 * (B * w2) ≤ R2 * (4 / I) * (A + B) := by
    have hnon : 0 ≤ R2 * B := mul_nonneg hR2 hB.le
    calc
      R2 * (B * w2) ≤ R2 * (B * (4 / I)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw2up hB.le) hR2
      _ ≤ R2 * (4 / I) * (A + B) := by
        have hp0 : 0 ≤ R2 * (4 / I) := by positivity
        have hBle : B ≤ A + B := le_add_of_nonneg_left hA
        calc
          R2 * (B * (4 / I)) = R2 * (4 / I) * B := by ring
          _ ≤ R2 * (4 / I) * (A + B) := mul_le_mul_of_nonneg_left hBle hp0
  have hrem2 : κ * (3 * (C * r ^ 2) * H + 6 * G) ≤
      (3 * C * (4 / I)) * R1 * (A + B) +
        (6 * (2 : ℝ) ^ (M.d + 1)) * R2 * (A + B) +
        (6 * (4 / I)) * R2 * (A + B) := by
    have hfirst := mul_le_mul_of_nonneg_left hvold (by norm_num : (0 : ℝ) ≤ 3)
    have hmixed : 6 * κ * G ≤ 6 * R2 * (A * w1 + B * w2) := by
      calc
        6 * κ * G = 6 * (κ * G) := by ring
        _ = 6 * (R2 * (κ * (r ^ M.d * χ * max F (r ^ 2 * χ)))) := by rw [hGid]
        _ = 6 * R2 * (κ * (r ^ M.d * χ * max F (r ^ 2 * χ))) := by ring
        _ ≤ 6 * R2 * (A * w1 + B * w2) := by
          exact mul_le_mul_of_nonneg_left hmax (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hR2)
    calc
      κ * (3 * (C * r ^ 2) * H + 6 * G) = 3 * (κ * (C * r ^ 2 * H)) + 6 * κ * G := by ring
      _ ≤ 3 * (C * (4 / I) * R1 * (A + B)) + 6 * R2 * (A * w1 + B * w2) :=
        add_le_add hfirst hmixed
      _ = (3 * C * (4 / I)) * R1 * (A + B) + 6 * R2 * (A * w1) + 6 * R2 * (B * w2) := by ring
      _ ≤ (3 * C * (4 / I)) * R1 * (A + B) +
          (6 * (2 : ℝ) ^ (M.d + 1)) * R2 * (A + B) +
          (6 * (4 / I)) * R2 * (A + B) := by
        have hm1 := mul_le_mul_of_nonneg_left hmix1 (by norm_num : (0 : ℝ) ≤ 6)
        have hm2 := mul_le_mul_of_nonneg_left hmix2 (by norm_num : (0 : ℝ) ≤ 6)
        linarith
  have hAe : A * |e1| ≤ |e1| * (A + B) := by
    have hnon : 0 ≤ |e1| := abs_nonneg _
    have hAle : A ≤ A + B := le_add_of_nonneg_right hB.le
    calc
      A * |e1| = |e1| * A := by ring
      _ ≤ |e1| * (A + B) := mul_le_mul_of_nonneg_left hAle hnon
  have hBe : B * |e2| ≤ |e2| * (A + B) := by
    have hnon : 0 ≤ |e2| := abs_nonneg _
    have hBle : B ≤ A + B := le_add_of_nonneg_left hA
    calc
      B * |e2| = |e2| * B := by ring
      _ ≤ |e2| * (A + B) := mul_le_mul_of_nonneg_left hBle hnon
  have hfinal := hmain.trans (add_le_add (add_le_add hrem2 (le_refl (A * |e1|)))
    (le_refl (B * |e2|)))
  calc
    |deriv (fun s => (M2.displacementMoment M 1 s u).toReal) r - sourceLeading M u r| ≤
        ((3 * C * (4 / I)) * R1 + (6 * (2 : ℝ) ^ (M.d + 1)) * R2 +
          (6 * (4 / I)) * R2) * (A + B) + A * |e1| + B * |e2| := by
      convert hfinal using 1
      ring
    _ ≤ ((3 * C * (4 / I)) * R1 + (6 * (2 : ℝ) ^ (M.d + 1)) * R2 +
          (6 * (4 / I)) * R2 + |e1| + |e2|) * (A + B) := by linarith
    _ = i57CaseOneODEError M C u r * sourceLeading M u r := by rfl

end SourceModelData
end PercLib.CriticalLRP.I57CaseOneODE
