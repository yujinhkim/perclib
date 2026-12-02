module

public import
  PercLib.CriticalLRP.LevyAnalysis.BrownianStoppedDensity.HigherDimensional.RateDerivative.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The CRT total-length mixture integral

This file proves the analytic integral needed in the proof of Theorem I.5.24 of
Hutchcroft, *Critical long-range percolation I* (arXiv:2508.18807v1).  The proof
uses the substitutions `t = s²`, `s ↦ s⁻¹`, and `u = s - s⁻¹`, followed by the
Gaussian integral.  No continuum random tree is defined here.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Set Filter
open PercLib.CriticalLRP.LevyAnalysis
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.CRTLength

/-- The inverse-Gaussian kernel arising after cancelling the CRT mass powers. -/
noncomputable def massKernel (a t : ℝ) : ℝ :=
  t ^ (-(3 : ℝ) / 2) * Real.exp (-a * (t + t⁻¹))

/-- The constant-in-time factor after the substitution `t = s²`. -/
noncomputable def squaredConstKernel (a s : ℝ) : ℝ :=
  Real.exp (-a * (s ^ 2 + (s ^ 2)⁻¹))

/-- The inverse-square factor after the substitution `t = s²`. -/
noncomputable def squaredNegTwoKernel (a s : ℝ) : ℝ :=
  s ^ (-2 : ℝ) * squaredConstKernel a s

/-- The coordinate `s - s⁻¹`, whose square is `s² + s⁻² - 2` on positive `s`. -/
noncomputable def logCoordinate (s : ℝ) : ℝ := s - s⁻¹

/-- The source's unnormalised integral, before its linear time rescaling. -/
noncomputable def sourceMixtureIntegrand (x t : ℝ) : ℝ :=
  t ^ (-(3 : ℝ) / 2) * Real.exp (-t / 2 - x ^ 2 / (2 * t))

lemma hasDerivAt_logCoordinate {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt logCoordinate (1 + (s ^ 2)⁻¹) s := by
  unfold logCoordinate
  convert (hasDerivAt_id s).sub (hasDerivAt_inv hs) using 1
  · funext t
    rfl
  · ring

lemma logCoordinate_injOn : InjOn logCoordinate (Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have hpos : 0 < 1 + (x * y)⁻¹ := by positivity
  have hfactor : (x - y) * (1 + (x * y)⁻¹) = 0 := by
    unfold logCoordinate at hxy
    field_simp [hx0.ne', hy0.ne'] at hxy ⊢
    nlinarith [hxy]
  have hsub : x - y = 0 := by
    exact (mul_eq_zero.mp hfactor).resolve_right hpos.ne'
  exact sub_eq_zero.mp hsub

lemma logCoordinate_image_Ioi : logCoordinate '' Ioi (0 : ℝ) = univ := by
  ext u
  simp only [mem_image, mem_Ioi, mem_univ, iff_true]
  let v := √(u ^ 2 + 4)
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hv : v ^ 2 = u ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have habs : |u| < v := by
    change |u| < √(u ^ 2 + 4)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
  have hy : 0 < (u + v) / 2 := by
    rcases le_or_gt 0 u with hu | hu
    · rw [abs_of_nonneg hu] at habs
      linarith
    · rw [abs_of_neg hu] at habs
      linarith
  refine ⟨(u + v) / 2, hy, ?_⟩
  have hd : 0 < (v - u) / 2 := by
    rcases le_or_gt 0 u with hu | hu
    · rw [abs_of_nonneg hu] at habs
      linarith
    · rw [abs_of_neg hu] at habs
      linarith
  have hinv : ((u + v) / 2)⁻¹ = (v - u) / 2 := by
    apply inv_eq_of_mul_eq_one_right
    nlinarith [hv]
  unfold logCoordinate
  rw [hinv]
  ring

lemma massKernel_comp_rpow_two {a s : ℝ} (hs : 0 < s) :
    (|(2 : ℝ)| * s ^ ((2 : ℝ) - 1)) • massKernel a (s ^ (2 : ℝ)) =
      2 * squaredNegTwoKernel a s := by
  have hpow : (s ^ (2 : ℝ)) ^ (-(3 : ℝ) / 2) = s ^ (-3 : ℝ) := by
    rw [← Real.rpow_mul hs.le]
    congr 1
    ring
  simp only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), smul_eq_mul]
  unfold massKernel squaredNegTwoKernel squaredConstKernel
  rw [hpow]
  norm_num
  field_simp [hs.ne']

lemma squaredConstKernel_comp_inv {a s : ℝ} :
    squaredConstKernel a (s ^ (-1 : ℝ)) = squaredConstKernel a s := by
  simp only [squaredConstKernel, Real.rpow_neg_one, inv_pow, inv_inv]
  congr 2
  ring

lemma squaredNegTwoKernel_comp_inv {a s : ℝ} (hs : 0 < s) :
    (|(-1 : ℝ)| * s ^ ((-1 : ℝ) - 1)) •
        squaredNegTwoKernel a (s ^ (-1 : ℝ)) = squaredConstKernel a s := by
  have hpow : (s ^ (-1 : ℝ)) ^ (-2 : ℝ) = s ^ (2 : ℝ) := by
    rw [← Real.rpow_mul hs.le]
    norm_num
  simp only [smul_eq_mul]
  unfold squaredNegTwoKernel
  rw [hpow, squaredConstKernel_comp_inv]
  norm_num
  field_simp [hs.ne']


lemma integrableOn_massKernel {a : ℝ} (ha : 0 < a) :
    IntegrableOn (massKernel a) (Ioi (0 : ℝ)) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_exp_neg_div
    (b := a) (c := a) (s := -(3 : ℝ) / 2) ha ha
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  unfold massKernel
  rw [show -a * (t + t⁻¹) = -a * t + -a / t by
    field_simp [ht.ne'] ; ring]
  rw [Real.exp_add]
  ring

lemma integrableOn_squaredNegTwoKernel {a : ℝ} (ha : 0 < a) :
    IntegrableOn (squaredNegTwoKernel a) (Ioi (0 : ℝ)) := by
  have hscale := (integrableOn_Ioi_comp_rpow_iff (massKernel a)
    (p := (2 : ℝ)) (by norm_num)).2 (integrableOn_massKernel ha)
  have htwo : IntegrableOn (fun s => 2 * squaredNegTwoKernel a s) (Ioi (0 : ℝ)) := by
    refine hscale.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact massKernel_comp_rpow_two hs
  have hinv := htwo.const_mul (2 : ℝ)⁻¹
  refine hinv.congr ?_
  filter_upwards [] with s
  ring

lemma integrableOn_squaredConstKernel {a : ℝ} (ha : 0 < a) :
    IntegrableOn (squaredConstKernel a) (Ioi (0 : ℝ)) := by
  have hscale := (integrableOn_Ioi_comp_rpow_iff (squaredNegTwoKernel a)
    (p := (-1 : ℝ)) (by norm_num)).2 (integrableOn_squaredNegTwoKernel ha)
  refine hscale.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact squaredNegTwoKernel_comp_inv hs

lemma integral_massKernel_comp_rpow_two (a : ℝ) :
    (∫ t in Ioi (0 : ℝ), massKernel a t) =
      ∫ s in Ioi (0 : ℝ), 2 * squaredNegTwoKernel a s := by
  rw [← integral_comp_rpow_Ioi (massKernel a) (p := (2 : ℝ)) (by norm_num)]
  exact setIntegral_congr_fun measurableSet_Ioi fun _s hs => massKernel_comp_rpow_two hs

lemma integral_squaredNegTwoKernel_eq_const (a : ℝ) :
    (∫ s in Ioi (0 : ℝ), squaredNegTwoKernel a s) =
      ∫ s in Ioi (0 : ℝ), squaredConstKernel a s := by
  rw [← integral_comp_rpow_Ioi (squaredNegTwoKernel a)
    (p := (-1 : ℝ)) (by norm_num)]
  exact setIntegral_congr_fun measurableSet_Ioi fun _s hs => squaredNegTwoKernel_comp_inv hs

lemma integral_squaredSum_eq_gaussian (a : ℝ) :
    (∫ s in Ioi (0 : ℝ), squaredNegTwoKernel a s + squaredConstKernel a s) =
      ∫ u : ℝ, Real.exp (-a * (u ^ 2 + 2)) := by
  have hchange := integral_image_eq_integral_abs_deriv_smul
    (f := logCoordinate) (f' := fun s => 1 + (s ^ 2)⁻¹) measurableSet_Ioi
    (fun _s hs => (hasDerivAt_logCoordinate hs.ne').hasDerivWithinAt)
    logCoordinate_injOn (fun u => Real.exp (-a * (u ^ 2 + 2)))
  rw [logCoordinate_image_Ioi, Measure.restrict_univ] at hchange
  rw [hchange]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hder : 0 < 1 + (s ^ 2)⁻¹ := by positivity
  have hcoord : (s - s⁻¹) ^ 2 + 2 = s ^ 2 + (s ^ 2)⁻¹ := by
    field_simp [hs.ne'] ; ring
  have hpow : s ^ (-2 : ℝ) = (s ^ 2)⁻¹ := by
    rw [Real.rpow_neg hs.le]
    exact congrArg Inv.inv (Real.rpow_natCast s 2)
  simp only [abs_of_pos hder, smul_eq_mul]
  unfold squaredNegTwoKernel squaredConstKernel logCoordinate
  rw [hcoord, hpow]
  ring

lemma integral_gaussian_shift (a : ℝ) :
    (∫ u : ℝ, Real.exp (-a * (u ^ 2 + 2))) =
      Real.exp (-(2 * a)) * √(Real.pi / a) := by
  calc
    (∫ u : ℝ, Real.exp (-a * (u ^ 2 + 2))) =
        ∫ u : ℝ, Real.exp (-(2 * a)) * Real.exp (-a * u ^ 2) := by
      apply integral_congr_ae
      filter_upwards [] with u
      rw [← Real.exp_add]
      congr 1
      ring
    _ = Real.exp (-(2 * a)) * ∫ u : ℝ, Real.exp (-a * u ^ 2) :=
      integral_const_mul _ _
    _ = Real.exp (-(2 * a)) * √(Real.pi / a) := by rw [integral_gaussian]

/-- The exact inverse-Gaussian/Bessel integral at index `1/2`. -/
theorem integral_massKernel {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), massKernel a t) =
      √(Real.pi / a) * Real.exp (-(2 * a)) := by
  calc
    (∫ t in Ioi (0 : ℝ), massKernel a t) =
        ∫ s in Ioi (0 : ℝ), 2 * squaredNegTwoKernel a s :=
      integral_massKernel_comp_rpow_two a
    _ = 2 * ∫ s in Ioi (0 : ℝ), squaredNegTwoKernel a s :=
      integral_const_mul _ _
    _ = (∫ s in Ioi (0 : ℝ), squaredNegTwoKernel a s) +
        ∫ s in Ioi (0 : ℝ), squaredNegTwoKernel a s := by ring
    _ = (∫ s in Ioi (0 : ℝ), squaredNegTwoKernel a s) +
        ∫ s in Ioi (0 : ℝ), squaredConstKernel a s := by
      rw [integral_squaredNegTwoKernel_eq_const]
    _ = ∫ s in Ioi (0 : ℝ), squaredNegTwoKernel a s + squaredConstKernel a s :=
      (integral_add (integrableOn_squaredNegTwoKernel ha)
        (integrableOn_squaredConstKernel ha)).symm
    _ = ∫ u : ℝ, Real.exp (-a * (u ^ 2 + 2)) := integral_squaredSum_eq_gaussian a
    _ = √(Real.pi / a) * Real.exp (-(2 * a)) := by
      rw [integral_gaussian_shift]
      ring


lemma sourceMixtureIntegrand_mul_left {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    sourceMixtureIntegrand x (x * t) = x ^ (-(3 : ℝ) / 2) * massKernel (x / 2) t := by
  unfold sourceMixtureIntegrand massKernel
  rw [Real.mul_rpow hx.le ht.le]
  rw [show -(x * t) / 2 - x ^ 2 / (2 * (x * t)) = -(x / 2) * (t + t⁻¹) by
    field_simp [hx.ne', ht.ne'] ; ring]
  ring

/-- The exact integral in the proof of Theorem I.5.24, including its constant. -/
theorem integral_sourceMixtureIntegrand {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi (0 : ℝ),
        t ^ (-(3 : ℝ) / 2) * Real.exp (-t / 2 - x ^ 2 / (2 * t))) =
      √(2 * Real.pi) * x⁻¹ * Real.exp (-x) := by
  have hscale := integral_comp_mul_left_Ioi' (sourceMixtureIntegrand x) 0 hx
  simp only [mul_zero, smul_eq_mul] at hscale
  change (∫ t in Ioi (0 : ℝ), sourceMixtureIntegrand x t) = _
  rw [← hscale]
  have hcomp : (∫ t in Ioi (0 : ℝ), sourceMixtureIntegrand x (x * t)) =
      x ^ (-(3 : ℝ) / 2) * ∫ t in Ioi (0 : ℝ), massKernel (x / 2) t := by
    calc
      (∫ t in Ioi (0 : ℝ), sourceMixtureIntegrand x (x * t)) =
          ∫ t in Ioi (0 : ℝ), x ^ (-(3 : ℝ) / 2) * massKernel (x / 2) t := by
        exact setIntegral_congr_fun measurableSet_Ioi fun _t ht =>
          sourceMixtureIntegrand_mul_left hx ht
      _ = x ^ (-(3 : ℝ) / 2) * ∫ t in Ioi (0 : ℝ), massKernel (x / 2) t :=
        integral_const_mul _ _
  rw [hcomp, integral_massKernel (half_pos hx)]
  rw [show -(2 * (x / 2)) = -x by ring]
  have hinvSqrt : (x⁻¹) ^ ((1 : ℝ) / 2) = x ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_neg_one x, ← Real.rpow_mul hx.le]
    congr 1
    ring
  have hsqrt : √(Real.pi / (x / 2)) = √(2 * Real.pi) * x ^ (-(1 : ℝ) / 2) := by
    calc
      √(Real.pi / (x / 2)) = √((2 * Real.pi) * x⁻¹) := by
        congr 1
        field_simp [hx.ne']
      _ = √(2 * Real.pi) * √(x⁻¹) := Real.sqrt_mul (by positivity) _
      _ = √(2 * Real.pi) * x ^ (-(1 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow x⁻¹, hinvSqrt]
  rw [hsqrt]
  have hxpow : x * x ^ (-(3 : ℝ) / 2) = x ^ (-(1 : ℝ) / 2) := by
    calc
      x * x ^ (-(3 : ℝ) / 2) = x ^ (1 : ℝ) * x ^ (-(3 : ℝ) / 2) := by
        rw [Real.rpow_one]
      _ = x ^ ((1 : ℝ) + (-(3 : ℝ) / 2)) := (Real.rpow_add hx _ _).symm
      _ = x ^ (-(1 : ℝ) / 2) := by congr 1; ring
  have hcancel : x ^ (-(1 : ℝ) / 2) * x ^ (-(1 : ℝ) / 2) = x⁻¹ := by
    calc
      x ^ (-(1 : ℝ) / 2) * x ^ (-(1 : ℝ) / 2) =
          x ^ ((-(1 : ℝ) / 2) + (-(1 : ℝ) / 2)) := (Real.rpow_add hx _ _).symm
      _ = x ^ (-1 : ℝ) := by congr 1; ring
      _ = x⁻¹ := Real.rpow_neg_one x
  calc
    x * (x ^ (-(3 : ℝ) / 2) *
        ((√(2 * Real.pi) * x ^ (-(1 : ℝ) / 2)) * Real.exp (-x))) =
      √(2 * Real.pi) * ((x * x ^ (-(3 : ℝ) / 2)) * x ^ (-(1 : ℝ) / 2)) *
        Real.exp (-x) := by ring
    _ = √(2 * Real.pi) * (x ^ (-(1 : ℝ) / 2) * x ^ (-(1 : ℝ) / 2)) *
        Real.exp (-x) := by rw [hxpow]
    _ = √(2 * Real.pi) * x⁻¹ * Real.exp (-x) := by rw [hcancel]

example : (∫ t in Ioi (0 : ℝ),
    t ^ (-(3 : ℝ) / 2) * Real.exp (-t / 2 - 1 ^ 2 / (2 * t))) =
      √(2 * Real.pi) * Real.exp (-1) := by
  simpa using integral_sourceMixtureIntegrand (x := (1 : ℝ)) zero_lt_one

#print axioms integral_massKernel
#print axioms integral_sourceMixtureIntegrand

end PercLib.CriticalLRP.CRTLength
