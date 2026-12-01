/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Bounded model-side companion to Proposition I.4.2 of arXiv:2508.18807v1.
No asymptotic, sharpness, triangle-condition, or first-moment comparison is asserted.
-/
module

public import PercLib.CriticalLRP.MomentMonotonicity.ReducedCoefficients.ExactPowerLaw
public import PercLib.CriticalLRP.Analysis.Cutoff.FluxODE
public import PercLib.CriticalLRP.Analysis.Cutoff.CutoffDefect.Limit

/-!
# Local cutoff differential and triangle bounds

The excluded-flux identity (I.4.6) and the uncut open-triangle estimate give
an exact two-sided rate at the actual cutoff model, with a canonical
power-law off-corner `HasDerivAt` specialization.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.PowerLawTriangle

open Orchestration BallAverage PivotFlux CutoffDefect

variable (M : SourceModelData)

/-- The source identity (I.4.6) at one radius, without strengthening a finite-moment
hypothesis at that radius to finiteness on an entire tail.  The derivative value is the
standardized excluded-cluster flux of (I.4.5). -/
theorem cutMass_ODE_at_of_flux {F' r : ℝ} (hr : 0 < r)
    (h2 : M.cutMoment 2 r ≠ ⊤)
    (hflux : F' = (M.betaCrit : ℝ) * |deriv M.K r| * (E1Sign.exclMass M r).toReal) :
    F' = (1 - (1 - (1 - cutE0 M r) * (1 - PivotFlux.cutE1 M r))) * (M.betaCrit : ℝ)
      * r ^ (-M.α - 1) * ((M.cutMassAt r 0).toReal) ^ 2 := by
  have hA : M.cutMassAt r 0 ≠ ⊤ :=
    ne_top_of_le_ne_top h2 (E1Sign.cutMassAt_le_cutMoment_two M r)
  have hA1 : (1 : ℝ) ≤ (M.cutMassAt r 0).toReal := by
    have h := ENNReal.toReal_mono hA (E1Sign.one_le_cutMassAt M r)
    simpa using h
  have hApos : (0 : ℝ) < (M.cutMassAt r 0).toReal := by linarith
  have hzero : (0 : M.V) ∈ M.ball r := by
    change M.S.ρ (toVec (0 : M.V)) ≤ r
    have h0 : toVec (0 : M.V) = 0 := by
      funext i
      simp [toVec]
    rw [h0, M.S.ρ_zero]
    exact hr.le
  have hbpos : 0 < (M.ball r).ncard := (Set.ncard_pos (M.finite_ball r)).mpr ⟨0, hzero⟩
  have hbR : (0 : ℝ) < ((M.ball r).ncard : ℝ) := by exact_mod_cast hbpos
  have hST : (E1Sign.pairMass M r).toReal - (E1Sign.connMass M r).toReal
      = (E1Sign.exclMass M r).toReal := by
    have hT : E1Sign.connMass M r ≠ ⊤ := E1Sign.connMass_ne_top M r h2
    have hEt : E1Sign.exclMass M r ≠ ⊤ := by
      have hp : E1Sign.pairMass M r ≠ ⊤ := E1Sign.pairMass_ne_top M r h2
      rw [E1Sign.pairMass_eq M r] at hp
      exact (ENNReal.add_ne_top.1 hp).2
    have hsplit : (E1Sign.pairMass M r).toReal
        = (E1Sign.connMass M r).toReal + (E1Sign.exclMass M r).toReal := by
      rw [E1Sign.pairMass_eq M r, ENNReal.toReal_add hT hEt]
    linarith
  have hEbar : VolumeMoments.oneSubEbar1 (VolumeMoments.cE1 (M.cutMassAt r 0).toReal
        (E1Sign.pairMass M r).toReal (E1Sign.connMass M r).toReal ((M.ball r).ncard : ℝ))
        |deriv M.K r| ((M.ball r).ncard : ℝ) r M.α
      = (1 - cutE0 M r) * (1 - PivotFlux.cutE1 M r) := by
    unfold VolumeMoments.oneSubEbar1 cutE0 PivotFlux.cutE1 VolumeMoments.oneSubE0
    ring
  have hkey := VolumeMoments.first_moment_ODE_of_pivot
    (A := (M.cutMassAt r 0).toReal) (S := (E1Sign.pairMass M r).toReal)
    (T := (E1Sign.connMass M r).toReal) (b := ((M.ball r).ncard : ℝ))
    (J := |deriv M.K r|) (β := (M.betaCrit : ℝ)) (r := r) (α := M.α) hApos hbR hr
  have hcoef : (1 - (1 - (1 - cutE0 M r) * (1 - PivotFlux.cutE1 M r)))
      = VolumeMoments.oneSubEbar1 (VolumeMoments.cE1 (M.cutMassAt r 0).toReal
          (E1Sign.pairMass M r).toReal (E1Sign.connMass M r).toReal ((M.ball r).ncard : ℝ))
          |deriv M.K r| ((M.ball r).ncard : ℝ) r M.α := by
    rw [← hEbar]
    ring
  rw [hflux, ← hST, hcoef]
  exact hkey

/-- A pointwise I.4.2 triangle-envelope estimate for the actual cutoff derivative.
Here `Qᵣ = |Bᵣ|⁻¹ ∑_{x∈Bᵣ} ∇(0,x)`, using the *uncut* critical open triangle as in
Lemma I.4.11.  The lower and upper rates otherwise have exactly the (I.4.6) normalization. -/
theorem cutMass_flux_triangle_bounds {F' r : ℝ} (hr : 0 < r)
    (h1 : M.cutMoment 1 r ≠ ⊤)
    (hT : nablaSup M (openTriangleNabla M) 0 ≠ ⊤)
    (hflux : F' = (M.betaCrit : ℝ) * |deriv M.K r| * (E1Sign.exclMass M r).toReal) :
    (1 - (((M.ball r).ncard : ℝ)⁻¹ *
        (ballSum M (openTriangleNabla M) r).toReal)) *
        ((1 - cutE0 M r) * (M.betaCrit : ℝ) * r ^ (-M.α - 1) *
          ((M.cutMassAt r 0).toReal) ^ 2) ≤ F' ∧
      F' ≤ (1 - cutE0 M r) * (M.betaCrit : ℝ) * r ^ (-M.α - 1) *
        ((M.cutMassAt r 0).toReal) ^ 2 := by
  have h2 : M.cutMoment 2 r ≠ ⊤ := E1Sign.cutMoment_two_ne_top_of_one M r h1
  have hE : 0 ≤ PivotFlux.cutE1 M r ∧ PivotFlux.cutE1 M r ≤
      ((M.ball r).ncard : ℝ)⁻¹ * (ballSum M (openTriangleNabla M) r).toReal :=
    CutoffDefect.cutE1_mem_Icc_ballSum M r hr.le h1 hT
  have hODE := cutMass_ODE_at_of_flux M hr h2 hflux
  have hE0 : 0 ≤ 1 - cutE0 M r := by
    unfold cutE0 VolumeMoments.oneSubE0
    have hpow : 0 ≤ r ^ (M.α + 1) := Real.rpow_nonneg hr.le _
    have hker : 0 ≤ |deriv M.K r| * ((M.ball r).ncard : ℝ) * r ^ (M.α + 1) := by
      positivity
    linarith
  have hrate : 0 ≤ (1 - cutE0 M r) * (M.betaCrit : ℝ) * r ^ (-M.α - 1) *
      ((M.cutMassAt r 0).toReal) ^ 2 := by
    have hpow : 0 ≤ r ^ (-M.α - 1) := Real.rpow_nonneg hr.le _
    positivity
  have hform : F' = (1 - PivotFlux.cutE1 M r) *
      ((1 - cutE0 M r) * (M.betaCrit : ℝ) * r ^ (-M.α - 1) *
        ((M.cutMassAt r 0).toReal) ^ 2) := by
    rw [hODE]
    ring
  rw [hform]
  constructor
  · exact mul_le_mul_of_nonneg_right (sub_le_sub_left hE.2 1) hrate
  · have hle : 1 - PivotFlux.cutE1 M r ≤ 1 := by linarith [hE.1]
    simpa using mul_le_mul_of_nonneg_right hle hrate

/-- **Canonical power-law model, off-corner differential inequality.**  Let
`Qᵣ = |Bᵣ|⁻¹ ∑_{x∈Bᵣ} ∇(0,x)`.  At `sourceModelWitness`, the proved excluded-flux
derivative lies between `(1-Qᵣ)` and `1` times `β_c |Bᵣ| r^(-d-α-1) χᵣ²`.

The single reduced-intensity finite-mean input is the one used by the off-corner
derivative theorem.  Positivity of `β_c`, finiteness of the triangle constant, and
`Qᵣ < 1` are separate: together with the root in `Bᵣ` and `1 ≤ χᵣ`, they make the whole
lower rate positive.  No first-moment asymptotic or tail estimate is assumed. -/
theorem sourceModelWitness_triangle_differential_bounds
    (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α)
    (hβ : 0 < ((Witness.sourceModelWitness d hd α hα).betaCrit : ℝ))
    {R : ℝ} (hR : 2 ≤ R) {c : NNReal}
    (hc : 1 - (2 / R) ^ ((d : ℝ) + α) ≤ (c : ℝ))
    (hfin : (∫⁻ ω, clusterVol ω (0 : (Witness.sourceModelWitness d hd α hα).V)
        ∂((Witness.sourceModelWitness d hd α hα).law
          ((Witness.sourceModelWitness d hd α hα).betaCrit * c))) ≠ ⊤)
    {a b r0 : ℝ} (hwin : (Witness.sourceModelWitness d hd α hα).IsOffCornerWindow a b)
    (har : a < r0) (hrb : r0 < b) (hbR : b ≤ R)
    (hT : nablaSup (Witness.sourceModelWitness d hd α hα)
      (openTriangleNabla (Witness.sourceModelWitness d hd α hα)) 0 ≠ ⊤)
    (hQ : (((Witness.sourceModelWitness d hd α hα).ball r0).ncard : ℝ)⁻¹ *
        (ballSum (Witness.sourceModelWitness d hd α hα)
          (openTriangleNabla (Witness.sourceModelWitness d hd α hα)) r0).toReal < 1) :
    HasDerivAt (Witness.sourceModelWitness d hd α hα).cutMassReal
        (((Witness.sourceModelWitness d hd α hα).betaCrit : ℝ) *
          r0 ^ (-(d : ℝ) - α - 1) *
          (Witness.sourceModelWitness d hd α hα).exclScalar r0) r0 ∧
      0 < (1 - (((Witness.sourceModelWitness d hd α hα).ball r0).ncard : ℝ)⁻¹ *
        (ballSum (Witness.sourceModelWitness d hd α hα)
          (openTriangleNabla (Witness.sourceModelWitness d hd α hα)) r0).toReal) *
        (((Witness.sourceModelWitness d hd α hα).betaCrit : ℝ) *
          (((Witness.sourceModelWitness d hd α hα).ball r0).ncard : ℝ) *
          r0 ^ (-(d : ℝ) - α - 1) *
          ((Witness.sourceModelWitness d hd α hα).cutMassAt r0 0).toReal ^ 2) ∧
      (1 - (((Witness.sourceModelWitness d hd α hα).ball r0).ncard : ℝ)⁻¹ *
        (ballSum (Witness.sourceModelWitness d hd α hα)
          (openTriangleNabla (Witness.sourceModelWitness d hd α hα)) r0).toReal) *
        (((Witness.sourceModelWitness d hd α hα).betaCrit : ℝ) *
          (((Witness.sourceModelWitness d hd α hα).ball r0).ncard : ℝ) *
          r0 ^ (-(d : ℝ) - α - 1) *
          ((Witness.sourceModelWitness d hd α hα).cutMassAt r0 0).toReal ^ 2) ≤
        ((Witness.sourceModelWitness d hd α hα).betaCrit : ℝ) *
          r0 ^ (-(d : ℝ) - α - 1) *
          (Witness.sourceModelWitness d hd α hα).exclScalar r0 ∧
      ((Witness.sourceModelWitness d hd α hα).betaCrit : ℝ) *
          r0 ^ (-(d : ℝ) - α - 1) *
          (Witness.sourceModelWitness d hd α hα).exclScalar r0 ≤
        ((Witness.sourceModelWitness d hd α hα).betaCrit : ℝ) *
          (((Witness.sourceModelWitness d hd α hα).ball r0).ncard : ℝ) *
          r0 ^ (-(d : ℝ) - α - 1) *
          ((Witness.sourceModelWitness d hd α hα).cutMassAt r0 0).toReal ^ 2 := by
  let M := Witness.sourceModelWitness d hd α hα
  have hr0 : 0 < r0 := lt_trans hwin.1 har
  have hb : 0 < b := hr0.trans hrb
  have hderiv : HasDerivAt M.cutMassReal
      ((M.betaCrit : ℝ) * r0 ^ (-(d : ℝ) - α - 1) * M.exclScalar r0) r0 :=
    Witness.sourceModelWitness_hasDerivAt_cutMassReal_powerLaw_of_eps
      d hd α hα hR hc hfin hwin har hrb hbR
  have h4b : M.cutMoment 4 b ≠ ⊤ :=
    M.cutMoment_four_ne_top_uniform_window_of_domination
      (fun r hr0' hrR => Witness.cutKernel_le_of_le_coe (r := r) d hd α hα hR hr0' hrR hc)
      hfin b hb hbR
  have h1b : M.cutMoment 1 b ≠ ⊤ :=
    ne_top_of_le_ne_top h4b
      (lintegral_mono fun ω => pow_le_pow_right₀
        (SourceModelData.one_le_clusterVol ω (0 : M.V)) (by norm_num))
  have h1r : M.cutMoment 1 r0 ≠ ⊤ :=
    ne_top_of_le_ne_top h1b (M.cutMoment_monotone 1 hrb.le)
  have habs : |deriv M.K r0| = r0 ^ (-(d : ℝ) - α - 1) := by
    simpa only [add_zero, one_mul] using
      Witness.abs_deriv_sourceModelWitness_K d hd α hα hr0
  have hflux : (M.betaCrit : ℝ) * r0 ^ (-(d : ℝ) - α - 1) * M.exclScalar r0 =
      (M.betaCrit : ℝ) * |deriv M.K r0| * (E1Sign.exclMass M r0).toReal := by
    rw [habs]
    rfl
  have hpow : r0 ^ (M.α + 1) * r0 ^ (-M.α - 1) = 1 := by
    rw [← Real.rpow_add hr0]
    norm_num
  have hrate : (1 - cutE0 M r0) * (M.betaCrit : ℝ) * r0 ^ (-M.α - 1) *
        (M.cutMassAt r0 0).toReal ^ 2 =
      (M.betaCrit : ℝ) * ((M.ball r0).ncard : ℝ) * r0 ^ (-(d : ℝ) - α - 1) *
        (M.cutMassAt r0 0).toReal ^ 2 := by
    unfold cutE0 VolumeMoments.oneSubE0
    rw [habs]
    calc
      (1 - (1 - r0 ^ (-(d : ℝ) - α - 1) * ((M.ball r0).ncard : ℝ) * r0 ^ (M.α + 1))) *
          (M.betaCrit : ℝ) * r0 ^ (-M.α - 1) * (M.cutMassAt r0 0).toReal ^ 2
          = (M.betaCrit : ℝ) * ((M.ball r0).ncard : ℝ) * r0 ^ (-(d : ℝ) - α - 1) *
              (r0 ^ (M.α + 1) * r0 ^ (-M.α - 1)) * (M.cutMassAt r0 0).toReal ^ 2 := by
            ring
      _ = (M.betaCrit : ℝ) * ((M.ball r0).ncard : ℝ) * r0 ^ (-(d : ℝ) - α - 1) *
          (M.cutMassAt r0 0).toReal ^ 2 := by rw [hpow]; ring
  have hbounds := cutMass_flux_triangle_bounds M hr0 h1r hT hflux
  rw [hrate] at hbounds
  have hβM : 0 < (M.betaCrit : ℝ) := hβ
  have h2r : M.cutMoment 2 r0 ≠ ⊤ := E1Sign.cutMoment_two_ne_top_of_one M r0 h1r
  have hA : M.cutMassAt r0 0 ≠ ⊤ :=
    ne_top_of_le_ne_top h2r (E1Sign.cutMassAt_le_cutMoment_two M r0)
  have hχ1 : (1 : ℝ) ≤ (M.cutMassAt r0 0).toReal := by
    have h := ENNReal.toReal_mono hA (E1Sign.one_le_cutMassAt M r0)
    simpa using h
  have hχpos : 0 < (M.cutMassAt r0 0).toReal := zero_lt_one.trans_le hχ1
  have hzero : (0 : M.V) ∈ M.ball r0 := by
    change M.S.ρ (toVec (0 : M.V)) ≤ r0
    have h0 : toVec (0 : M.V) = 0 := by
      funext i
      simp [toVec]
    rw [h0, M.S.ρ_zero]
    exact hr0.le
  have hcardNat : 0 < (M.ball r0).ncard :=
    (Set.ncard_pos (M.finite_ball r0)).mpr ⟨0, hzero⟩
  have hcard : (0 : ℝ) < ((M.ball r0).ncard : ℝ) := by exact_mod_cast hcardNat
  have hratepos : 0 < (M.betaCrit : ℝ) * ((M.ball r0).ncard : ℝ) *
      r0 ^ (-(d : ℝ) - α - 1) * (M.cutMassAt r0 0).toReal ^ 2 := by
    have hpowpos : 0 < r0 ^ (-(d : ℝ) - α - 1) := Real.rpow_pos_of_pos hr0 _
    positivity
  exact ⟨hderiv, mul_pos (sub_pos.mpr hQ) hratepos, hbounds.1, hbounds.2⟩

end PercLib.CriticalLRP.PowerLawTriangle

#print axioms PercLib.CriticalLRP.PowerLawTriangle.cutMass_ODE_at_of_flux
#print axioms PercLib.CriticalLRP.PowerLawTriangle.cutMass_flux_triangle_bounds
#print axioms PercLib.CriticalLRP.PowerLawTriangle.sourceModelWitness_triangle_differential_bounds
