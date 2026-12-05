/-
Integrated from member packet `smx9fpg1a/m5` after coordinator source review
and independent strict compilation. The full member-relative source mapping is
retained in this batch's integration documentation. This is PARTIAL support,
not a FULL numbered-row promotion.
-/
/-
Generic inverse asymptotics for the exact scale in Theorem I.1.15.

The exact inverse of a positive-index regularly varying scale is compared with
the project's infimum generalized inverse. Consequently the exact inverse is
regularly varying of reciprocal index, and the inverse slowly varying factor is
obtained without any eventual-equality assumption on the original scale.
-/
module

public import PercLib.CriticalLRP.Analysis.CriticalDimension.Transport

/-!
# Exact inverse asymptotics

This file isolates the order-isomorphism and real-power algebra used by the
exact bounded-pair construction. It proves no boundedness, early-interval,
model-moment, or tail statement.
-/

set_option linter.hashCommand false

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology

namespace PercLib.CriticalLRP.I115ExactInverse

open PercLib.CriticalLRP Analysis Orchestration

/-- An order isomorphism of `ℝ` diverges at `atTop`. -/
theorem tendsto_orderIso_atTop (e : ℝ ≃o ℝ) : Tendsto (fun x => e x) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨a, ha⟩ := e.surjective b
  filter_upwards [eventually_ge_atTop a] with x hx
  rw [← ha]
  exact e.monotone hx

/-- The inverse order isomorphism also diverges at `atTop`. -/
theorem tendsto_orderIso_symm_atTop (e : ℝ ≃o ℝ) :
    Tendsto (fun x => e.symm x) atTop atTop :=
  tendsto_orderIso_atTop e.symm

/-- The generalized inverse and an exact order-isomorphism inverse are
asymptotic. The right-inverse identity is needed only eventually. -/
theorem RVPosData.tendsto_genInv_div_orderIso_symm
    {f : ℝ → ℝ} {ρ : ℝ} (D : RVPosData f ρ) (e : ℝ ≃o ℝ)
    (hright : ∀ᶠ y in atTop, f (e.symm y) = y) :
    Tendsto (fun y => D.genInv y / e.symm y) atTop (𝓝 1) := by
  exact I115Transport.RVPosData.tendsto_genInv_div_of_rightInverse D
    (tendsto_orderIso_symm_atTop e) hright

/-- The reciprocal form of the generalized/exact inverse comparison. -/
theorem RVPosData.tendsto_orderIso_symm_div_genInv
    {f : ℝ → ℝ} {ρ : ℝ} (D : RVPosData f ρ) (e : ℝ ≃o ℝ)
    (hright : ∀ᶠ y in atTop, f (e.symm y) = y) :
    Tendsto (fun y => e.symm y / D.genInv y) atTop (𝓝 1) := by
  have h := (RVPosData.tendsto_genInv_div_orderIso_symm D e hright).inv₀ one_ne_zero
  simpa only [inv_div, inv_one] using h

/-- An exact order-isomorphism inverse is regularly varying with reciprocal
index. Continuity, monotonicity and Potter estimates are not additional
hypotheses: the comparison is with the generalized inverse already supplied by
`D`. -/
theorem RVPosData.regularlyVaryingAtTop_orderIso_symm
    {f : ℝ → ℝ} {ρ : ℝ} (D : RVPosData f ρ) (e : ℝ ≃o ℝ)
    (hright : ∀ᶠ y in atTop, f (e.symm y) = y) :
    RegularlyVaryingAtTop (fun y => e.symm y) (1 / ρ) := by
  exact D.regularlyVaryingAtTop_genInv.of_tendsto_div
    (RVPosData.tendsto_orderIso_symm_div_genInv D e hright)

/-- The `ρ`-power of the exact inverse is regularly varying of index one. -/
theorem RVPosData.regularlyVaryingAtTop_orderIso_symm_rpow
    {f : ℝ → ℝ} {ρ : ℝ} (D : RVPosData f ρ) (e : ℝ ≃o ℝ)
    (hright : ∀ᶠ y in atTop, f (e.symm y) = y) :
    RegularlyVaryingAtTop (fun y => (e.symm y) ^ ρ) 1 := by
  have hpos : ∀ᶠ y in atTop, 0 < e.symm y :=
    (tendsto_orderIso_symm_atTop e).eventually (eventually_gt_atTop 0)
  have hpow := (RVPosData.regularlyVaryingAtTop_orderIso_symm D e hright).rpow hpos (a := ρ)
  rwa [one_div_mul_cancel D.pos_index.ne'] at hpow

/-- **The exact inverse factor is slowly varying.** For an exact scale of
index `ρ > 0`, `n / H(n)^ρ` has index zero, where `H = e.symm`. -/
theorem RVPosData.slowlyVarying_id_div_orderIso_symm_rpow
    {f : ℝ → ℝ} {ρ : ℝ} (D : RVPosData f ρ) (e : ℝ ≃o ℝ)
    (hright : ∀ᶠ y in atTop, f (e.symm y) = y) :
    SlowlyVaryingAtTop (fun y => y / (e.symm y) ^ ρ) := by
  have hpow := RVPosData.regularlyVaryingAtTop_orderIso_symm_rpow D e hright
  have hmul := (regularlyVaryingAtTop_rpow (1 : ℝ)).mul hpow.inv
  rw [show (1 : ℝ) + -1 = 0 by ring] at hmul
  simpa only [SlowlyVaryingAtTop, Real.rpow_one, div_eq_mul_inv] using hmul

/-- The ratio-one form of slow variation for the exact inverse factor. -/
theorem RVPosData.tendsto_id_div_orderIso_symm_rpow_ratio
    {f : ℝ → ℝ} {ρ : ℝ} (D : RVPosData f ρ) (e : ℝ ≃o ℝ)
    (hright : ∀ᶠ y in atTop, f (e.symm y) = y)
    {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun y =>
      ((lam * y) / (e.symm (lam * y)) ^ ρ) / (y / (e.symm y) ^ ρ))
      atTop (𝓝 1) := by
  simpa only [Real.rpow_zero] using
    (RVPosData.slowlyVarying_id_div_orderIso_symm_rpow D e hright).2 lam hlam

end PercLib.CriticalLRP.I115ExactInverse

#print axioms PercLib.CriticalLRP.I115ExactInverse.tendsto_orderIso_atTop
#print axioms PercLib.CriticalLRP.I115ExactInverse.tendsto_orderIso_symm_atTop
#print axioms PercLib.CriticalLRP.I115ExactInverse.RVPosData.tendsto_genInv_div_orderIso_symm
#print axioms PercLib.CriticalLRP.I115ExactInverse.RVPosData.tendsto_orderIso_symm_div_genInv
#print axioms PercLib.CriticalLRP.I115ExactInverse.RVPosData.regularlyVaryingAtTop_orderIso_symm
#print axioms
  PercLib.CriticalLRP.I115ExactInverse.RVPosData.regularlyVaryingAtTop_orderIso_symm_rpow
#print axioms PercLib.CriticalLRP.I115ExactInverse.RVPosData.slowlyVarying_id_div_orderIso_symm_rpow
#print axioms
  PercLib.CriticalLRP.I115ExactInverse.RVPosData.tendsto_id_div_orderIso_symm_rpow_ratio
