/-
Accepted and independently rebuilt from Ultramath `smx46t47y`, member `m8`.
Production review base `36813bdb36aeaf88c9f2b15d6e8e105d0373cdb2`;
reviewed scratch source `.ultramath/smx46t47y/m8/Scaling.lean`.

Source: Tom Hutchcroft, *Critical long-range percolation I: High effective dimension*,
arXiv:2508.18807v1, Definition I.5.16 and the proof of Proposition I.5.30.
This file proves the stopped-transition-kernel scaling identity.  It does not construct
the Levy semigroup and does not assert the derivative identity (I.5.43).
-/
module

public import PercLib.CriticalLRP.Analysis.TreeRecurrence.Basic
public import PercLib.CriticalLRP.LevyAnalysis.LevyScaling

/-!
# Stopped-kernel and spatial-tree scaling

The process self-similarity premise remains explicit. The time substitution,
product-Haar substitution, tree-edge count and monomial exponent calculation
are proved without assuming the recurrence.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

namespace PercLib.CriticalLRP.TreeRecurrence

open MeasureTheory Set
open scoped Topology

/-- The time substitution in the proof of Proposition I.5.30.  Here `p lam t x` is
`p^lam_t(0,x)` and `a` is `alpha min 2`.  The premise is precisely the transition-density
identity `p^1_t(0,x) = lam^d p^lam_(lam^a t)(0,lam*x)`; the conclusion retains both the
stopped exponential clock and the source's `lam^(d-a)` prefactor. -/
theorem stoppedKernel_eq_of_transition_scaling
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ → ℝ → E → ℝ) (a lam : ℝ) (hlam : 0 < lam) (x : E)
    (hprocess : ∀ (t : ℝ) (y : E),
      p 1 t y = lam ^ (Module.finrank ℝ E : ℝ) * p lam (lam ^ a * t) (lam • y)) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-t) * p 1 t x) =
      lam ^ ((Module.finrank ℝ E : ℝ) - a) *
        ∫ s in Ioi (0 : ℝ), Real.exp (-(lam ^ (-a)) * s) * p lam s (lam • x) := by
  let b : ℝ := lam ^ (-a)
  let c : ℝ := lam ^ a
  have hc : 0 < c := Real.rpow_pos_of_pos hlam _
  change (∫ t in Ioi (0 : ℝ), Real.exp (-t) * p 1 t x) = _
  have hchange := integral_comp_mul_left_Ioi'
    (fun s : ℝ => Real.exp (-b * s) * p lam s (lam • x)) 0 hc
  simp only [mul_zero, smul_eq_mul] at hchange
  have hbc : b * c = 1 := by
    dsimp [b, c]
    rw [← Real.rpow_add hlam]
    simp
  have hcoef : lam ^ ((Module.finrank ℝ E : ℝ) - a) * c =
      lam ^ (Module.finrank ℝ E : ℝ) := by
    dsimp [c]
    rw [← Real.rpow_add hlam]
    congr 1
    ring
  change _ = lam ^ ((Module.finrank ℝ E : ℝ) - a) *
    ∫ s in Ioi (0 : ℝ), Real.exp (-b * s) * p lam s (lam • x)
  rw [← hchange, ← mul_assoc, hcoef]
  rw [← MeasureTheory.integral_const_mul]
  apply integral_congr_ae
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  have hexp : -b * (c * t) = -t := by
    calc
      -b * (c * t) = -(b * c) * t := by ring
      _ = -t := by rw [hbc]; ring
  rw [hexp]
  rw [hprocess t x]
  dsimp [c]
  ring

/-- Scalar multiplication commutes with adjoining the root. -/
theorem rootExtend_smul_apply {E : Type*} [Zero E] [SMulZeroClass ℝ E] {k : ℕ}
    (c : ℝ) (x : Fin k → E) (i : Fin (k + 1)) :
    rootExtend (c • x) i = c • rootExtend x i := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- Spatial substitution for the actual ordered-tree diagrams with coordinate-monomial
weights. `Q lam` is the stopped transition kernel without its outer scale factor. The
premise `hkernel` is the pointwise conclusion proved by
`stoppedKernel_eq_of_transition_scaling`; the conclusion is the exact `hscale` input to
`spatial_recurrence_of_scaling`, with exponent `-(p+a*k)`. -/
theorem spatialIntegral_eq_scaled_parametricIntegral_of_kernel_scaling
    {d k : ℕ} (G : SimpleGraph (Fin (k + 1))) (hG : G.IsTree)
    (κ : (Fin d → ℝ) → ℝ) (Q : ℝ → (Fin d → ℝ) → ℝ)
    (w : Fin k → Fin d → ℕ) (p : ℕ) (hp : ∑ i, monomialDegree (w i) = p)
    (a lam : ℝ) (hlam : 0 < lam)
    (hkernel : ∀ z, κ z = lam ^ ((d : ℝ) - a) * Q lam (lam • z)) :
    spatialIntegral G κ (fun i => coordinateMonomial (w i)) (piLebesgue d k) =
      lam ^ (-(p : ℝ) - a * (k : ℝ)) *
        parametricIntegral G Q (fun i => coordinateMonomial (w i))
          (piLebesgue d k) lam := by
  let P : Fin k → (Fin d → ℝ) → ℝ := fun i => coordinateMonomial (w i)
  have hpoint (z : Fin k → (Fin d → ℝ)) :
      spatialIntegrand G κ P (lam⁻¹ • z) =
        (lam ^ ((d : ℝ) - a)) ^ k * (lam⁻¹) ^ p *
          parametricIntegrand G Q P lam z := by
    have hedge (e : Fin (k + 1) × Fin (k + 1)) :
        κ (rootExtend (lam⁻¹ • z) e.1 - rootExtend (lam⁻¹ • z) e.2) =
          lam ^ ((d : ℝ) - a) * Q lam (rootExtend z e.1 - rootExtend z e.2) := by
      rw [rootExtend_smul_apply, rootExtend_smul_apply, ← smul_sub,
        hkernel, smul_inv_smul₀ hlam.ne']
    simp only [spatialIntegrand, parametricIntegrand]
    simp_rw [hedge]
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const, card_orderedEdges_of_isTree hG]
    change (lam ^ ((d : ℝ) - a)) ^ k * _ * ∏ i, P i ((lam⁻¹ • z) i) =
      (lam ^ ((d : ℝ) - a)) ^ k * (lam⁻¹) ^ p *
        ((∏ e ∈ orderedEdges G, Q lam (rootExtend z e.1 - rootExtend z e.2)) *
          ∏ i, P i (z i))
    have hw := coordinateMonomial_prod_smul w lam⁻¹ z
    rw [hp] at hw
    change (∏ i, P i ((lam⁻¹ • z) i)) = (lam⁻¹) ^ p * ∏ i, P i (z i) at hw
    rw [hw]
    ring
  have hfin : Module.finrank ℝ (Fin k → (Fin d → ℝ)) = k * d := by
    rw [Module.finrank_pi_fintype]
    simp
  let _ : (piLebesgue d k).IsAddHaarMeasure := by
    unfold piLebesgue
    exact { lt_top_of_isCompact := fun _ hK => IsCompact.measure_lt_top hK }
  have haar := Measure.integral_comp_inv_smul_of_nonneg (piLebesgue d k)
    (spatialIntegrand G κ P) hlam.le
  rw [hfin, smul_eq_mul] at haar
  have hL : (lam ^ ((d : ℝ) - a)) ^ k = lam ^ ((k : ℝ) * ((d : ℝ) - a)) := by
    calc
      (lam ^ ((d : ℝ) - a)) ^ k = (lam ^ ((d : ℝ) - a)) ^ (k : ℝ) :=
        (Real.rpow_natCast _ _).symm
      _ = lam ^ (((d : ℝ) - a) * (k : ℝ)) := (Real.rpow_mul hlam.le _ _).symm
      _ = lam ^ ((k : ℝ) * ((d : ℝ) - a)) := by congr 1; ring
  have hInv : (lam⁻¹) ^ p = lam ^ (-(p : ℝ)) := by
    calc
      (lam⁻¹) ^ p = (lam⁻¹) ^ (p : ℝ) := (Real.rpow_natCast _ _).symm
      _ = (lam ^ (p : ℝ))⁻¹ := Real.inv_rpow hlam.le _
      _ = lam ^ (-(p : ℝ)) := (Real.rpow_neg hlam.le _).symm
  have hfactor : (lam ^ ((d : ℝ) - a)) ^ k * (lam⁻¹) ^ p =
      lam ^ ((k * d : ℕ) : ℝ) * lam ^ (-(p : ℝ) - a * (k : ℝ)) := by
    rw [hL, hInv, ← Real.rpow_add hlam, ← Real.rpow_add hlam]
    congr 1
    push_cast
    ring
  have hint : lam ^ (k * d) * spatialIntegral G κ P (piLebesgue d k) =
      lam ^ (k * d) * (lam ^ (-(p : ℝ) - a * (k : ℝ)) *
        parametricIntegral G Q P (piLebesgue d k) lam) := by
    calc
      lam ^ (k * d) * spatialIntegral G κ P (piLebesgue d k) =
          ∫ z, spatialIntegrand G κ P (lam⁻¹ • z) ∂piLebesgue d k := haar.symm
      _ = ∫ z, (lam ^ ((d : ℝ) - a)) ^ k * (lam⁻¹) ^ p *
          parametricIntegrand G Q P lam z ∂piLebesgue d k := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hpoint
      _ = (lam ^ ((d : ℝ) - a)) ^ k * (lam⁻¹) ^ p *
          parametricIntegral G Q P (piLebesgue d k) lam := by
        unfold parametricIntegral
        simp only [MeasureTheory.integral_const_mul]
      _ = lam ^ (k * d) * (lam ^ (-(p : ℝ) - a * (k : ℝ)) *
          parametricIntegral G Q P (piLebesgue d k) lam) := by
        rw [← Real.rpow_natCast lam (k * d), hfactor, Real.rpow_natCast, mul_assoc]
  exact mul_left_cancel₀ (pow_ne_zero (k * d) hlam.ne') hint

/-- At parameter one the parametric stopped kernel agrees with the original kernel. -/
theorem stoppedKernel_one {d : ℕ} (p : ℝ → ℝ → (Fin d → ℝ) → ℝ) (a : ℝ) :
    (fun x => ∫ t in Ioi (0 : ℝ), Real.exp (-t) * p 1 t x) =
      (fun x => ∫ s in Ioi (0 : ℝ), Real.exp (-((1 : ℝ) ^ (-a)) * s) *
        p 1 s ((1 : ℝ) • x)) := by
  funext x
  simp

/-- The full scaling identity behind (I.5.42), expressed with the actual exponentially
stopped transition densities. The only process-level premise is the self-similarity of
`p`; the time change, spatial Haar change, edge count and coordinate-monomial homogeneity
are proved. For `alpha < 2`, set `a = alpha`; for `alpha >= 2`, set `a = 2`. -/
theorem spatialIntegral_stopped_scaling_of_transition_scaling
    {d k : ℕ} (G : SimpleGraph (Fin (k + 1))) (hG : G.IsTree)
    (density : ℝ → ℝ → (Fin d → ℝ) → ℝ)
    (w : Fin k → Fin d → ℕ) (p : ℕ) (hp : ∑ i, monomialDegree (w i) = p)
    (a : ℝ)
    (hprocess : ∀ {lam : ℝ}, 0 < lam → ∀ (t : ℝ) (y : Fin d → ℝ),
      density 1 t y = lam ^ (d : ℝ) * density lam (lam ^ a * t) (lam • y)) :
    ∀ lam : ℝ, 0 < lam →
      spatialIntegral G (fun x => ∫ t in Ioi (0 : ℝ), Real.exp (-t) * density 1 t x)
        (fun i => coordinateMonomial (w i)) (piLebesgue d k) =
      lam ^ (-(p : ℝ) - a * (k : ℝ)) *
        parametricIntegral G
          (fun lam x => ∫ s in Ioi (0 : ℝ), Real.exp (-(lam ^ (-a)) * s) * density lam s x)
          (fun i => coordinateMonomial (w i)) (piLebesgue d k) lam := by
  intro lam hlam
  apply spatialIntegral_eq_scaled_parametricIntegral_of_kernel_scaling G hG _ _ w p hp a lam hlam
  intro z
  simpa only [Module.finrank_fin_fun] using
    stoppedKernel_eq_of_transition_scaling density a lam hlam z (fun t y => by
      simpa only [Module.finrank_fin_fun] using hprocess hlam t y)

/-- A genuine stable-process non-vacuity check: the Cauchy semigroup in one dimension,
whose density is `t / (pi * (t^2+x^2))` for `t>0`, satisfies the premise at `a=1`.
This is a non-degenerate check of substitution, not an identification with the source's
truncated `Pi_lam` semigroup. -/
theorem cauchyDensity_transition_scaling (lam : ℝ) (hlam : 0 < lam) (t x : ℝ) :
    t / (Real.pi * (t ^ 2 + x ^ 2)) =
      lam ^ (Module.finrank ℝ ℝ : ℝ) *
        ((lam ^ (1 : ℝ) * t) /
          (Real.pi * ((lam ^ (1 : ℝ) * t) ^ 2 + (lam • x) ^ 2))) := by
  simp only [Module.finrank_self, Nat.cast_one, Real.rpow_one, smul_eq_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlam' : lam ≠ 0 := hlam.ne'
  field_simp

/-- Full non-vacuity of the process-to-tree theorem: a one-edge diagram in one spatial
coordinate with quadratic weight, driven by the genuine symmetric 1-stable Cauchy semigroup.
No claim is made that this independent-parameter semigroup is the source's truncated `Pi_lam`
semigroup; it is an analytic witness for the scaling and substitution interface. -/
example (lam : ℝ) (hlam : 0 < lam) :
    let density : ℝ → ℝ → (Fin 1 → ℝ) → ℝ := fun _ t y =>
      t / (Real.pi * (t ^ 2 + (y 0) ^ 2))
    spatialIntegral (SimpleGraph.pathGraph 2)
        (fun x => ∫ t in Ioi (0 : ℝ), Real.exp (-t) * density 1 t x)
        (fun _ : Fin 1 => coordinateMonomial (fun _ : Fin 1 => 2)) (piLebesgue 1 1) =
      lam ^ (-(2 : ℝ) - (1 : ℝ) * ((1 : ℕ) : ℝ)) *
        parametricIntegral (SimpleGraph.pathGraph 2)
          (fun (lam : ℝ) (x : Fin 1 → ℝ) =>
            ∫ s in Ioi (0 : ℝ), Real.exp (-(lam ^ (-(1 : ℝ))) * s) * density lam s x)
          (fun _ : Fin 1 => coordinateMonomial (fun _ : Fin 1 => 2))
          (piLebesgue 1 1) lam := by
  dsimp only
  refine spatialIntegral_stopped_scaling_of_transition_scaling
    (SimpleGraph.pathGraph 2) pathGraph_two_isTree
    (fun (_ : ℝ) (t : ℝ) (y : Fin 1 → ℝ) => t / (Real.pi * (t ^ 2 + (y 0) ^ 2)))
    (fun (_ : Fin 1) (_ : Fin 1) => 2) 2 ?_ 1 ?_ lam hlam
  · simp [monomialDegree]
  · intro lam' hlam' t y
    simpa only [Pi.smul_apply, smul_eq_mul, Module.finrank_self, Nat.cast_one] using
      cauchyDensity_transition_scaling lam' hlam' t (y 0)

end PercLib.CriticalLRP.TreeRecurrence

open PercLib.CriticalLRP.TreeRecurrence
#print axioms stoppedKernel_eq_of_transition_scaling
#print axioms rootExtend_smul_apply
#print axioms spatialIntegral_eq_scaled_parametricIntegral_of_kernel_scaling
#print axioms stoppedKernel_one
#print axioms spatialIntegral_stopped_scaling_of_transition_scaling
#print axioms cauchyDensity_transition_scaling
