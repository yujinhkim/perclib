/-
Integrated from member packet `smx9gn1vj/m6` after coordinator source review
and independent strict compilation. The full member-relative source mapping is
retained in this batch's integration documentation. This is PARTIAL support,
not a FULL numbered-row promotion.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.I530.StableTreeRecurrence.Basic
public import PercLib.CriticalLRP.LevyAnalysis.I535.Source

/-!
# Arbitrary-source stable stopped-kernel tree scaling

This module connects the actual `SourceNormData` stable stopped density from
Lemma I.5.35 to the ordered-tree diagrams of Proposition I.5.30.  The source
norm is not replaced by a Euclidean or ellipsoidal norm.  We prove the exact
cutoff scaling of its real stopped kernel and the resulting all-tree scaling
for arbitrary finite grouped inner-product monomials.

The positive-cutoff derivative and the `κ * 1_B * κ` replacement identity are
not asserted here; they remain the missing inputs to an arbitrary-source
stable recurrence.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex
open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.TreeRecurrence
open scoped ENNReal NNReal Topology Pointwise BigOperators RealInnerProductSpace
open scoped FourierTransform Convolution

namespace PercLib.CriticalLRP.LevyAnalysis.I535.SourceSpace

variable {d : ℕ}

/-- Exact cutoff scaling of the real arbitrary-source stopped kernel.  Unlike
`piLamStoppedFourierDensity_scaling`, this statement concerns the stopped law
whose jump cutoff is measured by the literal, possibly non-Euclidean source
norm. -/
theorem stableScaledKappaEReal_unit_eq_mul_scaled
    (S : SourceNormData d) [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin d)) :
    stableScaledKappaEReal S hα hα2 1 x =
      lam ^ ((d : ℝ) - α) * stableScaledKappaEReal S hα hα2 lam (lam • x) := by
  simp only [stableScaledKappaEReal, stableScaledKappaEJointDensity,
    inv_smul_smul₀ hlam.ne', ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hlam.le _)]
  rw [inv_one, one_smul, Real.one_rpow, ENNReal.ofReal_one, ENNReal.toReal_one,
    one_mul, ← mul_assoc, ← Real.rpow_add hlam]
  have he : (d : ℝ) - α + (α - (d : ℝ)) = 0 := by ring
  rw [he, Real.rpow_zero, one_mul]

/-- All-tree homogeneous scaling for the actual arbitrary-source stable
stopped kernel.  The integration measure is product Lebesgue measure on the
Euclidean coordinate carrier; the cutoff process itself retains `S.ρ`. -/
theorem spatialIntegral_stableSource_tree_scaling
    {k : ℕ} (S : SourceNormData d) [Nonempty (Fin d)]
    {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    {τ : Type*} (s : Finset τ) (v : τ → Fin k)
    (u : τ → EuclideanSpace ℝ (Fin d)) (a : τ → ℕ)
    (p : ℕ) (hp : ∑ q ∈ s, a q = p) {lam : ℝ} (hlam : 0 < lam) :
    let K : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := stableScaledKappaEReal S hα hα2
    let P : Fin k → EuclideanSpace ℝ (Fin d) → ℝ := vertexMonomial s v u a
    spatialIntegral G (K 1) P (Measure.pi fun _ : Fin k => volume) =
      lam ^ (-((p : ℝ) + α * (k : ℝ))) *
        parametricIntegral G K P (Measure.pi fun _ : Fin k => volume) lam := by
  classical
  dsimp only
  let K : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := stableScaledKappaEReal S hα hα2
  let P : Fin k → EuclideanSpace ℝ (Fin d) → ℝ := vertexMonomial s v u a
  apply spatialIntegral_eq_scaled_parametricIntegral_of_stable_kernel_scaling_homogeneous
    G hG (K 1) K (stableVertexMonomialDegree s v a) P p
    ((sum_stableVertexMonomialDegree s v a).trans hp)
  · intro i c z
    exact stableVertexMonomial_smul s v u a i c z
  · exact hlam
  · intro z
    simpa only [finrank_euclideanSpace_fin] using
      stableScaledKappaEReal_unit_eq_mul_scaled S hα hα2 hlam z

/-- Exact cutoff scaling of the literal scaled production source displacement
density.  This uses no choice of a continuous or Fourier representative. -/
theorem sourceStableScaledDisplacementReal_unit_eq_mul_scaled
    (M : SourceModelData) (hα2 : M.α < 2) [Nonempty (Fin M.d)]
    {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin M.d)) :
    sourceStableScaledDisplacementReal M hα2 1 x =
      lam ^ ((M.d : ℝ) - M.α) *
        sourceStableScaledDisplacementReal M hα2 lam (lam • x) := by
  simp only [sourceStableScaledDisplacementReal, inv_smul_smul₀ hlam.ne',
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hlam.le _)]
  rw [inv_one, one_smul, Real.one_rpow, ENNReal.ofReal_one, ENNReal.toReal_one,
    one_mul, ← mul_assoc, ← Real.rpow_add hlam]
  have he : (M.d : ℝ) - M.α + (M.α - (M.d : ℝ)) = 0 := by ring
  rw [he, Real.rpow_zero, one_mul]

/-- All-tree homogeneous scaling for the literal production source
displacement density in the stable regime. -/
theorem spatialIntegral_sourceStableDisplacement_tree_scaling
    (M : SourceModelData) (hα2 : M.α < 2) [Nonempty (Fin M.d)]
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    {τ : Type*} (s : Finset τ) (v : τ → Fin k)
    (u : τ → EuclideanSpace ℝ (Fin M.d)) (a : τ → ℕ)
    (p : ℕ) (hp : ∑ q ∈ s, a q = p) {lam : ℝ} (hlam : 0 < lam) :
    let K : ℝ → EuclideanSpace ℝ (Fin M.d) → ℝ :=
      sourceStableScaledDisplacementReal M hα2
    let P : Fin k → EuclideanSpace ℝ (Fin M.d) → ℝ := vertexMonomial s v u a
    spatialIntegral G (K 1) P (Measure.pi fun _ : Fin k => volume) =
      lam ^ (-((p : ℝ) + M.α * (k : ℝ))) *
        parametricIntegral G K P (Measure.pi fun _ : Fin k => volume) lam := by
  classical
  dsimp only
  let K : ℝ → EuclideanSpace ℝ (Fin M.d) → ℝ :=
    sourceStableScaledDisplacementReal M hα2
  let P : Fin k → EuclideanSpace ℝ (Fin M.d) → ℝ := vertexMonomial s v u a
  apply spatialIntegral_eq_scaled_parametricIntegral_of_stable_kernel_scaling_homogeneous
    G hG (K 1) K (stableVertexMonomialDegree s v a) P p
    ((sum_stableVertexMonomialDegree s v a).trans hp)
  · intro i c z
    exact stableVertexMonomial_smul s v u a i c z
  · exact hlam
  · intro z
    simpa only [finrank_euclideanSpace_fin] using
      sourceStableScaledDisplacementReal_unit_eq_mul_scaled M hα2 hlam z

/-- The unit-cutoff arbitrary-source analytic kernel is almost everywhere the
real representative of the production source displacement density. -/
theorem stableUnitKappaEReal_eq_sourceDisplacementDensity_ae
    (M : SourceModelData) (hα2 : M.α < 2) [Nonempty (Fin M.d)] :
    stableScaledKappaEReal M.S M.hα hα2 1 =ᵐ[volume]
      fun x => (sourceDisplacementDensity (SourceDisplacementRegime.stable hα2) x).toReal := by
  have h := stableScaledKappaEReal_eq_sourceStableScaledDisplacementReal_ae
    M hα2 (lam := 1) one_pos
  filter_upwards [h] with x hx
  rw [hx]
  simp [sourceStableScaledDisplacementReal]

end PercLib.CriticalLRP.LevyAnalysis.I535.SourceSpace
