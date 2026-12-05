/-
Integration source:
smx9ymoo4 m7/src/Ultramath/M7/I514Critical.lean.
Production base 02feb438; remaining named source inputs stay explicit.
-/

/-
Source: Hutchcroft, Proposition I.5.2 (paper-tex.txt:1542--1569) and the
proof of Proposition I.5.14 (paper-tex.txt:2218--2240).  The remaining
`DirectionalGyrationLower` input is precisely the static inline comparison
in the Cases 2 and 3 proof of I.5.2 (paper-tex.txt:2031--2041).

This module only connects the reviewed I.5.2 limits to the two predecessor
inputs used by the I.5.14 Gaussian assembly.  It does not prove the static
comparison or assemble Proposition I.5.14.
-/

module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I514Assembly.SourceAssembly
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I52Uniform.Directional

/-! # I.5.2 predecessors for the Gaussian I.5.14 assembly -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace PercLib.CriticalLRP.I514

open PercLib.CriticalLRP
open PercLib.CriticalLRP.Analysis
open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.I57Uniform

noncomputable section

/-- In HD(2)/HD(3), the reviewed uniform I.5.2 package gives the exact
second-moment RV predecessor required by I.5.14.  For `α > 2` it uses the
short-range limit and for `α = 2` the logarithmic limit; in either case the
I.5.2 index `max {2α, 2+α}` is `2α`.  The only input beyond criticality is
the static directional-versus-radial comparison from the proof of I.5.2. -/
theorem secondMoment_rv_HD23_of_directionalLower
    (M : SourceModelData) (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) (hα2 : 2 ≤ M.α)
    (hLower : DirectionalGyrationLower M u) :
    RegularlyVaryingAtTop
      (fun r => (M2.displacementMoment M 1 r u).toReal) (2 * M.α) := by
  have hHD : HD M := Or.inr hreg
  have hmax : max (2 * M.α) (2 + M.α) = 2 * M.α := max_eq_left (by linarith)
  by_cases hgt : 2 < M.α
  · obtain ⟨-, -, hrv, -, -⟩ :=
      I52Uniform.SourceModelData.directional_gt_of_HD
        M hHD hsub htop hu (fun _ => hLower) hgt
    rwa [hmax] at hrv
  · have heq : M.α = 2 := le_antisymm (le_of_not_gt hgt) hα2
    have hrv := (I52Uniform.SourceModelData.directional_two_of_HD
      M hHD hsub htop hu (fun _ => hLower) heq).1
    rwa [hmax] at hrv

/-- The exact family-shaped `hSecond` premise of the I.5.14 Gaussian assembly,
reduced to the earlier static I.5.2 comparison rather than assumed anew. -/
theorem secondMoment_rv_HD23_family_of_directionalLower
    (M : SourceModelData) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) {u : Fin M.d → ℝ} (hu : u ≠ 0)
    (hα2 : 2 ≤ M.α)
    (hLower : (M.Case2HD ∨ M.Case3HD) → DirectionalGyrationLower M u) :
    (M.Case2HD ∨ M.Case3HD) →
      RegularlyVaryingAtTop
        (fun r => (M2.displacementMoment M 1 r u).toReal) (2 * M.α) := by
  intro hreg
  exact secondMoment_rv_HD23_of_directionalLower
    M hreg hsub htop hu hα2 (hLower hreg)

/-- At the critical exponent `α = 2`, the nonzero normalized I.5.2 limit
`F₁ / (r² log r G) → 2Q` implies `r²G/F₁ → 0`.  Here `Q` is the actual
source-unit-ball directional moment, including its factor of two; no generic
regular-variation-at-index-zero argument is used. -/
theorem gaussian_scale_zero_critical_HD23_of_directionalLower
    (M : SourceModelData) (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) (hαeq : M.α = 2)
    (hLower : DirectionalGyrationLower M u) :
    Tendsto (fun r : ℝ => r ^ 2 * (M.cutMoment 1 r).toReal /
      (M2.displacementMoment M 1 r u).toReal) atTop (𝓝 0) := by
  have hlog := (I52Uniform.SourceModelData.directional_two_of_HD
    M (Or.inr hreg) hsub htop hu (fun _ => hLower) hαeq).2.2
  have hQ : 0 < M2.DirectionalCovariance.sourceBallMoment M.S u :=
    M2.DirectionalCovariance.sourceBallMoment_pos M.S (by
      have hd := M.hd
      omega) hu
  apply gaussian_scale_zero_of_log_normalized
    (L := 2 * M2.DirectionalCovariance.sourceBallMoment M.S u)
    (mul_ne_zero (by norm_num) hQ.ne')
  simpa only [Real.rpow_two] using hlog

/-- Both Gaussian predecessor hypotheses in their literal I.5.14 shapes.  The
first conjunct is `hSecond`; the second is `hqCritical`.  They share one
smaller, source-matched I.5.2 predecessor rather than being independent
assumptions. -/
theorem gaussian_HD23_predecessors_of_directionalLower
    (M : SourceModelData) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) {u : Fin M.d → ℝ} (hu : u ≠ 0)
    (hα2 : 2 ≤ M.α)
    (hLower : (M.Case2HD ∨ M.Case3HD) → DirectionalGyrationLower M u) :
    ((M.Case2HD ∨ M.Case3HD) →
      RegularlyVaryingAtTop
        (fun r => (M2.displacementMoment M 1 r u).toReal) (2 * M.α)) ∧
    ((M.Case2HD ∨ M.Case3HD) → M.α = 2 →
      Tendsto (fun r : ℝ => r ^ 2 * (M.cutMoment 1 r).toReal /
        (M2.displacementMoment M 1 r u).toReal) atTop (𝓝 0)) := by
  refine ⟨secondMoment_rv_HD23_family_of_directionalLower
    M hsub htop hu hα2 hLower, ?_⟩
  intro hreg hαeq
  exact gaussian_scale_zero_critical_HD23_of_directionalLower
    M hreg hsub htop hu hαeq (hLower hreg)

/-- The all-HD+ second-moment RV input with the previous detached `hSecond`
premise replaced by the genuine static I.5.2 predecessor. -/
theorem secondMoment_rv_gaussian_of_HDplus_of_directionalLower
    (M : SourceModelData) (hreg : HDplus M)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) (hα2 : 2 ≤ M.α)
    (hLower : (M.Case2HD ∨ M.Case3HD) → DirectionalGyrationLower M u) :
    RegularlyVaryingAtTop
      (fun r => (M2.displacementMoment M 1 r u).toReal) (2 * M.α) := by
  exact secondMoment_rv_gaussian_of_HDplus M hreg hsub htop hu hα2
    (secondMoment_rv_HD23_family_of_directionalLower
      M hsub htop hu hα2 hLower)

end
end PercLib.CriticalLRP.I514

#print axioms PercLib.CriticalLRP.I514.secondMoment_rv_HD23_of_directionalLower
#print axioms PercLib.CriticalLRP.I514.secondMoment_rv_HD23_family_of_directionalLower
#print axioms PercLib.CriticalLRP.I514.gaussian_scale_zero_critical_HD23_of_directionalLower
#print axioms PercLib.CriticalLRP.I514.gaussian_HD23_predecessors_of_directionalLower
#print axioms PercLib.CriticalLRP.I514.secondMoment_rv_gaussian_of_HDplus_of_directionalLower
