/-
Directional-to-radial moment bridge from `smx5l86pc`, member `m4`.
Production base: `feecd8b27a6bd68d38c4a6e5b4af972c523ec78c`.
-/

module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.DirectionalCovariance

/-!
# Coordinate-basis directional and radial second moments

This file proves the exact directional decomposition of the gyration numerator
and derives the radial covariance asymptotics from the directional inputs.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology Matrix MatrixOrder RealInnerProductSpace

namespace PercLib.CriticalLRP.Orchestration.M2.DirectionalCovariance

open PercLib.CriticalLRP.Analysis

/-- Pairing with a coordinate basis vector extracts that coordinate. -/
theorem dot_coordinate_basis {d : ℕ} (y : Fin d → ℝ) (i : Fin d) :
    dot y (Pi.single i 1) = y i := by
  classical
  simp [dot, Pi.single_apply, mul_ite, Finset.sum_ite_eq']

/-- The radial gyration numerator is the finite sum of the second directional
moments in the coordinate basis, exactly in `ℝ≥0∞` and without finiteness
assumptions. -/
theorem gyrationMoment_eq_sum_coordinate_displacementMoment
    (M : SourceModelData) (r : ℝ) :
    gyrationMoment M r =
      ∑ i : Fin M.d, displacementMoment M 1 r (Pi.single i 1) := by
  classical
  rw [gyrationMoment_eq_tsum]
  simp only [displacementMoment_eq_tsum]
  calc
    (∑' y : M.V, ENNReal.ofReal (dot (toVec y) (toVec y)) * cutTwoPointE M r y) =
        ∑' y : M.V, ∑ i : Fin M.d,
          ENNReal.ofReal ((dot (toVec y) (Pi.single i 1)) ^ (2 * 1)) *
            cutTwoPointE M r y := by
      apply tsum_congr
      intro y
      have hsum : dot (toVec y) (toVec y) =
          ∑ i : Fin M.d, (dot (toVec y) (Pi.single i 1)) ^ (2 * 1) := by
        simp only [dot_coordinate_basis, Nat.mul_one, pow_two]
        rfl
      rw [hsum, ENNReal.ofReal_sum_of_nonneg]
      · rw [Finset.sum_mul]
      · intro i hi
        exact pow_two_mul_nonneg 1
    _ = ∑' y : M.V, ∑' i : Fin M.d,
          ENNReal.ofReal ((dot (toVec y) (Pi.single i 1)) ^ (2 * 1)) *
            cutTwoPointE M r y := by
      apply tsum_congr
      intro y
      rw [tsum_fintype]
    _ = ∑' i : Fin M.d, ∑' y : M.V,
          ENNReal.ofReal ((dot (toVec y) (Pi.single i 1)) ^ (2 * 1)) *
            cutTwoPointE M r y := ENNReal.tsum_comm
    _ = ∑ i : Fin M.d, ∑' y : M.V,
          ENNReal.ofReal ((dot (toVec y) (Pi.single i 1)) ^ (2 * 1)) *
            cutTwoPointE M r y := tsum_fintype _

/-- When every coordinate second moment is finite, the real radial numerator
is exactly the sum of the real coordinate moments. -/
theorem gyrationMoment_toReal_eq_sum_coordinate_displacementMoment
    (M : SourceModelData) (r : ℝ)
    (hfin : ∀ i : Fin M.d, displacementMoment M 1 r (Pi.single i 1) ≠ ⊤) :
    (gyrationMoment M r).toReal =
      ∑ i : Fin M.d, (displacementMoment M 1 r (Pi.single i 1)).toReal := by
  rw [gyrationMoment_eq_sum_coordinate_displacementMoment]
  exact ENNReal.toReal_sum (fun i hi => hfin i)

/-- The coordinate-basis directional source-ball moments sum to the radial
source-ball moment. -/
theorem sum_sourceBallMoment_coordinate_basis {d : ℕ}
    (S : SourceNormData d) (hd : 0 < d) :
    (∑ i : Fin d, sourceBallMoment S (Pi.single i 1)) =
      sourceBallRadialMoment S := by
  classical
  rw [← sourceBallMatrix_trace S hd]
  apply Finset.sum_congr rfl
  intro i hi
  unfold sourceBallMoment sourceBallMatrix
  change (∫ y in sourceUnitBall S, dot y (Pi.single i 1) ^ 2) =
    ∫ y in sourceUnitBall S, y i * y i
  congr 1
  funext y
  rw [dot_coordinate_basis]
  ring

/-- A common-weight asymptotic for every positive-coefficient coordinate
second moment proves the corresponding radial gyration asymptotic.  Eventual
finiteness is derived from the positive coordinate limits. -/
theorem tendsto_gyrationMoment_div_of_coordinate_moments
    (M : SourceModelData) {W : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hF : ∀ i : Fin M.d, Tendsto
      (fun r => (displacementMoment M 1 r (Pi.single i 1)).toReal / W r) atTop
      (𝓝 (a * sourceBallMoment M.S (Pi.single i 1)))) :
    Tendsto (fun r => (gyrationMoment M r).toReal / W r) atTop
      (𝓝 (a * sourceBallRadialMoment M.S)) := by
  classical
  have hd : 0 < M.d := by
    have hd' := M.hd
    omega
  have hfin : ∀ᶠ r in atTop, ∀ i : Fin M.d,
      displacementMoment M 1 r (Pi.single i 1) ≠ ⊤ := by
    apply Filter.eventually_all.mpr
    intro i
    apply eventually_ne_top_of_tendsto_toReal_div_pos _ (hF i)
    apply mul_pos ha
    apply sourceBallMoment_pos M.S hd
    intro hzero
    have hi := congrFun hzero i
    simp at hi
  have hsum := tendsto_finsetSum Finset.univ
    (fun i hi => hF i)
  have hcongr : Tendsto
      (fun r => ∑ i : Fin M.d,
        (displacementMoment M 1 r (Pi.single i 1)).toReal / W r) atTop
      (𝓝 (∑ i : Fin M.d, a * sourceBallMoment M.S (Pi.single i 1))) := hsum
  have hmain : Tendsto (fun r => (gyrationMoment M r).toReal / W r) atTop
      (𝓝 (∑ i : Fin M.d, a * sourceBallMoment M.S (Pi.single i 1))) := by
    apply hcongr.congr'
    filter_upwards [hfin] with r hr
    rw [← Finset.sum_div, ← gyrationMoment_toReal_eq_sum_coordinate_displacementMoment M r hr]
  rw [← Finset.mul_sum, sum_sourceBallMoment_coordinate_basis M.S hd] at hmain
  exact hmain

/-- In the source's `α < 2` normalization, the directional asymptotics imply
the radial asymptotic: no independent radial hypothesis is needed. -/
theorem tendsto_gyrationMoment_of_directional_asymptotic_lt
    (M : SourceModelData) {c : ℝ} (hc : 0 < c) (hα : M.α < 2)
    (hF : ∀ u : Fin M.d → ℝ, Tendsto
      (fun r => (displacementMoment M 1 r u).toReal / r ^ (2 + M.α)) atTop
      (𝓝 (c * sourceBallMoment M.S u / (2 - M.α)))) :
    Tendsto (fun r => (gyrationMoment M r).toReal / r ^ (2 + M.α)) atTop
      (𝓝 (c * sourceBallRadialMoment M.S / (2 - M.α))) := by
  classical
  have ha : 0 < c / (2 - M.α) := div_pos hc (by linarith)
  have hmain := tendsto_gyrationMoment_div_of_coordinate_moments M
    (W := fun r => r ^ (2 + M.α)) ha (fun i => by
      simpa only [div_mul_eq_mul_div] using hF (Pi.single i 1))
  simpa only [div_mul_eq_mul_div] using hmain

/-- Full canonical covariance convergence in the `α < 2` regime from the
source-shaped directional asymptotics alone. -/
theorem tendsto_normalizedCutoffCovariance_of_directional_asymptotic_lt
    (M : SourceModelData) {c : ℝ} (hc : 0 < c) (hα : M.α < 2)
    (hF : ∀ u : Fin M.d → ℝ, Tendsto
      (fun r => (displacementMoment M 1 r u).toReal / r ^ (2 + M.α)) atTop
      (𝓝 (c * sourceBallMoment M.S u / (2 - M.α)))) :
    Tendsto (normalizedCutoffCovariance M) atTop
      (𝓝 (normalizedSourceBallMatrix M.S)) :=
  tendsto_normalizedCutoffCovariance_of_asymptotic_lt M hc hα hF
    (tendsto_gyrationMoment_of_directional_asymptotic_lt M hc hα hF)

/-- Full canonical covariance convergence in the exactly driven `α < 2`
regime from the directional ODE alone. -/
theorem tendsto_normalizedCutoffCovariance_exact_of_directional_lt
    (M : SourceModelData) {c : ℝ} (hc : 0 < c) (hα : M.α < 2)
    (hF : ∀ (u : Fin M.d → ℝ) (r : ℝ), 0 < r → HasDerivAt
      (fun s => (displacementMoment M 1 s u).toReal)
      ((2 * M.α / r) * (displacementMoment M 1 r u).toReal +
        c * r ^ (M.α + 1) * sourceBallMoment M.S u) r) :
    Tendsto (normalizedCutoffCovariance M) atTop
      (𝓝 (normalizedSourceBallMatrix M.S)) :=
  tendsto_normalizedCutoffCovariance_of_directional_asymptotic_lt M hc hα
    (fun u => Gyration.tendsto_div_rpow_of_lt hα (hF u))

/-- In the source's critical `r^4 log r` normalization, the directional
asymptotics imply the radial asymptotic. -/
theorem tendsto_gyrationMoment_of_directional_asymptotic_two
    (M : SourceModelData) {c : ℝ} (hc : 0 < c)
    (hF : ∀ u : Fin M.d → ℝ, Tendsto
      (fun r => (displacementMoment M 1 r u).toReal /
        (r ^ (4 : ℝ) * Real.log r)) atTop (𝓝 (c * sourceBallMoment M.S u))) :
    Tendsto (fun r => (gyrationMoment M r).toReal /
      (r ^ (4 : ℝ) * Real.log r)) atTop
      (𝓝 (c * sourceBallRadialMoment M.S)) :=
  tendsto_gyrationMoment_div_of_coordinate_moments M hc
    (fun i => hF (Pi.single i 1))

/-- Full canonical covariance convergence with the exact `r^4 log r` weight,
from the source-shaped directional asymptotics alone. -/
theorem tendsto_normalizedCutoffCovariance_of_directional_asymptotic_two
    (M : SourceModelData) {c : ℝ} (hc : 0 < c)
    (hF : ∀ u : Fin M.d → ℝ, Tendsto
      (fun r => (displacementMoment M 1 r u).toReal /
        (r ^ (4 : ℝ) * Real.log r)) atTop (𝓝 (c * sourceBallMoment M.S u))) :
    Tendsto (normalizedCutoffCovariance M) atTop
      (𝓝 (normalizedSourceBallMatrix M.S)) :=
  tendsto_normalizedCutoffCovariance_of_asymptotic_two M hc hF
    (tendsto_gyrationMoment_of_directional_asymptotic_two M hc hF)

/-- Full canonical covariance convergence in the exactly driven critical
regime from the directional ODE alone, retaining the `r^4 log r` weight. -/
theorem tendsto_normalizedCutoffCovariance_exact_of_directional_two
    (M : SourceModelData) {c : ℝ} (hc : 0 < c)
    (hF : ∀ (u : Fin M.d → ℝ) (r : ℝ), 0 < r → HasDerivAt
      (fun s => (displacementMoment M 1 s u).toReal)
      ((4 / r) * (displacementMoment M 1 r u).toReal +
        c * r ^ ((2 : ℝ) + 1) * sourceBallMoment M.S u) r) :
    Tendsto (normalizedCutoffCovariance M) atTop
      (𝓝 (normalizedSourceBallMatrix M.S)) :=
  tendsto_normalizedCutoffCovariance_of_directional_asymptotic_two M hc
    (fun u => Gyration.tendsto_div_rpow_log (hF u))

/-- The source-shaped `α < 2` directional asymptotics and first-moment
asymptotic imply the actual squared-gyration asymptotic. -/
theorem tendsto_xi2sq_of_directional_asymptotic_lt
    (M : SourceModelData) (hβ : 0 < (M.betaCrit : ℝ))
    (hαpos : 0 < M.α) (hα : M.α < 2)
    (hF : ∀ u : Fin M.d → ℝ, Tendsto
      (fun r => (displacementMoment M 1 r u).toReal / r ^ (2 + M.α)) atTop
      (𝓝 ((M.α ^ 2 / (M.betaCrit : ℝ)) * sourceBallMoment M.S u /
        (2 - M.α))))
    (hfirst : Tendsto (fun r => (M.cutMoment 1 r).toReal / r ^ M.α) atTop
      (𝓝 (M.α / (M.betaCrit : ℝ)))) :
    Tendsto (fun r => (xi2sq M r).toReal / r ^ (2 : ℝ)) atTop
      (𝓝 (M.α / (2 - M.α) * sourceBallRadialMoment M.S)) := by
  have hc : 0 < M.α ^ 2 / (M.betaCrit : ℝ) :=
    div_pos (sq_pos_of_pos hαpos) hβ
  have hd : 0 < M.d := by
    have hd' := M.hd
    omega
  have hrad := tendsto_gyrationMoment_of_directional_asymptotic_lt M hc hα hF
  have hmain := Gyration.tendsto_xi2sq_of_lt hβ hα
    (sourceBallRadialMoment_pos M.S hd) hαpos hrad hfirst
  have hfun : (fun r => (xi2sq M r).toReal / r ^ (2 : ℝ)) =
      (fun r => (gyrationMoment M r).toReal /
        (r ^ (2 : ℝ) * (M.cutMoment 1 r).toReal)) := by
    funext r
    simp only [xi2sq, ENNReal.toReal_div]
    ring
  rw [hfun]
  exact hmain

/-- The source-shaped critical directional asymptotics and first-moment
asymptotic imply the actual squared-gyration asymptotic, including `log r`. -/
theorem tendsto_xi2sq_of_directional_asymptotic_two
    (M : SourceModelData) (hβ : 0 < (M.betaCrit : ℝ)) (hα : M.α = 2)
    (hF : ∀ u : Fin M.d → ℝ, Tendsto
      (fun r => (displacementMoment M 1 r u).toReal /
        (r ^ (4 : ℝ) * Real.log r)) atTop
      (𝓝 ((4 / (M.betaCrit : ℝ)) * sourceBallMoment M.S u)))
    (hfirst : Tendsto (fun r => (M.cutMoment 1 r).toReal / r ^ M.α) atTop
      (𝓝 (M.α / (M.betaCrit : ℝ)))) :
    Tendsto (fun r => (xi2sq M r).toReal / (r ^ (2 : ℝ) * Real.log r)) atTop
      (𝓝 (M.α * sourceBallRadialMoment M.S)) := by
  have hc : 0 < 4 / (M.betaCrit : ℝ) := div_pos (by norm_num) hβ
  have hd : 0 < M.d := by
    have hd' := M.hd
    omega
  have hrad := tendsto_gyrationMoment_of_directional_asymptotic_two M hc hF
  have hfirst_two : Tendsto (fun r => (M.cutMoment 1 r).toReal / r ^ (2 : ℝ))
      atTop (𝓝 (2 / (M.betaCrit : ℝ))) := by
    simpa only [hα] using hfirst
  have hmain := Gyration.tendsto_xi2sq_of_two hβ
    (sourceBallRadialMoment_pos M.S hd) hrad hfirst_two
  rw [hα]
  have hfun : (fun r => (xi2sq M r).toReal / (r ^ (2 : ℝ) * Real.log r)) =
      (fun r => (gyrationMoment M r).toReal /
        (r ^ (2 : ℝ) * Real.log r * (M.cutMoment 1 r).toReal)) := by
    funext r
    simp only [xi2sq, ENNReal.toReal_div]
    ring
  rw [hfun]
  exact hmain

end PercLib.CriticalLRP.Orchestration.M2.DirectionalCovariance

namespace PercLib.CriticalLRP.Orchestration.M2.DirectionalCovariance

#print axioms dot_coordinate_basis
#print axioms gyrationMoment_eq_sum_coordinate_displacementMoment
#print axioms gyrationMoment_toReal_eq_sum_coordinate_displacementMoment
#print axioms sum_sourceBallMoment_coordinate_basis
#print axioms tendsto_gyrationMoment_div_of_coordinate_moments
#print axioms tendsto_gyrationMoment_of_directional_asymptotic_lt
#print axioms tendsto_normalizedCutoffCovariance_of_directional_asymptotic_lt
#print axioms tendsto_normalizedCutoffCovariance_exact_of_directional_lt
#print axioms tendsto_gyrationMoment_of_directional_asymptotic_two
#print axioms tendsto_normalizedCutoffCovariance_of_directional_asymptotic_two
#print axioms tendsto_normalizedCutoffCovariance_exact_of_directional_two
#print axioms tendsto_xi2sq_of_directional_asymptotic_lt
#print axioms tendsto_xi2sq_of_directional_asymptotic_two

end PercLib.CriticalLRP.Orchestration.M2.DirectionalCovariance
