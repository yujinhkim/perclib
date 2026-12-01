/-
Accepted and independently rebuilt from Ultramath `smx54j170`, member `m6`.
Production review base `deb0ac22d0d6f02ea59b04ca385bde26cf2a619c`;
reviewed scratch source `.ultramath/smx54j170/m6/GtEightLimit.lean`.
-/

module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.NearGtEight
public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.Shifted.Basic
public import PercLib.CriticalLRP.Analysis.MomentRegularVariation

/-!
# The `R → ∞` assembly for Case 2 in dimension greater than eight

The finite-radius near/far estimate is closed at `R = ∞`. Multiplication of
the vanishing far coefficient by the cutoff first moment uses the explicit
hypothesis that this moment is finite. The normalized first-moment
asymptotic supplies that finiteness at every radius through the production
theorem `cutMoment_one_ne_top_of_asymptotic`; no moment finiteness is inferred
from the triangle inequality itself.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false

@[expose] public section

open scoped ENNReal BigOperators Topology

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv Filter

/-- The Case-2 far coefficient tends to zero when `d > 8`. The source norm
factor `q` and both two-point comparison constants are retained verbatim. -/
theorem tendsto_case2FarConst_atTop (M : SourceModelData) (hd : 8 < M.d)
    (C q : ℝ) :
    Tendsto (fun R : ℝ => case2FarConst M C q R) atTop (𝓝 0) := by
  have hdR : (8 : ℝ) < M.d := by exact_mod_cast hd
  have hp : (0 : ℝ) < (M.d : ℝ) - 6 := by linarith
  have he : (6 : ℝ) - M.d = -((M.d : ℝ) - 6) := by ring
  have hpow : Tendsto (fun R : ℝ => R ^ ((6 : ℝ) - M.d)) atTop (𝓝 0) := by
    rw [he]
    exact tendsto_rpow_neg_atTop hp
  simpa only [case2FarConst, mul_zero] using
    hpow.const_mul ((M.d : ℝ) * case2TwoConst M C * (1 + q) ^ 2)

/-- At a finite cutoff first moment, the entire far contribution vanishes as
`R → ∞`. The finiteness hypothesis is necessary for ENNReal multiplication
continuity at the limiting pair `(0, cutMoment)`. -/
theorem tendsto_case2FarTerm_atTop (M : SourceModelData) (hd : 8 < M.d)
    (C q r : ℝ) (hm : M.cutMoment 1 r ≠ ⊤) :
    Tendsto (fun R : ℝ => ENNReal.ofReal (case2FarConst M C q R) *
      M.cutMoment 1 r) atTop (𝓝 0) := by
  have hcoef := ENNReal.tendsto_ofReal (tendsto_case2FarConst_atTop M hd C q)
  simpa using ENNReal.Tendsto.mul_const hcoef
    (b := M.cutMoment 1 r) (Or.inr hm)

/-- **Case 2, `d > 8`, with `R = ∞`.** At a fixed radius with finite cutoff
first moment, the weighted triangle has a uniform bound independent of `r`
and `z`. The proof takes the limit of the actual source-radius near/far
estimate along `R ≥ 2r`; it does not assign a value to `toReal ⊤`. -/
theorem weightedTriangleX_le_gt_eight_sourceBall_of_cutMoment_ne_top
    (M : SourceModelData) (hd : 8 < M.d) {C : ℝ} (hC : 1 ≤ C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (r : ℝ) (z : M.V) (hr : 2 ≤ r) (hz : z ∈ M.ball r)
    (hm : M.cutMoment 1 r ≠ ⊤) :
    weightedTriangleX M r z ≤ ENNReal.ofReal (case2NearConst M C) *
      ENNReal.ofReal (CriticalLRPConv.convConst M.d 4 4 0 0) := by
  let K : ℝ≥0∞ := ENNReal.ofReal (case2NearConst M C) *
    ENNReal.ofReal (CriticalLRPConv.convConst M.d 4 4 0 0)
  let q : ℝ := 1 / (2 * srcLowerUnit M.S)
  have hfar : Tendsto (fun R : ℝ => ENNReal.ofReal (case2FarConst M C q R) *
      M.cutMoment 1 r) atTop (𝓝 0) := tendsto_case2FarTerm_atTop M hd C q r hm
  have hlim : Tendsto (fun R : ℝ => K + ENNReal.ofReal (case2FarConst M C q R) *
      M.cutMoment 1 r) atTop (𝓝 K) := by
    simpa using (tendsto_const_nhds.add hfar :
      Tendsto (fun R : ℝ => K + ENNReal.ofReal (case2FarConst M C q R) *
        M.cutMoment 1 r) atTop (𝓝 (K + 0)))
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (2 * r)] with R hR
  calc
    weightedTriangleX M r z ≤
        ENNReal.ofReal (case2NearConst M C) * case2Near M z R +
          ENNReal.ofReal (case2FarConst M C q R) * M.cutMoment 1 r :=
      weightedTriangleX_le_case2Near_add_far_sourceBall M (by omega) hC hHD
        r R z hr hR hz
    _ ≤ K + ENNReal.ofReal (case2FarConst M C q R) * M.cutMoment 1 r := by
      apply add_le_add _ le_rfl
      exact mul_le_mul le_rfl (case2Near_le_ofReal_convConst_of_gt_eight M hd z R)
        bot_le bot_le

/-- The normalized first-moment asymptotic discharges the only finiteness
side condition in the `R = ∞` assembly. -/
theorem weightedTriangleX_le_gt_eight_sourceBall_of_asymptotic
    (M : SourceModelData) (hd : 8 < M.d) {C : ℝ} (hC : 1 ≤ C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (r : ℝ) (z : M.V) (hr : 2 ≤ r) (hz : z ∈ M.ball r) :
    weightedTriangleX M r z ≤ ENNReal.ofReal (case2NearConst M C) *
      ENNReal.ofReal (CriticalLRPConv.convConst M.d 4 4 0 0) := by
  exact weightedTriangleX_le_gt_eight_sourceBall_of_cutMoment_ne_top
    M hd hC hHD r z hr hz (M.cutMoment_one_ne_top_of_asymptotic hP r)

/-- The second, shifted weighted triangle has the same uniform `d > 8`
bound, by the production affine-reindexing equality. -/
theorem shiftedWeightedTriangleX_le_gt_eight_sourceBall_of_asymptotic
    (M : SourceModelData) (hd : 8 < M.d) {C : ℝ} (hC : 1 ≤ C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (r : ℝ) (z : M.V) (hr : 2 ≤ r) (hz : z ∈ M.ball r) :
    shiftedWeightedTriangleX M r z ≤ ENNReal.ofReal (case2NearConst M C) *
      ENNReal.ofReal (CriticalLRPConv.convConst M.d 4 4 0 0) := by
  rw [shiftedWeightedTriangleX_eq_weightedTriangleX]
  exact weightedTriangleX_le_gt_eight_sourceBall_of_asymptotic M hd hC hHD hP r z hr hz

/-- The two literal sums in the `d > 8` line of Lemma I.5.12, with the
source's normalized first-moment asymptotic and HD upper bound as inputs. -/
theorem weightedTriangles_le_gt_eight_sourceBall_of_asymptotic
    (M : SourceModelData) (hd : 8 < M.d) {C : ℝ} (hC : 1 ≤ C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (r : ℝ) (z : M.V) (hr : 2 ≤ r) (hz : z ∈ M.ball r) :
    (weightedTriangleX M r z ≤ ENNReal.ofReal (case2NearConst M C) *
        ENNReal.ofReal (CriticalLRPConv.convConst M.d 4 4 0 0)) ∧
      (shiftedWeightedTriangleX M r z ≤ ENNReal.ofReal (case2NearConst M C) *
        ENNReal.ofReal (CriticalLRPConv.convConst M.d 4 4 0 0)) :=
  ⟨weightedTriangleX_le_gt_eight_sourceBall_of_asymptotic M hd hC hHD hP r z hr hz,
    shiftedWeightedTriangleX_le_gt_eight_sourceBall_of_asymptotic M hd hC hHD hP r z hr hz⟩

end PercLib.CriticalLRP.Orchestration.I512

#print axioms PercLib.CriticalLRP.Orchestration.I512.tendsto_case2FarConst_atTop
#print axioms PercLib.CriticalLRP.Orchestration.I512.tendsto_case2FarTerm_atTop
#print axioms PercLib.CriticalLRP.Orchestration.I512.weightedTriangleX_le_gt_eight_sourceBall_of_cutMoment_ne_top
#print axioms PercLib.CriticalLRP.Orchestration.I512.weightedTriangleX_le_gt_eight_sourceBall_of_asymptotic
#print axioms PercLib.CriticalLRP.Orchestration.I512.shiftedWeightedTriangleX_le_gt_eight_sourceBall_of_asymptotic
#print axioms PercLib.CriticalLRP.Orchestration.I512.weightedTriangles_le_gt_eight_sourceBall_of_asymptotic
