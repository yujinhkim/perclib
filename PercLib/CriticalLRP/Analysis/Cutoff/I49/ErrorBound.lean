/- Arbitrary-intensity normalized error estimate, reused from accepted direction B. -/
module
public import PercLib.CriticalLRP.Analysis.Cutoff.AllSubcritical.Basic
public import PercLib.CriticalLRP.Correlation.CutoffThirdMoment
public import PercLib.CriticalLRP.Analysis.LatticeConvolution.LogFreeMarginal

/-!
# The normalized covariance defect and uniform error estimate.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section
open Filter Set MeasureTheory
open scoped Topology ENNReal NNReal BigOperators
open PercLib.CriticalLRP
open PercLib.CriticalLRP.Orchestration
attribute [local instance] Classical.propDecidable


namespace PercLib.CriticalLRP.E1Sign

open PercLib.Percolation.Bond

/-- Strict-subcritical sharpness makes every nonnegative-radius cutoff first moment finite. -/
theorem cutMassAtBeta_ne_top_of_subcritical (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) {β : ℝ≥0} (hβ : β < M.betaCrit)
    {r : ℝ} (hr : 0 ≤ r) : M.cutMassAtBeta β r 0 ≠ ⊤ := by
  apply ne_top_of_le_ne_top (hsub β hβ)
  exact M.cutMassAtBeta_le_law hr 0

/-- The native tree-graph coefficient `3`, at the actual normalized source cutoff kernel. -/
theorem third_moment_cutMassAtBeta (M : SourceModelData) (β : ℝ≥0) (r : ℝ) :
    (∫⁻ ω, Percolation.cardFun (cluster ω (0 : M.V)) ^ 3
      ∂(edgeMeasure (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) β))) ≤
    3 * (M.cutMassAtBeta β r 0) ^ 5 := by
  let π := bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) β
  have hcomm (a b : M.V) :
      twoPointFunction (M.cutKernel r) (M.cutKernel_nonneg r) β a b =
        twoPointFunction (M.cutKernel r) (M.cutKernel_nonneg r) β 0 (b - a) :=
    twoPointFunction_eq_origin (KernelPower.cutKernel_shift M r)
      (M.cutKernel_nonneg r) β a b
  have h := TreeExpansion.Native.third_moment_native π (fun a b => by
    simpa only [tau, twoPointFunction, longRangeMeasure, connSet, conn,
      edgeMeasure_eq_law] using hcomm a b)
  simpa only [π, SourceModelData.cutMassAtBeta, longRangeMeasure,
    edgeMeasure_eq_law, clusterVol, Percolation.cardFun_eq_encard] using h

/-- Lemma I.4.7 and the tree-graph estimate at arbitrary strictly subcritical intensity. -/
theorem cutE1At_nonneg_and_le_three (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) {β : ℝ≥0} (hβ : β < M.betaCrit)
    {r : ℝ} (hr : 0 < r) :
    0 ≤ PivotFlux.cutE1At M β r ∧
      PivotFlux.cutE1At M β r ≤
        3 * (M.cutMassAtBeta β r 0).toReal ^ 3 / ((M.ball r).ncard : ℝ) := by
  let π := bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) β
  let A := M.cutMassAtBeta β r 0
  let := Encodable.ofCountable (Sym2 M.V)
  have hAfin : A ≠ ⊤ := cutMassAtBeta_ne_top_of_subcritical M hsub hβ hr.le
  have hshift : ∀ (a : M.V) (e : Sym2 M.V), π (Sym2.map (fun x => x + a) e) = π e :=
    bernoulliEdgeProb_shift (KernelPower.cutKernel_shift M r) (M.cutKernel_nonneg r) β
  have hA : (∫⁻ ω, Percolation.cardFun (cluster ω (0 : M.V)) ∂(edgeMeasure π)) = A := by
    simp only [π, A, SourceModelData.cutMassAtBeta, longRangeMeasure, clusterVol,
      Percolation.cardFun_eq_encard]
  have hvol : ∀ y ∈ ballF M r,
      (∫⁻ ω, Percolation.cardFun (cluster ω y) ∂(edgeMeasure π)) = A := by
    intro y _hy
    calc
      (∫⁻ ω, Percolation.cardFun (cluster ω y) ∂(edgeMeasure π)) =
          ∫⁻ ω, Percolation.cardFun (cluster ω (0 : M.V)) ∂(edgeMeasure π) :=
        Hvol.hvol_cardFun hshift 0 y
      _ = A := hA
  have hthird : (∫⁻ ω, Percolation.cardFun (cluster ω (0 : M.V)) ^ 3
      ∂(edgeMeasure π)) ≤ 3 * A ^ 5 := by
    simpa only [π, A] using third_moment_cutMassAtBeta M β r
  have h := Hrest.cE1_le_three_mul_cube_div_of_finite
    (π := π) (bernoulliEdgeProb_lt_one (M.cutKernel_nonneg r) β)
    (0 : M.V) (ballF M r)
    (by
      rw [← Finset.card_pos, card_ballF]
      exact M.ball_ncard_pos r hr.le)
    (Percolation.edgeExhaustion (E := Sym2 M.V))
    Percolation.edgeExhaustion_mono Percolation.edgeExhaustion_cover
    A hA hvol hAfin hthird
  dsimp only at h
  simpa only [PivotFlux.cutE1At, pairMassAt_eq_cardFun, connMassAt_eq_cardFun,
    card_ballF, π, A] using h

end PercLib.CriticalLRP.E1Sign

namespace PercLib.CriticalLRP.PowerLawI42

open VolumeMoments.FirstMoment

/-- One structural constant and one positive tail work for the whole requested intensity strip.

The first component is the literal `herr` signature used by the I.4.9 capstone after
`rcases`ing the existential. No factor-2 or normalized-limit premise is used. -/
theorem exists_uniform_cutErrorAt_bound (M : SourceModelData)
    (hβc : 0 < (M.betaCrit : ℝ)) (hsub : M.SubcriticalFiniteMean) :
    ∃ C R₁ : ℝ, 0 < C ∧ 0 ≤ R₁ ∧
      ∀ β r, (M.betaCrit : ℝ) / 2 ≤ β → β < (M.betaCrit : ℝ) → R₁ ≤ r →
        |PivotFlux.cutErrorAt M β.toNNReal r| ≤
          1 / 8 + C * r ^ (3 * M.α - (M.d : ℝ)) *
            ((M.cutMassAtBeta β.toNNReal r 0).toReal /
              (M.α / β * r ^ M.α)) ^ 3 := by
  obtain ⟨c, hc, Rb, hRb, hball⟩ := M.exists_ball_ncard_lower
  obtain ⟨Ne, hNe⟩ := (Metric.tendsto_atTop.1 (PivotFlux.tendsto_cutE0 M))
    (1 / 8) (by norm_num)
  let R₁ := max 1 (max Rb Ne)
  let C₀ := (3 / c) * (2 * M.α / (M.betaCrit : ℝ)) ^ 3
  let C := (9 / 8 : ℝ) * C₀
  refine ⟨C, R₁, ?_, ?_, ?_⟩
  · dsimp [C, C₀]
    have htwo : 0 < 2 * M.α / (M.betaCrit : ℝ) :=
      div_pos (mul_pos (by norm_num) M.hα) hβc
    positivity
  · exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)
  · intro β r hβlo hβhi hr
    have hr1 : 1 ≤ r := (le_max_left 1 (max Rb Ne)).trans hr
    have hrpos : 0 < r := zero_lt_one.trans_le hr1
    have hβpos : 0 < β := by linarith
    have hβcpos : 0 < M.betaCrit := by exact_mod_cast hβc
    have hβlt : β.toNNReal < M.betaCrit := by
      simpa only [Real.toNNReal_coe] using
        (Real.toNNReal_lt_toNNReal_iff hβc).2 hβhi
    have hRbr : Rb ≤ r :=
      (le_trans (le_max_left Rb Ne) (le_max_right 1 (max Rb Ne))).trans hr
    have hNer : Ne ≤ r :=
      (le_trans (le_max_right Rb Ne) (le_max_right 1 (max Rb Ne))).trans hr
    have hE0 : |PivotFlux.cutE0 M r| ≤ 1 / 8 := by
      have h := hNe r hNer
      rw [Real.dist_eq, sub_zero] at h
      exact h.le
    have hAfin : M.cutMassAtBeta β.toNNReal r 0 ≠ ⊤ :=
      E1Sign.cutMassAtBeta_ne_top_of_subcritical M hsub hβlt hrpos.le
    have hApos : 0 < (M.cutMassAtBeta β.toNNReal r 0).toReal := by
      have hone : (1 : ℝ) ≤ (M.cutMassAtBeta β.toNNReal r 0).toReal := by
        have h := ENNReal.toReal_mono hAfin (M.one_le_cutMassAtBeta β.toNNReal r 0)
        simpa only [ENNReal.toReal_one] using h
      linarith
    have hE1 := E1Sign.cutE1At_nonneg_and_le_three M hsub hβlt hrpos
    have hball' : c * r ^ (M.d : ℝ) ≤ ((M.ball r).ncard : ℝ) := by
      simpa only [Real.rpow_natCast] using hball r hRbr
    have hbase := tree_graph_error_bound
      (E1 := PivotFlux.cutE1At M β.toNNReal r)
      (A := (M.cutMassAtBeta β.toNNReal r 0).toReal)
      (b := ((M.ball r).ncard : ℝ)) M.hα hβpos hc hrpos hApos hball' hE1.2
    have hdiv : M.α / β ≤ M.α / ((M.betaCrit : ℝ) / 2) :=
      div_le_div_of_nonneg_left M.hα.le (by positivity) hβlo
    have hratio : (M.α / β) ^ 3 ≤ (2 * M.α / (M.betaCrit : ℝ)) ^ 3 := by
      calc
        (M.α / β) ^ 3 ≤ (M.α / ((M.betaCrit : ℝ) / 2)) ^ 3 :=
          pow_le_pow_left₀ (div_pos M.hα hβpos).le hdiv 3
        _ = (2 * M.α / (M.betaCrit : ℝ)) ^ 3 := by
          congr 1
          field_simp
    have hscaled : PivotFlux.cutE1At M β.toNNReal r ≤
        C₀ * r ^ (3 * M.α - (M.d : ℝ)) *
          ((M.cutMassAtBeta β.toNNReal r 0).toReal /
            (M.α / β * r ^ M.α)) ^ 3 := by
      calc
        PivotFlux.cutE1At M β.toNNReal r ≤
            (3 / c) * (M.α / β) ^ 3 * r ^ (3 * M.α - (M.d : ℝ)) *
              ((M.cutMassAtBeta β.toNNReal r 0).toReal /
                (M.α / β * r ^ M.α)) ^ 3 := hbase
        _ ≤ (3 / c) * (2 * M.α / (M.betaCrit : ℝ)) ^ 3 *
              r ^ (3 * M.α - (M.d : ℝ)) *
              ((M.cutMassAtBeta β.toNNReal r 0).toReal /
                (M.α / β * r ^ M.α)) ^ 3 := by
          have hcoef : (3 / c) * (M.α / β) ^ 3 ≤
              (3 / c) * (2 * M.α / (M.betaCrit : ℝ)) ^ 3 :=
            mul_le_mul_of_nonneg_left hratio (div_pos (by norm_num) hc).le
          have hden : 0 < M.α / β * r ^ M.α :=
            mul_pos (div_pos M.hα hβpos) (Real.rpow_pos_of_pos hrpos M.α)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcoef
              (Real.rpow_nonneg hrpos.le (3 * M.α - (M.d : ℝ))))
            (pow_nonneg (div_nonneg hApos.le hden.le) 3)
        _ = C₀ * r ^ (3 * M.α - (M.d : ℝ)) *
              ((M.cutMassAtBeta β.toNNReal r 0).toReal /
                (M.α / β * r ^ M.α)) ^ 3 := rfl
    have hcomposite := error_of_E0_E1
      (C := C₀) (E0 := PivotFlux.cutE0 M r)
      (E1 := PivotFlux.cutE1At M β.toNNReal r)
      (A := (M.cutMassAtBeta β.toNNReal r 0).toReal)
      hE0 hE1.1 hscaled
    simpa only [PivotFlux.cutErrorAt, C] using hcomposite

end PercLib.CriticalLRP.PowerLawI42

#print axioms PercLib.CriticalLRP.E1Sign.pairMassAt_eq_cardFun
#print axioms PercLib.CriticalLRP.E1Sign.connMassAt_eq_cardFun
#print axioms PercLib.CriticalLRP.E1Sign.third_moment_cutMassAtBeta
#print axioms PercLib.CriticalLRP.E1Sign.cutE1At_nonneg_and_le_three
#print axioms PercLib.CriticalLRP.PowerLawI42.exists_uniform_cutErrorAt_bound


namespace PercLib.CriticalLRP.E1Sign

/-- Lemma I.4.7 at arbitrary intensity from finiteness of the cutoff first mean. -/
theorem cutE1At_nonneg_and_le_three_of_finite (M : SourceModelData) (β : ℝ≥0)
    {r : ℝ} (hr : 0 < r) (hAfin : M.cutMassAtBeta β r 0 ≠ ⊤) :
    0 ≤ PivotFlux.cutE1At M β r ∧
      PivotFlux.cutE1At M β r ≤
        3 * (M.cutMassAtBeta β r 0).toReal ^ 3 / ((M.ball r).ncard : ℝ) := by
  let π := bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) β
  let A := M.cutMassAtBeta β r 0
  let := Encodable.ofCountable (Sym2 M.V)
  have hAfin : A ≠ ⊤ := hAfin
  have hshift : ∀ (a : M.V) (e : Sym2 M.V), π (Sym2.map (fun x => x + a) e) = π e :=
    bernoulliEdgeProb_shift (KernelPower.cutKernel_shift M r) (M.cutKernel_nonneg r) β
  have hA : (∫⁻ ω, Percolation.cardFun (cluster ω (0 : M.V)) ∂(edgeMeasure π)) = A := by
    simp only [π, A, SourceModelData.cutMassAtBeta, longRangeMeasure, clusterVol,
      Percolation.cardFun_eq_encard]
  have hvol : ∀ y ∈ ballF M r,
      (∫⁻ ω, Percolation.cardFun (cluster ω y) ∂(edgeMeasure π)) = A := by
    intro y _hy
    calc
      (∫⁻ ω, Percolation.cardFun (cluster ω y) ∂(edgeMeasure π)) =
          ∫⁻ ω, Percolation.cardFun (cluster ω (0 : M.V)) ∂(edgeMeasure π) :=
        Hvol.hvol_cardFun hshift 0 y
      _ = A := hA
  have hthird : (∫⁻ ω, Percolation.cardFun (cluster ω (0 : M.V)) ^ 3
      ∂(edgeMeasure π)) ≤ 3 * A ^ 5 := by
    simpa only [π, A] using third_moment_cutMassAtBeta M β r
  have h := Hrest.cE1_le_three_mul_cube_div_of_finite
    (π := π) (bernoulliEdgeProb_lt_one (M.cutKernel_nonneg r) β)
    (0 : M.V) (ballF M r)
    (by
      rw [← Finset.card_pos, card_ballF]
      exact M.ball_ncard_pos r hr.le)
    (Percolation.edgeExhaustion (E := Sym2 M.V))
    Percolation.edgeExhaustion_mono Percolation.edgeExhaustion_cover
    A hA hvol hAfin hthird
  dsimp only at h
  simpa only [PivotFlux.cutE1At, pairMassAt_eq_cardFun, connMassAt_eq_cardFun,
    card_ballF, π, A] using h


/-- The critical covariance defect from a single finite critical cutoff first mean. -/
theorem cutE1_nonneg_and_le_three_of_finite (M : SourceModelData)
    {r : ℝ} (hr : 0 < r) (hfin : M.cutMassAt r 0 ≠ ⊤) :
    0 ≤ PivotFlux.cutE1 M r ∧ PivotFlux.cutE1 M r ≤
      3 * M.cutMassReal r ^ 3 / ((M.ball r).ncard : ℝ) := by
  have hfin' : M.cutMassAtBeta M.betaCrit r 0 ≠ ⊤ := by
    rw [SourceModelData.cutMassAtBeta_betaCrit]
    exact hfin
  simpa only [PivotFlux.cutE1At_betaCrit, SourceModelData.cutMassAtBeta_betaCrit,
    PivotFlux.cutE1, SourceModelData.cutMassReal] using
    cutE1At_nonneg_and_le_three_of_finite M M.betaCrit hr hfin'

end PercLib.CriticalLRP.E1Sign

#print axioms PercLib.CriticalLRP.E1Sign.cutE1At_nonneg_and_le_three_of_finite
#print axioms PercLib.CriticalLRP.E1Sign.cutE1_nonneg_and_le_three_of_finite
