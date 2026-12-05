module
public import PercLib.CriticalLRP.MomentMonotonicity.StrictCutoffEpsilon
public import PercLib.CriticalLRP.BK.CanonicalBridge
public import PercLib.CriticalLRP.Analysis.VolumeTailLatticePositivity
public import PercLib.CriticalLRP.Tightness.RandomBoxExit.Basic
public import PercLib.CriticalLRP.Orchestration.SourceModelRowSum
public import PercLib.Percolation.Bond.LocalFiniteness
public import PercLib.Probability.FiniteEnergy.Insertion

/-!
# Model facts used by the infinite-cluster uniqueness argument

Every non-loop edge has strictly positive kernel weight.  Its opening
probability is strictly below one at every finite intensity and is strictly
positive when the intensity is positive.  The finite source row sum gives
simultaneous almost-sure local finiteness.  The zero-intensity case is treated
separately rather than hidden in a global finite-energy assertion.
-/

open MeasureTheory Measure Filter Set
open scoped ENNReal NNReal Topology

set_option linter.hashCommand false

noncomputable section

@[expose] public section

namespace PercLib.CriticalLRP.Uniqueness

open PercLib.CriticalLRP
open PercLib.CriticalLRP.Orchestration
open PercLib.Percolation.Bond
open PercLib.Probability

namespace SourceModelData

variable (M : SourceModelData)

/-- Strict positivity of every non-loop source kernel weight. -/
theorem kernel_pos_of_ne {x y : M.V} (hxy : x ≠ y) : 0 < M.kernel s(x, y) := by
  rw [SourceModelData.kernel, radialSym_mk, ite_eq_right hxy]
  exact M.K_pos (M.S.dist_pos hxy)

/-- Every opening probability is strictly below one, including loops and zero
intensity. -/
theorem criticalProb_lt_one (e : Sym2 M.V) :
    bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit e < 1 :=
  bernoulliEdgeProb_lt_one M.kernel_nonneg M.betaCrit e

/-- At positive critical intensity, every non-loop opening probability is
strictly positive. -/
theorem criticalProb_pos_of_ne (hβ : 0 < M.betaCrit) {x y : M.V} (hxy : x ≠ y) :
    0 < (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit s(x, y) : ℝ) :=
  bernoulliEdgeProb_pos M.kernel_nonneg hβ (kernel_pos_of_ne M hxy)

/-- Every non-loop critical opening probability is in the open unit interval
when the critical intensity is positive. -/
theorem criticalProb_mem_Ioo_of_ne (hβ : 0 < M.betaCrit) {x y : M.V} (hxy : x ≠ y) :
    0 < bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit s(x, y) ∧
      bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit s(x, y) < 1 := by
  constructor
  · have h := criticalProb_pos_of_ne M hβ hxy
    exact_mod_cast h
  · exact criticalProb_lt_one M _

open scoped Classical in
/-- The off-diagonal opening-probability row is finite at every vertex. -/
theorem criticalProb_row_lt_top (v : M.V) :
    (∑' w, if w = v then 0 else
      (unitInterval.toNNReal
        (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit s(v, w)) : ℝ≥0∞)) < ⊤ := by
  let q : Sym2 M.V → unitInterval :=
    bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit
  let f : M.V → ℝ := fun w => (M.betaCrit : ℝ) * M.kernel s(v, w)
  have hf : Summable f := (M.kernel_row_summable v).mul_left (M.betaCrit : ℝ)
  have hfn : ∀ w, 0 ≤ f w := fun w => mul_nonneg M.betaCrit.2 (M.kernel_nonneg _)
  calc
    (∑' w, if w = v then 0 else
        (unitInterval.toNNReal (q s(v, w)) : ℝ≥0∞))
        ≤ ∑' w, (unitInterval.toNNReal (q s(v, w)) : ℝ≥0∞) := by
      apply ENNReal.tsum_le_tsum
      intro w
      split_ifs <;> simp
    _ ≤ ∑' w, ENNReal.ofReal (f w) := by
      apply ENNReal.tsum_le_tsum
      intro w
      exact RandomBoxExit.bernoulliEdgeProb_le_ofReal M M.betaCrit s(v, w)
    _ = ENNReal.ofReal (∑' w, f w) := (ENNReal.ofReal_tsum_of_nonneg hfn hf).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Almost surely every vertex has only finitely many open neighbours.  This
uses the literal uncut critical source law. -/
theorem ae_all_finite_neighbors :
    ∀ᵐ ω ∂M.criticalLaw, ∀ v, ((openGraph ω).neighborSet v).Finite := by
  classical
  apply ae_all_finite_neighbors_of_rowSum_lt_top
    (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
  intro v
  convert criticalProb_row_lt_top M v using 1
  apply tsum_congr
  intro w
  split_ifs <;> rfl

/-- If the critical intensity vanishes, the configured law is exactly the point
mass at the empty configuration. -/
theorem criticalLaw_eq_dirac_empty (hβ : M.betaCrit = 0) :
    M.criticalLaw = dirac (∅ : Config M.V) := by
  rw [SourceModelData.criticalLaw, SourceModelData.law, hβ]
  exact longRangeMeasure_zero M.kernel M.kernel_nonneg

/-- At zero critical intensity every root cluster is almost surely finite. -/
theorem ae_cluster_finite_of_betaCrit_eq_zero (hβ : M.betaCrit = 0) (x : M.V) :
    ∀ᵐ ω ∂M.criticalLaw, (cluster ω x).Finite := by
  rw [criticalLaw_eq_dirac_empty M hβ]
  simp [cluster_empty]

#print axioms kernel_pos_of_ne
#print axioms criticalProb_lt_one
#print axioms criticalProb_pos_of_ne
#print axioms criticalProb_mem_Ioo_of_ne
#print axioms criticalProb_row_lt_top
#print axioms ae_all_finite_neighbors
#print axioms criticalLaw_eq_dirac_empty
#print axioms ae_cluster_finite_of_betaCrit_eq_zero

end SourceModelData
end PercLib.CriticalLRP.Uniqueness
