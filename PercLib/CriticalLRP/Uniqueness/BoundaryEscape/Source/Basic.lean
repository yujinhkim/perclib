module
public import PercLib.CriticalLRP.Uniqueness.BoundaryEscape.Folner.Basic
public import PercLib.Percolation.Bond.Degree
public import PercLib.CriticalLRP.Tightness.RandomBoxExit.Basic
public import PercLib.CriticalLRP.Analysis.SourceKernelBounds

/-!
# Ordered boundary expectation for the actual normalized source law

The displacement-form escape mass is identified with the original ordered
vertex sum.  For an arbitrary normalized `SourceModelData`, its inherited row
summability gives a genuine summable critical displacement weight.  The
one-sided comparison `1 - exp(-t) ≤ t` then controls the actual expected number
of ordered open pairs leaving a finite window.  Along any supplied Følner
exhaustion, the real expected escape intensity tends to zero.
-/

open MeasureTheory Set Filter PercLib.Probability
open scoped ENNReal NNReal Topology Pointwise symmDiff

set_option autoImplicit false

@[expose] public section

namespace BKCount

variable {V : Type*} [AddCommGroup V]

open Classical in
/-- Displacement form and ordered-vertex form of the finite-window crossing
mass agree by translation and Tonelli for absolutely summable real weights. -/
theorem displacementEscapeMass_eq_ordered
    {w : V → ℝ} (hw : Summable w) (Λ : Finset V) :
    displacementEscapeMass w Λ =
      ∑ x ∈ Λ, ∑' y, if y ∈ Λ then 0 else w (y - x) := by
  classical
  let f : V → V → ℝ := fun x g => if x + g ∈ Λ then 0 else w g
  have hf (x : V) : Summable (f x) := by
    apply Summable.of_norm_bounded hw.abs
    intro g
    by_cases h : x + g ∈ Λ <;> simp [f, h]
  have hreindex (x : V) :
      (∑' g, f x g) = ∑' y, if y ∈ Λ then 0 else w (y - x) := by
    simpa [f] using (Equiv.addLeft x).tsum_eq
      (fun y => if y ∈ Λ then 0 else w (y - x))
  rw [displacementEscapeMass]
  calc
    (∑' g : V, ((Λ.filter (fun x => x + g ∉ Λ)).card : ℝ) * w g) =
        ∑' g : V, ∑ x ∈ Λ, f x g := by
      apply tsum_congr
      intro g
      symm
      calc
        (∑ x ∈ Λ, f x g) = ∑ x ∈ Λ, if x + g ∉ Λ then w g else 0 := by
          apply Finset.sum_congr rfl
          intro x hx
          by_cases h : x + g ∈ Λ <;> simp [f, h]
        _ = ∑ x ∈ Λ.filter (fun x => x + g ∉ Λ), w g :=
          (Finset.sum_filter (fun x => x + g ∉ Λ) (fun _ => w g)).symm
        _ = _ := by simp
    _ = ∑ x ∈ Λ, ∑' g : V, f x g :=
      Summable.tsum_finsetSum (fun x _ => hf x)
    _ = _ := Finset.sum_congr rfl (fun x _ => hreindex x)

open Classical in
/-- The real displacement mass is nonnegative whenever its weight is. -/
theorem displacementEscapeMass_nonneg {w : V → ℝ} (hw0 : ∀ g, 0 ≤ w g)
    (Λ : Finset V) : 0 ≤ displacementEscapeMass w Λ := by
  rw [displacementEscapeMass]
  exact tsum_nonneg (fun g => mul_nonneg (Nat.cast_nonneg _) (hw0 g))

end BKCount

namespace PercLib.CriticalLRP.Orchestration

open PercLib.CriticalLRP
open PercLib.Percolation.Bond

/-- Translation expresses the raw source kernel using the displacement weight. -/
theorem sourceDisplacementWeight_sub (M : SourceModelData) (x y : M.V) :
    sourceDisplacementWeight M (y - x) = (M.betaCrit : ℝ) * M.kernel s(x, y) := by
  classical
  by_cases h : y = x
  · subst y
    simp [sourceDisplacementWeight, SourceModelData.kernel, radialSym_mk]
  · have h' : x ≠ y := Ne.symm h
    have hy : y - x ≠ 0 := sub_ne_zero.mpr h
    rw [sourceDisplacementWeight, ite_eq_right hy, SourceModelData.kernel,
      radialSym_mk, ite_eq_right h']
    congr 2
    rw [SourceNormData.dist, toVec_sub_eq_neg, M.S.ρ_neg]

/-- The normalized source's inherited incident-row summability makes the
critical displacement weight absolutely summable in `(d,α)`. -/
theorem summable_sourceDisplacementWeight (M : SourceModelData) :
    Summable (sourceDisplacementWeight M) := by
  apply (M.kernel_row_summable 0).mul_left (M.betaCrit : ℝ) |>.congr
  intro y
  simpa using (sourceDisplacementWeight_sub M 0 y).symm

/-- Positivity is inherited from the exact source kernel, not from an unproved
power-law comparison at small radii. -/
theorem sourceDisplacementWeight_nonneg (M : SourceModelData) (y : M.V) :
    0 ≤ sourceDisplacementWeight M y := by
  have h : sourceDisplacementWeight M y = (M.betaCrit : ℝ) * M.kernel s(0, y) := by
    simpa using sourceDisplacementWeight_sub M 0 y
  rw [h]
  exact mul_nonneg M.betaCrit.coe_nonneg (M.kernel_nonneg s(0, y))

open Classical in
/-- **One-sided ordered boundary expectation bound at the actual source law.**
The left side is the exact `lintegral_encard_boundary_pairs` expectation. -/
theorem lintegral_boundary_le_ofReal_displacementEscapeMass (M : SourceModelData)
    (Λ : Finset M.V) :
    (∫⁻ ω, ({z : M.V × M.V | z.1 ∈ Λ ∧ z.2 ∉ Λ ∧
        (openGraph ω).Adj z.1 z.2}.encard : ℝ≥0∞) ∂(M.criticalLaw)) ≤
      ENNReal.ofReal (BKCount.displacementEscapeMass (sourceDisplacementWeight M) Λ) := by
  classical
  rw [BKCount.displacementEscapeMass_eq_ordered (summable_sourceDisplacementWeight M),
    ENNReal.ofReal_sum_of_nonneg]
  · rw [show M.criticalLaw = law (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit) from
      rfl, lintegral_encard_boundary_pairs
      (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit) Λ]
    apply Finset.sum_le_sum
    intro x hx
    rw [ENNReal.ofReal_tsum_of_nonneg]
    · apply ENNReal.tsum_le_tsum
      intro y
      split_ifs with hy
      · simp
      · rw [sourceDisplacementWeight_sub]
        exact RandomBoxExit.bernoulliEdgeProb_le_ofReal M M.betaCrit s(x, y)
    · intro y
      split_ifs <;> simp [sourceDisplacementWeight_nonneg]
    · have hs : Summable (fun y => sourceDisplacementWeight M (y - x)) := by
        simpa [Function.comp_def, sub_eq_add_neg] using
          (Equiv.addRight (-x)).summable_iff.mpr (summable_sourceDisplacementWeight M)
      apply Summable.of_norm_bounded hs.abs
      intro y
      by_cases hy : y ∈ Λ <;> simp [hy]
  · intro x hx
    exact tsum_nonneg (fun y => by
      split_ifs <;> simp [sourceDisplacementWeight_nonneg])

/-- **Actual source escape intensity along a counting-measure Følner
exhaustion.**  The boundary observable is exactly the number of ordered open
adjacent pairs from the window to its complement.  The expectation-to-real
comparison is one-sided and explicitly guarded by the real nonnegative mass;
no cancellation of `toReal ⊤` is used. -/
theorem tendsto_critical_boundary_intensity_of_addFoelner
    (M : SourceModelData) {ι : Type*} {l : Filter ι} {F : ι → Finset M.V}
    (hF : IsAddFoelner M.V Measure.count l (fun i => (F i : Set M.V))) :
    Tendsto (fun i =>
      (∫⁻ ω, ({z : M.V × M.V | z.1 ∈ F i ∧ z.2 ∉ F i ∧
          (openGraph ω).Adj z.1 z.2}.encard : ℝ≥0∞) ∂(M.criticalLaw)).toReal /
        ((F i).card : ℝ)) l (𝓝 0) := by
  have hmass := BKCount.tendsto_displacementEscapeMass_div_card_of_addFoelner hF
    (summable_sourceDisplacementWeight M) (sourceDisplacementWeight_nonneg M)
  apply squeeze_zero (fun i => by positivity) (fun i => ?_)
  · exact hmass
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply ENNReal.toReal_le_of_le_ofReal
      (BKCount.displacementEscapeMass_nonneg (sourceDisplacementWeight_nonneg M) (F i))
    exact lintegral_boundary_le_ofReal_displacementEscapeMass M (F i)

end PercLib.CriticalLRP.Orchestration

end
