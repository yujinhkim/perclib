module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I514Slab.Case23

/-! # Off-slab partition and directional second-moment lower bound -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I514

open PercLib.CriticalLRP Orchestration M2

attribute [local instance] Classical.propDecidable

/-- The full annular mass splits exactly into the angled slab and its strict
absolute-coordinate complement. -/
lemma annulusMass_eq_slab_add_off (M : SourceModelData) (r s R ε : ℝ)
    (u : Fin M.d → ℝ) :
    annulusMass M r s R = angledSlabMass M r s R ε u +
      offAngledSlabMass M r s R ε u := by
  unfold annulusMass angledSlabMass offAngledSlabMass
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro x
  by_cases hx : x ∈ sourceAnnulus M s R
  · have hx' : s ≤ M.S.ρ (toVec x) ∧ M.S.ρ (toVec x) ≤ R := hx
    by_cases hdot : |dot (toVec x) u| ≤ ε * R
    · have hs : x ∈ angledSlab M s R ε u := ⟨hx'.1, hx'.2, hdot⟩
      have ho : x ∉ offAngledSlab M s R ε u := by
        intro h
        exact (not_lt_of_ge hdot) h.2.2
      simp [hx, hs, ho]
    · have hs : x ∉ angledSlab M s R ε u := by
        intro h
        exact hdot h.2.2
      have ho : x ∈ offAngledSlab M s R ε u := ⟨hx'.1, hx'.2, lt_of_not_ge hdot⟩
      simp [hx, hs, ho]
  · have hs : x ∉ angledSlab M s R ε u := by
      intro h
      exact hx ⟨h.1, h.2.1⟩
    have ho : x ∉ offAngledSlab M s R ε u := by
      intro h
      exact hx ⟨h.1, h.2.1⟩
    simp [hx, hs, ho]

/-- The off-slab mass has the squared-directional-weight lower bound
`(ε R)^2` pointwise, hence supplies an actual lower bound for the second
`displacementMoment`. -/
lemma ofReal_sq_mul_offAngledSlabMass_le_displacementMoment
    (M : SourceModelData) (r s R ε : ℝ) (hεR : 0 ≤ ε * R)
    (u : Fin M.d → ℝ) :
    ENNReal.ofReal ((ε * R) ^ 2) * offAngledSlabMass M r s R ε u ≤
      displacementMoment M 1 r u := by
  have hoff : offAngledSlabMass M r s R ε u ≤
      ∑' y : M.V, if ε * R ≤ |dot (toVec y) u| then cutTwoPointE M r y else 0 := by
    unfold offAngledSlabMass
    apply ENNReal.tsum_le_tsum
    intro y
    by_cases hy : y ∈ offAngledSlab M s R ε u
    · have habs : ε * R ≤ |dot (toVec y) u| := hy.2.2.le
      simp [hy, habs]
    · simp [hy]
  calc
    ENNReal.ofReal ((ε * R) ^ 2) * offAngledSlabMass M r s R ε u ≤
        ENNReal.ofReal ((ε * R) ^ 2) *
          (∑' y : M.V, if ε * R ≤ |dot (toVec y) u| then cutTwoPointE M r y else 0) :=
      mul_le_mul' le_rfl hoff
    _ ≤ displacementMoment M 1 r u := by
      simpa using ofReal_pow_mul_tsum_indicator_le_displacementMoment
        M 1 r u hεR

end PercLib.CriticalLRP.I514
