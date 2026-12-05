/- Corner-safe analytic components for Lemma I.4.10. -/
module

public import PercLib.CriticalLRP.VolumeMoments.I410.Scalar
public import PercLib.CriticalLRP.VolumeMoments.FirstMoment.CornerSafe

/-!
# Hutchcroft Lemma I.4.10: supporting analysis in CornerBasic.
-/

@[expose] public section

open Filter Set Topology MeasureTheory
open scoped Topology

namespace PercLib.CriticalLRP.VolumeMoments.LemmaI410

/-- The marginal ODE comparison with only absolute continuity and an a.e.
derivative.  The rescaling `h = (4e-1)/3` makes `(3β/4)(1-h) = β(1-e)`. -/
theorem admissible_of_error_quarter_ae
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {F e : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hac : ∀ R, r ≤ R → AbsolutelyContinuousOnInterval F r R)
    (hpos : ∀ t, r ≤ t → 0 < F t)
    (hae : ∀ᵐ t ∂(volume.restrict (Ici r)),
      HasDerivAt F ((1 - e t) * β * t ^ (-α - 1) * (F t) ^ 2) t)
    (hmeas : Measurable e)
    (herr : ∀ t, r ≤ t → |e t| ≤ 1 / 4) :
    ∀ s, r ≤ s → F s ≤ 2 * α / β * s ^ α := by
  let h : ℝ → ℝ := fun t => (4 * e t - 1) / 3
  have hderiv : ∀ᵐ t ∂(volume.restrict (Ici r)),
      HasDerivAt F ((3 / 4 * β) * (1 - h t) * t ^ (-α - 1) * (F t) ^ 2) t := by
    filter_upwards [hae] with t ht
    convert ht using 1
    dsimp [h]
    ring
  have hmeasH : Measurable h := ((hmeas.const_mul 4).sub_const 1).div_const 3
  have hC : ∀ t, r ≤ t → |h t| ≤ 1 := by
    intro t ht
    have he := abs_le.1 (herr t ht)
    rw [abs_le]
    constructor <;> dsimp [h] <;> linarith [he.1, he.2]
  have hneg : ∀ t, r ≤ t → h t ≤ 0 := by
    intro t ht
    have he := abs_le.1 (herr t ht)
    dsimp [h]
    linarith [he.2]
  intro s hs
  have hmain := CornerSafe.lemma_I_4_5_one_ae (f := F) (h := h) (A := 3 / 4 * β)
    (α := α) (r₀ := r) (C := 1) (by positivity) hα hr hac hpos hderiv hmeasH hC hneg s hs
  have hcoef : α / (3 / 4 * β) = 4 * α / (3 * β) := by field_simp
  rw [hcoef] at hmain
  have hle : 4 * α / (3 * β) ≤ 2 * α / β := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 3 * β) hβ]
    nlinarith [mul_pos hα hβ]
  exact hmain.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (by linarith) _))

end PercLib.CriticalLRP.VolumeMoments.LemmaI410
