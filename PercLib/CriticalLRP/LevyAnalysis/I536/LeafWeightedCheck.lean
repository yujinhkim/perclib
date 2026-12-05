/-
Integrated from member packet `smx9gn1vj/m4` after coordinator source review
and independent strict compilation. The full member-relative source mapping is
retained in this batch's integration documentation. This is PARTIAL support,
not a FULL numbered-row promotion.
-/
/-
Non-vacuity for the local-`L¹` dominated tree-diagram limit.

The common bound and the dominating tree integral hold for every real cutoff
parameter.  The kernel is nontrivially rescaled at positive parameters and is
held fixed at negative parameters, which avoids an artificial restriction of
the real index type or an unbounded prefactor near `-1`.
-/
module
public import PercLib.CriticalLRP.LevyAnalysis.I536.LeafWeighted

/-!
# Non-vacuity of the dominated local-`L¹` diagram theorem
-/

@[expose] public section

namespace UltraM6

open MeasureTheory Filter
open scoped Topology BigOperators

set_option autoImplicit false
set_option linter.style.longLine false

/-- The local-`L¹` dominated diagram theorem is non-vacuous on every tree:
`Φ = 1`, an arbitrary globally integrable nonnegative `G`, and `H = 2G`
satisfy all hypotheses.  The resulting kernel family varies with `t` at
positive parameters. -/
theorem tendsto_leaf_weighted_diagram_check {d k : ℕ} (T : TreeShape k)
    (G : Ec d → ℝ) (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hGint : Integrable G volume) :
    Tendsto (fun t : ℝ => ∫ x : Fin k → Ec d,
      (∏ i, (if t < 0 then G ((T.chart x) i)
        else (1 + (t + 1)⁻¹) * G ((T.chart x) i))) * 1) atTop
      (𝓝 (∫ x : Fin k → Ec d, (∏ i, G (T.chart x i)) * 1)) := by
  classical
  let K : ℝ → Ec d → ℝ := fun t x =>
    if t < 0 then G x else (1 + (t + 1)⁻¹) * G x
  have hδ : Tendsto (fun t : ℝ => (t + 1)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_id
    exact tendsto_inv_atTop_zero.comp h1
  have hfactor (t : ℝ) (ht : 0 ≤ t) :
      0 ≤ 1 + (t + 1)⁻¹ ∧ 1 + (t + 1)⁻¹ ≤ 2 := by
    have ht1 : 0 < t + 1 := by linarith
    have hi0 : 0 ≤ (t + 1)⁻¹ := inv_nonneg.mpr ht1.le
    have hi1 : (t + 1)⁻¹ ≤ 1 := by
      exact inv_le_one_of_one_le₀ (by linarith)
    constructor <;> linarith
  have hbound : ∀ t x, |K t x| ≤ 2 * G x := by
    intro t x
    dsimp only [K]
    split_ifs with ht
    · rw [abs_of_nonneg (hG0 x)]
      linarith [hG0 x]
    · have ht' : 0 ≤ t := le_of_not_gt ht
      obtain ⟨ha0, ha2⟩ := hfactor t ht'
      rw [abs_of_nonneg (mul_nonneg ha0 (hG0 x))]
      exact mul_le_mul_of_nonneg_right ha2 (hG0 x)
  have hH : ∀ x, 0 ≤ 2 * G x := by
    intro x
    exact mul_nonneg (by norm_num) (hG0 x)
  have hKmeas : ∀ t, Measurable (K t) := by
    intro t
    dsimp only [K]
    split_ifs
    · exact hGm
    · exact hGm.const_mul _
  have hprod : Integrable (fun x : Fin k → Ec d => ∏ i : Fin k, (2 * G) (x i)) volume :=
    Integrable.fintype_prod (fun _i => hGint.const_mul 2)
  have hmp : MeasurePreserving (T.chart (d := d)) volume volume :=
    ⟨T.measurable_chart, map_chart_eq T⟩
  have hdom : Integrable (fun x : Fin k → Ec d =>
      (∏ i, (2 * G) (T.chart x i)) * |(1 : ℝ)|) := by
    have hc := hmp.integrable_comp_of_integrable hprod
    simpa only [Function.comp_def, abs_one, mul_one] using hc
  have hKint : ∀ t C, IsCompact C → IntegrableOn (K t) C := by
    intro t C _hC
    apply Integrable.integrableOn
    dsimp only [K]
    split_ifs
    · exact hGint
    · exact hGint.const_mul _
  have hconv : ∀ C, IsCompact C →
      Tendsto (fun t : ℝ => ∫ x in C, ‖K t x - G x‖) atTop (𝓝 0) := by
    intro C hC
    have hpt : ∀ (t : ℝ) (x : Ec d),
        |(1 + (t + 1)⁻¹) * G x - G x| = |(t + 1)⁻¹| * |G x| := by
      intro t x
      have h : (1 + (t + 1)⁻¹) * G x - G x = (t + 1)⁻¹ * G x := by ring
      rw [h, abs_mul]
    have hInt (t : ℝ) : ∫ x in C, |(1 + (t + 1)⁻¹) * G x - G x| =
        |(t + 1)⁻¹| * ∫ x in C, |G x| := by
      simp only [hpt]
      rw [integral_const_mul]
    have hmain : Tendsto (fun t : ℝ => |(t + 1)⁻¹| * ∫ x in C, |G x|)
        atTop (𝓝 0) := by
      simpa using hδ.abs.mul_const (∫ x in C, |G x|)
    apply hmain.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp [K, not_lt_of_ge ht, Real.norm_eq_abs, hInt]
  exact tendsto_diagram_of_localL1_of_dominating T K G (fun x => 2 * G x) (fun _ => 1)
    hKmeas hGm measurable_const hbound hH hdom hKint
    (fun _C _hC => hGint.integrableOn) hconv

end UltraM6
