module
public import PercLib.CriticalLRP.Uniqueness.BoundaryEscape.Defs

/-!
# Weighted ordered escape along a Følner exhaustion

For a nonnegative summable displacement weight on a countable additive group,
the expected ordered crossing mass has a deterministic real-valued bound.  Its
per-window ratio tends to zero along every counting-measure Følner exhaustion.
This is a deterministic fact about the displacement kernel, not a uniqueness or
no-infinite-cluster theorem.
-/

open MeasureTheory Set Filter PercLib.Probability
open scoped ENNReal NNReal Topology Pointwise symmDiff

set_option autoImplicit false

@[expose] public section

namespace BKCount

variable {V ι : Type*} [AddCommGroup V] [MeasurableSpace V]
  [MeasurableSingletonClass V]

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- The exiting vertices for displacement `g` lie in the translated symmetric
difference with `-g`. -/
theorem exit_subset_symmDiff (Λ : Finset V) (g : V) :
    {x : V | x ∈ Λ ∧ x + g ∉ Λ} ⊆
      ((-g) +ᵥ (Λ : Set V)) ∆ (Λ : Set V) := by
  intro x hx
  apply Or.inr
  refine ⟨hx.1, ?_⟩
  intro hxtrans
  obtain ⟨y, hy, hyx⟩ := hxtrans
  apply hx.2
  change y ∈ Λ at hy
  rw [← hyx]
  convert hy using 1
  change -g + y + g = y
  abel

open Classical in
/-- Exact finite-cardinality control by the counting measure of the symmetric
difference.  Finiteness is proved before any `toReal` conversion. -/
theorem exit_card_le_toReal_count_symmDiff (Λ : Finset V) (g : V) :
    ((Λ.filter (fun x => x + g ∉ Λ)).card : ℝ) ≤
      (Measure.count (((-g) +ᵥ (Λ : Set V)) ∆ (Λ : Set V))).toReal := by
  classical
  let E : Set V := {x | x ∈ Λ ∧ x + g ∉ Λ}
  let T : Set V := ((-g) +ᵥ (Λ : Set V)) ∆ (Λ : Set V)
  have hΛt : ((-g) +ᵥ (Λ : Set V)).Finite := by
    change ((-g + ·) '' (Λ : Set V)).Finite
    exact Λ.finite_toSet.image _
  have hT : T.Finite := hΛt.symmDiff Λ.finite_toSet
  have hsub : E ⊆ T := exit_subset_symmDiff Λ g
  have hE : E = (↑(Λ.filter (fun x => x + g ∉ Λ)) : Set V) := by
    ext x
    simp [E]
  have hcard : ((Λ.filter (fun x => x + g ∉ Λ)).card : ℕ∞) ≤ T.encard := by
    rw [← Set.encard_coe_eq_coe_finsetCard, ← hE]
    exact Set.encard_le_encard hsub
  have hle : (((Λ.filter (fun x => x + g ∉ Λ)).card : ℕ∞) : ℝ≥0∞) ≤
      Measure.count T := by
    rw [Measure.count_apply hT.measurableSet]
    exact_mod_cast hcard
  have hreal := ENNReal.toReal_mono (by
    rw [Measure.count_apply hT.measurableSet]
    exact ENat.toENNReal_ne_top.mpr hT.encard_lt_top.ne) hle
  simpa only [T, ENat.toENNReal_coe, ENNReal.toReal_natCast] using hreal

open Classical in
/-- A fixed displacement has vanishing normalized exit cardinality along a
counting-measure Følner exhaustion. -/
theorem tendsto_exit_card_div_card_of_addFoelner
    {l : Filter ι} {F : ι → Finset V}
    (hF : IsAddFoelner V Measure.count l (fun i => (F i : Set V))) (g : V) :
    Tendsto (fun i => (((F i).filter (fun x => x + g ∉ F i)).card : ℝ) /
      ((F i).card : ℝ)) l (𝓝 0) := by
  have hlim := hF.tendsto_meas_vadd_symmDiff (-g)
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  change Tendsto (fun i =>
    (Measure.count (((-g) +ᵥ (F i : Set V)) ∆ (F i : Set V)) /
      Measure.count (F i : Set V)).toReal) l (𝓝 0) at hreal
  apply squeeze_zero (fun i => by positivity) (fun i => ?_)
  · simpa only [ENNReal.toReal_div, Measure.count_apply_finset,
      ENNReal.toReal_natCast] using hreal
  · exact div_le_div_of_nonneg_right (exit_card_le_toReal_count_symmDiff (F i) g)
      (Nat.cast_nonneg _)

open Classical in
/-- **Summable-displacement Følner escape bound.**  The ratio is defined with
ordinary real sums and cardinalities; no extended-real infinity is cancelled. -/
theorem tendsto_displacementEscapeMass_div_card_of_addFoelner
    {l : Filter ι} {F : ι → Finset V} {w : V → ℝ}
    (hF : IsAddFoelner V Measure.count l (fun i => (F i : Set V)))
    (hw : Summable w) (hw0 : ∀ g, 0 ≤ w g) :
    Tendsto (fun i => displacementEscapeMass w (F i) / ((F i).card : ℝ)) l (𝓝 0) := by
  let f : ι → V → ℝ := fun i g =>
    (((F i).filter (fun x => x + g ∉ F i)).card : ℝ) / ((F i).card : ℝ) * w g
  have hpoint : ∀ g : V, Tendsto (fun i => f i g) l (𝓝 0) := by
    intro g
    have h := (tendsto_exit_card_div_card_of_addFoelner hF g).mul_const (w g)
    simpa [f] using h
  have hbound : ∀ᶠ i in l, ∀ g : V, ‖f i g‖ ≤ w g := by
    filter_upwards [hF.eventually_meas_ne_zero] with i hi g
    have hi0 : ((F i).card : ℝ) ≠ 0 := by
      rw [Measure.count_apply_finset] at hi
      exact_mod_cast hi
    have hdiv : (((F i).filter (fun x => x + g ∉ F i)).card : ℝ) /
        ((F i).card : ℝ) ≤ 1 := by
      apply (div_le_one₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by
        exact_mod_cast hi0)))).mpr
      exact_mod_cast Finset.card_filter_le (F i) (fun x => x + g ∉ F i)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hw0 g))]
    calc
      f i g ≤ 1 * w g := mul_le_mul_of_nonneg_right hdiv (hw0 g)
      _ = w g := one_mul _
  have hlim := tendsto_tsum_of_dominated_convergence hw hpoint hbound
  have hnorm (i : ι) : displacementEscapeMass w (F i) / ((F i).card : ℝ) = ∑' g : V, f i g := by
    rw [displacementEscapeMass, ← tsum_div_const]
    apply tsum_congr
    intro g
    simp [f, div_eq_mul_inv, mul_comm, mul_left_comm]
  simpa only [hnorm, tsum_zero] using hlim

end BKCount

end
