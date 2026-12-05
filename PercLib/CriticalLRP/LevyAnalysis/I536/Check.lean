/-
A non-vacuity check for the tree-diagram limit `tendsto_diagram_integral`.

The hypotheses of the diagram limit are simultaneously satisfiable with a nontrivial kernel
family: take the trivial product of boxes `B i = univ`, a globally integrable kernel `G`, the
constant test functional `Φ = 1`, and the rescaled kernels `K t = (1 + (t+1)⁻¹) • G`.  The local
`L¹` difference is computed explicitly, `∫ |K t x - G x| = |(t+1)⁻¹| ∫ |G| → 0`, so the limit
theorem applies and yields a genuine (non-constant) limit statement.
-/
module
public import PercLib.CriticalLRP.LevyAnalysis.I536.Core

@[expose] public section

namespace UltraM6

open MeasureTheory Filter
open scoped Topology

theorem tendsto_diagram_integral_check {d k : ℕ} (G : Ec d → ℝ) (hGm : Measurable G)
    (hG : Integrable G volume) :
    Tendsto (fun t : ℝ =>
        ∫ y : Fin k → Ec d, (∏ i, ((1 + (t + 1)⁻¹) * G (y i))) * 1)
      atTop (𝓝 (∫ y : Fin k → Ec d, (∏ i, G (y i)) * 1)) := by
  classical
  -- the scaling factor tends to `0`
  have hδ : Tendsto (fun t : ℝ => (t + 1)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t + 1) atTop atTop := tendsto_atTop_add_const_right _ 1
      tendsto_id
    exact tendsto_inv_atTop_zero.comp h1
  -- the explicit `L¹` difference on the (trivial) boxes
  have hconv : ∀ _i : Fin k, Tendsto
      (fun t : ℝ => ∫ x in (Set.univ : Set (Ec d)), |(1 + (t + 1)⁻¹) * G x - G x|)
      atTop (𝓝 0) := by
    intro i
    have hpt : ∀ (t : ℝ) (x : Ec d),
        |(1 + (t + 1)⁻¹) * G x - G x| = |(t + 1)⁻¹| * |G x| := by
      intro t x
      have h : (1 + (t + 1)⁻¹) * G x - G x = (t + 1)⁻¹ * G x := by ring
      rw [h, abs_mul]
    have hInt : ∀ t : ℝ, ∫ x in (Set.univ : Set (Ec d)),
        |(1 + (t + 1)⁻¹) * G x - G x| = |(t + 1)⁻¹| * ∫ x in (Set.univ : Set (Ec d)), |G x| := by
      intro t
      simp only [hpt]
      rw [integral_const_mul]
    simp only [hInt]
    have hfin : (∫ x in (Set.univ : Set (Ec d)), |G x|) = ∫ x, |G x| := by simp
    rw [hfin]
    simpa using hδ.abs.mul_const (∫ x : Ec d, |G x|)
  refine tendsto_diagram_integral (K := fun t x => (1 + (t + 1)⁻¹) * G x) (G := G)
    (Φ := fun _ => 1) (M := 1) (B := fun _ => Set.univ) zero_le_one ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ hconv
  · intro y; simp
  · intro y _ i; simp
  · exact aestronglyMeasurable_const
  · intro i; exact MeasurableSet.univ
  · intro t
    exact hGm.const_mul _
  · exact hGm
  · intro t i
    simpa using hG.const_mul (1 + (t + 1)⁻¹)
  · intro i
    simpa using hG

end UltraM6
