/-
Integrated from member packet `smx9hs04l/m6` after coordinator source review
and independent strict compilation. Detailed source mappings are retained in
the batch documentation. This is PARTIAL support, not a FULL promotion.
-/
/-
Literal leaf-only test functionals for the I.5.36 diagram limit, including a finite
class sum with independent signs. No internal-vertex compact support is introduced.
-/
module
public import PercLib.CriticalLRP.LevyAnalysis.I536.CanonicalCoding.Basic

/-!
Signed leaf-only source tests and their finite-class dominated local-L1 diagram limits for I.5.36.
-/

@[expose] public section

namespace UltraM6

open MeasureTheory Filter
open scoped Topology BigOperators

set_option autoImplicit false
set_option linter.style.longLine false

@[simp] theorem abs_leafWeight {E : Type*} {n k : ℕ} (leaf : Fin n → Fin k)
    (φ : Fin n → E → ℝ) (x : Fin k → E) :
    |leafWeight leaf φ x| = leafWeight leaf (fun a z => |φ a z|) x := by
  classical
  exact Finset.abs_prod _ _

theorem measurable_leafWeight {E : Type*} [MeasurableSpace E] {n k : ℕ}
    (leaf : Fin n → Fin k) (φ : Fin n → E → ℝ) (hφ : ∀ a, Measurable (φ a)) :
    Measurable (leafWeight leaf φ) := by
  classical
  exact Finset.measurable_prod _ (fun a _ => (hφ a).comp (measurable_pi_apply (leaf a)))

/-- The local-`L¹` dominated diagram limit with the literal product of source tests at
labelled leaves. The other non-root coordinates are precisely the untested internal
coordinates; no artificial test or support condition is imposed on them. -/
theorem tendsto_leafWeight_diagram_of_localL1 {d n k : ℕ} {l : Filter ℝ}
    [l.IsCountablyGenerated] [l.NeBot] (T : TreeShape k) (leaf : Fin n → Fin k)
    (K : ℝ → Ec d → ℝ) (G H : Ec d → ℝ) (φ : Fin n → Ec d → ℝ)
    (hKmeas : ∀ t, Measurable (K t)) (hGmeas : Measurable G)
    (hφmeas : ∀ a, Measurable (φ a))
    (hbound : ∀ t x, |K t x| ≤ H x) (hH : ∀ x, 0 ≤ H x)
    (hdom : Integrable (fun x : Fin k → Ec d =>
      (∏ i, H (T.chart x i)) * |leafWeight leaf φ x|))
    (hKint : ∀ t C, IsCompact C → IntegrableOn (K t) C)
    (hGint : ∀ C, IsCompact C → IntegrableOn G C)
    (hconv : ∀ C, IsCompact C →
      Tendsto (fun t => ∫ x in C, ‖K t x - G x‖) l (𝓝 0)) :
    Tendsto (fun t => ∫ x : Fin k → Ec d,
      (∏ i, K t (T.chart x i)) * leafWeight leaf φ x) l
      (𝓝 (∫ x : Fin k → Ec d, (∏ i, G (T.chart x i)) * leafWeight leaf φ x)) :=
  tendsto_diagram_of_localL1_of_dominating T K G H (leafWeight leaf φ)
    hKmeas hGmeas (measurable_leafWeight leaf φ hφmeas) hbound hH hdom hKint hGint hconv

/-- Finite-class version with a possibly different leaf coding for each parent chart and
arbitrary signed coefficients. In particular, zero and negative class coefficients are
preserved rather than replaced by a nonnegative surrogate. -/
theorem tendsto_finset_leafWeight_diagram_of_localL1 {d n k : ℕ}
    {τ : Type*} [Fintype τ] {l : Filter ℝ} [l.IsCountablyGenerated] [l.NeBot]
    (Tt : τ → TreeShape k) (leaf : τ → Fin n → Fin k) (c : τ → ℝ)
    (K : ℝ → Ec d → ℝ) (G H : Ec d → ℝ) (φ : Fin n → Ec d → ℝ)
    (hKmeas : ∀ t, Measurable (K t)) (hGmeas : Measurable G)
    (hφmeas : ∀ a, Measurable (φ a))
    (hbound : ∀ t x, |K t x| ≤ H x) (hH : ∀ x, 0 ≤ H x)
    (hdom : ∀ a, Integrable (fun x : Fin k → Ec d =>
      (∏ i, H ((Tt a).chart x i)) * |leafWeight (leaf a) φ x|))
    (hKint : ∀ t C, IsCompact C → IntegrableOn (K t) C)
    (hGint : ∀ C, IsCompact C → IntegrableOn G C)
    (hconv : ∀ C, IsCompact C →
      Tendsto (fun t => ∫ x in C, ‖K t x - G x‖) l (𝓝 0)) :
    Tendsto (fun t => ∑ a, c a * ∫ x : Fin k → Ec d,
      (∏ i, K t ((Tt a).chart x i)) * leafWeight (leaf a) φ x) l
      (𝓝 (∑ a, c a * ∫ x : Fin k → Ec d,
        (∏ i, G ((Tt a).chart x i)) * leafWeight (leaf a) φ x)) := by
  apply tendsto_finsetSum Finset.univ
  intro a _ha
  exact (tendsto_leafWeight_diagram_of_localL1 (Tt a) (leaf a) K G H φ
    hKmeas hGmeas hφmeas hbound hH (hdom a) hKint hGint hconv).const_mul (c a)

end UltraM6
