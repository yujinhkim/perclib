/-
Integration source:
`.ultramath/smx9xhkmx/m7/src/PercLib/CriticalLRP/LevyAnalysis/I534/SourceAssembly/Green.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

/-
Almost-everywhere Green comparison for the labelled I.5.34 diagrams.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.I534.SourceAssembly.RealTest

/-! Factorial estimates from an a.e. comparison with the Riesz kernel. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace PercLib.CriticalLRP.Orchestration.I534SourceAssembly

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.Orchestration.I534Canonical
open PercLib.CriticalLRP.TreeExpansion

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The Riesz convolution estimate transports through a comparison required only
almost everywhere in the integrated spatial variable. -/
theorem hconv_of_ae_le_riesz {β : ℝ} (hβ0 : 0 < β)
    (hβ2 : 2 * β < (Module.finrank ℝ E : ℝ))
    {G : E → E → ℝ≥0∞} {C : ℝ≥0∞}
    (hG : ∀ x, ∀ᵐ y ∂volume, G x y ≤ C * I534.rieszKernel β x y) :
    ∀ (x : E) (B : ℝ≥0∞) (u : E → ℝ≥0∞),
      (∀ y, u y ≤ B * I534.decayWeight
        (2 * ((Module.finrank ℝ E : ℝ) - β)) y) →
      ∫⁻ y, G x y * u y ≤
        B * (C * ENNReal.ofReal (I534.convK (E := E)
          ((Module.finrank ℝ E : ℝ) - β))) *
          I534.decayWeight ((Module.finrank ℝ E : ℝ) - β) x := by
  intro x B u hu
  let w : E → ℝ≥0∞ := I534.decayWeight
    (2 * ((Module.finrank ℝ E : ℝ) - β))
  have hR := I534.hconv_rieszKernel (E := E) hβ0 hβ2 x B
    (fun y => B * w y) (fun _ => le_rfl)
  have hmeas : Measurable (fun y =>
      I534.rieszKernel β x y * (B * w y)) := by
    apply Measurable.mul
    · exact I534.measurable_rieszKernel β x
    · exact measurable_const.mul (I534.measurable_decayWeight _)
  calc
    (∫⁻ y, G x y * u y) ≤
        ∫⁻ y, (C * I534.rieszKernel β x y) * (B * w y) := by
      apply lintegral_mono_ae
      filter_upwards [hG x] with y hy
      exact mul_le_mul' hy (hu y)
    _ = C * ∫⁻ y, I534.rieszKernel β x y * (B * w y) := by
      simpa only [mul_assoc] using lintegral_const_mul C hmeas
    _ ≤ C * (B * ENNReal.ofReal (I534.convK (E := E)
          ((Module.finrank ℝ E : ℝ) - β)) *
        I534.decayWeight ((Module.finrank ℝ E : ℝ) - β) x) :=
      mul_le_mul_of_nonneg_left hR zero_le
    _ = B * (C * ENNReal.ofReal (I534.convK (E := E)
          ((Module.finrank ℝ E : ℝ) - β))) *
        I534.decayWeight ((Module.finrank ℝ E : ℝ) - β) x := by ring

/-- Uniform bound for every genuinely labelled source tree when the Green
kernel is dominated by a scalar Riesz kernel almost everywhere in its second
variable.  No pointwise strengthening on diagonal null sets is made. -/
theorem treeDiagram_le_of_ae_le_riesz {β : ℝ} (hβ0 : 0 < β)
    (hβ2 : 2 * β < (Module.finrank ℝ E : ℝ))
    {G : E → E → ℝ≥0∞}
    (hGmeas : Measurable (fun z : E × E => G z.1 z.2)) {C : ℝ≥0∞}
    (hG : ∀ x, ∀ᵐ y ∂volume, G x y ≤ C * I534.rieszKernel β x y)
    {n : ℕ} (t : RTree (Fin n)) (ht : RTree.FullyLabelled t)
    {A : ℝ≥0∞} (hA : 1 ≤ A) {φ : E → ℝ≥0∞} (hφ : Measurable φ)
    (hφbound : ∀ y, φ y ≤ A * I534.decayWeight
      (2 * ((Module.finrank ℝ E : ℝ) - β)) y) :
    I111.treeDiagram volume G (fun _ => φ) t ≤
      (A * (C * ENNReal.ofReal (I534.convK (E := E)
        ((Module.finrank ℝ E : ℝ) - β)))) ^ n *
      (C * ENNReal.ofReal (I534.convK (E := E)
        ((Module.finrank ℝ E : ℝ) - β))) ^ (n - 1) := by
  have hconv := hconv_of_ae_le_riesz (E := E) hβ0 hβ2 hG
  have hleaves : t.numLeaves = n := by
    simpa only [RTree.numLeaves, Fintype.card_fin] using ht.2
  have hbound := I534.diagramWeight_le (β := β) (G := G)
    (K := C * ENNReal.ofReal (I534.convK (E := E)
      ((Module.finrank ℝ E : ℝ) - β))) hA hconv hφbound (eraseLabels t) 0
  calc
    I111.treeDiagram volume G (fun _ => φ) t =
        posTreeIntegral volume G φ t 0 :=
      treeDiagram_eq_posTreeIntegral_of_fullyLabelled volume G φ t ht
    _ = I534.diagramWeight G φ (eraseLabels t) 0 :=
      posTreeIntegral_eq_diagramWeight volume G φ hGmeas hφ rfl t 0
    _ ≤ (A * (C * ENNReal.ofReal (I534.convK (E := E)
          ((Module.finrank ℝ E : ℝ) - β)))) ^ (eraseLabels t).leafCount *
        (C * ENNReal.ofReal (I534.convK (E := E)
          ((Module.finrank ℝ E : ℝ) - β))) ^ (eraseLabels t).nodeCount *
        I534.decayWeight ((Module.finrank ℝ E : ℝ) - β) 0 := hbound
    _ = (A * (C * ENNReal.ofReal (I534.convK (E := E)
          ((Module.finrank ℝ E : ℝ) - β)))) ^ n *
        (C * ENNReal.ofReal (I534.convK (E := E)
          ((Module.finrank ℝ E : ℝ) - β))) ^ (n - 1) := by
      rw [leafCount_eraseLabels, nodeCount_eraseLabels, hleaves]
      simp [I534.decayWeight]

/-- Exact non-plane source-class factorial estimate from the a.e. Green
comparison. -/
theorem canonicalMomentDiagram_factorial_le_of_ae_le_riesz
    {β : ℝ} (hβ0 : 0 < β) (hβ2 : 2 * β < (Module.finrank ℝ E : ℝ))
    {G : E → E → ℝ≥0∞}
    (hGmeas : Measurable (fun z : E × E => G z.1 z.2)) {C : ℝ≥0∞}
    (hC1 : 1 ≤ C)
    (hG : ∀ x, ∀ᵐ y ∂volume, G x y ≤ C * I534.rieszKernel β x y)
    {n : ℕ} (hn : 1 ≤ n) {A K : ℝ≥0∞} (hA : 1 ≤ A)
    (hK : ENNReal.ofReal (I534.convK (E := E)
      ((Module.finrank ℝ E : ℝ) - β)) ≤ K) (hK1 : 1 ≤ K)
    {φ : E → ℝ≥0∞} (hφ : Measurable φ)
    (hφbound : ∀ y, φ y ≤ A * I534.decayWeight
      (2 * ((Module.finrank ℝ E : ℝ) - β)) y) :
    I111.canonicalMomentDiagram volume G (fun _ : Fin n => φ) ≤
      (8 * A * (C * K) * (C * K)) ^ n * (n.factorial : ℝ≥0∞) := by
  have hCK1 : 1 ≤ C * K := by
    calc
      (1 : ℝ≥0∞) = 1 * 1 := by rw [one_mul]
      _ ≤ C * K := mul_le_mul' hC1 hK1
  apply canonicalMomentDiagram_factorial_le_of_tree_bound hn volume G
    (fun _ : Fin n => φ) A (C * K) hCK1
  intro S _hS
  have htree := treeDiagram_le_of_ae_le_riesz hβ0 hβ2 hGmeas hG
    (RTree.orbitRep (Fin n) S) (fullyLabelled_orbitRep S) hA hφ hφbound
  exact htree.trans (by
    apply mul_le_mul'
    · exact pow_le_pow_left' (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hK zero_le) zero_le) n
    · exact pow_le_pow_left' (mul_le_mul_of_nonneg_left hK zero_le) (n - 1))

/-- Conditional repeated nonnegative-test estimate for any supplied candidate
with the exact numbered moment formula at the same Green kernel. -/
theorem exists_repeatedSourceTestMoment_factorial_bound_of_ae_le_riesz
    {β : ℝ} (hβ0 : 0 < β) (hβ2 : 2 * β < (Module.finrank ℝ E : ℝ))
    {G : E → E → ℝ≥0∞}
    (hGmeas : Measurable (fun z : E × E => G z.1 z.2)) {C : ℝ≥0∞}
    (hCfin : C ≠ ⊤) (hC1 : 1 ≤ C)
    (hG : ∀ x, ∀ᵐ y ∂volume, G x y ≤ C * I534.rieszKernel β x y)
    (N : Measure (I111.ExcursionCarrier E)) (hN : I111.HasCanonicalMomentFormula N volume G)
    (φ : I111.SourceTest E) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ n : ℕ, 1 ≤ n →
      I111.randomProductMoment N (fun _ : Fin n => φ) ≤
        D ^ n * (n.factorial : ℝ≥0∞) := by
  have hs0 : 0 < (Module.finrank ℝ E : ℝ) - β := by linarith
  obtain ⟨A, hAfin, hA1, hA⟩ := sourceTest_exists_decayEnvelope φ hs0
  let K0 : ℝ≥0∞ := ENNReal.ofReal (I534.convK (E := E)
    ((Module.finrank ℝ E : ℝ) - β))
  let K : ℝ≥0∞ := max 1 K0
  let D : ℝ≥0∞ := 8 * A * (C * K) * (C * K)
  have hK0fin : K0 ≠ ⊤ := by
    dsimp only [K0]
    exact I534.convK_ofReal_ne_top β
  have hKfin : K ≠ ⊤ := by
    dsimp only [K]
    finiteness
  have hDfin : D ≠ ⊤ := by
    dsimp only [D]
    finiteness
  refine ⟨D, hDfin, ?_⟩
  intro n hn
  let w : E → ℝ≥0∞ := fun y => (φ.toFun y : ℝ≥0∞)
  have hw : Measurable w := φ.continuous_toFun.measurable.coe_nnreal_ennreal
  have hwbound : ∀ y, w y ≤ A * I534.decayWeight
      (2 * ((Module.finrank ℝ E : ℝ) - β)) y := hA
  have hdiag := canonicalMomentDiagram_factorial_le_of_ae_le_riesz hβ0 hβ2
    hGmeas hC1 hG hn hA1 (le_max_right 1 K0) (le_max_left 1 K0) hw hwbound
  calc
    I111.randomProductMoment N (fun _ : Fin n => φ) =
        I111.canonicalMomentDiagram volume G
          (I111.testWeight (fun _ : Fin n => φ)) := hN n hn (fun _ : Fin n => φ)
    _ = I111.canonicalMomentDiagram volume G (fun _ : Fin n => w) := rfl
    _ ≤ (8 * A * (C * K) * (C * K)) ^ n * (n.factorial : ℝ≥0∞) := hdiag
    _ = D ^ n * (n.factorial : ℝ≥0∞) := rfl

/-- Full real-test factorial conclusion from an a.e. Riesz comparison and only
the numbered nonnegative canonical moment formula. -/
theorem exists_realAbsTestMoment_factorial_bound_of_ae_le_riesz
    {β : ℝ} (hβ0 : 0 < β) (hβ2 : 2 * β < (Module.finrank ℝ E : ℝ))
    {G : E → E → ℝ≥0∞}
    (hGmeas : Measurable (fun z : E × E => G z.1 z.2)) {C : ℝ≥0∞}
    (hCfin : C ≠ ⊤) (hC1 : 1 ≤ C)
    (hG : ∀ x, ∀ᵐ y ∂volume, G x y ≤ C * I534.rieszKernel β x y)
    (N : Measure (I111.ExcursionCarrier E)) (hN : I111.HasCanonicalMomentFormula N volume G)
    (φ : E → ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    ∃ D : ℝ≥0, ∀ p : ℕ, 1 ≤ p →
      realAbsTestMoment N φ p ≤ (D : ℝ≥0∞) ^ p * (p.factorial : ℝ≥0∞) := by
  apply exists_realAbsTestMoment_factorial_bound N φ hφ hφc
  exact exists_repeatedSourceTestMoment_factorial_bound_of_ae_le_riesz
    hβ0 hβ2 hGmeas hCfin hC1 hG N hN (absSourceTest φ hφ hφc)

end PercLib.CriticalLRP.Orchestration.I534SourceAssembly

end
