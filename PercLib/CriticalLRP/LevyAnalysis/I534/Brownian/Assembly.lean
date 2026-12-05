/-
Integrated from member packet `smx9hs04l/m4` after coordinator source review
and independent strict compilation. Detailed source mappings are retained in
the batch documentation. This is PARTIAL support, not a FULL promotion.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.I534.Brownian.Basic

/-!
# Brownian instantiation of the labelled I.5.34 estimate

The global covariance-transported Green comparison is fed into the existing
convolution induction and the accepted non-plane labelled source-tree assembly.
No tree-counting argument is reproved.  The final source-test estimate is
conditional on an explicit canonical moment formula for the same Brownian Green
kernel; it neither constructs `N` nor assumes an unnamed moment existential.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Pointwise RealInnerProductSpace MatrixOrder BigOperators

namespace PercLib.CriticalLRP.Orchestration.I534Brownian

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.Orchestration.I534Canonical
open PercLib.CriticalLRP.TreeExpansion
open PercLib.CriticalLRP.LevyAnalysis.I535

/-! ## Measurability and convolution transport -/

/-- Joint measurability of production's covariance-transported Brownian kernel. -/
theorem measurable_transportedBrownianGreenKernel_pair
    {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) (hf : LinearMap.det f ≠ 0) :
    Measurable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      transportedBrownianGreenKernel f hf z.1 z.2) := by
  classical
  have hreal : Measurable (transportedGreenReal f hf) := by
    unfold transportedGreenReal isoGreenReal
    exact measurable_const.mul ((measurable_isoResolventReal 0).comp
      (covarianceRoot f hf).symm.continuous.measurable)
  exact hreal.ennreal_ofReal.comp (measurable_fst.sub measurable_snd)

/-- A pointwise scalar comparison with the Riesz kernel transports its proved
convolution-decay estimate.  The source leaf envelope and decay exponent are
unchanged; the scalar is absorbed only into the convolution constant. -/
theorem hconv_of_le_riesz
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {β : ℝ} (hβ0 : 0 < β) (hβ2 : 2 * β < (Module.finrank ℝ E : ℝ))
    {G : E → E → ℝ≥0∞} {C : ℝ≥0∞}
    (hG : ∀ x y, G x y ≤ C * I534.rieszKernel β x y) :
    ∀ (x : E) (B : ℝ≥0∞) (u : E → ℝ≥0∞),
      (∀ y, u y ≤ B * I534.decayWeight
        (2 * ((Module.finrank ℝ E : ℝ) - β)) y) →
      ∫⁻ y, G x y * u y ≤
        B * (C * ENNReal.ofReal (I534.convK (E := E)
          ((Module.finrank ℝ E : ℝ) - β))) *
          I534.decayWeight ((Module.finrank ℝ E : ℝ) - β) x := by
  intro x B u hu
  let w : E → ℝ≥0∞ := I534.decayWeight (2 * ((Module.finrank ℝ E : ℝ) - β))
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
      apply lintegral_mono
      intro y
      exact mul_le_mul' (hG x y) (hu y)
    _ = C * ∫⁻ y, I534.rieszKernel β x y * (B * w y) := by
      simpa only [mul_assoc] using lintegral_const_mul C hmeas
    _ ≤ C * (B * ENNReal.ofReal (I534.convK (E := E)
          ((Module.finrank ℝ E : ℝ) - β)) *
        I534.decayWeight ((Module.finrank ℝ E : ℝ) - β) x) :=
      mul_le_mul_of_nonneg_left hR zero_le
    _ = B * (C * ENNReal.ofReal (I534.convK (E := E)
          ((Module.finrank ℝ E : ℝ) - β))) *
        I534.decayWeight ((Module.finrank ℝ E : ℝ) - β) x := by
      ring

/-! ## The exact non-plane labelled source diagrams -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Uniform bound for each genuine fully labelled source tree evaluated with the
literal covariance-transported Brownian Green kernel. -/
theorem treeDiagram_le_brownian_of_fullyLabelled
    (hd : 4 < Fintype.card ι)
    (f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) (hf : LinearMap.det f ≠ 0)
    (i : ι) {n : ℕ} (t : RTree (Fin n)) (ht : RTree.FullyLabelled t)
    {A : ℝ≥0∞} (hA : 1 ≤ A) {φ : EuclideanSpace ℝ ι → ℝ≥0∞}
    (hφ : Measurable φ)
    (hφbound : ∀ y, φ y ≤ A * I534.decayWeight
      (2 * ((Fintype.card ι : ℝ) - 2)) y) :
    I111.treeDiagram volume (transportedBrownianGreenKernel f hf) (fun _ => φ) t ≤
      (A * (ENNReal.ofReal (brownianRieszConstant f hf i) *
        ENNReal.ofReal (I534.convK (E := EuclideanSpace ℝ ι)
          ((Fintype.card ι : ℝ) - 2)))) ^ n *
        (ENNReal.ofReal (brownianRieszConstant f hf i) *
          ENNReal.ofReal (I534.convK (E := EuclideanSpace ℝ ι)
            ((Fintype.card ι : ℝ) - 2))) ^ (n - 1) := by
  classical
  let G := transportedBrownianGreenKernel f hf
  let C : ℝ≥0∞ := ENNReal.ofReal (brownianRieszConstant f hf i)
  have hd2 : 2 < Fintype.card ι := by omega
  have hβ2 : 2 * (2 : ℝ) <
      (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) := by
    rw [finrank_euclideanSpace]
    exact_mod_cast hd
  have hcomp : ∀ x y, G x y ≤ C * I534.rieszKernel 2 x y := by
    intro x y
    exact transportedBrownianGreenKernel_le_riesz hd2 f hf i x y
  have hconv := hconv_of_le_riesz (E := EuclideanSpace ℝ ι)
    (β := (2 : ℝ)) (by norm_num) hβ2 hcomp
  have hleaves : t.numLeaves = n := by
    simpa only [RTree.numLeaves, Fintype.card_fin] using ht.2
  have hφbound' : ∀ y, φ y ≤ A * I534.decayWeight
      (2 * ((Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) - 2)) y := by
    simpa only [finrank_euclideanSpace] using hφbound
  have hbound' := I534.diagramWeight_le (β := (2 : ℝ)) (G := G)
    (K := C * ENNReal.ofReal (I534.convK (E := EuclideanSpace ℝ ι)
      ((Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) - 2)))
    hA hconv hφbound' (eraseLabels t) 0
  calc
    I111.treeDiagram volume G (fun _ => φ) t =
        posTreeIntegral volume G φ t 0 :=
      treeDiagram_eq_posTreeIntegral_of_fullyLabelled volume G φ t ht
    _ = I534.diagramWeight G φ (eraseLabels t) 0 :=
      posTreeIntegral_eq_diagramWeight volume G φ
        (measurable_transportedBrownianGreenKernel_pair f hf) hφ rfl t 0
    _ ≤ (A * (C * ENNReal.ofReal (I534.convK (E := EuclideanSpace ℝ ι)
          ((Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) - 2)))) ^
          (eraseLabels t).leafCount *
        (C * ENNReal.ofReal (I534.convK (E := EuclideanSpace ℝ ι)
          ((Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) - 2))) ^
          (eraseLabels t).nodeCount *
          I534.decayWeight
            ((Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) - 2) 0 := hbound'
    _ = (A * (C * ENNReal.ofReal (I534.convK (E := EuclideanSpace ℝ ι)
          ((Fintype.card ι : ℝ) - 2)))) ^ n *
        (C * ENNReal.ofReal (I534.convK (E := EuclideanSpace ℝ ι)
          ((Fintype.card ι : ℝ) - 2))) ^ (n - 1) := by
      rw [leafCount_eraseLabels, nodeCount_eraseLabels, hleaves]
      simp [I534.decayWeight, C, finrank_euclideanSpace]

omit [DecidableEq ι] in
/-- **Brownian Green instantiation of the canonical non-plane source estimate.**
For `d > 4`, the exact right-hand side of (I.1.11), evaluated with the literal
covariance-transported Brownian kernel, has factorial growth. -/
theorem canonicalMomentDiagram_factorial_le_brownian
    (hd : 4 < Fintype.card ι)
    (f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) (hf : LinearMap.det f ≠ 0)
    (i : ι) {n : ℕ} (hn : 1 ≤ n)
    {A K : ℝ≥0∞} (hA : 1 ≤ A)
    (hK : ENNReal.ofReal (I534.convK (E := EuclideanSpace ℝ ι)
      ((Fintype.card ι : ℝ) - 2)) ≤ K) (hK1 : 1 ≤ K)
    {φ : EuclideanSpace ℝ ι → ℝ≥0∞} (hφ : Measurable φ)
    (hφbound : ∀ y, φ y ≤ A * I534.decayWeight
      (2 * ((Fintype.card ι : ℝ) - 2)) y) :
    I111.canonicalMomentDiagram volume (transportedBrownianGreenKernel f hf)
        (fun _ : Fin n => φ) ≤
      (8 * A * (ENNReal.ofReal (brownianRieszConstant f hf i) * K) *
        (ENNReal.ofReal (brownianRieszConstant f hf i) * K)) ^ n *
          (n.factorial : ℝ≥0∞) := by
  classical
  let C : ℝ≥0∞ := ENNReal.ofReal (brownianRieszConstant f hf i)
  let K0 : ℝ≥0∞ := ENNReal.ofReal (I534.convK (E := EuclideanSpace ℝ ι)
    ((Fintype.card ι : ℝ) - 2))
  have hC1 : 1 ≤ C := by
    dsimp only [C]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_brownianRieszConstant f hf i)
  have hCK1 : 1 ≤ C * K := by
    calc
      (1 : ℝ≥0∞) = 1 * 1 := by rw [one_mul]
      _ ≤ C * K := mul_le_mul' hC1 hK1
  apply canonicalMomentDiagram_factorial_le_of_tree_bound hn volume
    (transportedBrownianGreenKernel f hf) (fun _ : Fin n => φ) A (C * K) hCK1
  intro S _hS
  have htree := treeDiagram_le_brownian_of_fullyLabelled hd f hf i
    (RTree.orbitRep (Fin n) S) (fullyLabelled_orbitRep S) hA hφ hφbound
  exact htree.trans (by
    apply mul_le_mul'
    · exact pow_le_pow_left' (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hK zero_le) zero_le) n
    · exact pow_le_pow_left' (mul_le_mul_of_nonneg_left hK zero_le) (n - 1))

omit [DecidableEq ι] in
/-- Conditional factorial estimate for repeated source-test moments of any
candidate `N` satisfying (I.1.11) with the actual transported Brownian kernel. -/
theorem exists_repeatedSourceTestMoment_factorial_bound_brownian
    (hd : 4 < Fintype.card ι)
    (f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) (hf : LinearMap.det f ≠ 0)
    (i : ι) (N : Measure (I111.ExcursionCarrier (EuclideanSpace ℝ ι)))
    (hN : I111.HasCanonicalMomentFormula N volume (transportedBrownianGreenKernel f hf))
    (φ : I111.SourceTest (EuclideanSpace ℝ ι)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n : ℕ, 1 ≤ n →
      I111.randomProductMoment N (fun _ : Fin n => φ) ≤
        C ^ n * (n.factorial : ℝ≥0∞) := by
  classical
  have hs0 : 0 < (Fintype.card ι : ℝ) - 2 := by
    have hdR : (4 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨A, hAfin, hA1, hA⟩ := sourceTest_exists_decayEnvelope φ hs0
  let K0 : ℝ≥0∞ := ENNReal.ofReal (I534.convK (E := EuclideanSpace ℝ ι)
    ((Fintype.card ι : ℝ) - 2))
  let K : ℝ≥0∞ := max 1 K0
  let B : ℝ≥0∞ := ENNReal.ofReal (brownianRieszConstant f hf i)
  let C : ℝ≥0∞ := 8 * A * (B * K) * (B * K)
  have hK0fin : K0 ≠ ⊤ := by
    dsimp only [K0]
    exact ENNReal.ofReal_ne_top
  have hKfin : K ≠ ⊤ := by
    dsimp only [K]
    finiteness
  have hBfin : B ≠ ⊤ := ENNReal.ofReal_ne_top
  have hK : K0 ≤ K := le_max_right _ _
  have hK1 : 1 ≤ K := le_max_left _ _
  have hCfin : C ≠ ⊤ := by
    dsimp only [C]
    finiteness
  refine ⟨C, hCfin, ?_⟩
  intro n hn
  let w : EuclideanSpace ℝ ι → ℝ≥0∞ := fun y => (φ.toFun y : ℝ≥0∞)
  have hw : Measurable w := φ.continuous_toFun.measurable.coe_nnreal_ennreal
  have hwbound : ∀ y, w y ≤ A * I534.decayWeight
      (2 * ((Fintype.card ι : ℝ) - 2)) y := hA
  have hdiag := canonicalMomentDiagram_factorial_le_brownian hd f hf i hn
    hA1 hK hK1 hw hwbound
  calc
    I111.randomProductMoment N (fun _ : Fin n => φ) =
        I111.canonicalMomentDiagram volume (transportedBrownianGreenKernel f hf)
          (I111.testWeight (fun _ : Fin n => φ)) := hN n hn (fun _ : Fin n => φ)
    _ = I111.canonicalMomentDiagram volume (transportedBrownianGreenKernel f hf)
          (fun _ : Fin n => w) := rfl
    _ ≤ (8 * A * (B * K) * (B * K)) ^ n * (n.factorial : ℝ≥0∞) := hdiag
    _ = C ^ n * (n.factorial : ℝ≥0∞) := rfl

end PercLib.CriticalLRP.Orchestration.I534Brownian

end
