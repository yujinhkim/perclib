/-
Theorem I.1.17 support: bounded continuous moment functionals on finite measures.

A mass window is compactly supported.  Consequently a product of the windowed
mass with arbitrarily many bounded-continuous test integrals is again bounded,
although the unwindowed test moments are not bounded on all finite measures.
-/
module

public import PercLib.CriticalLRP.Analysis.CriticalDimension.I117.Defs
public import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # Mass-windowed random-measure moments

The definitions and bounds in this file supply the bounded continuous
functionals used in the noncompact moment problem for I.1.17. -/

set_option linter.hashCommand false

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology Bornology
open scoped ENNReal NNReal Topology BoundedContinuousFunction BigOperators

namespace PercLib.CriticalLRP.I117.RandomMeasure

variable {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E]

/-- The real value of a nonnegative bounded continuous test against a finite
measure. -/
noncomputable def testEval (μ : FiniteMeasure E) (φ : E →ᵇ ℝ≥0) : ℝ :=
  μ.testAgainstNN φ

/-- A compactly supported continuous function of the total mass. -/
noncomputable def massWindow (g : C_cb(ℝ, ℝ)) (μ : FiniteMeasure E) : ℝ :=
  (g : ℝ →ᵇ ℝ) (μ.mass : ℝ)

/-- The bounded-continuous random-measure moment with a compactly supported
mass window. -/
noncomputable def windowedMoment (g : C_cb(ℝ, ℝ)) {n : ℕ}
    (φ : Fin n → E →ᵇ ℝ≥0) (μ : FiniteMeasure E) : ℝ :=
  massWindow g μ * ∏ i, testEval μ (φ i)

omit [OpensMeasurableSpace E] in
@[simp] theorem testEval_zero (μ : FiniteMeasure E) :
    testEval μ 0 = 0 := by
  simp [testEval]

omit [OpensMeasurableSpace E] in
@[simp] theorem zero_testEval (φ : E →ᵇ ℝ≥0) :
    testEval 0 φ = 0 := by
  simp [testEval]

omit [OpensMeasurableSpace E] in
theorem testEval_nonneg (μ : FiniteMeasure E) (φ : E →ᵇ ℝ≥0) :
    0 ≤ testEval μ φ := by
  exact NNReal.coe_nonneg _

/-- The basic moment bound before mass truncation. -/
theorem testEval_le (μ : FiniteMeasure E) (φ : E →ᵇ ℝ≥0) :
    testEval μ φ ≤ (nndist φ 0 : ℝ) * (μ.mass : ℝ) := by
  have h := μ.testAgainstNN_lipschitz_estimate φ 0
  simp only [FiniteMeasure.testAgainstNN_zero, zero_add] at h
  exact_mod_cast h

/-- Test integrals are continuous in the weak topology on finite measures. -/
theorem continuous_testEval (φ : E →ᵇ ℝ≥0) : Continuous (testEval (E := E) · φ) := by
  exact NNReal.continuous_coe.comp (FiniteMeasure.continuous_testAgainstNN_eval φ)

/-- Mass windows are continuous. -/
theorem continuous_massWindow (g : C_cb(ℝ, ℝ)) :
    Continuous (massWindow (E := E) g) := by
  exact (g : ℝ →ᵇ ℝ).continuous.comp
    (NNReal.continuous_coe.comp FiniteMeasure.continuous_mass)

/-- Windowed moments are continuous. -/
theorem continuous_windowedMoment (g : C_cb(ℝ, ℝ)) {n : ℕ}
    (φ : Fin n → E →ᵇ ℝ≥0) : Continuous (windowedMoment g φ) := by
  exact (continuous_massWindow g).mul
    (continuous_finsetProd _ (fun i _ => continuous_testEval (φ i)))

/-- A compactly supported window has a real radius outside which it vanishes. -/
theorem exists_window_radius (g : C_cb(ℝ, ℝ)) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, R < |x| → (g : ℝ →ᵇ ℝ) x = 0 := by
  obtain ⟨R, hR⟩ := (mem_compactlySupported.mp g.2).isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x hx => ?_⟩
  have hxnot : x ∉ Metric.closedBall (0 : ℝ) R := by
    intro h
    have hxR : |x| ≤ R := by simpa [Real.dist_eq] using h
    have hmax : R ≤ max R 1 := le_max_left _ _
    linarith
  apply image_eq_zero_of_notMem_tsupport
  intro hxs
  exact hxnot (hR hxs)

/-- Multiplication of compactly supported windows. -/
noncomputable def windowMul (g h : C_cb(ℝ, ℝ)) : C_cb(ℝ, ℝ) :=
  ⟨(g : ℝ →ᵇ ℝ) * h, mem_compactlySupported.mpr
    (mem_compactlySupported.mp g.2).mul_right⟩

@[simp] theorem windowMul_apply (g h : C_cb(ℝ, ℝ)) (x : ℝ) :
    (windowMul g h : ℝ →ᵇ ℝ) x = (g : ℝ →ᵇ ℝ) x * (h : ℝ →ᵇ ℝ) x := rfl

omit [TopologicalSpace E] [OpensMeasurableSpace E] in
@[simp] theorem massWindow_windowMul (g h : C_cb(ℝ, ℝ)) (μ : FiniteMeasure E) :
    massWindow (windowMul g h) μ = massWindow g μ * massWindow h μ := rfl

/-- The explicit bound that makes a windowed moment a bounded continuous
function. -/
theorem norm_windowedMoment_le (g : C_cb(ℝ, ℝ)) {n : ℕ}
    (φ : Fin n → E →ᵇ ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : FiniteMeasure E, ‖windowedMoment g φ μ‖ ≤ C := by
  obtain ⟨R, hR, hgR⟩ := exists_window_radius g
  let C := ‖(g : ℝ →ᵇ ℝ)‖ * R ^ n * ∏ i, (nndist (φ i) 0 : ℝ)
  refine ⟨C, by positivity, fun μ => ?_⟩
  by_cases hμ : R < (μ.mass : ℝ)
  · have hmabs : R < |(μ.mass : ℝ)| := by
      rwa [abs_of_nonneg (NNReal.coe_nonneg _)]
    rw [windowedMoment, massWindow, hgR _ hmabs, zero_mul, norm_zero]
    positivity
  · have hm : (μ.mass : ℝ) ≤ R := le_of_not_gt hμ
    have heval : ∀ i : Fin n, testEval μ (φ i) ≤
        (nndist (φ i) 0 : ℝ) * R :=
      fun i => (testEval_le μ (φ i)).trans
        (mul_le_mul_of_nonneg_left hm (NNReal.coe_nonneg _))
    have hprod : ∏ i, testEval μ (φ i) ≤
        (∏ i, (nndist (φ i) 0 : ℝ)) * R ^ n := by
      calc
        ∏ i, testEval μ (φ i) ≤
            ∏ i, ((nndist (φ i) 0 : ℝ) * R) := by
          exact Finset.prod_le_prod₀ (fun i _ => testEval_nonneg μ (φ i))
            (fun i _ => heval i)
        _ = (∏ i, (nndist (φ i) 0 : ℝ)) * R ^ n := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    rw [windowedMoment, norm_mul, norm_prod]
    have hnormg : ‖massWindow g μ‖ ≤ ‖(g : ℝ →ᵇ ℝ)‖ :=
      (g : ℝ →ᵇ ℝ).norm_coe_le_norm _
    have hnonnegprod : 0 ≤ ∏ i, ‖testEval μ (φ i)‖ := by positivity
    calc
      ‖massWindow g μ‖ * ∏ i, ‖testEval μ (φ i)‖ ≤
          ‖(g : ℝ →ᵇ ℝ)‖ * ∏ i, ‖testEval μ (φ i)‖ := by gcongr
      _ = ‖(g : ℝ →ᵇ ℝ)‖ * ∏ i, testEval μ (φ i) := by
        congr 1
        apply Finset.prod_congr rfl
        intro i hi
        exact Real.norm_of_nonneg (testEval_nonneg μ (φ i))
      _ ≤ ‖(g : ℝ →ᵇ ℝ)‖ * ((∏ i, (nndist (φ i) 0 : ℝ)) * R ^ n) := by
        gcongr
      _ = C := by simp only [C]; ring

/-- Windowed moments as bounded continuous functions. -/
noncomputable def windowedMomentBCF (g : C_cb(ℝ, ℝ)) {n : ℕ}
    (φ : Fin n → E →ᵇ ℝ≥0) : FiniteMeasure E →ᵇ ℝ where
  toFun := windowedMoment g φ
  continuous_toFun := continuous_windowedMoment g φ
  map_bounded' := by
    obtain ⟨C, hC, hbound⟩ := norm_windowedMoment_le (E := E) g φ
    exact ⟨2 * C, fun μ ν => BoundedContinuousFunction.dist_le_two_norm' (fun ξ => hbound ξ) μ ν⟩

@[simp] theorem windowedMomentBCF_apply (g : C_cb(ℝ, ℝ)) {n : ℕ}
    (φ : Fin n → E →ᵇ ℝ≥0) (μ : FiniteMeasure E) :
    windowedMomentBCF g φ μ = windowedMoment g φ μ := rfl


theorem windowedMomentBCF_mul (g h : C_cb(ℝ, ℝ)) {n m : ℕ}
    (φ : Fin n → E →ᵇ ℝ≥0) (ψ : Fin m → E →ᵇ ℝ≥0) :
    windowedMomentBCF g φ * windowedMomentBCF h ψ =
      windowedMomentBCF (windowMul g h) (Fin.append φ ψ) := by
  ext μ
  simp only [BoundedContinuousFunction.mul_apply, windowedMomentBCF_apply,
    windowedMoment, massWindow_windowMul, Fin.prod_univ_add, Fin.append_left,
    Fin.append_right]
  ring

/-- The constant function or one compactly-windowed test moment. -/
def IsMomentBasis (F : FiniteMeasure E →ᵇ ℝ) : Prop :=
  F = 1 ∨ ∃ (g : C_cb(ℝ, ℝ)) (_ : (g : ℝ →ᵇ ℝ) 0 = 0)
    (n : ℕ) (φ : Fin n → E →ᵇ ℝ≥0), F = windowedMomentBCF g φ

/-- Linear span of the constant and the windowed moments. -/
noncomputable def momentSpan : Submodule ℝ (FiniteMeasure E →ᵇ ℝ) :=
  Submodule.span ℝ {F | IsMomentBasis F}

theorem isMomentBasis_mul {a b : FiniteMeasure E →ᵇ ℝ}
    (ha : IsMomentBasis a) (hb : IsMomentBasis b) : IsMomentBasis (a * b) := by
  rcases ha with rfl | ⟨g, hg, n, φ, rfl⟩
  · simpa using hb
  rcases hb with rfl | ⟨h, hh, m, ψ, rfl⟩
  · simp only [mul_one]
    exact Or.inr ⟨g, hg, n, φ, rfl⟩
  exact Or.inr ⟨windowMul g h, by simp [hg, hh], n + m, Fin.append φ ψ,
    (windowedMomentBCF_mul g h φ ψ)⟩

theorem mul_mem_momentSpan {a b : FiniteMeasure E →ᵇ ℝ}
    (ha : a ∈ momentSpan (E := E)) (hb : b ∈ momentSpan (E := E)) :
    a * b ∈ momentSpan (E := E) := by
  refine Submodule.span_induction (p := fun x _ => x * b ∈ momentSpan) ?_ ?_ ?_ ?_ ha
  · intro x hx
    refine Submodule.span_induction (p := fun y _ => x * y ∈ momentSpan) ?_ ?_ ?_ ?_ hb
    · intro y hy
      exact Submodule.subset_span (isMomentBasis_mul hx hy)
    · simp
    · intro y z _ _ hy hz
      rw [mul_add]
      exact (momentSpan).add_mem hy hz
    · intro r y _ hy
      rw [mul_smul_comm]
      exact (momentSpan).smul_mem r hy
  · simp
  · intro x y _ _ hx hy
    rw [add_mul]
    exact (momentSpan).add_mem hx hy
  · intro r x _ hx
    rw [smul_mul_assoc]
    exact (momentSpan).smul_mem r hx

/-- The star algebra generated by all mass-windowed test moments. -/
noncomputable def momentAlgebra : StarSubalgebra ℝ (FiniteMeasure E →ᵇ ℝ) where
  carrier := momentSpan (E := E)
  zero_mem' := (momentSpan).zero_mem
  one_mem' := Submodule.subset_span (Or.inl rfl)
  mul_mem' := mul_mem_momentSpan
  add_mem' := (momentSpan).add_mem
  algebraMap_mem' := by
    intro r
    rw [Algebra.algebraMap_eq_smul_one]
    exact (momentSpan).smul_mem r (Submodule.subset_span (Or.inl rfl))
  star_mem' := by
    intro F hF
    change star F ∈ momentSpan (E := E)
    change F ∈ momentSpan (E := E) at hF
    have hstar : star F = F := by
      ext μ
      simp
    rwa [hstar]

theorem one_mem_momentAlgebra : (1 : FiniteMeasure E →ᵇ ℝ) ∈ momentAlgebra (E := E) :=
  (one_mem (s := momentAlgebra (E := E)))

theorem windowedMoment_mem_momentAlgebra (g : C_cb(ℝ, ℝ))
    (hg : (g : ℝ →ᵇ ℝ) 0 = 0) {n : ℕ} (φ : Fin n → E →ᵇ ℝ≥0) :
    windowedMomentBCF g φ ∈ momentAlgebra (E := E) := by
  exact Submodule.subset_span (Or.inr ⟨g, hg, n, φ, rfl⟩)


/-- A compactly supported window separating a positive point `a` from zero and
from a second nonnegative point `b`. -/
theorem exists_window_one_zero {a b : ℝ} (ha : 0 < a) (hab : a ≠ b) :
    ∃ g : C_cb(ℝ, ℝ), (g : ℝ →ᵇ ℝ) a = 1 ∧
      (g : ℝ →ᵇ ℝ) b = 0 ∧ (g : ℝ →ᵇ ℝ) 0 = 0 := by
  have hd : Disjoint ({a} : Set ℝ) ({0, b} : Set ℝ) := by
    rw [Set.disjoint_left]
    intro x hxa hxb
    rw [Set.mem_singleton_iff] at hxa
    subst x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxb
    rcases hxb with rfl | rfl
    · exact (ne_of_gt ha) rfl
    · exact hab rfl
  obtain ⟨f, hfa, hft, hfsupp, hfrange⟩ :=
    exists_continuous_one_zero_of_isCompact (isCompact_singleton : IsCompact ({a} : Set ℝ))
      (Set.toFinite ({0, b} : Set ℝ)).isClosed hd
  let G : C_cb(ℝ, ℝ) := ⟨ofCompactSupport f f.continuous hfsupp,
    ofCompactSupport_mem f f.continuous hfsupp⟩
  refine ⟨G, ?_, ?_, ?_⟩
  · change f a = 1
    exact hfa (Set.mem_singleton a)
  · change f b = 0
    exact hft (by simp : b ∈ ({0, b} : Set ℝ))
  · change f 0 = 0
    exact hft (by simp : (0 : ℝ) ∈ ({0, b} : Set ℝ))

section Separation

variable [BorelSpace E] [HasOuterApproxClosed E]

omit [OpensMeasurableSpace E] in
/-- Nonnegative test integrals separate distinct finite Borel measures. -/
theorem exists_testEval_ne {μ ν : FiniteMeasure E} (hne : μ ≠ ν) :
    ∃ φ : E →ᵇ ℝ≥0, testEval μ φ ≠ testEval ν φ := by
  by_contra h
  push Not at h
  apply hne
  apply FiniteMeasure.toMeasure_injective
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro φ
  have hφ : μ.testAgainstNN φ = ν.testAgainstNN φ := by
    apply NNReal.coe_injective
    exact h φ
  have hφ' := congrArg (fun z : ℝ≥0 => (z : ℝ≥0∞)) hφ
  simpa only [FiniteMeasure.testAgainstNN_coe_eq] using hφ'

/-- Constants and mass-windowed nonnegative test moments separate points of the
finite-measure carrier. -/
theorem momentAlgebra_separatesPoints :
    ((momentAlgebra (E := E)).map
      (BoundedContinuousFunction.toContinuousMapStarₐ ℝ)).SeparatesPoints := by
  intro μ ν hne
  by_cases hm : μ.mass = ν.mass
  · have hμ0 : μ.mass ≠ 0 := by
      intro h0
      have hμz : μ = 0 := (μ.mass_zero_iff).mp h0
      have hνz : ν = 0 := (ν.mass_zero_iff).mp (hm ▸ h0)
      exact hne (hμz.trans hνz.symm)
    obtain ⟨φ, hφ⟩ := exists_testEval_ne hne
    obtain ⟨g, hga, hg0, hgzero⟩ := exists_window_one_zero
      (a := (μ.mass : ℝ)) (b := 0)
      (by exact_mod_cast (pos_iff_ne_zero.mpr hμ0)) (NNReal.coe_ne_zero.mpr hμ0)
    let F : FiniteMeasure E →ᵇ ℝ := windowedMomentBCF g (fun _ : Fin 1 => φ)
    refine ⟨(fun ξ => F ξ), ?_, ?_⟩
    · refine ⟨F.toContinuousMapStarₐ ℝ, ?_, rfl⟩
      exact (StarSubalgebra.mem_map (S := momentAlgebra (E := E))
        (f := BoundedContinuousFunction.toContinuousMapStarₐ ℝ)
        (y := F.toContinuousMapStarₐ ℝ)).mpr
        ⟨F, windowedMoment_mem_momentAlgebra g hgzero _, rfl⟩
    · change F μ ≠ F ν
      simp only [F, windowedMomentBCF_apply, windowedMoment, massWindow, hga,
        Fin.prod_univ_one, one_mul]
      rw [← hm, hga]
      simpa using hφ
  · by_cases hμ0 : μ.mass = 0
    · have hνpos : 0 < (ν.mass : ℝ) := by
        have hν0 : ν.mass ≠ 0 := by
          intro h0
          exact hm (hμ0.trans h0.symm)
        exact_mod_cast (pos_iff_ne_zero.mpr hν0)
      obtain ⟨g, hga, hg0, hgzero⟩ := exists_window_one_zero
        (a := (ν.mass : ℝ)) (b := (μ.mass : ℝ)) hνpos
        (by exact fun h => hm (Subtype.ext h.symm))
      let F : FiniteMeasure E →ᵇ ℝ :=
        windowedMomentBCF g (fun i : Fin 0 => Fin.elim0 i)
      refine ⟨(fun ξ => F ξ), ?_, ?_⟩
      · refine ⟨F.toContinuousMapStarₐ ℝ, ?_, rfl⟩
        exact (StarSubalgebra.mem_map (S := momentAlgebra (E := E))
          (f := BoundedContinuousFunction.toContinuousMapStarₐ ℝ)
          (y := F.toContinuousMapStarₐ ℝ)).mpr
          ⟨F, windowedMoment_mem_momentAlgebra g hgzero _, rfl⟩
      · change F μ ≠ F ν
        simp [F, windowedMoment, massWindow, hμ0, hga, hgzero]
    · have hμpos : 0 < (μ.mass : ℝ) := by
        exact_mod_cast (pos_iff_ne_zero.mpr hμ0)
      obtain ⟨g, hga, hg0, hgzero⟩ := exists_window_one_zero
        (a := (μ.mass : ℝ)) (b := (ν.mass : ℝ)) hμpos
        (by exact fun h => hm (Subtype.ext h))
      let F : FiniteMeasure E →ᵇ ℝ :=
        windowedMomentBCF g (fun i : Fin 0 => Fin.elim0 i)
      refine ⟨(fun ξ => F ξ), ?_, ?_⟩
      · refine ⟨F.toContinuousMapStarₐ ℝ, ?_, rfl⟩
        exact (StarSubalgebra.mem_map (S := momentAlgebra (E := E))
          (f := BoundedContinuousFunction.toContinuousMapStarₐ ℝ)
          (y := F.toContinuousMapStarₐ ℝ)).mpr
          ⟨F, windowedMoment_mem_momentAlgebra g hgzero _, rfl⟩
      · change F μ ≠ F ν
        simp [F, windowedMoment, massWindow, hga, hg0]

end Separation



section Cemetery

variable [MeasurableSingletonClass (FiniteMeasure E)]

/-- Pad a finite law of mass at most `C` at the zero finite measure and
normalize to a probability law.  Source mass windows vanish at this cemetery
point, so their integrals are only multiplied by `C⁻¹`. -/
noncomputable def cemeteryProbability (Λ : FiniteMeasure (FiniteMeasure E))
    (C : ℝ≥0) (hC : 0 < C) (hΛ : Λ.mass ≤ C) :
    ProbabilityMeasure (FiniteMeasure E) where
  val := C⁻¹ • ((Λ : Measure (FiniteMeasure E)) +
    (C - Λ.mass) • Measure.dirac (0 : FiniteMeasure E))
  property := by
    rw [isProbabilityMeasure_iff]
    simp only [Measure.coe_smul, Pi.smul_apply, Measure.add_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), ENNReal.smul_def,
      smul_eq_mul, mul_one]
    rw [← FiniteMeasure.ennreal_mass]
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le hΛ, ← ENNReal.coe_mul,
      inv_mul_cancel₀ (ne_of_gt hC), ENNReal.coe_one]


/-- Integrals of functions vanishing at the cemetery point are scaled exactly
by the common mass bound. -/
theorem integral_cemeteryProbability [BorelSpace (FiniteMeasure E)]
    (Λ : FiniteMeasure (FiniteMeasure E)) (C : ℝ≥0) (hC : 0 < C)
    (hΛ : Λ.mass ≤ C) (F : FiniteMeasure E →ᵇ ℝ) (hF0 : F 0 = 0) :
    ∫ μ, F μ ∂(cemeteryProbability Λ C hC hΛ : Measure _) =
      (C : ℝ)⁻¹ * ∫ μ, F μ ∂(Λ : Measure (FiniteMeasure E)) := by
  change ∫ μ, F μ ∂(((C⁻¹ : ℝ≥0) : ℝ≥0∞) • ((Λ : Measure (FiniteMeasure E)) +
    (((C - Λ.mass : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0 : FiniteMeasure E)))) = _
  have hpad : Integrable F (((C - Λ.mass : ℝ≥0) : ℝ≥0∞) •
      Measure.dirac (0 : FiniteMeasure E)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [integral_smul_measure, integral_add_measure
    (BoundedContinuousFunction.integrable _ F) hpad, integral_smul_measure, integral_dirac]
  simp [hF0, smul_eq_mul]

end Cemetery

section MomentConvergence

variable [BorelSpace E] [HasOuterApproxClosed E]
variable [BorelSpace (FiniteMeasure E)]
variable {ι : Type*} {l : Filter ι}
variable {ν : ι → ProbabilityMeasure (FiniteMeasure E)}
variable {νlim : ProbabilityMeasure (FiniteMeasure E)}

omit [BorelSpace E] [HasOuterApproxClosed E] in
/-- Convergence of every source-shaped windowed moment propagates through the
whole generated star algebra. -/
theorem tendsto_integral_of_mem_momentAlgebra
    (h : ∀ (g : C_cb(ℝ, ℝ)) (_hg : (g : ℝ →ᵇ ℝ) 0 = 0) (n : ℕ)
      (φ : Fin n → E →ᵇ ℝ≥0),
      Tendsto (fun i => ∫ μ, windowedMomentBCF g φ μ ∂(ν i : Measure _)) l
        (𝓝 (∫ μ, windowedMomentBCF g φ μ ∂(νlim : Measure _))))
    {F : FiniteMeasure E →ᵇ ℝ} (hF : F ∈ momentAlgebra (E := E)) :
    Tendsto (fun i => ∫ μ, F μ ∂(ν i : Measure _)) l
      (𝓝 (∫ μ, F μ ∂(νlim : Measure _))) := by
  refine Submodule.span_induction (p := fun F _ => Tendsto
    (fun i => ∫ μ, F μ ∂(ν i : Measure _)) l
      (𝓝 (∫ μ, F μ ∂(νlim : Measure _)))) ?_ ?_ ?_ ?_ hF
  · intro F hF
    rcases hF with rfl | ⟨g, hg, n, φ, rfl⟩
    · simpa using (tendsto_const_nhds : Tendsto (fun _ : ι => (1 : ℝ)) l (𝓝 1))
    · exact h g hg n φ
  · simpa using (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℝ)) l (𝓝 0))
  · intro F G _ _ hF hG
    have hfun : ∀ i, ∫ μ, (F + G) μ ∂(ν i : Measure _) =
        (∫ μ, F μ ∂(ν i : Measure _)) + ∫ μ, G μ ∂(ν i : Measure _) := by
      intro i
      simp only [BoundedContinuousFunction.add_apply]
      exact integral_add (BoundedContinuousFunction.integrable _ F)
        (BoundedContinuousFunction.integrable _ G)
    have hlim : ∫ μ, (F + G) μ ∂(νlim : Measure _) =
        (∫ μ, F μ ∂(νlim : Measure _)) + ∫ μ, G μ ∂(νlim : Measure _) := by
      simp only [BoundedContinuousFunction.add_apply]
      exact integral_add (BoundedContinuousFunction.integrable _ F)
        (BoundedContinuousFunction.integrable _ G)
    simp only [hfun, hlim]
    exact hF.add hG
  · intro c F _ hF
    have hfun : (fun i => ∫ μ, (c • F) μ ∂(ν i : Measure _)) =
        fun i => c * ∫ μ, F μ ∂(ν i : Measure _) := by
      funext i
      simp only [BoundedContinuousFunction.smul_apply, smul_eq_mul, integral_const_mul]
    have hlim : ∫ μ, (c • F) μ ∂(νlim : Measure _) =
        c * ∫ μ, F μ ∂(νlim : Measure _) := by
      simp only [BoundedContinuousFunction.smul_apply, smul_eq_mul, integral_const_mul]
    rw [hfun, hlim]
    exact hF.const_mul c

/-- **Tightness and the source's mass-windowed moments imply weak convergence.**
No weak-convergence or determinacy statement is among the hypotheses. -/
theorem tendsto_probabilityMeasure_of_windowedMoments
    [PolishSpace (FiniteMeasure E)]
    (htight : IsTightMeasureSet {μ : Measure (FiniteMeasure E) |
      ∃ i, (ν i : Measure (FiniteMeasure E)) = μ})
    (h : ∀ (g : C_cb(ℝ, ℝ)) (_hg : (g : ℝ →ᵇ ℝ) 0 = 0) (n : ℕ)
      (φ : Fin n → E →ᵇ ℝ≥0),
      Tendsto (fun i => ∫ μ, windowedMomentBCF g φ μ ∂(ν i : Measure _)) l
        (𝓝 (∫ μ, windowedMomentBCF g φ μ ∂(νlim : Measure _)))) :
    Tendsto ν l (𝓝 νlim) := by
  exact ProbabilityMeasure.tendsto_of_tight_of_separatesPoints ℝ htight
    momentAlgebra_separatesPoints
    (fun F hF => tendsto_integral_of_mem_momentAlgebra h hF)

end MomentConvergence

end PercLib.CriticalLRP.I117.RandomMeasure

#print axioms PercLib.CriticalLRP.I117.RandomMeasure.testEval_le
#print axioms PercLib.CriticalLRP.I117.RandomMeasure.continuous_windowedMoment
#print axioms PercLib.CriticalLRP.I117.RandomMeasure.exists_window_radius
#print axioms PercLib.CriticalLRP.I117.RandomMeasure.norm_windowedMoment_le
#print axioms PercLib.CriticalLRP.I117.RandomMeasure.testEval_zero
#print axioms PercLib.CriticalLRP.I117.RandomMeasure.zero_testEval
#print axioms PercLib.CriticalLRP.I117.RandomMeasure.testEval_nonneg
#print axioms PercLib.CriticalLRP.I117.RandomMeasure.continuous_testEval
#print axioms PercLib.CriticalLRP.I117.RandomMeasure.continuous_massWindow
#print axioms PercLib.CriticalLRP.I117.RandomMeasure.windowMul_apply
#print axioms PercLib.CriticalLRP.I117.RandomMeasure.massWindow_windowMul
#print axioms PercLib.CriticalLRP.I117.RandomMeasure.windowedMomentBCF_apply

#print axioms PercLib.CriticalLRP.I117.RandomMeasure.windowedMomentBCF_mul
#print axioms PercLib.CriticalLRP.I117.RandomMeasure.isMomentBasis_mul
#print axioms PercLib.CriticalLRP.I117.RandomMeasure.mul_mem_momentSpan
#print axioms PercLib.CriticalLRP.I117.RandomMeasure.exists_window_one_zero
#print axioms PercLib.CriticalLRP.I117.RandomMeasure.exists_testEval_ne
#print axioms PercLib.CriticalLRP.I117.RandomMeasure.momentAlgebra_separatesPoints
#print axioms PercLib.CriticalLRP.I117.RandomMeasure.tendsto_integral_of_mem_momentAlgebra
#print axioms PercLib.CriticalLRP.I117.RandomMeasure.tendsto_probabilityMeasure_of_windowedMoments
#print axioms PercLib.CriticalLRP.I117.RandomMeasure.cemeteryProbability
#print axioms PercLib.CriticalLRP.I117.RandomMeasure.integral_cemeteryProbability
#print axioms PercLib.CriticalLRP.I117.RandomMeasure.one_mem_momentAlgebra
#print axioms PercLib.CriticalLRP.I117.RandomMeasure.windowedMoment_mem_momentAlgebra
