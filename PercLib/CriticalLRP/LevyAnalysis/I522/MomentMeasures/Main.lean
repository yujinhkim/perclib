/-
Conditional I.5.22 development for Ultramath smx9q905o, member m3.
Source: Hutchcroft, *Critical long-range percolation I*, PDF p.81.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.I522.MomentMeasures.Defs
public import PercLib.CriticalLRP.Analysis.MomentToChiSquare.Convergence
public import PercLib.CriticalLRP.MomentConvergence

/-!
# Moment convergence on a noncompact carrier

The main theorem transfers unbounded continuous moments to weak subsequential limits by pushforward
and the checked univariate clamping argument. Tightness then upgrades convergence of every monomial
to weak convergence, provided the limiting law is determined by those monomials.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction

namespace PercLib.CriticalLRP.I522

open PercLib.CriticalLRP.MomentProblem

/-- Transfer the first moment of an arbitrary continuous functional to a weak limit. This is the
production univariate clamping argument applied to the pushforward by that functional; a uniform
second-moment bound is essential because the functional need not be bounded. -/
theorem integrable_and_integral_eq_of_tendsto_of_sq_bound
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {ρ : ℕ → ProbabilityMeasure Y} {ν : ProbabilityMeasure Y}
    (hconv : Tendsto ρ atTop (𝓝 ν)) (f : C(Y, ℝ)) {C m : ℝ} (hC0 : 0 ≤ C)
    (hint2 : ∀ n, Integrable (fun y => |f y| ^ 2) (ρ n : Measure Y))
    (hbound : ∀ n, ∫ y, |f y| ^ 2 ∂(ρ n : Measure Y) ≤ C)
    (hm : Tendsto (fun n => ∫ y, f y ∂(ρ n : Measure Y)) atTop (𝓝 m)) :
    Integrable (fun y => f y) (ν : Measure Y) ∧ ∫ y, f y ∂(ν : Measure Y) = m := by
  let ρ' : ℕ → ProbabilityMeasure ℝ := fun n => (ρ n).map f
  let ν' : ProbabilityMeasure ℝ := ν.map f
  have hconv' : Tendsto ρ' atTop (𝓝 ν') :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous ρ ν hconv f.continuous
  have hf (n : ℕ) : AEMeasurable f (ρ n : Measure Y) :=
    f.continuous.measurable.aemeasurable
  have hint2' : ∀ n, Integrable (fun x : ℝ => |x| ^ (2 * 1)) (ρ' n : Measure ℝ) := by
    intro n
    change Integrable (fun x : ℝ => |x| ^ (2 * 1)) ((ρ n : Measure Y).map f)
    apply (integrable_map_measure (by fun_prop) (hf n)).2
    simpa only [Function.comp_def, Nat.mul_one, sq_abs] using hint2 n
  have hbound' : ∀ n, ∫ x, |x| ^ (2 * 1) ∂(ρ' n : Measure ℝ) ≤ C := by
    intro n
    change (∫ x, |x| ^ (2 * 1) ∂((ρ n : Measure Y).map f)) ≤ C
    rw [integral_map (hf n) (by fun_prop)]
    simpa only [Function.comp_apply, Nat.mul_one] using hbound n
  have hm' : Tendsto (fun n => ∫ x, x ^ 1 ∂(ρ' n : Measure ℝ)) atTop (𝓝 m) := by
    have heq : ∀ n, (∫ x, x ^ 1 ∂(ρ' n : Measure ℝ)) = ∫ y, f y ∂(ρ n : Measure Y) := by
      intro n
      change (∫ x, x ^ 1 ∂((ρ n : Measure Y).map f)) = _
      rw [integral_map (hf n) (by fun_prop)]
      simp only [pow_one]
    simp_rw [heq]
    exact hm
  obtain ⟨hintν, hval⟩ := SwarmM4.integral_pow_eq_of_tendsto hconv' 1 hC0 hint2' hbound' hm'
  have hfν : AEMeasurable f (ν : Measure Y) := f.continuous.measurable.aemeasurable
  constructor
  · have hi : Integrable (fun x : ℝ => x ^ 1) ((ν : Measure Y).map f) := hintν
    have hi' := (integrable_map_measure (by fun_prop) hfν).1 hi
    simpa only [Function.comp_def, pow_one] using hi'
  · change (∫ x, x ^ 1 ∂((ν : Measure Y).map f)) = m at hval
    rw [integral_map hfν (by fun_prop)] at hval
    simpa only [Function.comp_apply, pow_one] using hval

/-- A finite product and its append-square are represented by the same continuous monomial. No
compactness of the underlying carrier is needed for this algebraic identity. -/
theorem monomial_append_self
    {Y : Type*} [TopologicalSpace Y] {T : Type*} (Φ : T → C(Y, ℝ))
    {n : ℕ} (f : Fin n → T) :
    monomial Φ (Fin.append f f) = monomial Φ f * monomial Φ f := by
  ext y
  simp only [monomial, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    ContinuousMap.mul_apply]

/-- **Tightness and convergent continuous moments imply weak convergence.** The monomials are
finite products of the given continuous generators. Every monomial must be integrable, its moments
must converge, and the proposed limit must be determined by these moments. The proof takes a weak
subsequential limit, transfers each unbounded moment using its own appended-square bound, and then
applies determinacy. -/
theorem tendsto_of_tight_of_continuous_moment_tendsto
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [PseudoMetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [FirstCountableTopology (ProbabilityMeasure Y)]
    {T : Type*} (Φ : T → C(Y, ℝ))
    {ν : ℕ → ProbabilityMeasure Y} {νlim : ProbabilityMeasure Y}
    (hdet : ∀ ν' : ProbabilityMeasure Y,
      (∀ (n : ℕ) (f : Fin n → T),
        ∫ y, monomial Φ f y ∂(ν' : Measure Y) =
          ∫ y, monomial Φ f y ∂(νlim : Measure Y)) → ν' = νlim)
    (htight : IsTightMeasureSet {μ : Measure Y | ∃ k, (ν k : Measure Y) = μ})
    (hint : ∀ (k n : ℕ) (f : Fin n → T),
      Integrable (fun y => monomial Φ f y) (ν k : Measure Y))
    (hmom : ∀ (n : ℕ) (f : Fin n → T),
      Tendsto (fun k => ∫ y, monomial Φ f y ∂(ν k : Measure Y)) atTop
        (𝓝 (∫ y, monomial Φ f y ∂(νlim : Measure Y)))) :
    Tendsto ν atTop (𝓝 νlim) := by
  have hS : IsCompact (closure (Set.range ν)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert htight using 2
    ext μ
    simp [eq_comm]
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have hmem : ∀ k, ν (ns k) ∈ closure (Set.range ν) := fun k => subset_closure ⟨ns k, rfl⟩
  obtain ⟨ν', -, φ, hφ, hconv⟩ := hS.tendsto_subseq hmem
  have hσ : Tendsto (fun k => ns (φ k)) atTop atTop := hns.comp hφ.tendsto_atTop
  have hconv' : Tendsto (fun k => ν (ns (φ k))) atTop (𝓝 ν') := hconv
  have hmom' : ∀ (n : ℕ) (f : Fin n → T),
      ∫ y, monomial Φ f y ∂(ν' : Measure Y) =
        ∫ y, monomial Φ f y ∂(νlim : Measure Y) := by
    intro n f
    obtain ⟨C, hC0, hC⟩ := SwarmM4.exists_bound_of_tendsto
      (hmom (n + n) (Fin.append f f))
    have hsqfun : (fun y => |monomial Φ f y| ^ 2) =
        (fun y => monomial Φ (Fin.append f f) y) := by
      funext y
      rw [sq_abs, pow_two]
      change (monomial Φ f * monomial Φ f) y = monomial Φ (Fin.append f f) y
      rw [← monomial_append_self]
    have hint2 : ∀ k, Integrable (fun y => |monomial Φ f y| ^ 2)
        (ν (ns (φ k)) : Measure Y) := by
      intro k
      rw [hsqfun]
      exact hint (ns (φ k)) (n + n) (Fin.append f f)
    have hbound : ∀ k, ∫ y, |monomial Φ f y| ^ 2 ∂(ν (ns (φ k)) : Measure Y) ≤ C := by
      intro k
      rw [hsqfun]
      exact hC (ns (φ k))
    have hm : Tendsto (fun k => ∫ y, monomial Φ f y ∂(ν (ns (φ k)) : Measure Y)) atTop
        (𝓝 (∫ y, monomial Φ f y ∂(νlim : Measure Y))) := (hmom n f).comp hσ
    exact (integrable_and_integral_eq_of_tendsto_of_sq_bound hconv' (monomial Φ f)
      hC0 hint2 hbound hm).2
  refine ⟨φ, ?_⟩
  rw [hdet ν' hmom'] at hconv'
  exact hconv'

/-- Radius-indexed version of the continuous-moment theorem, matching the `r → ∞` quantifier of
Corollary I.5.22. Global tightness is stated explicitly; it is not inferred from tightness of
one-dimensional marginals or from convergence of moments alone. -/
theorem tendsto_real_of_tight_of_continuous_moment_tendsto
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [PseudoMetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [FirstCountableTopology (ProbabilityMeasure Y)]
    {T : Type*} (Φ : T → C(Y, ℝ))
    {ν : ℝ → ProbabilityMeasure Y} {νlim : ProbabilityMeasure Y}
    (hdet : ∀ ν' : ProbabilityMeasure Y,
      (∀ (n : ℕ) (f : Fin n → T),
        ∫ y, monomial Φ f y ∂(ν' : Measure Y) =
          ∫ y, monomial Φ f y ∂(νlim : Measure Y)) → ν' = νlim)
    (htight : IsTightMeasureSet {μ : Measure Y | ∃ r, (ν r : Measure Y) = μ})
    (hint : ∀ (r : ℝ) (n : ℕ) (f : Fin n → T),
      Integrable (fun y => monomial Φ f y) (ν r : Measure Y))
    (hmom : ∀ (n : ℕ) (f : Fin n → T),
      Tendsto (fun r => ∫ y, monomial Φ f y ∂(ν r : Measure Y)) atTop
        (𝓝 (∫ y, monomial Φ f y ∂(νlim : Measure Y)))) :
    Tendsto ν atTop (𝓝 νlim) := by
  rw [tendsto_iff_seq_tendsto]
  intro s hs
  change Tendsto (fun k => ν (s k)) atTop (𝓝 νlim)
  apply tendsto_of_tight_of_continuous_moment_tendsto Φ hdet
  · apply htight.subset
    rintro μ ⟨k, rfl⟩
    exact ⟨s k, rfl⟩
  · intro k n f
    exact hint (s k) n f
  · intro n f
    exact (hmom n f).comp hs

end PercLib.CriticalLRP.I522
