/-
Accepted and independently rebuilt from Ultramath `smx51hdph`, member `m6`.
Production review base `48c5a9ad61eb34bde13a7f05180d9c0381f9c513`;
reviewed scratch source `.ultramath/smx51hdph/m6/LevyTransition/Basic.lean`.

A fixed-time convolution-semigroup construction for the symmetric Levy measures in
Hutchcroft, arXiv:2508.18807v1, Section I.5.2.

The only choices used below are the canonical probability measures supplied by Levy's
continuity theorem. In particular, no transition-scaling identity is assumed.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.Dispersion
public import PercLib.CriticalLRP.LevyAnalysis.LevyScaling

/-!
# Fixed-time symmetric Levy transition laws

Finite compound-Poisson marginals and their infinite-activity limits.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex
open scoped ENNReal NNReal Topology Pointwise BigOperators

namespace PercLib.CriticalLRP.LevyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The fixed-time law of a compound Poisson process with (not necessarily normalized)
finite jump measure `ρ`. The `k`-jump term has mass `exp (-t ρ(E)) t^k / k!`. -/
noncomputable def compoundPoisson (t : ℝ≥0) (ρ : Measure E) : Measure E :=
  Measure.sum fun k : ℕ =>
    ENNReal.ofReal (Real.exp (-(t : ℝ) * ρ.real Set.univ) * (t : ℝ) ^ k / k.factorial) •
      convPow ρ k

/-- The total mass of `compoundPoisson` is one, by the Poisson series. -/
theorem compoundPoisson_univ (t : ℝ≥0) (ρ : Measure E) [IsFiniteMeasure ρ] :
    compoundPoisson t ρ Set.univ = 1 := by
  rw [compoundPoisson, Measure.sum_apply _ MeasurableSet.univ]
  let Λ : ℝ := ρ.real Set.univ
  let r : ℝ≥0 := ⟨(t : ℝ) * Λ, mul_nonneg t.coe_nonneg (by
    dsimp [Λ]
    exact ENNReal.toReal_nonneg)⟩
  have hΛ : ρ Set.univ = ENNReal.ofReal Λ := by
    dsimp [Λ]
    exact (ENNReal.ofReal_toReal (measure_ne_top ρ Set.univ)).symm
  have hterm : ∀ k : ℕ,
      (ENNReal.ofReal (Real.exp (-(t : ℝ) * ρ.real Set.univ) * (t : ℝ) ^ k / k.factorial) •
          convPow ρ k) Set.univ =
        ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / k.factorial) := by
    intro k
    rw [Measure.smul_apply, smul_eq_mul, convPow_univ, hΛ]
    have hmass : (ENNReal.ofReal Λ) ^ k = ENNReal.ofReal (Λ ^ k) := by
      rw [ENNReal.ofReal_pow]
      dsimp [Λ]
      exact ENNReal.toReal_nonneg
    rw [hmass, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hr : (r : ℝ) = (t : ℝ) * Λ := rfl
    change Real.exp (-(t : ℝ) * Λ) * (t : ℝ) ^ k / k.factorial * Λ ^ k = _
    rw [hr]
    field_simp
    ring
  simp_rw [hterm]
  have hsum := ProbabilityTheory.hasSum_one_poissonMeasure r
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum.summable,
    hsum.tsum_eq, ENNReal.ofReal_one]

/-- The characteristic function of a finite-measure compound-Poisson marginal. -/
theorem charFun_compoundPoisson (t : ℝ≥0) (ρ : Measure E) [IsFiniteMeasure ρ]
    (hρ : Measure.map (fun x : E => -x) ρ = ρ) (u : E) :
    charFun (compoundPoisson t ρ) u =
      Complex.exp (-(t : ℂ) * (levyPsi ρ u : ℂ)) := by
  have hmass : (Measure.sum fun k : ℕ =>
      ENNReal.ofReal (Real.exp (-(t : ℝ) * ρ.real Set.univ) * (t : ℝ) ^ k / k.factorial) •
        convPow ρ k) Set.univ ≠ ⊤ := by
    rw [← compoundPoisson, compoundPoisson_univ]
    exact ENNReal.one_ne_top
  rw [compoundPoisson, charFun_measure_sum _ hmass u]
  let Λ : ℝ := ρ.real Set.univ
  let z : ℂ := (t : ℂ) * charFun ρ u
  have hterm : ∀ k : ℕ,
      charFun (ENNReal.ofReal
          (Real.exp (-(t : ℝ) * ρ.real Set.univ) * (t : ℝ) ^ k / k.factorial) •
        convPow ρ k) u =
        ((Real.exp (-(t : ℝ) * Λ) : ℝ) : ℂ) * (z ^ k / k.factorial) := by
    intro k
    rw [charFun_apply, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
      ← charFun_apply, charFun_convPow, Complex.real_smul]
    dsimp [Λ, z]
    push_cast
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp z).tsum_eq, ← exp_eq_exp_ℂ,
    Complex.ofReal_exp, ← Complex.exp_add]
  have hφ : charFun ρ u = ((Λ : ℝ) : ℂ) - ((levyPsi ρ u : ℝ) : ℂ) := by
    dsimp [Λ]
    exact charFun_eq_real_sub ρ hρ u
  dsimp [z]
  rw [hφ]
  congr 1
  push_cast
  ring

/-- `compoundPoisson` is a probability measure for every finite jump measure. -/
instance instIsProbabilityMeasureCompoundPoisson (t : ℝ≥0) (ρ : Measure E)
    [IsFiniteMeasure ρ] : IsProbabilityMeasure (compoundPoisson t ρ) :=
  ⟨compoundPoisson_univ t ρ⟩

/-- Every symmetric Levy measure has a canonical fixed-time marginal with characteristic
function `exp (-t ψ)`.  The construction is the weak limit of the explicit compound-Poisson
laws of the same small-jump truncations used in `Dispersion.lean`. -/
theorem exists_levyTransition (Pi : Measure E)
    (hPi : ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂Pi ≠ ⊤)
    (hsymm : Measure.map (fun x : E => -x) Pi = Pi) (t : ℝ≥0) :
    ∃ ν : ProbabilityMeasure E, ∀ u : E,
      charFun (ν : Measure E) u = Complex.exp (-(t : ℂ) * (levyPsi Pi u : ℂ)) := by
  set rho : ℕ → Measure E := fun n => Pi.restrict (truncSet n) with hrho
  have hfin : ∀ n, IsFiniteMeasure (rho n) := fun n => ⟨by
    change (Pi.restrict (truncSet n)) Set.univ < ⊤
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact lt_top_iff_ne_top.mpr (truncSet_ne_top Pi hPi n)⟩
  have hsymm_n : ∀ n, Measure.map (fun x : E => -x) (rho n) = rho n := fun n =>
    map_neg_restrict_of_invariant Pi hsymm (measurableSet_truncSet n) (truncSet_neg n)
  set nu : ℕ → ProbabilityMeasure E := fun n =>
    ⟨compoundPoisson t (rho n), instIsProbabilityMeasureCompoundPoisson t (rho n)⟩ with hnu
  have hprob : ∀ n, IsProbabilityMeasure ((nu n : Measure E)) := fun n => (nu n).2
  set f : E → ℂ := fun u => Complex.exp (-(t : ℂ) * (levyPsi Pi u : ℂ)) with hf
  have hconv : ∀ u : E, Tendsto (fun n => charFun ((nu n : Measure E)) u) atTop
      (𝓝 (f u)) := by
    intro u
    have h1 : ∀ n, charFun ((nu n : Measure E)) u =
        Complex.exp (-(t : ℂ) * (levyPsi (rho n) u : ℂ)) := by
      intro n
      exact charFun_compoundPoisson t (rho n) (hsymm_n n) u
    simp_rw [h1]
    have h2 := tendsto_levyPsi_trunc Pi hPi u
    have h2' : Tendsto (fun n => ((levyPsi (rho n) u : ℝ) : ℂ)) atTop
        (𝓝 ((levyPsi Pi u : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto (levyPsi Pi u)).comp h2
    have h3 : Tendsto (fun n => -(t : ℂ) * ((levyPsi (rho n) u : ℝ) : ℂ)) atTop
        (𝓝 (-(t : ℂ) * ((levyPsi Pi u : ℝ) : ℂ))) := tendsto_const_nhds.mul h2'
    have h4 : Tendsto
        (fun n => Complex.exp (-(t : ℂ) * ((levyPsi (rho n) u : ℝ) : ℂ))) atTop
        (𝓝 (Complex.exp (-(t : ℂ) * ((levyPsi Pi u : ℝ) : ℂ)))) :=
      (Complex.continuous_exp.tendsto
        (-(t : ℂ) * ((levyPsi Pi u : ℝ) : ℂ))).comp h3
    simpa only [hf] using h4
  have hcont : ContinuousAt f 0 := by
    have hψ := tendsto_levyPsi_zero Pi hPi
    have h1' : Tendsto (fun u : E => ((levyPsi Pi u : ℝ) : ℂ)) (𝓝 0) (𝓝 0) := by
      have h := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hψ
      change Tendsto (fun u : E => ((levyPsi Pi u : ℝ) : ℂ)) (𝓝 0)
        (𝓝 ((0 : ℝ) : ℂ)) at h
      simpa only [Complex.ofReal_zero] using h
    have h2 : Tendsto (fun u : E => -(t : ℂ) * ((levyPsi Pi u : ℝ) : ℂ)) (𝓝 0)
        (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (-(t : ℂ))) (f := 𝓝 (0 : E))).mul h1'
      simpa using h
    have h3 : Tendsto (fun u : E => Complex.exp (-(t : ℂ) * ((levyPsi Pi u : ℝ) : ℂ)))
        (𝓝 0) (𝓝 (Complex.exp (0 : ℂ))) :=
      (Complex.continuous_exp.tendsto (0 : ℂ)).comp h2
    have h4 : f 0 = 1 := by simp [hf, levyPsi_zero]
    rw [ContinuousAt, h4]
    simpa only [hf, Complex.exp_zero] using h3
  have htight : IsTightMeasureSet (Set.range fun n => ((nu n : Measure E))) :=
    isTightMeasureSet_of_tendsto_charFun hcont hconv
  have hset : {x : Measure E | ∃ μ ∈ Set.range nu, (μ : Measure E) = x} =
      Set.range fun n => ((nu n : Measure E)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_range, exists_exists_eq_and]
  have hcomp : IsCompact (closure (Set.range nu)) := by
    apply isCompact_closure_of_isTightMeasureSet
    rw [hset]
    exact htight
  obtain ⟨mu, -, phi, hphi, hlim⟩ :=
    hcomp.tendsto_subseq (fun n => subset_closure (Set.mem_range_self n))
  refine ⟨mu, fun u => ?_⟩
  have h2 : Tendsto (fun n => charFun ((nu (phi n) : Measure E)) u) atTop
      (𝓝 (charFun (mu : Measure E) u)) :=
    (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hlim) u
  have h3 : Tendsto (fun n => charFun ((nu (phi n) : Measure E)) u) atTop
      (𝓝 (f u)) := (hconv u).comp hphi.tendsto_atTop
  exact tendsto_nhds_unique h2 h3

/-- The canonical fixed-time probability law generated by a symmetric Levy measure. -/
noncomputable def levyTransition (Pi : Measure E)
    (hPi : ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂Pi ≠ ⊤)
    (hsymm : Measure.map (fun x : E => -x) Pi = Pi) (t : ℝ≥0) : ProbabilityMeasure E :=
  Classical.choose (exists_levyTransition Pi hPi hsymm t)

/-- Characteristic function of the canonical fixed-time law. -/
theorem charFun_levyTransition (Pi : Measure E)
    (hPi : ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂Pi ≠ ⊤)
    (hsymm : Measure.map (fun x : E => -x) Pi = Pi) (t : ℝ≥0) (u : E) :
    charFun (levyTransition Pi hPi hsymm t : Measure E) u =
      Complex.exp (-(t : ℂ) * (levyPsi Pi u : ℂ)) :=
  Classical.choose_spec (exists_levyTransition Pi hPi hsymm t) u

/-- The fixed-time marginal for the source's unit-cutoff Levy measure `Π₁`. -/
noncomputable def piOneTransition (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (t : ℝ≥0) : ProbabilityMeasure E :=
  levyTransition (PiOne α μ) (PiOne_levy_measure μ hα hα2) (PiOne_symm μ α) t

/-- The source time change `t ↦ λ^{-α} t`, clipped to nonnegative time. -/
noncomputable def levyRescaleTime (α lam : ℝ) (t : ℝ) : ℝ≥0 :=
  Real.toNNReal (lam ^ (-α) * t)

/-- An explicit realization of the source parametric family:
`L^λ_t = λ L^1_{λ^{-α}t}`.  Its generator is identified separately by `charFun_piLamTransition`,
so this construction does not assume the conclusion about `Π_λ`. -/
noncomputable def piLamTransition (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (lam : ℝ) (t : ℝ≥0) : ProbabilityMeasure E :=
  (piOneTransition μ hα hα2 (levyRescaleTime α lam (t : ℝ))).map (fun x : E => lam • x)

/-- A real-valued RN density of the unit-cutoff fixed-time law; negative times are sent to
time zero.  The theorems using this function state the required absolute continuity explicitly. -/
noncomputable def piOneDensity (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (t : ℝ) (x : E) : ℝ :=
  ((piOneTransition μ hα hα2 t.toNNReal : Measure E).rnDeriv μ x).toReal

/-- The density transported by the explicit spatial pushforward `L^λ_t = λ L^1_{λ^{-α}t}`.
This is a construction, not an assumed transition-scaling premise. -/
noncomputable def piLamDensity (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (lam : ℝ) (t : ℝ) (x : E) : ℝ :=
  lam ^ (-(finrank ℝ E : ℝ)) *
    ((piOneTransition μ hα hα2 (levyRescaleTime α lam t) : Measure E).rnDeriv μ
      (lam⁻¹ • x)).toReal

/-- The explicit `PiLp 2`-to-coordinate identity wrapper used by the production tree
integrals. `WithLp.equiv` changes only the representation, not the coordinates or constants. -/
noncomputable def piLamDensityOnPi {d : ℕ} [NeZero d]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (lam : ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  piLamDensity μ hα hα2 lam t ((WithLp.equiv 2 (Fin d → ℝ)).symm x)

#print axioms compoundPoisson_univ
#print axioms charFun_compoundPoisson
#print axioms exists_levyTransition
#print axioms charFun_levyTransition

end PercLib.CriticalLRP.LevyAnalysis
