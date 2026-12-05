/-
Integrated from
`.ultramath/smx9u3mr3/m8/PercLib/CriticalLRP/LevyAnalysis/I522/SourceAssembly/Basic.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Imported from the reviewed smx9u3mr3 packet; remaining source inputs stay explicit.
-/

/-
Actual size-biased cutoff empirical-law objects for I.5.22.
-/
module
public import PercLib.CriticalLRP.LevyAnalysis.I522.MomentMeasures.Assembly
public import PercLib.CriticalLRP.LevyAnalysis.I533.Basic

/-!
# Size-biased cutoff empirical laws

The configuration law has the genuine cluster-volume density and finite-measure
normalization.  The empirical measure reuses production I.5.33's scaled cluster
measure at spatial scale `σ(r)` and mass scale `E|K|²/E|K|`.  A finite realization
on `FiniteMeasure (Ec d)` is supplied separately, because infinite clusters cannot
be represented by that carrier.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction ENNReal

set_option autoImplicit false
set_option linter.style.longLine false

namespace PercLib.CriticalLRP.I522

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.LevyAnalysis.I533
open UltraM6

/-- The unnormalized size-biased cutoff configuration law, with its literal
cluster-volume density. -/
noncomputable def sizeBiasedCutoffFiniteMeasure (M : SourceModelData) (r : ℝ)
    (hfin : ∫⁻ ω, clusterVol ω (0 : M.V) ∂M.cutLaw r ≠ ∞) :
    FiniteMeasure (Config M.V) :=
  ⟨(M.cutLaw r).withDensity (fun ω => clusterVol ω (0 : M.V)),
    isFiniteMeasure_withDensity hfin⟩

/-- The normalized size-biased configuration law.  Every source-level theorem
using this definition requires the finite measure to be nonzero, so normalization's
zero-measure fallback is outside the proved scope. -/
noncomputable def sizeBiasedCutoffLaw (M : SourceModelData) (r : ℝ)
    (hfin : ∫⁻ ω, clusterVol ω (0 : M.V) ∂M.cutLaw r ≠ ∞) :
    ProbabilityMeasure (Config M.V) :=
  (sizeBiasedCutoffFiniteMeasure M r hfin).normalize

/-- The source's size-biased mean `E|K|²/E|K|`. -/
noncomputable def sizeBiasedMean (M : SourceModelData) (r : ℝ) : ℝ :=
  (∫ ω, ((clusterVol ω (0 : M.V)).toReal) ^ 2 ∂M.cutLaw r) /
    ∫ ω, (clusterVol ω (0 : M.V)).toReal ∂M.cutLaw r

/-- The printed normalized empirical spatial measure under the size-biased law.
`scaledClusterMeasure` expands to `(E|K|²/E|K|)⁻¹` times the counting measure on
`x / σ(r)` for `x ∈ K_0`. -/
noncomputable def normalizedSizeBiasedEmpiricalMeasure (M : SourceModelData)
    (σ : ℝ → ℝ) (r : ℝ) (ω : Config M.V) : Measure (Ec M.d) :=
  scaledClusterMeasure M (σ r) (sizeBiasedMean M r) ω

/-- The random finite-measure law obtained from a supplied finite realization `e`.
The realization is proved equal to `normalizedSizeBiasedEmpiricalMeasure` almost
everywhere in the source assembly; no weak convergence is built into this map. -/
noncomputable def sizeBiasedEmpiricalLaw (M : SourceModelData) (_σ : ℝ → ℝ)
    (hfin : ∀ r, ∫⁻ ω, clusterVol ω (0 : M.V) ∂M.cutLaw r ≠ ∞)
    (e : ℝ → Config M.V → FiniteMeasure (Ec M.d)) (r : ℝ) :
    ProbabilityMeasure (FiniteMeasure (Ec M.d)) :=
  (sizeBiasedCutoffLaw M r (hfin r)).map (e r)

end PercLib.CriticalLRP.I522
