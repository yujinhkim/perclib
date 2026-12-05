/-
Integrated from
`.ultramath/smx9u3mr3/m8/PercLib/CriticalLRP/LevyAnalysis/I537/SourceAssembly/Basic.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Imported from the reviewed smx9u3mr3 packet; remaining source inputs stay explicit.
-/

/-
Source objects for the conditional I.5.37 assembly.
-/
module
public import PercLib.CriticalLRP.LevyAnalysis.I537.SourceAssembly.RealAssembly
public import PercLib.CriticalLRP.LevyAnalysis.I533.Basic

/-!
# Source objects for Lemma I.5.37

`cutoffReferenceMeasure` contains exactly the `η(R)⁻¹`-scaled loop-safe cutoff
law at `σ⁻¹(sR)`.  `scaledClusterObservable` reuses I.5.33's production cluster
measure, with spatial scaling `R⁻¹` and mass normalization `ζ(R)⁻¹`.  No canonical
measure or internal fixed-scale measure is defined or asserted to exist.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction ENNReal

set_option autoImplicit false
set_option linter.style.longLine false

namespace PercLib.CriticalLRP.LevyAnalysis.I537

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.LevyAnalysis.I533
open UltraM6

/-- The source joint observable `f(Y) X^n` integrated against a reference measure. -/
noncomputable def rawJoint {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (X Y : Ω → ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ ω, f (Y ω) * (X ω) ^ n ∂ρ

/-- The `η(R)⁻¹`-scaled cutoff reference law at `σ⁻¹(sR)`. -/
noncomputable def cutoffReferenceMeasure (M : SourceModelData) (σInv η : ℝ → ℝ)
    (s R : ℝ) : Measure (Config M.V) :=
  ENNReal.ofReal ((η R)⁻¹) • M.cutLaw (σInv (s * R))

/-- The actual scaled-cluster pairing with a spatial test. -/
noncomputable def scaledClusterObservable (M : SourceModelData) (ζ : ℝ → ℝ)
    (φ : Ec M.d → ℝ) (R : ℝ) (ω : Config M.V) : ℝ :=
  pairing (scaledClusterMeasure M R (ζ R) ω) φ

/-- The real-observable weighted scalar law.  Nonnegativity is an explicit input;
this definition performs no `ENNReal.toReal` operation. -/
noncomputable def realWeightedPushforward {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) (X Y : Ω → ℝ) (hX0 : ∀ ω, 0 ≤ X ω) (n : ℕ)
    (hfin : ∫⁻ ω, ENNReal.ofReal ((X ω) ^ n) ∂ρ ≠ ∞) : FiniteMeasure ℝ :=
  weightedPushforward ρ (fun ω => (X ω).toNNReal) (fun ω => (Y ω).toNNReal) n (by
    simpa only [coe_toNNReal_ennreal_of_nonneg (hX0 _),
      ← ENNReal.ofReal_pow (hX0 _) n, ENNReal.ofReal_coe_nnreal] using hfin)

/-- The printed normalized cutoff joint expectation. -/
noncomputable def normalizedCutoffJoint (M : SourceModelData) (σInv ζ η : ℝ → ℝ)
    (f : ℝ → ℝ) (φ ψ : Ec M.d → ℝ) (n : ℕ) (s R : ℝ) : ℝ :=
  (η R)⁻¹ * rawJoint (M.cutLaw (σInv (s * R)))
    (scaledClusterObservable M ζ φ R) (scaledClusterObservable M ζ ψ R) f n

end PercLib.CriticalLRP.LevyAnalysis.I537
