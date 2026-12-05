/-
Integrated from
`.ultramath/smx9u3mr3/m8/PercLib/CriticalLRP/LevyAnalysis/I537/SourceAssembly/Source.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Imported from the reviewed smx9u3mr3 packet; remaining source inputs stay explicit.
-/

/-
Actual cutoff/canonical-functional wrapper for conditional I.5.37.
-/
module
public import PercLib.CriticalLRP.LevyAnalysis.I537.SourceAssembly.Basic

/-!
# Conditional source statement of Lemma I.5.37

The theorem in this file preserves the actual `σ⁻¹(sR)` cutoff law, `η(R)`
normalization, I.5.33 scaled-cluster measure and canonical-measure carrier.  Its
remaining inputs are the source proof's weighted moments, factorial bounds,
finiteness and nonzero normalizers.  In particular, no bounded-test limit or weak
convergence is an input.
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

/-- A pointwise-nonnegative spatial test has nonnegative scaled-cluster pairing. -/
theorem scaledClusterObservable_nonneg (M : SourceModelData) (ζ : ℝ → ℝ)
    {φ : Ec M.d → ℝ} (hφ0 : ∀ x, 0 ≤ φ x) (R : ℝ) (ω : Config M.V) :
    0 ≤ scaledClusterObservable M ζ φ R ω := by
  exact integral_nonneg (fun x => hφ0 x)

/-- The scaled reference measure gives exactly the printed `η(R)⁻¹` expectation. -/
theorem rawJoint_cutoffReferenceMeasure (M : SourceModelData) (σInv ζ η : ℝ → ℝ)
    (hη : ∀ R, 0 ≤ (η R)⁻¹) (f : ℝ → ℝ) (φ ψ : Ec M.d → ℝ) (n : ℕ) (s R : ℝ) :
    rawJoint (cutoffReferenceMeasure M σInv η s R)
      (scaledClusterObservable M ζ φ R) (scaledClusterObservable M ζ ψ R) f n =
      normalizedCutoffJoint M σInv ζ η f φ ψ n s R := by
  rw [rawJoint, cutoffReferenceMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (hη R), normalizedCutoffJoint, rawJoint]
  rfl

/-- A zero real weight annihilates the raw joint observable for every `n ≥ 1`. -/
theorem rawJoint_eq_zero_of_weight_zero {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) (X Y : Ω → ℝ) (f : ℝ → ℝ) {n : ℕ} (hn : n ≠ 0)
    (hX : ∀ ω, X ω = 0) : rawJoint ρ X Y f n = 0 := by
  simp [rawJoint, hX, hn]

/-- A zero tested observable annihilates every sharp-level raw joint observable. -/
theorem rawJoint_eq_zero_of_zero_test {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) (X Y : Ω → ℝ) (f : ℝ → ℝ) (n : ℕ)
    (hY : ∀ ω, Y ω = 0) (hzero : ∃ ε > 0, ∀ x ∈ Set.Icc 0 ε, f x = 0) :
    rawJoint ρ X Y f n = 0 := by
  obtain ⟨ε, hε, hεf⟩ := hzero
  have hf0 : f 0 = 0 := hεf 0 ⟨le_rfl, hε.le⟩
  simp [rawJoint, hY, hf0]

/-- The normalized cutoff functional vanishes when the weighting spatial test is
identically zero and `n ≥ 1`. -/
theorem normalizedCutoffJoint_eq_zero_of_weight_zero
    (M : SourceModelData) (σInv ζ η : ℝ → ℝ) (f : ℝ → ℝ) (φ ψ : Ec M.d → ℝ)
    {n : ℕ} (hn : n ≠ 0) (hφ : ∀ x, φ x = 0) (s R : ℝ) :
    normalizedCutoffJoint M σInv ζ η f φ ψ n s R = 0 := by
  simp [normalizedCutoffJoint, rawJoint, scaledClusterObservable, pairing, hφ, hn]

/-- The normalized cutoff functional also vanishes when the tested spatial function
is identically zero, because the sharp-level premise gives `f 0 = 0`. -/
theorem normalizedCutoffJoint_eq_zero_of_zero_test
    (M : SourceModelData) (σInv ζ η : ℝ → ℝ) (f : ℝ → ℝ) (φ ψ : Ec M.d → ℝ)
    (n : ℕ) (hψ : ∀ x, ψ x = 0)
    (hzero : ∃ ε > 0, ∀ x ∈ Set.Icc 0 ε, f x = 0) (s R : ℝ) :
    normalizedCutoffJoint M σInv ζ η f φ ψ n s R = 0 := by
  obtain ⟨ε, hε, hεf⟩ := hzero
  have hf0 : f 0 = 0 := hεf 0 ⟨le_rfl, hε.le⟩
  simp [normalizedCutoffJoint, rawJoint, scaledClusterObservable, pairing, hψ, hf0]

/-- **I.5.37 at its actual cutoff/canonical carrier, for `n ≥ 1`.**

The fixed-scale internal measures `ρB s` and canonical candidate `N` are supplied,
not constructed.  The named hypotheses are exactly the genuine raw joint-moment
limits (including order zero), factorial bounds, moment finiteness and positive
normalizers needed by the source proof.  The conclusions include every internal
`R`-limit and the outer `s`-limit for the original bounded-test functionals. -/
theorem lemma_I_5_37_positive_of_raw_moment_inputs
    (M : SourceModelData) (σInv ζ η : ℝ → ℝ)
    (ρB : ℝ → Measure (Measure (Ec M.d))) (N : Measure (Measure (Ec M.d)))
    (φ ψ : Ec M.d → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hφ0 : ∀ x, 0 ≤ φ x) (hψ0 : ∀ x, 0 ≤ ψ x)
    (hη : ∀ R, 0 ≤ (η R)⁻¹)
    (hfinA : ∀ s (_hs : 0 < s) R, ∫⁻ ω, ENNReal.ofReal
      ((scaledClusterObservable M ζ φ R ω) ^ n) ∂cutoffReferenceMeasure M σInv η s R ≠ ∞)
    (hfinB : ∀ s (_hs : 0 < s), ∫⁻ μ, ENNReal.ofReal ((pairing μ φ) ^ n) ∂ρB s ≠ ∞)
    (hfinC : ∫⁻ μ, ENNReal.ofReal ((pairing μ φ) ^ n) ∂N ≠ ∞)
    (hmeasAφ : ∀ R, Measurable (scaledClusterObservable M ζ φ R))
    (hmeasAψ : ∀ R, Measurable (scaledClusterObservable M ζ ψ R))
    (hmeasBφ : Measurable (fun μ : Measure (Ec M.d) => pairing μ φ))
    (hmeasBψ : Measurable (fun μ : Measure (Ec M.d) => pairing μ ψ))
    (hWA : ∀ s (hs : 0 < s) R, realWeightedPushforward (cutoffReferenceMeasure M σInv η s R)
      (scaledClusterObservable M ζ φ R) (scaledClusterObservable M ζ ψ R)
      (scaledClusterObservable_nonneg M ζ hφ0 R) n (hfinA s hs R) ≠ 0)
    (hWB : ∀ s (hs : 0 < s), realWeightedPushforward (ρB s) (fun μ => pairing μ φ)
      (fun μ => pairing μ ψ) (fun _μ => integral_nonneg (fun x => hφ0 x)) n (hfinB s hs) ≠ 0)
    (hWC : realWeightedPushforward N (fun μ => pairing μ φ)
      (fun μ => pairing μ ψ) (fun _μ => integral_nonneg (fun x => hφ0 x)) n hfinC ≠ 0)
    (hintA : ∀ (s : ℝ) (hs : 0 < s) (R : ℝ) (k : ℕ), Integrable (fun x : ℝ => |x| ^ k)
      (realWeightedPushforward (cutoffReferenceMeasure M σInv η s R)
        (scaledClusterObservable M ζ φ R) (scaledClusterObservable M ζ ψ R)
        (scaledClusterObservable_nonneg M ζ hφ0 R) n (hfinA s hs R) : Measure ℝ))
    (hintB : ∀ (s : ℝ) (hs : 0 < s) (k : ℕ), Integrable (fun x : ℝ => |x| ^ k)
      (realWeightedPushforward (ρB s) (fun μ => pairing μ φ) (fun μ => pairing μ ψ)
        (fun _μ => integral_nonneg (fun x => hφ0 x)) n (hfinB s hs) : Measure ℝ))
    (hintC : ∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k)
      (realWeightedPushforward N (fun μ => pairing μ φ) (fun μ => pairing μ ψ)
        (fun _μ => integral_nonneg (fun x => hφ0 x)) n hfinC : Measure ℝ))
    (hmomInner : ∀ (s : ℝ), 0 < s → ∀ (k : ℕ),
      Tendsto (fun R => rawJoint (cutoffReferenceMeasure M σInv η s R)
        (scaledClusterObservable M ζ φ R) (scaledClusterObservable M ζ ψ R)
        (fun x => x ^ k) n) atTop
        (𝓝 (rawJoint (ρB s) (fun μ => pairing μ φ) (fun μ => pairing μ ψ)
          (fun x => x ^ k) n)))
    (hmomOuter : ∀ k : ℕ,
      Tendsto (fun s => rawJoint (ρB s) (fun μ => pairing μ φ) (fun μ => pairing μ ψ)
        (fun x => x ^ k) n) atTop
        (𝓝 (rawJoint N (fun μ => pairing μ φ) (fun μ => pairing μ ψ)
          (fun x => x ^ k) n)))
    (Cinner : ℝ → ℝ) (hCinner : ∀ s, 0 < s → 0 < Cinner s)
    (hfacA : ∀ (s : ℝ) (hs : 0 < s) (R : ℝ) (k : ℕ),
      ∫ x : ℝ, |x| ^ k ∂(realWeightedPushforward (cutoffReferenceMeasure M σInv η s R)
        (scaledClusterObservable M ζ φ R) (scaledClusterObservable M ζ ψ R)
        (scaledClusterObservable_nonneg M ζ hφ0 R) n (hfinA s hs R) : Measure ℝ) ≤
        (realWeightedPushforward (cutoffReferenceMeasure M σInv η s R)
          (scaledClusterObservable M ζ φ R) (scaledClusterObservable M ζ ψ R)
          (scaledClusterObservable_nonneg M ζ hφ0 R) n (hfinA s hs R)).mass.toReal *
          (Cinner s ^ k * (k.factorial : ℝ)))
    {Couter : ℝ} (hCouter : 0 < Couter)
    (hfacB : ∀ (s : ℝ) (hs : 0 < s) (k : ℕ),
      ∫ x : ℝ, |x| ^ k ∂(realWeightedPushforward (ρB s) (fun μ => pairing μ φ)
        (fun μ => pairing μ ψ) (fun _μ => integral_nonneg (fun x => hφ0 x)) n
        (hfinB s hs) : Measure ℝ) ≤
        (realWeightedPushforward (ρB s) (fun μ => pairing μ φ) (fun μ => pairing μ ψ)
          (fun _μ => integral_nonneg (fun x => hφ0 x)) n (hfinB s hs)).mass.toReal *
          (Couter ^ k * (k.factorial : ℝ)))
    (f : ℝ → ℝ) (hfcont : ContinuousOn f (Set.Ici 0))
    (hfbdd : ∃ C, ∀ x ∈ Set.Ici 0, |f x| ≤ C) :
    (∀ s, 0 < s → Tendsto (normalizedCutoffJoint M σInv ζ η f φ ψ n s) atTop
      (𝓝 (rawJoint (ρB s) (fun μ => pairing μ φ) (fun μ => pairing μ ψ) f n))) ∧
    Tendsto (fun s => rawJoint (ρB s) (fun μ => pairing μ φ) (fun μ => pairing μ ψ) f n)
      atTop (𝓝 (rawJoint N (fun μ => pairing μ φ) (fun μ => pairing μ ψ) f n)) := by
  have hnonnegBφ : ∀ μ : Measure (Ec M.d), 0 ≤ pairing μ φ :=
    fun μ => integral_nonneg (fun x => hφ0 x)
  have hnonnegBψ : ∀ μ : Measure (Ec M.d), 0 ≤ pairing μ ψ :=
    fun μ => integral_nonneg (fun x => hψ0 x)
  let scale : ℝ → ℝ := fun s => if 0 < s then s else 1
  have hscale (s : ℝ) : 0 < scale s := by
    simp only [scale]
    split_ifs with hs
    · exact hs
    · exact zero_lt_one
  have hscale_eq {s : ℝ} (hs : 0 < s) : scale s = s := by simp [scale, hs]
  have hmomOuter' : ∀ k : ℕ,
      Tendsto (fun s => rawJoint (ρB (scale s)) (fun μ => pairing μ φ)
        (fun μ => pairing μ ψ) (fun x => x ^ k) n) atTop
        (𝓝 (rawJoint N (fun μ => pairing μ φ) (fun μ => pairing μ ψ)
          (fun x => x ^ k) n)) := by
    intro k
    apply (hmomOuter k).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [hscale_eq hs]
  have h := weightedPushforward_real_doubleLimit_of_raw_moments
    (fun s R => cutoffReferenceMeasure M σInv η (scale s) R)
    (fun _ R => scaledClusterObservable M ζ φ R)
    (fun _ R => scaledClusterObservable M ζ ψ R)
    (fun s => ρB (scale s)) (fun μ => pairing μ φ) (fun μ => pairing μ ψ)
    N (fun μ => pairing μ φ) (fun μ => pairing μ ψ) n hn
    (fun _ R ω => scaledClusterObservable_nonneg M ζ hφ0 R ω)
    (fun _ R ω => scaledClusterObservable_nonneg M ζ hψ0 R ω)
    hnonnegBφ hnonnegBψ hnonnegBφ hnonnegBψ
    (fun s R => hfinA (scale s) (hscale s) R) (fun s => hfinB (scale s) (hscale s)) hfinC
    (fun _ R => hmeasAφ R) (fun _ R => hmeasAψ R) hmeasBφ hmeasBψ hmeasBφ hmeasBψ
    (by simpa only [realWeightedPushforward] using fun s R => hWA (scale s) (hscale s) R)
    (by simpa only [realWeightedPushforward] using fun s => hWB (scale s) (hscale s))
    (by simpa only [realWeightedPushforward] using hWC)
    (by simpa only [realWeightedPushforward] using fun s R k => hintA (scale s) (hscale s) R k)
    (by simpa only [realWeightedPushforward] using fun s k => hintB (scale s) (hscale s) k)
    (by simpa only [realWeightedPushforward] using hintC)
    (fun s k => hmomInner (scale s) (hscale s) k) hmomOuter'
    (fun s => Cinner (scale s)) (fun s => hCinner (scale s) (hscale s))
    (by simpa only [realWeightedPushforward] using fun s R k => hfacA (scale s) (hscale s) R k) hCouter
    (by simpa only [realWeightedPushforward] using fun s k => hfacB (scale s) (hscale s) k) f hfcont hfbdd
  have h' :
      (∀ s, Tendsto (fun R => rawJoint (cutoffReferenceMeasure M σInv η (scale s) R)
        (scaledClusterObservable M ζ φ R) (scaledClusterObservable M ζ ψ R) f n) atTop
        (𝓝 (rawJoint (ρB (scale s)) (fun μ => pairing μ φ) (fun μ => pairing μ ψ) f n))) ∧
      Tendsto (fun s => rawJoint (ρB (scale s)) (fun μ => pairing μ φ) (fun μ => pairing μ ψ) f n)
        atTop (𝓝 (rawJoint N (fun μ => pairing μ φ) (fun μ => pairing μ ψ) f n)) := by
    simpa only [rawJoint] using h
  constructor
  · intro s hs
    have hi := h'.1 s
    simpa only [hscale_eq hs, rawJoint_cutoffReferenceMeasure M σInv ζ η hη] using hi
  · apply h'.2.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [hscale_eq hs]


/-- **I.5.37 at its actual cutoff/canonical carrier in the sharp-level `n = 0`
case.**  The first-weighted moments are the actual scaled-cluster moments of order
`k+1`.  As in the source, this case is reduced to `n = 1` with `φ = ψ`; no
zero-denominator convention or discarded atom at zero is used. -/
theorem lemma_I_5_37_zero_of_firstWeighted_moment_inputs
    (M : SourceModelData) (σInv ζ η : ℝ → ℝ)
    (ρB : ℝ → Measure (Measure (Ec M.d))) (N : Measure (Measure (Ec M.d)))
    (ψ : Ec M.d → ℝ) (hψ0 : ∀ x, 0 ≤ ψ x)
    (hη : ∀ R, 0 ≤ (η R)⁻¹)
    (hfinA : ∀ s (_hs : 0 < s) R, ∫⁻ ω, ENNReal.ofReal
      ((scaledClusterObservable M ζ ψ R ω) ^ 1) ∂cutoffReferenceMeasure M σInv η s R ≠ ∞)
    (hfinB : ∀ s (_hs : 0 < s), ∫⁻ μ, ENNReal.ofReal ((pairing μ ψ) ^ 1) ∂ρB s ≠ ∞)
    (hfinC : ∫⁻ μ, ENNReal.ofReal ((pairing μ ψ) ^ 1) ∂N ≠ ∞)
    (hmeasAψ : ∀ R, Measurable (scaledClusterObservable M ζ ψ R))
    (hmeasBψ : Measurable (fun μ : Measure (Ec M.d) => pairing μ ψ))
    (hWA : ∀ s (hs : 0 < s) R, realWeightedPushforward (cutoffReferenceMeasure M σInv η s R)
      (scaledClusterObservable M ζ ψ R) (scaledClusterObservable M ζ ψ R)
      (scaledClusterObservable_nonneg M ζ hψ0 R) 1 (hfinA s hs R) ≠ 0)
    (hWB : ∀ s (hs : 0 < s), realWeightedPushforward (ρB s) (fun μ => pairing μ ψ)
      (fun μ => pairing μ ψ) (fun _μ => integral_nonneg (fun x => hψ0 x)) 1 (hfinB s hs) ≠ 0)
    (hWC : realWeightedPushforward N (fun μ => pairing μ ψ)
      (fun μ => pairing μ ψ) (fun _μ => integral_nonneg (fun x => hψ0 x)) 1 hfinC ≠ 0)
    (hintA : ∀ (s : ℝ) (hs : 0 < s) (R : ℝ) (k : ℕ), Integrable (fun x : ℝ => |x| ^ k)
      (realWeightedPushforward (cutoffReferenceMeasure M σInv η s R)
        (scaledClusterObservable M ζ ψ R) (scaledClusterObservable M ζ ψ R)
        (scaledClusterObservable_nonneg M ζ hψ0 R) 1 (hfinA s hs R) : Measure ℝ))
    (hintB : ∀ (s : ℝ) (hs : 0 < s) (k : ℕ), Integrable (fun x : ℝ => |x| ^ k)
      (realWeightedPushforward (ρB s) (fun μ => pairing μ ψ) (fun μ => pairing μ ψ)
        (fun _μ => integral_nonneg (fun x => hψ0 x)) 1 (hfinB s hs) : Measure ℝ))
    (hintC : ∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k)
      (realWeightedPushforward N (fun μ => pairing μ ψ) (fun μ => pairing μ ψ)
        (fun _μ => integral_nonneg (fun x => hψ0 x)) 1 hfinC : Measure ℝ))
    (hmomInner : ∀ (s : ℝ), 0 < s → ∀ (k : ℕ),
      Tendsto (fun R => ∫ ω, (scaledClusterObservable M ζ ψ R ω) ^ (k + 1)
        ∂cutoffReferenceMeasure M σInv η s R) atTop
        (𝓝 (∫ μ, (pairing μ ψ) ^ (k + 1) ∂ρB s)))
    (hmomOuter : ∀ k : ℕ,
      Tendsto (fun s => ∫ μ, (pairing μ ψ) ^ (k + 1) ∂ρB s) atTop
        (𝓝 (∫ μ, (pairing μ ψ) ^ (k + 1) ∂N)))
    (Cinner : ℝ → ℝ) (hCinner : ∀ s, 0 < s → 0 < Cinner s)
    (hfacA : ∀ (s : ℝ) (hs : 0 < s) (R : ℝ) (k : ℕ),
      ∫ x : ℝ, |x| ^ k ∂(realWeightedPushforward (cutoffReferenceMeasure M σInv η s R)
        (scaledClusterObservable M ζ ψ R) (scaledClusterObservable M ζ ψ R)
        (scaledClusterObservable_nonneg M ζ hψ0 R) 1 (hfinA s hs R) : Measure ℝ) ≤
        (realWeightedPushforward (cutoffReferenceMeasure M σInv η s R)
          (scaledClusterObservable M ζ ψ R) (scaledClusterObservable M ζ ψ R)
          (scaledClusterObservable_nonneg M ζ hψ0 R) 1 (hfinA s hs R)).mass.toReal *
          (Cinner s ^ k * (k.factorial : ℝ)))
    {Couter : ℝ} (hCouter : 0 < Couter)
    (hfacB : ∀ (s : ℝ) (hs : 0 < s) (k : ℕ),
      ∫ x : ℝ, |x| ^ k ∂(realWeightedPushforward (ρB s) (fun μ => pairing μ ψ)
        (fun μ => pairing μ ψ) (fun _μ => integral_nonneg (fun x => hψ0 x)) 1
        (hfinB s hs) : Measure ℝ) ≤
        (realWeightedPushforward (ρB s) (fun μ => pairing μ ψ) (fun μ => pairing μ ψ)
          (fun _μ => integral_nonneg (fun x => hψ0 x)) 1 (hfinB s hs)).mass.toReal *
          (Couter ^ k * (k.factorial : ℝ)))
    (f : ℝ → ℝ) (hfcont : ContinuousOn f (Set.Ici 0))
    (hzero : ∃ ε > 0, ∀ x ∈ Set.Icc 0 ε, f x = 0)
    (hfbdd : ∃ C, ∀ x ∈ Set.Ici 0, |f x| ≤ C) :
    (∀ s, 0 < s → Tendsto (normalizedCutoffJoint M σInv ζ η f ψ ψ 0 s) atTop
      (𝓝 (rawJoint (ρB s) (fun μ => pairing μ ψ) (fun μ => pairing μ ψ) f 0))) ∧
    Tendsto (fun s => rawJoint (ρB s) (fun μ => pairing μ ψ) (fun μ => pairing μ ψ) f 0)
      atTop (𝓝 (rawJoint N (fun μ => pairing μ ψ) (fun μ => pairing μ ψ) f 0)) := by
  let scale : ℝ → ℝ := fun s => if 0 < s then s else 1
  have hscale (s : ℝ) : 0 < scale s := by
    simp only [scale]
    split_ifs with hs
    · exact hs
    · exact zero_lt_one
  have hscale_eq {s : ℝ} (hs : 0 < s) : scale s = s := by simp [scale, hs]
  have hnonnegB : ∀ μ : Measure (Ec M.d), 0 ≤ pairing μ ψ :=
    fun μ => integral_nonneg (fun x => hψ0 x)
  have hfinA' : ∀ s R, ∫⁻ ω, ((scaledClusterObservable M ζ ψ R ω).toNNReal : ℝ≥0∞) ^ 1
      ∂cutoffReferenceMeasure M σInv η (scale s) R ≠ ∞ := by
    intro s R
    simpa only [coe_toNNReal_ennreal_of_nonneg (scaledClusterObservable_nonneg M ζ hψ0 R _),
      ← ENNReal.ofReal_pow (scaledClusterObservable_nonneg M ζ hψ0 R _) 1,
      ENNReal.ofReal_coe_nnreal] using hfinA (scale s) (hscale s) R
  have hfinB' : ∀ s, ∫⁻ μ, ((pairing μ ψ).toNNReal : ℝ≥0∞) ^ 1 ∂ρB (scale s) ≠ ∞ := by
    intro s
    simpa only [coe_toNNReal_ennreal_of_nonneg (hnonnegB _),
      ← ENNReal.ofReal_pow (hnonnegB _) 1, ENNReal.ofReal_coe_nnreal] using hfinB (scale s) (hscale s)
  have hfinC' : ∫⁻ μ, ((pairing μ ψ).toNNReal : ℝ≥0∞) ^ 1 ∂N ≠ ∞ := by
    simpa only [coe_toNNReal_ennreal_of_nonneg (hnonnegB _),
      ← ENNReal.ofReal_pow (hnonnegB _) 1, ENNReal.ofReal_coe_nnreal] using hfinC
  have hmomInner' : ∀ (s : ℝ) (k : ℕ),
      Tendsto (fun R => ∫ ω, ((scaledClusterObservable M ζ ψ R ω).toNNReal : ℝ) ^ (k + 1)
        ∂cutoffReferenceMeasure M σInv η (scale s) R) atTop
        (𝓝 (∫ μ, ((pairing μ ψ).toNNReal : ℝ) ^ (k + 1) ∂ρB (scale s))) := by
    simpa only [Real.coe_toNNReal _ (scaledClusterObservable_nonneg M ζ hψ0 _ _),
      Real.coe_toNNReal _ (hnonnegB _)] using fun s k => hmomInner (scale s) (hscale s) k
  have hmomOuter' : ∀ k : ℕ,
      Tendsto (fun s => ∫ μ, ((pairing μ ψ).toNNReal : ℝ) ^ (k + 1)
        ∂ρB (scale s)) atTop
        (𝓝 (∫ μ, ((pairing μ ψ).toNNReal : ℝ) ^ (k + 1) ∂N)) := by
    intro k
    have ho : Tendsto (fun s => ∫ μ, (pairing μ ψ) ^ (k + 1)
        ∂ρB (scale s)) atTop (𝓝 (∫ μ, (pairing μ ψ) ^ (k + 1) ∂N)) := by
      apply (hmomOuter k).congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      rw [hscale_eq hs]
    simpa only [Real.coe_toNNReal _ (hnonnegB _)] using ho
  have h := sharpLevel_doubleLimit_of_firstWeighted_raw_moments
    (fun s R => cutoffReferenceMeasure M σInv η (scale s) R)
    (fun _ R ω => (scaledClusterObservable M ζ ψ R ω).toNNReal)
    (fun s => ρB (scale s)) (fun μ => (pairing μ ψ).toNNReal) N (fun μ => (pairing μ ψ).toNNReal)
    hfinA' hfinB' hfinC' (fun _ R => (hmeasAψ R).real_toNNReal)
    hmeasBψ.real_toNNReal hmeasBψ.real_toNNReal
    (by simpa only [realWeightedPushforward] using fun s R => hWA (scale s) (hscale s) R)
    (by simpa only [realWeightedPushforward] using fun s => hWB (scale s) (hscale s))
    (by simpa only [realWeightedPushforward] using hWC)
    (by simpa only [realWeightedPushforward] using fun s R k => hintA (scale s) (hscale s) R k)
    (by simpa only [realWeightedPushforward] using fun s k => hintB (scale s) (hscale s) k)
    (by simpa only [realWeightedPushforward] using hintC)
    hmomInner' hmomOuter' (fun s => Cinner (scale s))
    (fun s => hCinner (scale s) (hscale s))
    (by simpa only [realWeightedPushforward] using fun s R k => hfacA (scale s) (hscale s) R k) hCouter
    (by simpa only [realWeightedPushforward] using fun s k => hfacB (scale s) (hscale s) k) f hfcont hzero hfbdd
  have h' :
      (∀ s, Tendsto (fun R => ∫ ω, f (scaledClusterObservable M ζ ψ R ω)
        ∂cutoffReferenceMeasure M σInv η (scale s) R) atTop
        (𝓝 (∫ μ, f (pairing μ ψ) ∂ρB (scale s)))) ∧
      Tendsto (fun s => ∫ μ, f (pairing μ ψ) ∂ρB (scale s)) atTop
        (𝓝 (∫ μ, f (pairing μ ψ) ∂N)) := by
    simpa only [Real.coe_toNNReal _ (scaledClusterObservable_nonneg M ζ hψ0 _ _),
      Real.coe_toNNReal _ (hnonnegB _)] using h
  have href (s R : ℝ) :
      (∫ ω, f (scaledClusterObservable M ζ ψ R ω)
        ∂cutoffReferenceMeasure M σInv η s R) =
        normalizedCutoffJoint M σInv ζ η f ψ ψ 0 s R := by
    rw [← rawJoint_cutoffReferenceMeasure M σInv ζ η hη f ψ ψ 0]
    simp only [rawJoint, pow_zero, mul_one]
  constructor
  · intro s hs
    have hi : Tendsto (normalizedCutoffJoint M σInv ζ η f ψ ψ 0 s) atTop
        (𝓝 (∫ μ, f (pairing μ ψ) ∂ρB s)) := by
      simpa only [hscale_eq hs, href] using h'.1 s
    simpa only [rawJoint, pow_zero, mul_one] using hi
  · have ho : Tendsto (fun s => ∫ μ, f (pairing μ ψ) ∂ρB s) atTop
        (𝓝 (∫ μ, f (pairing μ ψ) ∂N)) := by
      apply h'.2.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      rw [hscale_eq hs]
    simpa only [rawJoint, pow_zero, mul_one] using ho


end PercLib.CriticalLRP.LevyAnalysis.I537
