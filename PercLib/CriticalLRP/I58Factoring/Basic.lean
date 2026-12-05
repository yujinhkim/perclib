/-
# Lemma I.5.8: the first two separated-product factoring terms

`ℝ≥0∞` definitions for the genuine separated two-cluster moments, their
independent-product comparison terms, and the all-connected error.  All new
definitions in this packet live in this file.  No finite-window law or signed
infinite subtraction is used.
-/
module

public import PercLib.CriticalLRP.I58Covariance.Main

/-! Extended-nonnegative definitions for the two leading factoring estimates. -/

set_option autoImplicit false
set_option linter.style.longLine false

open MeasureTheory Measure Finset Filter
open scoped ENNReal NNReal Topology

@[expose] public section

noncomputable section

namespace PercLib.CriticalLRP.I58Factoring

open PercLib.CriticalLRP Orchestration
open PercLib.CriticalLRP.I58FluxTransport
open PercLib.CriticalLRP.I58Covariance
open PercLib.CriticalLRP.I58Covariance.SourceModelData

namespace SourceModelData

variable (M : SourceModelData)

/-- The separated two-cluster moment with root-cluster weight `q`. -/
noncomputable def separatedWeighted (r : ℝ) (q : M.V → ℝ) (y : M.V) : ℝ≥0∞ :=
  ∫⁻ ω, indN y 0 ω * (clusterVol ω y * spatialMomentENN q 0 ω) ∂(M.cutLaw r)

/-- The corresponding product of the two one-cluster means. -/
noncomputable def independentWeighted (r : ℝ) (q : M.V → ℝ) : ℝ≥0∞ :=
  M.cutMoment 1 r * ∫⁻ ω, spatialMomentENN q 0 ω ∂(M.cutLaw r)

/-- The all-connected majorant with the same weight `q (x)`. -/
noncomputable def connectedWeighted (r : ℝ) (q : M.V → ℝ) (y : M.V) : ℝ≥0∞ :=
  ∑' x, ∑' z, M.cutLaw r (pairAllSet (0 : M.V) x y z) * ENNReal.ofReal (q x)

/-- First leading term of I.5.8: `(E|K|)^2 Σ_{y∈B_r} ⟨y,u⟩²`. -/
noncomputable def firstLeading (r : ℝ) (u : Fin M.d → ℝ) : ℝ≥0∞ :=
  M.cutMoment 1 r ^ 2 * ∑' y, ballWeight M.S.ρ r y * qWeight u y

/-- The actual separated first source term, summed over the source ball. -/
noncomputable def firstSeparated (r : ℝ) (u : Fin M.d → ℝ) : ℝ≥0∞ :=
  ∑' y, ballWeight M.S.ρ r y * qWeight u y * separatedWeighted M r (fun _ => 1) y

/-- Its sharp all-connected error, before the source-norm `r²` estimate. -/
noncomputable def firstConnectedError (r : ℝ) (u : Fin M.d → ℝ) : ℝ≥0∞ :=
  ∑' y, ballWeight M.S.ρ r y * connectedY M r u y

/-- Second leading term: `|B_r| E|K| E[Σ_x ⟨x,u⟩²]`. -/
noncomputable def secondLeading (r : ℝ) (u : Fin M.d → ℝ) : ℝ≥0∞ :=
  ((M.ball r).ncard : ℝ≥0∞) * independentWeighted M r (fun x => dotR u x ^ 2)

/-- The actual separated second source term, summed over the source ball. -/
noncomputable def secondSeparated (r : ℝ) (u : Fin M.d → ℝ) : ℝ≥0∞ :=
  ∑' y, ballWeight M.S.ρ r y * separatedWeighted M r (fun x => dotR u x ^ 2) y

/-- The mixed cluster/window/spatial error of the second source estimate. -/
noncomputable def secondConnectedError (r : ℝ) (u : Fin M.d → ℝ) : ℝ≥0∞ :=
  ∑' y, ballWeight M.S.ρ r y * connectedX M r u y

end SourceModelData
end PercLib.CriticalLRP.I58Factoring

end
