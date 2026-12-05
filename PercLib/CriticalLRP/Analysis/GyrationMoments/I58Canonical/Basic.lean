module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58Transport.Basic
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58Cancellation.Basic
public import PercLib.CriticalLRP.Analysis.Cutoff.Fibre.RussoAssembly.Main

/-!
# Finite target-weighted excluded increments for Lemma I.5.8

Definitions in this file are deliberately limited to finite target weighting of the already landed
unit-weight excluded increment, and the shear used to compare ordered pairs with the source's
`(x,w)` coordinates. No finite-window law is introduced.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open scoped ENNReal NNReal

@[expose] public section

namespace PercLib.CriticalLRP.I58Canonical

open PercLib.CriticalLRP Orchestration

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Countable V]

/-- A finite target-weighted excluded increment. The singleton in `edgeIncr` is essential:
summing over `z ∈ A` afterwards would otherwise count every target once for every weight. -/
noncomputable def weightedEdgeIncr (Q : V → ℝ≥0∞) (A : Finset V)
    (d : V → V → Prop) [DecidableRel d] (hd : ∀ a b, (d a b ↔ d b a))
    (ω : Config V) (o : V) (e : Sym2 V) : ℝ≥0∞ :=
  ∑ z ∈ A, Q z * edgeIncr d hd ω o {z} e

/-- The signed second directional moment of the cluster rooted at `a`. -/
noncomputable def quadraticClusterMoment {d : ℕ} (u : Fin d → ℝ) (a : I58FluxTransport.Lat d)
    (ω : Config (I58FluxTransport.Lat d)) : ℝ :=
  ∑' z, I58FluxTransport.connR a z ω * I58FluxTransport.dotR u z ^ 2

/-- The signed second directional moment of `K_a`, recentred at `y`. -/
noncomputable def shiftedQuadraticClusterMoment {d : ℕ} (u : Fin d → ℝ)
    (a y : I58FluxTransport.Lat d) (ω : Config (I58FluxTransport.Lat d)) : ℝ :=
  ∑' z, I58FluxTransport.connR a z ω * I58FluxTransport.dotR u (z - y) ^ 2

/-- One displaced-cluster summand of the source's transported Russo flux. -/
noncomputable def rawFluxTermB {d : ℕ} (χ : I58FluxTransport.Lat d → ℝ) (u : Fin d → ℝ)
    (y : I58FluxTransport.Lat d) (ω : Config (I58FluxTransport.Lat d)) : ℝ :=
  χ y * (I58FluxTransport.discR y 0 ω *
    ∑' x, I58FluxTransport.connR 0 x ω *
      ∑' z, I58FluxTransport.connR y z ω * I58FluxTransport.dotR u (z - x) ^ 2)

/-- `A_y`: the bridge-position square in the six-term expansion. -/
noncomputable def sixTermA {d : ℕ} (χ : I58FluxTransport.Lat d → ℝ) (u : Fin d → ℝ)
    (y : I58FluxTransport.Lat d) (ω : Config (I58FluxTransport.Lat d)) : ℝ :=
  χ y * (I58FluxTransport.discR y 0 ω * ((clusterVol ω 0).toReal *
    ((clusterVol ω y).toReal * I58FluxTransport.dotR u y ^ 2)))

/-- `B_y`: the far-cluster recentred square in the six-term expansion. -/
noncomputable def sixTermB {d : ℕ} (χ : I58FluxTransport.Lat d → ℝ) (u : Fin d → ℝ)
    (y : I58FluxTransport.Lat d) (ω : Config (I58FluxTransport.Lat d)) : ℝ :=
  χ y * (I58FluxTransport.discR y 0 ω *
    ((clusterVol ω 0).toReal * shiftedQuadraticClusterMoment u y y ω))

/-- `C_y`: the root-cluster square in the six-term expansion. -/
noncomputable def sixTermC {d : ℕ} (χ : I58FluxTransport.Lat d → ℝ) (u : Fin d → ℝ)
    (y : I58FluxTransport.Lat d) (ω : Config (I58FluxTransport.Lat d)) : ℝ :=
  χ y * (I58FluxTransport.discR y 0 ω *
    ((clusterVol ω y).toReal * quadraticClusterMoment u 0 ω))

/-- `E_y`: the signed cluster-moment cross term, retained separately from its independent
product part and from the bridge-position cross term `dfTermF`. -/
noncomputable def sixTermE {d : ℕ} (χ : I58FluxTransport.Lat d → ℝ) (u : Fin d → ℝ)
    (y : I58FluxTransport.Lat d) (ω : Config (I58FluxTransport.Lat d)) : ℝ :=
  χ y * (I58FluxTransport.discR y 0 ω *
    (I58FluxTransport.shiftedLinearClusterMoment u y y ω *
      I58FluxTransport.linearClusterMoment u 0 ω))

/-- First half of the explicit BC exchange defect. -/
noncomputable def bcFirst {d : ℕ} (χ : I58FluxTransport.Lat d → ℝ) (u : Fin d → ℝ)
    (y : I58FluxTransport.Lat d) (ω : Config (I58FluxTransport.Lat d)) : ℝ :=
  χ y * (I58FluxTransport.discR y 0 ω *
    ((clusterVol ω 0).toReal * quadraticClusterMoment u y ω))

/-- Second half of the explicit BC exchange defect. -/
noncomputable def bcSecond {d : ℕ} (χ : I58FluxTransport.Lat d → ℝ) (u : Fin d → ℝ)
    (y : I58FluxTransport.Lat d) (ω : Config (I58FluxTransport.Lat d)) : ℝ :=
  χ y * (I58FluxTransport.discR y 0 ω *
    ((clusterVol ω y).toReal * shiftedQuadraticClusterMoment u 0 y ω))

/-- The ordered-pair shear `(x,y) ↦ (x,y-x)`, with inverse `(x,w) ↦ (x,x+w)`. -/
def pairShear (G : Type*) [AddGroup G] : G × G ≃ G × G where
  toFun p := (p.1, p.2 - p.1)
  invFun p := (p.1, p.2 + p.1)
  left_inv := by
    rintro ⟨x, y⟩
    simp
  right_inv := by
    rintro ⟨x, w⟩
    simp

@[simp] theorem pairShear_apply (G : Type*) [AddGroup G] (p : G × G) :
    pairShear G p = (p.1, p.2 - p.1) := rfl

@[simp] theorem pairShear_symm_apply (G : Type*) [AddGroup G] (p : G × G) :
    (pairShear G).symm p = (p.1, p.2 + p.1) := rfl

end PercLib.CriticalLRP.I58Canonical

end
