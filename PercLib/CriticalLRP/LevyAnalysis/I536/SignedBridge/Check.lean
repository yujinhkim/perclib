/-
Integrated from
`.ultramath/smx9u3mr3/m7/src/PercLib/CriticalLRP/LevyAnalysis/I536/SignedBridge/Check.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Imported from the reviewed smx9u3mr3 packet; remaining source inputs stay explicit.
-/

/-
Non-vacuity check for the signed I.5.36 recursive bridge on a one-leaf tree.
-/
module
public import PercLib.CriticalLRP.LevyAnalysis.I536.SignedBridge.Assembly

/-! Non-vacuity check for the signed I.5.36 recursive bridge. -/

@[expose] public section

noncomputable section

namespace PercLib.CriticalLRP.I536.SignedBridge

open MeasureTheory
open PercLib.CriticalLRP.TreeExpansion
open PercLib.CriticalLRP.I536.VertexChart

set_option autoImplicit false

/-- The recursive Fubini domain is automatic at a leaf. -/
theorem signedFubiniReady_leaf {d : ℕ} (K : UltraM6.Ec d → ℝ)
    (φ : Fin 1 → UltraM6.Ec d → ℝ) (v : UltraM6.Ec d) :
    SignedFubiniReady volume K φ (.leaf 0) v := by
  trivial

/-- The full bridge specializes to the one-source-leaf diagram with no
integrability or positivity assumption. -/
example {d : ℕ} (K : UltraM6.Ec d → ℝ) (φ : Fin 1 → UltraM6.Ec d → ℝ) :
    I521.SignedDiagram.positionIntegral volume (fun a b => K (a - b)) φ (.leaf 0) =
      vertexDiagram volume K φ (.leaf 0) 0 := by
  exact signedPositionIntegral_eq_vertexDiagram_of_fullyLabelled K φ (.leaf 0)
    (by constructor <;> decide) (signedFubiniReady_leaf K φ 0)

end PercLib.CriticalLRP.I536.SignedBridge

end
