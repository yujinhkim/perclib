/-
The event fibre code from the accepted `.ultramath/smx3b3o7d/m4/Defs.lean`.
-/
module
public import Mathlib

/-! # The two-point coding of a measurable event -/

set_option autoImplicit false

@[expose] public section

namespace LRP.KLBern

open Classical in
/-- An event code: `0` on `s`, `1` outside `s`. -/
noncomputable def evCode {α : Type*} (s : Set α) : α → Fin 2 :=
  fun a => if a ∈ s then 0 else 1

end LRP.KLBern
