/-
Derived from `.ultramath/smx36qlwx/m3/IncidentWeight.lean`, an endpoint-incident
proof submitted as a finding by member `m3` and independently rebuilt by the integrator.
-/

module
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.ClusterDecides.Endpoints

/-! # An equivalence between incident unordered pairs and their other endpoint -/

set_option autoImplicit false

@[expose] public section

namespace LRP.ClusterReplay.RevealmentCharge.IncidentSum

/-- The map `x ↦ s(v, x)` is injective: the incident edges of `v` are indexed by the other
endpoint, with the loop `s(v, v)` occurring once. -/
theorem mk_left_injective {V : Type*} (v : V) : Function.Injective fun x : V => s(v, x) := by
  intro x y h
  rcases Sym2.eq_iff.1 h with ⟨-, h2⟩ | ⟨h1, h2⟩
  · exact h2
  · exact h2.trans h1

/-- **The edges incident to `v` are indexed by `V`.** The inverse sends `x` to the incident edge
`s(v, x)`; the forward map reads off the other endpoint of an edge known to contain `v`. -/
noncomputable def sym2MemEquiv {V : Type*} [DecidableEq V] (v : V) :
    ↥{e : Sym2 V | v ∈ e} ≃ V where
  toFun e := Sym2.Mem.other' e.2
  invFun x := ⟨s(v, x), Sym2.mem_mk_left v x⟩
  left_inv e := Subtype.ext (Sym2.other_spec' e.2)
  right_inv x := mk_left_injective v (Sym2.other_spec' (Sym2.mem_mk_left v x))

end LRP.ClusterReplay.RevealmentCharge.IncidentSum
