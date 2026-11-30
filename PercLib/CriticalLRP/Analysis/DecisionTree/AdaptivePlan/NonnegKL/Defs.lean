/-
Derived from the accepted `.ultramath/smx3a0vub/m4/NonnegKL.lean`. These definitions
support the nonnegative-weight adaptive KL layer and its source-model non-vacuity witnesses.
-/
module
public import PercLib.CriticalLRP.Orchestration.Defs
public import PercLib.CriticalLRP.Orchestration.ModelWitness.Defs

/-! # Encoding and lattice equivalences for nonnegative adaptive KL -/

set_option autoImplicit false
set_option warn.classDefReducibility false

@[expose] public section

/-- Unordered pairs of an encodable type are encodable. -/
def sym2Encodable (V : Type*) [Encodable V] : Encodable (Sym2 V) :=
  Encodable.ofEquiv { s : Multiset V // Multiset.card s = 2 } (Sym2.equivMultiset V)

attribute [instance 100] sym2Encodable

/-- The source lattice `Fin d → ℤ` is infinite in positive dimension. -/
theorem latticeInfinite (d : ℕ) [NeZero d] : Infinite (Fin d → ℤ) := by
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  infer_instance

attribute [instance 100] latticeInfinite

namespace LRP.ClusterReplay.AdaptiveSequence.StreamKL

open PercLib.CriticalLRP.Orchestration

/-- Right translation of the source lattice by a vertex. -/
def latticeAddRight (M : SourceModelData) (v : M.V) : M.V ≃ M.V where
  toFun x := x + v
  invFun x := x - v
  left_inv x := by simp
  right_inv x := by simp

namespace SourceWitness

/-- The production witness model at `d = 1`, `α = 1`. -/
noncomputable abbrev W : SourceModelData := Witness.sourceModelWitness 1 le_rfl 1 zero_lt_one

theorem W_d : (W).d = 1 := rfl

theorem finSub : Subsingleton (Fin W.d) := by
  rw [W_d]; infer_instance

attribute [local instance] finSub

/-- The unique index of the one-point lattice `Fin W.d`. -/
def base : Fin W.d := ⟨0, by rw [W_d]; omega⟩

theorem eq_base (i : Fin W.d) : i = base := Subsingleton.elim i base

/-- The coordinate equivalence from the one-point lattice to `ℤ`. -/
noncomputable def oneEquiv : (Fin W.d → ℤ) ≃ ℤ where
  toFun y := y base
  invFun n := fun _ => n
  left_inv y := by
    funext i
    rw [eq_base i]
  right_inv n := rfl

end SourceWitness
end LRP.ClusterReplay.AdaptiveSequence.StreamKL
