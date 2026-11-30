/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Coordinator assembly of focused, independently elaborated proof components.
-/

module
public import PercLib.CriticalLRP.Analysis.DecisionTree.AnswerStream

/-! # The canonical mass of the first adaptive answer -/

set_option autoImplicit false
@[expose] public section
namespace LRP.ClusterReplay.AdaptiveSequence

open MeasureTheory Set LRP.Tree LRP.Window LRP.Window.Adaptive
open scoped ENNReal NNReal

variable {J : Sym2 ℕ → ℝ}

/-- The first step of the adaptive tree chooses exactly its prescribed first edge. -/
theorem first_step (_u : Sym2 ℕ → Bool) :
    LRP.Window.Adaptive.adaptTree.step [] = some (LRP.Window.Adaptive.natEdge (0, true)) := rfl

/-- The first reconstructed answer is the bit at the actual first edge. -/
theorem seq_first (u : Sym2 ℕ → Bool) :
    seq LRP.Window.Adaptive.adaptTree u 0 =
      some (u (LRP.Window.Adaptive.natEdge (0, true))) := by
  exact seq_of_step_some LRP.Window.Adaptive.adaptTree u (k := 0)
    (e := LRP.Window.Adaptive.natEdge (0, true)) (first_step u)

/-- The canonical law of each possible first answer is its edge's Bernoulli mass. -/
theorem first_answer_mass (hJ : ∀ e : Sym2 ℕ, 0 ≤ J e) (β : ℝ≥0) (b : Bool) :
    PercLib.CriticalLRP.longRangeMeasure J hJ β
      {ω : PercLib.CriticalLRP.Config ℕ |
        seq LRP.Window.Adaptive.adaptTree (LRP.Window.bitOf ω) 0 = some b} =
      ENNReal.ofReal (LRP.bem J (β : ℝ) (LRP.Window.Adaptive.natEdge (0, true)) b) := by
  have hlaw : LRP.Tree.Lawful LRP.Window.Adaptive.adaptTree
      [(LRP.Window.Adaptive.natEdge (0, true), b)] := by
    change LRP.Tree.LawfulFrom LRP.Window.Adaptive.adaptTree []
      [(LRP.Window.Adaptive.natEdge (0, true), b)]
    exact ⟨rfl, trivial⟩
  have hnd : (([(LRP.Window.Adaptive.natEdge (0, true), b)] : List (Sym2 ℕ × Bool)).map
      Prod.fst).Nodup := by simp
  have hset :
      {ω : PercLib.CriticalLRP.Config ℕ |
        seq LRP.Window.Adaptive.adaptTree (LRP.Window.bitOf ω) 0 = some b} =
      {ω : PercLib.CriticalLRP.Config ℕ |
        LRP.Tree.transcript LRP.Window.Adaptive.adaptTree (LRP.Window.bitOf ω)
          ([(LRP.Window.Adaptive.natEdge (0, true), b)]).length =
          [(LRP.Window.Adaptive.natEdge (0, true), b)]} := by
    ext ω
    change seq LRP.Window.Adaptive.adaptTree (LRP.Window.bitOf ω) 0 = some b ↔
      LRP.Tree.transcript LRP.Window.Adaptive.adaptTree (LRP.Window.bitOf ω)
        ([(LRP.Window.Adaptive.natEdge (0, true), b)]).length =
        [(LRP.Window.Adaptive.natEdge (0, true), b)]
    rw [seq_first, LRP.Tree.transcript_eq_iff]
    simp [hlaw]
  rw [hset]
  have hm := LRP.Window.longRangeMeasure_transcript_of_lawful J hJ β hlaw hnd
  rw [hm]
  simp

set_option linter.hashCommand false in
#print axioms first_answer_mass

end LRP.ClusterReplay.AdaptiveSequence
