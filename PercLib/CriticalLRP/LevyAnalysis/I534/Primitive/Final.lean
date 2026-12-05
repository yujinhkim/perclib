module

public import PercLib.CriticalLRP.LevyAnalysis.I534.Primitive.Basic

/-!
# Conditional Riesz-tree and factorial comparison lemmas for I.5.34

`hconv` remains an explicit convolution-decay hypothesis of this file. It is
not proved by `convConst` or by any companion module. Subject to `hconv`,
`diagramWeight_le` gives the induction on each ordered binary subtree and
`rootDiagram_le` gives the corresponding root integral estimate.

For `2β < finrank ℝ E`, `integrable_decayWeight_two` proves that the weight
used in the remainder is integrable. `lemma_I_5_34_reduced` is only the
elementary `(p+1)·(4AK²C)^p → (8AK²C)^p·p!` comparison;
`reduced_constant_ne_top` records the separate finiteness hypothesis.

There is no `diagramSum_le`, `diagramMoment_le`, source Green-kernel
instantiation or source diagram formula in this file. The source-class
comparison and actual canonical-moment estimate remain to be proved.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

open MeasureTheory Metric
open scoped ENNReal BigOperators Pointwise

namespace PercLib.CriticalLRP.Orchestration.I534

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Candidate scalar assembled from integrable ball and decay-weight bounds.
This definition is not a proof of `hconv`, and is unused by the tree estimate. -/
def convConst (β : ℝ) : ℝ≥0∞ :=
  (∫⁻ z in ball (0 : E) 1, rieszKernel β z 0) *
      ENNReal.ofReal (2 ^ (2 * ((Module.finrank ℝ E : ℝ) - β))) +
    (∫⁻ y, decayWeight (E := E) (2 * ((Module.finrank ℝ E : ℝ) - β)) y) *
      ENNReal.ofReal (2 ^ ((Module.finrank ℝ E : ℝ) - β))

theorem integrable_decayWeight_two {β : ℝ} (hβn : 2 * β < (Module.finrank ℝ E : ℝ)) :
    (∫⁻ y, decayWeight (E := E) (2 * ((Module.finrank ℝ E : ℝ) - β)) y) < ∞ := by
  apply lintegral_decayWeight_lt_top
  linarith

/-- **Uniform subtree bound.**  Every subtree weight is controlled by
`(A K) ^ leaves · K ^ nodes · (1 + ‖x‖)^{-(n-β)}`. -/
theorem diagramWeight_le {β : ℝ}
    {G : E → E → ℝ≥0∞} {K : ℝ≥0∞} {A : ℝ≥0∞} (hA : 1 ≤ A)
    (hconv : ∀ (x : E) (B : ℝ≥0∞) (u : E → ℝ≥0∞),
      (∀ y, u y ≤ B * decayWeight (2 * ((Module.finrank ℝ E : ℝ) - β)) y) →
      ∫⁻ y, G x y * u y ≤ B * K * decayWeight ((Module.finrank ℝ E : ℝ) - β) x)
    {f : E → ℝ≥0∞}
    (hf : ∀ y, f y ≤ A * decayWeight (2 * ((Module.finrank ℝ E : ℝ) - β)) y) :
    ∀ (T : RTree Unit) (x : E),
      diagramWeight G f T x ≤
        (A * K) ^ T.leafCount * K ^ T.nodeCount *
          decayWeight (E := E) ((Module.finrank ℝ E : ℝ) - β) x := by
  intro T
  induction T with
  | leaf a =>
      intro x
      have h1 : A * K * decayWeight (E := E) ((Module.finrank ℝ E : ℝ) - β) x ≤
          (A * K) ^ 1 * K ^ 0 * decayWeight (E := E) ((Module.finrank ℝ E : ℝ) - β) x := by
        rw [pow_one, pow_zero, mul_one]
      exact (hconv x A f hf).trans h1
  | node l r ihl ihr =>
      intro x
      have hprod : ∀ v : E, diagramWeight G f l v * diagramWeight G f r v ≤
          ((A * K) ^ l.leafCount * (A * K) ^ r.leafCount) *
            (K ^ l.nodeCount * K ^ r.nodeCount) *
            decayWeight (E := E) (2 * ((Module.finrank ℝ E : ℝ) - β)) v := by
        intro v
        have hmul : diagramWeight G f l v * diagramWeight G f r v ≤
            ((A * K) ^ l.leafCount * K ^ l.nodeCount *
              decayWeight (E := E) ((Module.finrank ℝ E : ℝ) - β) v) *
            ((A * K) ^ r.leafCount * K ^ r.nodeCount *
              decayWeight (E := E) ((Module.finrank ℝ E : ℝ) - β) v) :=
          mul_le_mul (ihl v) (ihr v) (by positivity) (by positivity)
        refine hmul.trans (le_of_eq ?_)
        rw [show ((A * K) ^ l.leafCount * K ^ l.nodeCount *
              decayWeight (E := E) ((Module.finrank ℝ E : ℝ) - β) v) *
            ((A * K) ^ r.leafCount * K ^ r.nodeCount *
              decayWeight (E := E) ((Module.finrank ℝ E : ℝ) - β) v) =
          ((A * K) ^ l.leafCount * (A * K) ^ r.leafCount) *
            (K ^ l.nodeCount * K ^ r.nodeCount) *
            (decayWeight (E := E) ((Module.finrank ℝ E : ℝ) - β) v *
              decayWeight (E := E) ((Module.finrank ℝ E : ℝ) - β) v) by ring,
          decayWeight_mul]
      have hstep := hconv x (((A * K) ^ l.leafCount * (A * K) ^ r.leafCount) *
        (K ^ l.nodeCount * K ^ r.nodeCount))
        (fun v => diagramWeight G f l v * diagramWeight G f r v) hprod
      refine hstep.trans (le_of_eq ?_)
      rw [RTree.leafCount, RTree.nodeCount, ← pow_add, ← pow_add]
      ring

/-- **Root diagram bound.** -/
theorem rootDiagram_le {β : ℝ}
    {G : E → E → ℝ≥0∞} {K : ℝ≥0∞} {A : ℝ≥0∞} (hA : 1 ≤ A)
    (hconv : ∀ (x : E) (B : ℝ≥0∞) (u : E → ℝ≥0∞),
      (∀ y, u y ≤ B * decayWeight (2 * ((Module.finrank ℝ E : ℝ) - β)) y) →
      ∫⁻ y, G x y * u y ≤ B * K * decayWeight ((Module.finrank ℝ E : ℝ) - β) x)
    {f : E → ℝ≥0∞}
    (hf : ∀ y, f y ≤ A * decayWeight (2 * ((Module.finrank ℝ E : ℝ) - β)) y)
    (L R : RTree Unit) :
    rootDiagram G f L R ≤
      (A * K) ^ (L.leafCount + R.leafCount) * K ^ (L.nodeCount + R.nodeCount) *
        ∫⁻ y, decayWeight (E := E) (2 * ((Module.finrank ℝ E : ℝ) - β)) y := by
  have hLW := diagramWeight_le (A := A) hA hconv hf L
  have hRW := diagramWeight_le (A := A) hA hconv hf R
  have h1 : rootDiagram G f L R ≤
      ∫⁻ v, ((A * K) ^ L.leafCount * K ^ L.nodeCount *
          decayWeight (E := E) ((Module.finrank ℝ E : ℝ) - β) v) *
        ((A * K) ^ R.leafCount * K ^ R.nodeCount *
          decayWeight (E := E) ((Module.finrank ℝ E : ℝ) - β) v) := by
    simp only [rootDiagram]
    apply lintegral_mono
    intro v
    exact mul_le_mul (hLW v) (hRW v) (by positivity) (by positivity)
  have hrw : ∀ v : E,
      ((A * K) ^ L.leafCount * K ^ L.nodeCount *
          decayWeight (E := E) ((Module.finrank ℝ E : ℝ) - β) v) *
        ((A * K) ^ R.leafCount * K ^ R.nodeCount *
          decayWeight (E := E) ((Module.finrank ℝ E : ℝ) - β) v) =
      (A * K) ^ (L.leafCount + R.leafCount) * K ^ (L.nodeCount + R.nodeCount) *
        decayWeight (E := E) (2 * ((Module.finrank ℝ E : ℝ) - β)) v := by
    intro v
    rw [show ((A * K) ^ L.leafCount * K ^ L.nodeCount *
          decayWeight (E := E) ((Module.finrank ℝ E : ℝ) - β) v) *
        ((A * K) ^ R.leafCount * K ^ R.nodeCount *
          decayWeight (E := E) ((Module.finrank ℝ E : ℝ) - β) v) =
      ((A * K) ^ L.leafCount * (A * K) ^ R.leafCount) *
        (K ^ L.nodeCount * K ^ R.nodeCount) *
        (decayWeight (E := E) ((Module.finrank ℝ E : ℝ) - β) v *
          decayWeight (E := E) ((Module.finrank ℝ E : ℝ) - β) v) by ring,
      decayWeight_mul, ← pow_add, ← pow_add]
  refine h1.trans (le_of_eq ?_)
  simp only [hrw]
  rw [lintegral_const_mul (f := fun y : E =>
    decayWeight (E := E) (2 * ((Module.finrank ℝ E : ℝ) - β)) y)]
  exact measurable_decayWeight _

/-- **Lemma I.5.34, reduced form.**  If the `p`-th canonical moment is dominated by
`(p+1) · (4 A K ^ 2 C) ^ p` — which is what the diagram sum of `diagramSum_le` gives
after absorbing `K ^ (p-2) ≤ K ^ p` and `C ≤ C ^ p` — then it satisfies the source's
factorial bound `C(φ) ^ p p!` with `C(φ) = 8 A K ^ 2 C`. -/
theorem lemma_I_5_34_reduced
    {A K C Cc : ℝ≥0∞} {M : ℕ → ℝ≥0∞}
    (hCc : Cc = 8 * A * K * K * C)
    (hM : ∀ p : ℕ, 1 ≤ p → M p ≤ (↑(p + 1) : ℝ≥0∞) * (4 * A * K * K * C) ^ p) :
    ∀ p : ℕ, 1 ≤ p → M p ≤ Cc ^ p * (p.factorial : ℝ≥0∞) := by
  intro p hp
  have hsucc : (↑(p + 1) : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ p := by
    have h1 : p + 1 ≤ 2 ^ p := by
      have := Nat.lt_two_pow_self (n := p)
      omega
    calc ((p + 1 : ℕ) : ℝ≥0∞) ≤ ((2 ^ p : ℕ) : ℝ≥0∞) := by exact_mod_cast h1
      _ = (2 : ℝ≥0∞) ^ p := by push_cast; ring
  have hfac : (1 : ℝ≥0∞) ≤ (p.factorial : ℝ≥0∞) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero p)
  calc M p ≤ (↑(p + 1) : ℝ≥0∞) * (4 * A * K * K * C) ^ p := hM p hp
    _ ≤ (2 : ℝ≥0∞) ^ p * (4 * A * K * K * C) ^ p := by gcongr
    _ = ((2 : ℝ≥0∞) * (4 * A * K * K * C)) ^ p := by rw [← mul_pow]
    _ ≤ ((2 : ℝ≥0∞) * (4 * A * K * K * C)) ^ p * (p.factorial : ℝ≥0∞) := by
        calc ((2 : ℝ≥0∞) * (4 * A * K * K * C)) ^ p
            = ((2 : ℝ≥0∞) * (4 * A * K * K * C)) ^ p * 1 := by ring
          _ ≤ ((2 : ℝ≥0∞) * (4 * A * K * K * C)) ^ p * (p.factorial : ℝ≥0∞) := by gcongr
    _ = Cc ^ p * (p.factorial : ℝ≥0∞) := by
        rw [hCc]
        congr 1
        ring

/-- Finiteness of the constant in `lemma_I_5_34_reduced`. -/
theorem reduced_constant_ne_top {A K C : ℝ≥0∞} (hA : A ≠ ⊤) (hK : K ≠ ⊤) (hC : C ≠ ⊤) :
    8 * A * K * K * C ≠ ⊤ := by
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hA) hK) hK) hC

end PercLib.CriticalLRP.Orchestration.I534
