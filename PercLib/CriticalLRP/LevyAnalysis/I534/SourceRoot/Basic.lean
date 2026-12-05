module

public import PercLib.CriticalLRP.LevyAnalysis.I534.RieszConv.Basic

/-!
# Source-rooted Riesz diagrams

For the source formula (I.1.11), the root is the labelled leaf `0` pinned at the
origin.  Evaluating the already integrated primitive `diagramWeight` at zero retains
the root-parent Green edge, including in the one-leaf case.  This file records that
source-rooted reading and specializes the proved Riesz induction to it.

The sum below is over unlabelled plane shapes with one common leaf test.  It is not
identified with the exact labelled non-plane class or with a canonical-`N` moment.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace PercLib.CriticalLRP.Orchestration.I534

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (G : E → E → ℝ≥0∞) (f : E → ℝ≥0∞)

/-- A source tree diagram with its distinguished root leaf pinned at zero.  Unlike
`rootDiagram`, this evaluation retains the Green factor on the root-parent edge. -/
def sourceRootDiagram (T : RTree Unit) : ℝ≥0∞ := diagramWeight G f T 0

@[simp] theorem sourceRootDiagram_leaf (a : Unit) :
    sourceRootDiagram G f (.leaf a) = ∫⁻ y, G 0 y * f y := rfl

@[simp] theorem sourceRootDiagram_node (L R : RTree Unit) :
    sourceRootDiagram G f (.node L R) =
      ∫⁻ v, G 0 v * (diagramWeight G f L v * diagramWeight G f R v) := rfl

/-- The finite sum of source-rooted diagrams over all unlabelled plane shapes with
`p` leaves and a common leaf test. -/
def planeSourceShapeSum (p : ℕ) : ℝ≥0∞ :=
  ∑ T : {T : RTree Unit // RTree.leafCount T = p}, sourceRootDiagram G f T.1

/-- The Riesz bound for one source-rooted tree.  This is a direct specialization of
`diagramWeight_le_riesz`; no new convolution integral is proved or assumed. -/
theorem sourceRootDiagram_le_riesz {β : ℝ} (hβ0 : 0 < β)
    (hβ2 : 2 * β < (Module.finrank ℝ E : ℝ)) {A : ℝ≥0∞} (hA : 1 ≤ A)
    (hf : ∀ y, f y ≤ A * decayWeight (2 * ((Module.finrank ℝ E : ℝ) - β)) y)
    (T : RTree Unit) :
    sourceRootDiagram (rieszKernel β) f T ≤
      (A * ENNReal.ofReal (convK (E := E) ((Module.finrank ℝ E : ℝ) - β))) ^ T.leafCount *
        (ENNReal.ofReal (convK (E := E) ((Module.finrank ℝ E : ℝ) - β))) ^ T.nodeCount := by
  have h := diagramWeight_le_riesz hβ0 hβ2 hA hf T 0
  simpa [sourceRootDiagram, decayWeight] using h

/-- The same per-tree bound in terms only of the prescribed total leaf count. -/
theorem sourceRootDiagram_le_riesz_of_leafCount {β : ℝ} (hβ0 : 0 < β)
    (hβ2 : 2 * β < (Module.finrank ℝ E : ℝ)) {A : ℝ≥0∞} (hA : 1 ≤ A)
    (hf : ∀ y, f y ≤ A * decayWeight (2 * ((Module.finrank ℝ E : ℝ) - β)) y)
    (p : ℕ) (T : {T : RTree Unit // RTree.leafCount T = p}) :
    sourceRootDiagram (rieszKernel β) f T.1 ≤
      (A * ENNReal.ofReal (convK (E := E) ((Module.finrank ℝ E : ℝ) - β))) ^ p *
        (ENNReal.ofReal (convK (E := E) ((Module.finrank ℝ E : ℝ) - β))) ^ (p - 1) := by
  have h := sourceRootDiagram_le_riesz (f := f) hβ0 hβ2 hA hf T.1
  have hnodes : T.1.nodeCount = p - 1 := by
    have hc := RTree.nodeCount_add_one T.1
    omega
  simpa [T.2, hnodes] using h

/-- The finite plane-source-shape sum obeys an exponential bound in the number of
leaves.  The estimate keeps `K^(p-1)`, rather than silently enlarging it to `K^p`.
No factorial or canonical-measure conclusion is drawn from this plane estimate. -/
theorem planeSourceShapeSum_le_riesz {β : ℝ} (hβ0 : 0 < β)
    (hβ2 : 2 * β < (Module.finrank ℝ E : ℝ)) {A : ℝ≥0∞} (hA : 1 ≤ A)
    (hf : ∀ y, f y ≤ A * decayWeight (2 * ((Module.finrank ℝ E : ℝ) - β)) y)
    (p : ℕ) :
    planeSourceShapeSum (rieszKernel β) f p ≤
      (4 : ℝ≥0∞) ^ p *
        ((A * ENNReal.ofReal (convK (E := E) ((Module.finrank ℝ E : ℝ) - β))) ^ p *
          (ENNReal.ofReal (convK (E := E) ((Module.finrank ℝ E : ℝ) - β))) ^ (p - 1)) := by
  let K : ℝ≥0∞ := ENNReal.ofReal (convK (E := E) ((Module.finrank ℝ E : ℝ) - β))
  let B : ℝ≥0∞ := (A * K) ^ p * K ^ (p - 1)
  calc
    planeSourceShapeSum (rieszKernel β) f p
      = ∑ T : {T : RTree Unit // RTree.leafCount T = p},
          sourceRootDiagram (rieszKernel β) f T.1 := rfl
    _ ≤ ∑ _T : {T : RTree Unit // RTree.leafCount T = p}, B := by
      apply Finset.sum_le_sum
      intro T _
      exact sourceRootDiagram_le_riesz_of_leafCount (f := f) hβ0 hβ2 hA hf p T
    _ = (Fintype.card {T : RTree Unit // RTree.leafCount T = p} : ℝ≥0∞) * B := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ (4 : ℝ≥0∞) ^ p * B := by
      apply mul_le_mul_of_nonneg_right _ zero_le
      exact_mod_cast RTree.card_shape_le_pow p

/-- A finite uniform convolution constant gives a factorial bound for the complete
plane-source-shape sum.  The proof enlarges the convolution constant to `K ≥ 1` and
uses only `1 ≤ p!`. -/
theorem planeSourceShapeSum_factorial_le_riesz {β : ℝ} (hβ0 : 0 < β)
    (hβ2 : 2 * β < (Module.finrank ℝ E : ℝ)) {A K : ℝ≥0∞} (hA : 1 ≤ A)
    (hK : ENNReal.ofReal (convK (E := E) ((Module.finrank ℝ E : ℝ) - β)) ≤ K)
    (hK1 : 1 ≤ K)
    (hf : ∀ y, f y ≤ A * decayWeight (2 * ((Module.finrank ℝ E : ℝ) - β)) y)
    (p : ℕ) :
    planeSourceShapeSum (rieszKernel β) f p ≤
      (4 * A * K * K) ^ p * (p.factorial : ℝ≥0∞) := by
  have hbase := planeSourceShapeSum_le_riesz (f := f) hβ0 hβ2 hA hf p
  have hprev : K ^ (p - 1) ≤ K ^ p := pow_le_pow_right' hK1 (by omega)
  have hfac : (1 : ℝ≥0∞) ≤ (p.factorial : ℝ≥0∞) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero p)
  calc
    planeSourceShapeSum (rieszKernel β) f p ≤
        (4 : ℝ≥0∞) ^ p *
          ((A * ENNReal.ofReal (convK (E := E) ((Module.finrank ℝ E : ℝ) - β))) ^ p *
            (ENNReal.ofReal (convK (E := E) ((Module.finrank ℝ E : ℝ) - β))) ^ (p - 1)) :=
      hbase
    _ ≤ (4 : ℝ≥0∞) ^ p * ((A * K) ^ p * K ^ p) := by
      gcongr; omega
    _ = (4 * A * K * K) ^ p := by simp only [mul_pow]; ring
    _ ≤ (4 * A * K * K) ^ p * (p.factorial : ℝ≥0∞) := by
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left hfac (zero_le : 0 ≤ (4 * A * K * K) ^ p))

/-- With the plane-contour prefactor `2^(p-1)`, the Riesz source diagrams have the
factorial growth asserted by Lemma I.5.34.  This remains an estimate of the explicit
plane diagram family, not an identification with `N[μ[φ]^p]`. -/
theorem two_pow_mul_planeSourceShapeSum_factorial_le_riesz {β : ℝ} (hβ0 : 0 < β)
    (hβ2 : 2 * β < (Module.finrank ℝ E : ℝ)) {A K : ℝ≥0∞} (hA : 1 ≤ A)
    (hK : ENNReal.ofReal (convK (E := E) ((Module.finrank ℝ E : ℝ) - β)) ≤ K)
    (hK1 : 1 ≤ K)
    (hf : ∀ y, f y ≤ A * decayWeight (2 * ((Module.finrank ℝ E : ℝ) - β)) y)
    (p : ℕ) :
    (2 : ℝ≥0∞) ^ (p - 1) * planeSourceShapeSum (rieszKernel β) f p ≤
      (8 * A * K * K) ^ p * (p.factorial : ℝ≥0∞) := by
  have hsum := planeSourceShapeSum_factorial_le_riesz (f := f) hβ0 hβ2 hA hK hK1 hf p
  have htwo : (2 : ℝ≥0∞) ^ (p - 1) ≤ (2 : ℝ≥0∞) ^ p :=
    pow_le_pow_right' (by norm_num) (by omega)
  calc
    (2 : ℝ≥0∞) ^ (p - 1) * planeSourceShapeSum (rieszKernel β) f p
      ≤ (2 : ℝ≥0∞) ^ (p - 1) * ((4 * A * K * K) ^ p * (p.factorial : ℝ≥0∞)) := by
        gcongr
    _ ≤ (2 : ℝ≥0∞) ^ p * ((4 * A * K * K) ^ p * (p.factorial : ℝ≥0∞)) := by
      gcongr
    _ = (8 * A * K * K) ^ p * (p.factorial : ℝ≥0∞) := by
      rw [show (8 : ℝ≥0∞) * A * K * K = 2 * (4 * A * K * K) by ring]
      simp only [mul_pow]
      ring

/-- Nonvacuity form: with finite envelope and convolution constants, the complete
plane-contour diagram is finite, not merely bounded by a possibly infinite power. -/
theorem two_pow_mul_planeSourceShapeSum_ne_top {β : ℝ} (hβ0 : 0 < β)
    (hβ2 : 2 * β < (Module.finrank ℝ E : ℝ)) {A K : ℝ≥0∞} (hA : 1 ≤ A)
    (hK : ENNReal.ofReal (convK (E := E) ((Module.finrank ℝ E : ℝ) - β)) ≤ K)
    (hK1 : 1 ≤ K)
    (hf : ∀ y, f y ≤ A * decayWeight (2 * ((Module.finrank ℝ E : ℝ) - β)) y)
    (hAfin : A ≠ ⊤) (hKfin : K ≠ ⊤) (p : ℕ) :
    (2 : ℝ≥0∞) ^ (p - 1) * planeSourceShapeSum (rieszKernel β) f p ≠ ⊤ := by
  apply ne_top_of_le_ne_top (b := (8 * A * K * K) ^ p * (p.factorial : ℝ≥0∞))
  · finiteness
  · exact two_pow_mul_planeSourceShapeSum_factorial_le_riesz (f := f)
      hβ0 hβ2 hA hK hK1 hf p

end PercLib.CriticalLRP.Orchestration.I534

end
