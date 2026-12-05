/-
Reviewed completed partial package from smx9ymoo4; named inputs remain explicit.
No FULL-row promotion is claimed by this migration comment.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I529.RestoredBounds.Bounds
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528.SourceAssembly.Restored

/-! # Dominated finite-to-infinite convergence of restored splitting pieces -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false
set_option linter.unusedSimpArgs false

@[expose] public section

open MeasureTheory Measure Filter Finset
open scoped BigOperators ENNReal NNReal Topology

namespace PercLib.CriticalLRP.I529

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I528
open PercLib.CriticalLRP.I527

attribute [local instance] Classical.propDecidable

variable {V : Type*} {d n : ℕ}

/-- The explicit restored majorant is nonnegative on every configuration. -/
theorem restoredWindowMajorant_nonneg [Countable V] [AddCommGroup V]
    (ell : (Fin d → ℝ) → V → ℝ) (P : Fin n → SourceMonomial d)
    (o : V) (x y : V) (ω : Config V) :
    0 ≤ restoredWindowMajorant ell P o x y ω := by
  classical
  unfold restoredWindowMajorant
  split_ifs <;> try exact le_rfl
  exact restoredIncrementEnvelope_nonneg ell _ _ P x y

/-- One finite splitting term on the two truncated clusters is measurable.
The new-cluster factors are translated `sMomentTrunc`s rooted at `y`, while
old-cluster factors are `sMomentTrunc`s rooted at `o`. -/
theorem measurable_restoredSplitTerm_truncatedCluster [Countable V] [AddCommGroup V]
    (ell : (Fin d → ℝ) → V → ℝ) (P : Fin n → SourceMonomial d)
    (o : V) (A : Finset V) (I : Finset (Fin n))
    (S : (i : I) → Fin 3 → Multiset (Fin d → ℝ)) (x y : V) :
    Measurable (fun ω : Config V => restoredSplitTerm ell
      (truncatedCluster o A ω) (truncatedCluster y A ω) P I S x y) := by
  unfold restoredSplitTerm truncatedCluster
  simp_rw [← sMomentTrunc_eq_sum_filter]
  exact (measurable_const.mul (measurable_const.mul
    (Finset.measurable_prod _ fun i _ =>
      measurable_sMomentTrunc (fun z => multisetEval ell (S i 1) (z - y)) y A))).mul
    (Finset.measurable_prod _ fun i _ =>
      measurable_sMomentTrunc (fun z => orderedEval ell (P i) z) o A)

/-- The complete truncated restored increment is measurable on the infinite
configuration space; no finite-volume graph or finite-cluster law is used. -/
theorem measurable_restoredIncrement_truncatedCluster [Countable V] [AddCommGroup V]
    (ell : (Fin d → ℝ) → V → ℝ) (P : Fin n → SourceMonomial d)
    (o : V) (A : Finset V) (x y : V) :
    Measurable (fun ω : Config V => restoredIncrement ell
      (truncatedCluster o A ω) (truncatedCluster y A ω) P x y) := by
  unfold restoredIncrement
  apply Finset.measurable_sum
  intro I hI
  apply Finset.measurable_sum
  intro S hS
  exact measurable_restoredSplitTerm_truncatedCluster ell P o A I S x y

/-- Both genuine old-cluster membership and far-endpoint exclusion are
measurable events for the oriented restored increment. -/
theorem measurable_orientedRestoredIncrement [Countable V] [AddCommGroup V]
    (ell : (Fin d → ℝ) → V → ℝ) (P : Fin n → SourceMonomial d)
    (o : V) (A : Finset V) (x y : V) :
    Measurable (orientedRestoredIncrement ell P o A x y) := by
  unfold orientedRestoredIncrement
  exact Measurable.ite (measurableSet_cluster_mem o x)
    (Measurable.ite (measurableSet_cluster_mem o y) measurable_const
      (measurable_restoredIncrement_truncatedCluster ell P o A x y)) measurable_const

/-- Almost-everywhere strong measurability of the actual restored increment
follows from its measurable spatial truncations on the finite-cluster event. -/
theorem aestronglyMeasurable_restoredIncrementReal [Countable V] [AddCommGroup V]
    (μ : Measure (Config V)) (A : ℕ → Finset V)
    (hAmono : Monotone A) (hA : ∀ z : V, ∃ k, z ∈ A k)
    (ell : (Fin d → ℝ) → V → ℝ) (P : Fin n → SourceMonomial d)
    (o : V) (x y : V)
    (hfinite : ∀ᵐ ω ∂μ, (cluster ω o).Finite ∧ (cluster ω y).Finite) :
    AEStronglyMeasurable (restoredIncrementReal ell P o x y) μ := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun k => (measurable_orientedRestoredIncrement ell P o (A k) x y).aestronglyMeasurable) ?_
  filter_upwards [hfinite] with ω hω
  exact tendsto_orientedRestoredIncrementReal_of_finite A hAmono hA ell P o x y hω.1 hω.2

/-- **Dominated finite-to-infinite convergence of a genuine restored piece.**
The dominating function is not an arbitrary renamed error: it is exactly the
sum of the absolute values of all source splitting terms on the full finite old
and restored clusters.  Its integrability is the sole analytical predecessor;
finite-cluster support supplies pointwise convergence and the deterministic
monotone envelopes supply the uniform bound. -/
theorem tendsto_integral_orientedRestoredIncrement [Countable V] [AddCommGroup V]
    (μ : Measure (Config V)) (A : ℕ → Finset V)
    (hAmono : Monotone A) (hA : ∀ z : V, ∃ k, z ∈ A k)
    (ell : (Fin d → ℝ) → V → ℝ) (P : Fin n → SourceMonomial d)
    (o : V) (x y : V)
    (hfinite : ∀ᵐ ω ∂μ, (cluster ω o).Finite ∧ (cluster ω y).Finite)
    (hmajorant : Integrable (restoredWindowMajorant ell P o x y) μ) :
    Tendsto (fun k => ∫ ω, orientedRestoredIncrement ell P o (A k) x y ω ∂μ) atTop
      (𝓝 (∫ ω, restoredIncrementReal ell P o x y ω ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence
    (F := fun k ω => orientedRestoredIncrement ell P o (A k) x y ω)
    (f := fun ω => restoredIncrementReal ell P o x y ω)
    (bound := restoredWindowMajorant ell P o x y)
    (fun k => (measurable_orientedRestoredIncrement ell P o (A k) x y).aestronglyMeasurable)
    hmajorant ?_ ?_
  · intro k
    filter_upwards [hfinite] with ω hω
    simpa only [Real.norm_eq_abs] using
      abs_orientedRestoredIncrement_le_majorant_of_finite ell P o x y (A k) hω.1 hω.2
  · filter_upwards [hfinite] with ω hω
    exact tendsto_orientedRestoredIncrementReal_of_finite A hAmono hA ell P o x y hω.1 hω.2

/-- The unordered closed-edge majorant is nonnegative. -/
theorem closedRestoredWindowMajorant_nonneg [Countable V] [AddCommGroup V]
    (ell : (Fin d → ℝ) → V → ℝ) (P : Fin n → SourceMonomial d)
    (o : V) (x y : V) (ω : Config V) :
    0 ≤ closedRestoredWindowMajorant ell P o s(x, y) ω := by
  by_cases he : s(x, y) ∈ ω
  · simp [closedRestoredWindowMajorant, he]
  · simp only [closedRestoredWindowMajorant, Sym2.lift_mk, he, ite_false]
    exact add_nonneg (restoredWindowMajorant_nonneg ell P o x y ω)
      (restoredWindowMajorant_nonneg ell P o y x ω)

/-- Both actual orientations on an unordered closed edge are dominated by the
explicit closed-edge envelope on every configuration. -/
theorem abs_closedRestoredIncrementReal_le_majorant_mk [Countable V] [AddCommGroup V]
    (ell : (Fin d → ℝ) → V → ℝ) (P : Fin n → SourceMonomial d)
    (o : V) (x y : V) (ω : Config V) :
    |closedRestoredIncrementReal ell P o s(x, y) ω| ≤
      closedRestoredWindowMajorant ell P o s(x, y) ω := by
  by_cases he : s(x, y) ∈ ω
  · simp [closedRestoredIncrementReal, closedRestoredWindowMajorant, he]
  · simp only [closedRestoredIncrementReal, closedRestoredWindowMajorant,
      Sym2.lift_mk, he, ite_false]
    exact (abs_add_le _ _).trans (add_le_add
      (abs_restoredIncrementReal_le_majorant ell P o x y ω)
      (abs_restoredIncrementReal_le_majorant ell P o y x ω))

/-- The uniform finite-window bound for both orientations on a closed edge. -/
theorem abs_closedRestoredIncrement_le_majorant_of_finite_mk
    [Countable V] [AddCommGroup V]
    (ell : (Fin d → ℝ) → V → ℝ) (P : Fin n → SourceMonomial d)
    (o : V) (x y : V) (A : Finset V) {ω : Config V}
    (ho : (cluster ω o).Finite) (hx : (cluster ω x).Finite)
    (hy : (cluster ω y).Finite) :
    |closedRestoredIncrement ell P o A s(x, y) ω| ≤
      closedRestoredWindowMajorant ell P o s(x, y) ω := by
  by_cases he : s(x, y) ∈ ω
  · simp [closedRestoredIncrement, closedRestoredWindowMajorant, he]
  · simp only [closedRestoredIncrement, closedRestoredWindowMajorant,
      Sym2.lift_mk, he, ite_false]
    exact (abs_add_le _ _).trans (add_le_add
      (abs_orientedRestoredIncrement_le_majorant_of_finite ell P o x y A ho hy)
      (abs_orientedRestoredIncrement_le_majorant_of_finite ell P o y x A ho hx))

/-- Measurability of the complete two-orientation closed-edge increment. -/
theorem measurable_closedRestoredIncrement_mk [Countable V] [AddCommGroup V]
    (ell : (Fin d → ℝ) → V → ℝ) (P : Fin n → SourceMonomial d)
    (o : V) (A : Finset V) (x y : V) :
    Measurable (closedRestoredIncrement ell P o A s(x, y)) := by
  change Measurable (fun ω : Config V => if s(x, y) ∈ ω then 0 else
    orientedRestoredIncrement ell P o A x y ω + orientedRestoredIncrement ell P o A y x ω)
  exact Measurable.ite (measurableSet_mem s(x, y)) measurable_const
    ((measurable_orientedRestoredIncrement ell P o A x y).add
      (measurable_orientedRestoredIncrement ell P o A y x))

/-- Dominated finite-to-infinite convergence of the complete closed-edge
restored increment, retaining both orientations and the closed event. -/
theorem tendsto_integral_closedRestoredIncrement_mk [Countable V] [AddCommGroup V]
    (μ : Measure (Config V)) (A : ℕ → Finset V)
    (hAmono : Monotone A) (hA : ∀ z : V, ∃ k, z ∈ A k)
    (ell : (Fin d → ℝ) → V → ℝ) (P : Fin n → SourceMonomial d)
    (o : V) (x y : V)
    (hfinite : ∀ᵐ ω ∂μ, (cluster ω o).Finite ∧
      (cluster ω y).Finite ∧ (cluster ω x).Finite)
    (hmajorant : Integrable (closedRestoredWindowMajorant ell P o s(x, y)) μ) :
    Tendsto (fun k => ∫ ω, closedRestoredIncrement ell P o (A k) s(x, y) ω ∂μ) atTop
      (𝓝 (∫ ω, closedRestoredIncrementReal ell P o s(x, y) ω ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence
    (F := fun k ω => closedRestoredIncrement ell P o (A k) s(x, y) ω)
    (f := fun ω => closedRestoredIncrementReal ell P o s(x, y) ω)
    (bound := closedRestoredWindowMajorant ell P o s(x, y))
    (fun k => (measurable_closedRestoredIncrement_mk ell P o (A k) x y).aestronglyMeasurable)
    hmajorant ?_ ?_
  · intro k
    filter_upwards [hfinite] with ω hω
    simpa only [Real.norm_eq_abs] using
      abs_closedRestoredIncrement_le_majorant_of_finite_mk ell P o x y (A k)
        hω.1 hω.2.2 hω.2.1
  · filter_upwards [hfinite] with ω hω
    by_cases he : s(x, y) ∈ ω
    · simp [closedRestoredIncrement, closedRestoredIncrementReal, he]
    · simp only [closedRestoredIncrement, closedRestoredIncrementReal,
        Sym2.lift_mk, he, ite_false]
      exact (tendsto_orientedRestoredIncrementReal_of_finite A hAmono hA ell P o x y
        hω.1 hω.2.1).add
        (tendsto_orientedRestoredIncrementReal_of_finite A hAmono hA ell P o y x
          hω.1 hω.2.2)

open PercLib.CriticalLRP.Orchestration

/-- The source-supported version on the actual cutoff law.  Outside the exact
source radius the integrands and majorant vanish; inside it the preceding
closed-edge DCT applies unchanged. -/
theorem tendsto_integral_sourceClosedRestoredIncrement_mk
    (M : SourceModelData) (r : ℝ) (A : ℕ → Finset M.V)
    (hAmono : Monotone A) (hA : ∀ z : M.V, ∃ k, z ∈ A k)
    (ell : (Fin M.d → ℝ) → M.V → ℝ) (P : Fin n → SourceMonomial M.d)
    (x y : M.V)
    (hfinite : ∀ᵐ ω ∂(M.cutLaw r), (cluster ω (0 : M.V)).Finite ∧
      (cluster ω y).Finite ∧ (cluster ω x).Finite)
    (hmajorant : Integrable (fun ω =>
      if inSupport M r s(x, y) then
        closedRestoredWindowMajorant ell P (0 : M.V) s(x, y) ω else 0) (M.cutLaw r)) :
    Tendsto (fun k => ∫ ω, sourceClosedRestoredIncrement M r ell P (A k) s(x, y) ω
      ∂(M.cutLaw r)) atTop
      (𝓝 (∫ ω, sourceClosedRestoredIncrementReal M r ell P s(x, y) ω ∂(M.cutLaw r))) := by
  by_cases hs : inSupport M r s(x, y)
  · have hG : Integrable (closedRestoredWindowMajorant ell P (0 : M.V) s(x, y))
        (M.cutLaw r) := by simpa [hs] using hmajorant
    simpa only [sourceClosedRestoredIncrement, sourceClosedRestoredIncrementReal, hs,
      ite_true] using tendsto_integral_closedRestoredIncrement_mk (M.cutLaw r) A hAmono hA
        ell P (0 : M.V) x y hfinite hG
  · simp [sourceClosedRestoredIncrement, sourceClosedRestoredIncrementReal, hs]

/-- The same source-edge limit with the literal percolation coefficient
`β_c * (-deriv M.K r)` outside the integral. -/
theorem tendsto_scaled_integral_sourceClosedRestoredIncrement_mk
    (M : SourceModelData) (r : ℝ) (A : ℕ → Finset M.V)
    (hAmono : Monotone A) (hA : ∀ z : M.V, ∃ k, z ∈ A k)
    (ell : (Fin M.d → ℝ) → M.V → ℝ) (P : Fin n → SourceMonomial M.d)
    (x y : M.V)
    (hfinite : ∀ᵐ ω ∂(M.cutLaw r), (cluster ω (0 : M.V)).Finite ∧
      (cluster ω y).Finite ∧ (cluster ω x).Finite)
    (hmajorant : Integrable (fun ω =>
      if inSupport M r s(x, y) then
        closedRestoredWindowMajorant ell P (0 : M.V) s(x, y) ω else 0) (M.cutLaw r)) :
    Tendsto (fun k => (M.betaCrit : ℝ) * (-(deriv M.K r)) *
      ∫ ω, sourceClosedRestoredIncrement M r ell P (A k) s(x, y) ω ∂(M.cutLaw r)) atTop
      (𝓝 ((M.betaCrit : ℝ) * (-(deriv M.K r)) *
        ∫ ω, sourceClosedRestoredIncrementReal M r ell P s(x, y) ω ∂(M.cutLaw r))) := by
  exact (tendsto_integral_sourceClosedRestoredIncrement_mk M r A hAmono hA ell P x y
    hfinite hmajorant).const_mul ((M.betaCrit : ℝ) * (-(deriv M.K r)))

/-- The absolute expectation of the actual oriented restored increment is
bounded by the expectation of its explicit two-cluster splitting envelope. -/
theorem abs_integral_restoredIncrementReal_le [Countable V] [AddCommGroup V]
    (μ : Measure (Config V)) (ell : (Fin d → ℝ) → V → ℝ)
    (P : Fin n → SourceMonomial d) (o : V) (x y : V)
    (hmajorant : Integrable (restoredWindowMajorant ell P o x y) μ) :
    |∫ ω, restoredIncrementReal ell P o x y ω ∂μ| ≤
      ∫ ω, restoredWindowMajorant ell P o x y ω ∂μ := by
  simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le
    (f := restoredIncrementReal ell P o x y) hmajorant
    (Filter.Eventually.of_forall fun ω => by
      simpa only [Real.norm_eq_abs] using
        abs_restoredIncrementReal_le_majorant ell P o x y ω)

/-- The actual closed-edge bound for an arbitrary unordered edge. -/
theorem abs_closedRestoredIncrementReal_le_majorant [Countable V] [AddCommGroup V]
    (ell : (Fin d → ℝ) → V → ℝ) (P : Fin n → SourceMonomial d)
    (o : V) (e : Sym2 V) (ω : Config V) :
    |closedRestoredIncrementReal ell P o e ω| ≤
      closedRestoredWindowMajorant ell P o e ω := by
  induction e using Sym2.inductionOn with
  | _ x y => exact abs_closedRestoredIncrementReal_le_majorant_mk ell P o x y ω

/-- Expectation form of the complete two-orientation closed-edge bound. -/
theorem abs_integral_closedRestoredIncrementReal_le [Countable V] [AddCommGroup V]
    (μ : Measure (Config V)) (ell : (Fin d → ℝ) → V → ℝ)
    (P : Fin n → SourceMonomial d) (o : V) (e : Sym2 V)
    (hmajorant : Integrable (closedRestoredWindowMajorant ell P o e) μ) :
    |∫ ω, closedRestoredIncrementReal ell P o e ω ∂μ| ≤
      ∫ ω, closedRestoredWindowMajorant ell P o e ω ∂μ := by
  simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le
    (f := closedRestoredIncrementReal ell P o e) hmajorant
    (Filter.Eventually.of_forall fun ω => by
      simpa only [Real.norm_eq_abs] using
        abs_closedRestoredIncrementReal_le_majorant ell P o e ω)

/-- Pointwise old/new/mixed-cluster bound for an arbitrary source-supported
edge on the actual source model. -/
theorem abs_sourceClosedRestoredIncrementReal_le_majorant
    (M : SourceModelData) (r : ℝ) (ell : (Fin M.d → ℝ) → M.V → ℝ)
    (P : Fin n → SourceMonomial M.d) (e : Sym2 M.V) (ω : Config M.V) :
    |sourceClosedRestoredIncrementReal M r ell P e ω| ≤
      if inSupport M r e then closedRestoredWindowMajorant ell P (0 : M.V) e ω else 0 := by
  by_cases hs : inSupport M r e
  · simp only [sourceClosedRestoredIncrementReal, hs, ite_true]
    exact abs_closedRestoredIncrementReal_le_majorant ell P (0 : M.V) e ω
  · simp [sourceClosedRestoredIncrementReal, hs]

/-- The genuine source-law expectation bound for every signed restored edge.
This is the bounded percolation object to which an HD+ phase estimate can be
applied; it is not itself a little-`o` claim. -/
theorem abs_integral_sourceClosedRestoredIncrementReal_le
    (M : SourceModelData) (r : ℝ) (ell : (Fin M.d → ℝ) → M.V → ℝ)
    (P : Fin n → SourceMonomial M.d) (e : Sym2 M.V)
    (hmajorant : Integrable (fun ω =>
      if inSupport M r e then closedRestoredWindowMajorant ell P (0 : M.V) e ω else 0)
      (M.cutLaw r)) :
    |∫ ω, sourceClosedRestoredIncrementReal M r ell P e ω ∂(M.cutLaw r)| ≤
      ∫ ω, (if inSupport M r e then
        closedRestoredWindowMajorant ell P (0 : M.V) e ω else 0) ∂(M.cutLaw r) := by
  simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le
    (f := sourceClosedRestoredIncrementReal M r ell P e) hmajorant
    (Filter.Eventually.of_forall fun ω => by
      simpa only [Real.norm_eq_abs] using
        abs_sourceClosedRestoredIncrementReal_le_majorant M r ell P e ω)

end PercLib.CriticalLRP.I529
