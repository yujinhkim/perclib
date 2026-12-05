/-
Proofs for the conditional I.5.24 distance-array assembly.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.CRTLength.DistanceArray.Basic

/-!
# Conditional Theorem I.5.24

The CRT input is a disintegration into total length and independent edge
proportions for each uniform non-plane labelled shape. The second input is the
classical Gamma--Dirichlet product rule. Neither is an assertion that two
CRT/combinatorial distance-array laws already agree.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PercLib.CriticalLRP.CRTLength

open PercLib.CriticalLRP.TreeExpansion

/-- Every labelled source shape has exactly `n` leaves. -/
theorem shapeTree_numLeaves {n : ℕ} (s : SourceShape n) :
    (shapeTree s).numLeaves = n := by
  have h : RTree.FullyLabelled (shapeTree s) := by
    exact (Classical.choose (Finset.mem_image.mp s.2)).property
  exact h.2.trans (Fintype.card_fin n)

/-- In particular, there are exactly `2*n-1` independent exponential clocks,
not `2*n+1` or `2*(n+1)-1`. -/
theorem card_treeEdge {n : ℕ} (s : SourceShape n) :
    Fintype.card (TreeEdge s) = 2 * n - 1 := by
  rw [RTree.card_atlasEdge_leaves, shapeTree_numLeaves]

/-- The source's shape family is nonempty for every positive sample size. -/
theorem sourceShape_nonempty {n : ℕ} (hn : 0 < n) : Nonempty (SourceShape n) := by
  have hc : 0 < Fintype.card (SourceShape n) := by
    rw [Fintype.card_of_subtype (RTree.swapOrbits (Fin n)) (fun x => Iff.rfl),
      RTree.card_swapOrbits_fin_eq_dfactorial n hn]
    exact VolumeMoments.M_pos (n - 1)
  exact Fintype.card_pos_iff.mp hc

/-- The distance-array construction is measurable as a function of all edge
lengths. This is needed for the pushforward to be a genuine probability law. -/
theorem measurable_weightedDistanceArray {n : ℕ} (t : RTree (Fin n)) :
    Measurable (weightedDistanceArray t) := by
  unfold weightedDistanceArray weightedLeafDistance
  fun_prop

/-- Scaling an entire array is measurable. -/
theorem measurable_scaleDistanceArray {n : ℕ} (c : ℝ) :
    Measurable (scaleDistanceArray (n := n) c) := by
  unfold scaleDistanceArray
  fun_prop

/-- Scalar multiplication of the total length law is measurable on proportions. -/
theorem measurable_scaleEdges {n : ℕ} (s : SourceShape n) (x : ℝ) :
    Measurable (scaleEdges (t := shapeTree s) x) := by
  unfold scaleEdges
  fun_prop

@[simp] theorem weightedLeafDistance_self {n : ℕ} (t : RTree (Fin n))
    (w : RTree.AtlasEdge t → ℝ) (a : Option (Fin n)) :
    weightedLeafDistance t w a a = 0 := by
  simp [weightedLeafDistance]

theorem weightedLeafDistance_comm {n : ℕ} (t : RTree (Fin n))
    (w : RTree.AtlasEdge t → ℝ) (a b : Option (Fin n)) :
    weightedLeafDistance t w a b = weightedLeafDistance t w b a := by
  unfold weightedLeafDistance
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : edgeOnLeafPath e (atlasAddress t a) =
    edgeOnLeafPath e (atlasAddress t b)
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- With nonnegative edge lengths the path formula is nonnegative. -/
theorem weightedLeafDistance_nonneg {n : ℕ} (t : RTree (Fin n))
    (w : RTree.AtlasEdge t → ℝ) (hw : ∀ e, 0 ≤ w e) (a b : Option (Fin n)) :
    0 ≤ weightedLeafDistance t w a b := by
  unfold weightedLeafDistance
  apply Finset.sum_nonneg
  intro e _
  split_ifs
  · exact le_rfl
  · exact hw e

/-- The symmetric-difference path formula satisfies the triangle inequality
entrywise for every choice of nonnegative edge lengths. -/
theorem weightedLeafDistance_triangle {n : ℕ} (t : RTree (Fin n))
    (w : RTree.AtlasEdge t → ℝ) (hw : ∀ e, 0 ≤ w e) (a b c : Option (Fin n)) :
    weightedLeafDistance t w a c ≤
      weightedLeafDistance t w a b + weightedLeafDistance t w b c := by
  unfold weightedLeafDistance
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  have he := hw e
  generalize ha : edgeOnLeafPath e (atlasAddress t a) = ba
  generalize hb : edgeOnLeafPath e (atlasAddress t b) = bb
  generalize hc : edgeOnLeafPath e (atlasAddress t c) = bc
  cases ba <;> cases bb <;> cases bc <;> simp_all

/-- Multiplying every edge length by `c` multiplies every entry of the joint
array by exactly `c`; no total-length-only scaling assertion is involved. -/
theorem weightedDistanceArray_scaleEdges {n : ℕ} (t : RTree (Fin n))
    (c : ℝ) (w : RTree.AtlasEdge t → ℝ) :
    weightedDistanceArray t (scaleEdges c w) =
      scaleDistanceArray c (weightedDistanceArray t w) := by
  funext a b
  simp only [weightedDistanceArray, weightedLeafDistance, scaleDistanceArray,
    scaleEdges, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring

/-- A measurable distance-array pushforward of a probability edge law is a
probability law on the full array, not merely on its total-length marginal. -/
theorem isProbabilityMeasure_distanceArray_map {n : ℕ} (s : SourceShape n)
    (μ : Measure (TreeEdge s → ℝ)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map (weightedDistanceArray (shapeTree s))) := by
  constructor
  rw [Measure.map_apply (measurable_weightedDistanceArray (shapeTree s))
    MeasurableSet.univ]
  simp

/-- A normalized uniform average of probability laws over the nonempty finite
shape family is a probability law. -/
theorem isProbabilityMeasure_uniformShapeAverage {n : ℕ} [Nonempty (SourceShape n)]
    (law : SourceShape n → Measure (Option (Fin n) → Option (Fin n) → ℝ))
    [∀ s, IsProbabilityMeasure (law s)] :
    IsProbabilityMeasure (uniformShapeAverage law) := by
  constructor
  rw [uniformShapeAverage, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  change (Fintype.card (SourceShape n) : ℝ≥0∞)⁻¹ * (Fintype.card (SourceShape n) : ℝ≥0∞) = 1
  rw [ENNReal.inv_mul_cancel]
  · exact_mod_cast Fintype.card_ne_zero (α := SourceShape n)
  · exact ENNReal.natCast_ne_top _

/-- The displayed exponential-edge uniform-labelled-tree joint array is an
actual probability measure for every positive `n`. -/
theorem isProbabilityMeasure_exponentialDistanceArrayLaw {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (exponentialDistanceArrayLaw n) := by
  let _ : Nonempty (SourceShape n) := sourceShape_nonempty hn
  let _ : ∀ s : SourceShape n, IsProbabilityMeasure
      ((Measure.pi (fun _ : TreeEdge s => expMeasure 1)).map
        (weightedDistanceArray (shapeTree s))) := by
    intro s
    let _ : ∀ _e : TreeEdge s, IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      fun _ => isProbabilityMeasure_expMeasure zero_lt_one
    exact isProbabilityMeasure_distanceArray_map s _
  exact isProbabilityMeasure_uniformShapeAverage _

/-- The half-scaled joint array is also a probability law. -/
theorem isProbabilityMeasure_exponentialHalfDistanceArrayLaw {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (exponentialHalfDistanceArrayLaw n) := by
  let _ : IsProbabilityMeasure (exponentialDistanceArrayLaw n) :=
    isProbabilityMeasure_exponentialDistanceArrayLaw hn
  constructor
  rw [exponentialHalfDistanceArrayLaw,
    Measure.map_apply (measurable_scaleDistanceArray (1 / 2)) MeasurableSet.univ]
  simp

/-- **Conditional source assembly of Theorem I.5.24 (chi-squared formulation).**

`crtLaw` is an externally supplied joint distance-array law for the reduced
CRT with `χ²(2*n-1)` mass. `hCRT` is Aldous's reduced-tree disintegration,
after the established mass-bias normalization: uniform non-plane shape,
conditional total length, and independent uniform edge proportions. It does
not compare that law with the exponential-edge model. `hGammaDirichlet` is the
separate classical identity for each fixed shape.

Production's `massBiasedLengthMeasure_eq_crtTotalLengthMeasure_of_pos` supplies
the scalar inverse-Gaussian mixture step exactly with bias exponent `n-1` and
final Gamma shape `2*n-1`. The new conclusion is equality of the *entire*
`Option (Fin n)`-indexed distance arrays. -/
theorem theorem_I_5_24_conditional {n : ℕ} (hn : 0 < n)
    (crtLaw : Measure (Option (Fin n) → Option (Fin n) → ℝ))
    (proportions : ∀ s : SourceShape n, Measure (TreeEdge s → ℝ))
    (hCRT : crtLaw = subdividedDistanceArrayLaw
      (massBiasedLengthMeasure (n - 1)) proportions)
    (hGammaDirichlet : ∀ s : SourceShape n,
      scaledSubdivisionMeasure s (crtTotalLengthMeasure n) (proportions s) =
        Measure.pi (fun _ : TreeEdge s => expMeasure 1)) :
    crtLaw = exponentialDistanceArrayLaw n := by
  rw [hCRT]
  unfold subdividedDistanceArrayLaw exponentialDistanceArrayLaw
  rw [massBiasedLengthMeasure_eq_crtTotalLengthMeasure_of_pos hn]
  apply congrArg uniformShapeAverage
  funext s
  rw [hGammaDirichlet s]

/-- The same assembly followed by the exact one-half rescaling of every entry
of the joint distance array. -/
theorem theorem_I_5_24_half_conditional {n : ℕ} (hn : 0 < n)
    (crtLaw : Measure (Option (Fin n) → Option (Fin n) → ℝ))
    (proportions : ∀ s : SourceShape n, Measure (TreeEdge s → ℝ))
    (hCRT : crtLaw = subdividedDistanceArrayLaw
      (massBiasedLengthMeasure (n - 1)) proportions)
    (hGammaDirichlet : ∀ s : SourceShape n,
      scaledSubdivisionMeasure s (crtTotalLengthMeasure n) (proportions s) =
        Measure.pi (fun _ : TreeEdge s => expMeasure 1)) :
    crtLaw.map (scaleDistanceArray (1 / 2)) = exponentialHalfDistanceArrayLaw n := by
  unfold exponentialHalfDistanceArrayLaw
  exact congrArg (Measure.map (scaleDistanceArray (1 / 2)))
    (theorem_I_5_24_conditional hn crtLaw proportions hCRT hGammaDirichlet)

end PercLib.CriticalLRP.CRTLength
