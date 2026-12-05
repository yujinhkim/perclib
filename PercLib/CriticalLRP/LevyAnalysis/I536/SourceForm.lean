/-
The source form of the tree-diagram limit (Lemma I.5.36, `s → ∞` limit).

`Chart.lean` proves the chart substitution `∫ x, F (chart x) = ∫ y, F y`; here the chart is
identified as a linear equivalence of `ℝ^d`-valued edge variables, which gives a measurable
inverse.  The vertex test functions `φ i` are then transported to edge coordinates
(`Φ y = ∏ i, φ i (chart⁻¹ y i)`), and the diagram limit of `Core.lean` is transferred back to the
source's literal spatial form

  `∫ x, ∏ i, κ(x_{par i} - x_i) ∏ i, φ i (x i) dx`

for compactly supported continuous `φ i` (no nonnegativity assumed).
-/
module
public import PercLib.CriticalLRP.LevyAnalysis.I536.Core
public import PercLib.CriticalLRP.LevyAnalysis.I536.Chart

@[expose] public section

namespace UltraM6

open MeasureTheory Filter
open scoped Topology

set_option linter.style.longLine false

namespace TreeShape

variable {k d : ℕ} (T : TreeShape k)

theorem xv_add (x y : Fin k → Ec d) : xv (x + y) = xv x + xv y := by
  funext v
  rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨j, rfl⟩
  · simp [xv]
  · simp [xv]

theorem xv_smul (c : ℝ) (x : Fin k → Ec d) : xv (c • x) = c • xv x := by
  funext v
  rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨j, rfl⟩
  · simp [xv]
  · simp [xv]

theorem chart_add (x y : Fin k → Ec d) : T.chart (x + y) = T.chart x + T.chart y := by
  funext i
  simp only [chart, edgeVar, xv_add, Pi.add_apply]
  abel

theorem chart_smul (c : ℝ) (x : Fin k → Ec d) : T.chart (c • x) = c • T.chart x := by
  funext i
  simp only [chart, edgeVar, xv_smul, Pi.smul_apply]
  exact (smul_sub c (xv x (T.par i)) (xv x i.succ)).symm

/-- The chart as a linear map. -/
noncomputable def chartLM : (Fin k → Ec d) →ₗ[ℝ] (Fin k → Ec d) where
  toFun := T.chart
  map_add' := T.chart_add
  map_smul' := T.chart_smul

/-- The chart is injective: the parent indices strictly decrease, so the value at a vertex is
recovered from the edge variables by following the parent chain. -/
theorem chart_injective : Function.Injective (T.chart (d := d)) := by
  intro x y hxy
  funext i
  have key : ∀ n, ∀ i : Fin k, i.1 = n → x i = y i := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i hi
      have h := congrFun hxy i
      have hle_par := T.le_par i
      have hpar : xv x (T.par i) = xv y (T.par i) := by
        rcases Fin.eq_zero_or_eq_succ (T.par i) with h0 | ⟨j, hj⟩
        · rw [h0, xv_zero, xv_zero]
        · rw [hj] at hle_par ⊢
          change x j = y j
          refine ih j.1 ?_ j rfl
          simp only [Fin.val_succ] at hle_par
          omega
      simp only [chart, edgeVar, xv_succ] at h
      rw [hpar] at h
      calc x i = xv y (T.par i) - (xv y (T.par i) - x i) := by abel
        _ = xv y (T.par i) - (xv y (T.par i) - y i) := by rw [h]
        _ = y i := by abel
  exact key i.1 i rfl

/-- The chart is a linear equivalence. -/
noncomputable def chartEquiv : (Fin k → Ec d) ≃ₗ[ℝ] (Fin k → Ec d) :=
  LinearEquiv.ofBijective T.chartLM
    ⟨T.chart_injective, (LinearMap.injective_iff_surjective.mp T.chart_injective)⟩

theorem chartEquiv_apply (x : Fin k → Ec d) : T.chartEquiv x = T.chart x := rfl

theorem chartEquiv_symm_chart (x : Fin k → Ec d) : T.chartEquiv.symm (T.chart x) = x :=
  LinearEquiv.symm_apply_apply T.chartEquiv x

theorem chart_chartEquiv_symm (y : Fin k → Ec d) : T.chart (T.chartEquiv.symm y) = y :=
  LinearEquiv.apply_symm_apply T.chartEquiv y

/-- The inverse chart is measurable (it is linear on a finite-dimensional space). -/
theorem measurable_chartEquiv_symm : Measurable (T.chartEquiv (d := d)).symm :=
  Continuous.measurable (LinearMap.continuous_of_finiteDimensional
    ((T.chartEquiv (d := d)).symm : (Fin k → Ec d) →ₗ[ℝ] (Fin k → Ec d)))

end TreeShape

/-! ## The support box of the edge variables -/

/-- The compact set containing every edge difference of the vertex test functions: differences of
points of `⋃ i, tsupport (φ i)`, and `0 - x` for the pinned root. -/
noncomputable def Bsupp {k d : ℕ} (φ : Fin k → Ec d → ℝ) : Set (Ec d) :=
  (fun p : Ec d × Ec d => p.1 - p.2) ''
    ((insert 0 (⋃ i, tsupport (φ i))) ×ˢ (⋃ i, tsupport (φ i)))

theorem isCompact_tsupport_union {k d : ℕ} (φ : Fin k → Ec d → ℝ)
    (hφ : ∀ i, HasCompactSupport (φ i)) :
    IsCompact (⋃ i, tsupport (φ i)) := by
  refine isCompact_iUnion (fun i => ?_)
  exact (hφ i).isCompact

theorem measurableSet_Bsupp {k d : ℕ} (φ : Fin k → Ec d → ℝ)
    (hφ : ∀ i, HasCompactSupport (φ i)) : MeasurableSet (Bsupp φ) :=
  ((isCompact_tsupport_union φ hφ).insert 0).prod (isCompact_tsupport_union φ hφ) |>.image
    (by fun_prop : Continuous fun p : Ec d × Ec d => p.1 - p.2) |>.measurableSet


/-! ## The source form of the diagram limit -/

section SourceForm

variable {d k : ℕ} (T : TreeShape k)

/-- A common bound for a finite family of continuous functions with compact support. -/
theorem exists_bound_of_hasCompactSupport {k d : ℕ} (φ : Fin k → Ec d → ℝ)
    (hφc : ∀ i, Continuous (φ i)) (hφcs : ∀ i, HasCompactSupport (φ i)) :
    ∃ M, 0 ≤ M ∧ ∀ i x, |φ i x| ≤ M := by
  classical
  choose C hC using fun i =>
    (hφcs i).isCompact.exists_bound_of_continuousOn ((hφc i).continuousOn)
  refine ⟨∑ i, max 0 (C i), Finset.sum_nonneg (fun i _ => le_max_left _ _), fun i x => ?_⟩
  by_cases hx : x ∈ tsupport (φ i)
  · have h1 : |φ i x| ≤ max 0 (C i) := by
      rw [← Real.norm_eq_abs]
      exact (hC i x hx).trans (le_max_right _ _)
    exact h1.trans (Finset.single_le_sum (f := fun j => max 0 (C j))
      (fun j _ => le_max_left _ _) (Finset.mem_univ i))
  · have h0 : φ i x = 0 := by
      by_contra h
      exact hx (subset_tsupport (φ i) (by simpa [Function.mem_support] using h))
    rw [h0, abs_zero]
    exact Finset.sum_nonneg (fun j _ => le_max_left _ _)

/-- **The `s → ∞` limit of Lemma I.5.36 in the source's spatial coordinates.**  For every rooted
tree `T` with `k` non-root vertices, every tuple of continuous test functions with compact support
and bounds `|φ i| ≤ M`, and every family of kernels whose local `L¹` difference on the edge box
tends to zero (Lemma I.5.35), the tree-diagram integral in vertex coordinates converges.  Both
signs are allowed for the test functions. -/
theorem tendsto_diagram_source_form {l : Filter ℝ}
    (K : ℝ → Ec d → ℝ) (G : Ec d → ℝ) (φ : Fin k → Ec d → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hφbdd : ∀ i x, |φ i x| ≤ M)
    (hφmeas : ∀ i, Measurable (φ i)) (hφcs : ∀ i, HasCompactSupport (φ i))
    (hKmeas : ∀ t, Measurable (K t)) (hGmeas : Measurable G)
    (hKint : ∀ t, IntegrableOn (K t) (Bsupp φ))
    (hGint : IntegrableOn G (Bsupp φ))
    (hconv : Tendsto (fun t => ∫ x in Bsupp φ, |K t x - G x|) l (𝓝 0)) :
    Tendsto (fun t => ∫ x : Fin k → Ec d, (∏ i, K t (T.chart x i)) * ∏ i, φ i (x i)) l
      (𝓝 (∫ x : Fin k → Ec d, (∏ i, G (T.chart x i)) * ∏ i, φ i (x i))) := by
  classical
  set B := Bsupp φ with hBdef
  have hBmeas : MeasurableSet B := measurableSet_Bsupp φ hφcs
  -- the test functional transported to edge coordinates
  set Φ : (Fin k → Ec d) → ℝ := fun y => ∏ i, φ i (T.chartEquiv.symm y i) with hΦdef
  have hΦchart : ∀ x : Fin k → Ec d, Φ (T.chart x) = ∏ i, φ i (x i) := by
    intro x
    simp only [hΦdef, T.chartEquiv_symm_chart]
  have hΦmeas : Measurable Φ := by
    refine Finset.measurable_prod _ (fun i _ => ?_)
    have hcomp : Measurable fun y : Fin k → Ec d => T.chartEquiv.symm y i :=
      Measurable.comp (measurable_pi_apply i) T.measurable_chartEquiv_symm
    exact (hφmeas i).comp hcomp
  have hΦbdd : ∀ y, |Φ y| ≤ M ^ k := by
    intro y
    rw [hΦdef]
    calc |∏ i, φ i (T.chartEquiv.symm y i)|
        = ∏ i, |φ i (T.chartEquiv.symm y i)| := Finset.abs_prod _ _
      _ ≤ ∏ _i : Fin k, M :=
          prod_le_prod_of_nonneg _ (fun i _ => abs_nonneg _) (fun i _ => hφbdd i _)
      _ = M ^ k := by simp [Finset.prod_const]
  have hΦsupp : ∀ y, Φ y ≠ 0 → ∀ i, y i ∈ Bsupp φ := by
    intro y hy i
    have hx : ∀ j : Fin k, T.chartEquiv.symm y j ∈ ⋃ i, tsupport (φ i) := by
      intro j
      have h1 : φ j (T.chartEquiv.symm y j) ≠ 0 := by
        intro h0
        exact hy (by rw [hΦdef]; exact Finset.prod_eq_zero (Finset.mem_univ j) h0)
      exact Set.mem_iUnion.mpr
        ⟨j, subset_tsupport (φ j) (by simpa [Function.mem_support] using h1)⟩
    have hyy : y = T.chart (T.chartEquiv.symm y) := (T.chart_chartEquiv_symm y).symm
    rw [hyy]
    rcases Fin.eq_zero_or_eq_succ (T.par i) with h0 | ⟨j, hj⟩
    · refine ⟨(0, T.chartEquiv.symm y i), ⟨?_, hx i⟩, ?_⟩
      · exact Set.mem_insert_iff.mpr (Or.inl rfl)
      · simp only [TreeShape.chart, TreeShape.edgeVar, h0, TreeShape.xv_zero,
          TreeShape.xv_succ]
    · refine ⟨(T.chartEquiv.symm y j, T.chartEquiv.symm y i), ⟨?_, hx i⟩, ?_⟩
      · exact Set.mem_insert_iff.mpr (Or.inr (hx j))
      · simp only [TreeShape.chart, TreeShape.edgeVar, hj, TreeShape.xv_succ]
  -- integrability of the diagram integrand in edge coordinates
  have hFint : ∀ (L : Ec d → ℝ), Measurable L → IntegrableOn L B →
      Integrable (fun y : Fin k → Ec d => (∏ i, L (y i)) * Φ y) volume := by
    intro L hL hLint
    have hg : Integrable (Set.indicator B fun x => |L x|) volume :=
      (integrable_indicator_iff hBmeas).mpr hLint.abs
    have hprod : Integrable (fun y : Fin k → Ec d =>
        ∏ i, Set.indicator B (fun x => |L x|) (y i)) volume :=
      Integrable.fintype_prod (fun _ => hg)
    refine Integrable.mono' (hprod.const_mul (M ^ k)) ?_ ?_
    · exact ((Finset.measurable_prod _ (fun i _ => hL.comp (measurable_pi_apply i))).mul
        hΦmeas).aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hb : ∀ i, y i ∈ B
      · have h1 : |∏ i, L (y i)| ≤ ∏ i, Set.indicator B (fun x => |L x|) (y i) := by
          rw [Finset.abs_prod]
          refine prod_le_prod_of_nonneg _ (fun i _ => abs_nonneg _) (fun i _ => ?_)
          rw [Set.indicator_of_mem (hb i)]
        calc |∏ i, L (y i)| * |Φ y| ≤ (∏ i, Set.indicator B (fun x => |L x|) (y i)) * M ^ k :=
              mul_le_mul h1 (hΦbdd y) (abs_nonneg _) (Finset.prod_nonneg (fun i _ => by
                rw [Set.indicator_apply]; split_ifs <;> positivity))
          _ = M ^ k * ∏ i, Set.indicator B (fun x => |L x|) (y i) := by ring
      · have hΦ0 : Φ y = 0 := by
          by_contra hc
          exact hb (hΦsupp y hc)
        rw [hΦ0, abs_zero, mul_zero]
        exact mul_nonneg (by positivity)
          (Finset.prod_nonneg (fun i _ => by
            rw [Set.indicator_apply]; split_ifs <;> positivity))
  -- transfer between the vertex and edge coordinates
  have htransfer : ∀ (L : Ec d → ℝ), Measurable L → IntegrableOn L B →
      ∫ x : Fin k → Ec d, (∏ i, L (T.chart x i)) * ∏ i, φ i (x i)
        = ∫ y : Fin k → Ec d, (∏ i, L (y i)) * Φ y := by
    intro L hL hLint
    have h1 := integral_chart_eq T (fun y : Fin k → Ec d => (∏ i, L (y i)) * Φ y)
      (hFint L hL hLint)
    rw [← h1]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun x => by
      dsimp only
      rw [hΦchart]))
  -- the edge-coordinate limit
  have hylim : Tendsto (fun t => ∫ y : Fin k → Ec d, (∏ i, K t (y i)) * Φ y) l
      (𝓝 (∫ y : Fin k → Ec d, (∏ i, G (y i)) * Φ y)) :=
    tendsto_diagram_integral K G Φ (M ^ k) (fun _ => B) (by positivity) hΦbdd hΦsupp
      hΦmeas.aestronglyMeasurable
      (fun _ => hBmeas) hKmeas hGmeas (fun t _ => hKint t) (fun _ => hGint)
      (fun _ => hconv)
  have hfun : (fun t => ∫ x : Fin k → Ec d, (∏ i, K t (T.chart x i)) * ∏ i, φ i (x i))
      = fun t => ∫ y : Fin k → Ec d, (∏ i, K t (y i)) * Φ y :=
    funext (fun t => htransfer (K t) (hKmeas t) (hKint t))
  rw [hfun, htransfer G hGmeas hGint]
  exact hylim

/-- **The finite tree sum.**  The source's Lemma I.5.36 sums the diagram over the finite family
`𝒯_n` of tree shapes with fixed multiplicities; a finite sum of the per-tree limits converges.
This covers the `Σ_{T ∈ 𝒯_n}` in the source without any further summability input (for fixed `n`
the family of tree shapes is finite). -/
theorem tendsto_diagram_finset_source_form {l : Filter ℝ} {ι : Type*} [Fintype ι]
    (Tt : ι → TreeShape k) (c : ι → ℝ)
    (K : ℝ → Ec d → ℝ) (G : Ec d → ℝ) (φ : Fin k → Ec d → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hφbdd : ∀ i x, |φ i x| ≤ M)
    (hφmeas : ∀ i, Measurable (φ i)) (hφcs : ∀ i, HasCompactSupport (φ i))
    (hKmeas : ∀ t, Measurable (K t)) (hGmeas : Measurable G)
    (hKint : ∀ t, IntegrableOn (K t) (Bsupp φ))
    (hGint : IntegrableOn G (Bsupp φ))
    (hconv : Tendsto (fun t => ∫ x in Bsupp φ, |K t x - G x|) l (𝓝 0)) :
    Tendsto (fun t => ∑ i, c i * ∫ x : Fin k → Ec d,
        (∏ j, K t ((Tt i).chart x j)) * ∏ j, φ j (x j)) l
      (𝓝 (∑ i, c i * ∫ x : Fin k → Ec d,
        (∏ j, G ((Tt i).chart x j)) * ∏ j, φ j (x j))) := by
  refine tendsto_finsetSum (Finset.univ : Finset ι) (fun i _ => ?_)
  exact (tendsto_diagram_source_form (Tt i) K G φ M hM hφbdd hφmeas hφcs hKmeas hGmeas hKint
    hGint hconv).const_mul (c i)

/-- **The source form with the literal test-function hypotheses.**  Compactly supported
continuous test functions (no common bound supplied, no nonnegativity), and the local `L¹` limit of
Lemma I.5.35. -/
theorem tendsto_diagram_source_form' {l : Filter ℝ} (T : TreeShape k)
    (K : ℝ → Ec d → ℝ) (G : Ec d → ℝ) (φ : Fin k → Ec d → ℝ)
    (hφc : ∀ i, Continuous (φ i)) (hφcs : ∀ i, HasCompactSupport (φ i))
    (hKmeas : ∀ t, Measurable (K t)) (hGmeas : Measurable G)
    (hKint : ∀ t, IntegrableOn (K t) (Bsupp φ))
    (hGint : IntegrableOn G (Bsupp φ))
    (hconv : Tendsto (fun t => ∫ x in Bsupp φ, |K t x - G x|) l (𝓝 0)) :
    Tendsto (fun t => ∫ x : Fin k → Ec d, (∏ i, K t (T.chart x i)) * ∏ i, φ i (x i)) l
      (𝓝 (∫ x : Fin k → Ec d, (∏ i, G (T.chart x i)) * ∏ i, φ i (x i))) := by
  obtain ⟨M, hM, hφbdd⟩ := exists_bound_of_hasCompactSupport φ hφc hφcs
  exact tendsto_diagram_source_form T K G φ M hM hφbdd (fun i => (hφc i).measurable) hφcs
    hKmeas hGmeas hKint hGint hconv

/-- The same with the literal test-function hypotheses, summed over a finite family of trees. -/
theorem tendsto_diagram_finset_source_form' {l : Filter ℝ} {ι : Type*} [Fintype ι]
    (Tt : ι → TreeShape k) (c : ι → ℝ)
    (K : ℝ → Ec d → ℝ) (G : Ec d → ℝ) (φ : Fin k → Ec d → ℝ)
    (hφc : ∀ i, Continuous (φ i)) (hφcs : ∀ i, HasCompactSupport (φ i))
    (hKmeas : ∀ t, Measurable (K t)) (hGmeas : Measurable G)
    (hKint : ∀ t, IntegrableOn (K t) (Bsupp φ))
    (hGint : IntegrableOn G (Bsupp φ))
    (hconv : Tendsto (fun t => ∫ x in Bsupp φ, |K t x - G x|) l (𝓝 0)) :
    Tendsto (fun t => ∑ i, c i * ∫ x : Fin k → Ec d,
        (∏ j, K t ((Tt i).chart x j)) * ∏ j, φ j (x j)) l
      (𝓝 (∑ i, c i * ∫ x : Fin k → Ec d,
        (∏ j, G ((Tt i).chart x j)) * ∏ j, φ j (x j))) := by
  obtain ⟨M, hM, hφbdd⟩ := exists_bound_of_hasCompactSupport φ hφc hφcs
  exact tendsto_diagram_finset_source_form Tt c K G φ M hM hφbdd (fun i => (hφc i).measurable)
    hφcs hKmeas hGmeas hKint hGint hconv


end SourceForm

end UltraM6
