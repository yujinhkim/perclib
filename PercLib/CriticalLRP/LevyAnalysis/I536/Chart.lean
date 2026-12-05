/-
Tree diagrams in the source's vertex coordinates.

Lemma I.5.36's diagram for a tree `T` is the integral over `x : ℝ^{d·(2n-1)}` of
`∏_{i ~ j} κ(x_i - x_j) ∏_i φ_i(x_i)`, with the root pinned at `0`.  `Core.lean` proves the
limit theorem in the tree's own edge-difference coordinates
`y_i = x_{par i} - x_i`.  This file proves that the change of variables `x ↦ y` is measure
preserving (the chart is a rooted triangular substitution with Jacobian one), so the two forms of
the diagram integral coincide; this is the step that makes the `s → ∞` limit of I.5.36 literally
about the source's diagram integrals.

The proof is by induction on the number of vertices: the last vertex is always a leaf in the
parent-index convention `(par i).1 ≤ i.1`, so peeling it is a single one-dimensional substitution
`t ↦ c - t`, which preserves Lebesgue measure on `ℝ^d`.
-/
module
public import PercLib.CriticalLRP.LevyAnalysis.I536.Defs

@[expose] public section

namespace UltraM6

open MeasureTheory Filter
open scoped Topology

set_option linter.style.longLine false

/-- A rooted increasing tree shape with `k` non-root vertices: `par i` is the parent of vertex
`i.succ`, the root is vertex `0`, and every parent has strictly smaller index. -/
structure TreeShape (k : ℕ) where
  par : Fin k → Fin (k + 1)
  le_par : ∀ i, (par i).1 ≤ i.1

namespace TreeShape

variable {k d : ℕ}

/-- The vertex values determined by the non-root assignment `x`, with `x₀ = 0`. -/
def xv (x : Fin k → Ec d) : Fin (k + 1) → Ec d := Fin.cases 0 x

@[simp] theorem xv_zero (x : Fin k → Ec d) : xv x 0 = 0 := rfl

@[simp] theorem xv_succ (x : Fin k → Ec d) (j : Fin k) : xv x j.succ = x j := rfl

/-- The edge difference attached to the edge from `par i` to `i.succ`. -/
noncomputable def edgeVar (T : TreeShape k) (x : Fin k → Ec d) (i : Fin k) : Ec d :=
  xv x (T.par i) - xv x i.succ

/-- The triangular chart `x ↦ (x_{par i} - x_i)`. -/
noncomputable def chart (T : TreeShape k) (x : Fin k → Ec d) : Fin k → Ec d :=
  fun i => T.edgeVar x i

/-- Restriction to the first `k` vertices, dropping the last vertex (always a leaf). -/
def restrict (T : TreeShape (k + 1)) : TreeShape k where
  par i := ⟨(T.par (Fin.castSucc i)).1, by
    have h1 := T.le_par (Fin.castSucc i)
    have h2 : i.1 < k := i.isLt
    omega⟩
  le_par i := T.le_par (Fin.castSucc i)

/-- The parent of the last vertex, as a vertex of the restricted tree. -/
def lastParent (T : TreeShape (k + 1)) : Fin (k + 1) :=
  ⟨(T.par (Fin.last k)).1, by
    have h1 := T.le_par (Fin.last k)
    omega⟩

/-- The value of the parent of the last vertex, read off from the restricted assignment. -/
noncomputable def lastVal (T : TreeShape (k + 1)) (x' : Fin k → Ec d) : Ec d :=
  xv x' T.lastParent

/-- The parent of the last vertex reads through `castSucc`. -/
theorem par_last_eq_castSucc (T : TreeShape (k + 1)) :
    T.par (Fin.last k) = Fin.castSucc T.lastParent := Fin.ext rfl

/-- Vertex values of an extended assignment at a non-last vertex only see the restricted
assignment. -/
theorem xv_snoc_castSucc (x' : Fin k → Ec d) (t : Ec d) (w : Fin (k + 1)) :
    xv (Fin.snoc x' t) (Fin.castSucc w) = xv x' w := by
  rcases Fin.eq_zero_or_eq_succ w with rfl | ⟨u, rfl⟩
  · rw [Fin.castSucc_zero]
    exact xv_zero x'
  · rw [← Fin.succ_castSucc u]
    rw [xv_succ, Fin.snoc_castSucc, xv_succ]

/-- The vertex value at the last vertex of an extended assignment is `t`. -/
theorem xv_snoc_succ_last (x' : Fin k → Ec d) (t : Ec d) :
    xv (Fin.snoc x' t) ((Fin.last k).succ) = t := by
  change Fin.cases 0 (Fin.snoc x' t) ((Fin.last k).succ) = t
  rw [Fin.cases_succ]
  exact @Fin.snoc_last k (fun _ => Ec d) t x'

/-- The same, indexed by the last vertex of the extended vertex set. -/
theorem xv_snoc_last (x' : Fin k → Ec d) (t : Ec d) :
    xv (Fin.snoc x' t) (Fin.last (k + 1)) = t := by
  rw [← Fin.succ_last k]
  exact xv_snoc_succ_last x' t

/-- On the first `k` vertices, the chart of the extended tree is the chart of the restricted
tree. -/
theorem chart_snoc_castSucc (T : TreeShape (k + 1)) (x' : Fin k → Ec d) (t : Ec d) (j : Fin k) :
    T.chart (Fin.snoc x' t) (Fin.castSucc j) = T.restrict.chart x' j := by
  have hpar : T.par (Fin.castSucc j) = Fin.castSucc (T.restrict.par j) := Fin.ext rfl
  have hsucc : (Fin.castSucc j).succ = Fin.castSucc j.succ := Fin.succ_castSucc j
  simp only [chart, edgeVar, hpar, hsucc, xv_snoc_castSucc]

/-- On the last vertex, the chart value is `lastVal x' - t`. -/
theorem chart_snoc_last (T : TreeShape (k + 1)) (x' : Fin k → Ec d) (t : Ec d) :
    T.chart (Fin.snoc x' t) (Fin.last k) = T.lastVal x' - t := by
  have hpar : T.par (Fin.last k) = Fin.castSucc T.lastParent := T.par_last_eq_castSucc
  simp only [chart, edgeVar, hpar, xv_snoc_castSucc, lastVal]
  rw [Fin.succ_last, xv_snoc_last]

/-- The full chart of an extended assignment. -/
theorem chart_snoc (T : TreeShape (k + 1)) (x' : Fin k → Ec d) (t : Ec d) :
    T.chart (Fin.snoc x' t) = Fin.snoc (T.restrict.chart x') (T.lastVal x' - t) := by
  funext i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · rw [chart_snoc_castSucc, Fin.snoc_castSucc]
  · rw [chart_snoc_last, Fin.snoc_last]

/-- Measurability of the chart. -/
theorem measurable_chart (T : TreeShape k) :
    Measurable (T.chart (d := d)) := by
  refine measurable_pi_iff.mpr (fun i => ?_)
  have h1 : Measurable fun x : Fin k → Ec d => xv x (T.par i) := by
    rcases Fin.eq_zero_or_eq_succ (T.par i) with h0 | ⟨j, hj⟩
    · rw [h0]; exact measurable_const
    · rw [hj]; exact measurable_pi_apply j
  have h2 : Measurable fun x : Fin k → Ec d => xv x i.succ := measurable_pi_apply i
  exact h1.sub h2

end TreeShape

/-! ## The measure-preserving decomposition by the last vertex -/

theorem piFinSuccAbove_symm_last {k d : ℕ} (t : Ec d) (x' : Fin k → Ec d) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Ec d) (Fin.last k)).symm (t, x')
      = (Fin.snoc (α := fun _ => Ec d) x' t) := by
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
  change (Fin.last k).insertNth t x' = (Fin.snoc (α := fun _ => Ec d) x' t)
  funext j
  rcases Fin.eq_castSucc_or_eq_last j with ⟨m, rfl⟩ | rfl
  · rw [← Fin.succAbove_last, Fin.insertNth_apply_succAbove, Fin.succAbove_last,
      Fin.snoc_castSucc]
  · rw [Fin.insertNth_apply_same, Fin.snoc_last]

theorem lintegral_snoc {k d : ℕ} (h : (Fin (k + 1) → Ec d) → ENNReal) (hh : Measurable h) :
    ∫⁻ x : Fin (k + 1) → Ec d, h x
      = ∫⁻ x' : Fin k → Ec d, ∫⁻ t : Ec d, h (Fin.snoc x' t) := by
  classical
  have hmpE : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Ec d) (Fin.last k)).symm
      (volume.prod (Measure.pi fun _ : Fin k => (volume : Measure (Ec d))))
      (Measure.pi fun _ : Fin (k + 1) => (volume : Measure (Ec d))) :=
    (measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) => (volume : Measure (Ec d))) (Fin.last k)).symm _
  have hcomp := hmpE.lintegral_comp (f := h) hh
  calc ∫⁻ x : Fin (k + 1) → Ec d, h x
      = ∫⁻ p : Ec d × (Fin k → Ec d),
          h ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Ec d)
            (Fin.last k)).symm p) := hcomp.symm
    _ = ∫⁻ p : Ec d × (Fin k → Ec d), h (Fin.snoc p.2 p.1) := by
          refine lintegral_congr (fun p => ?_)
          rw [piFinSuccAbove_symm_last]
    _ = ∫⁻ t : Ec d, ∫⁻ x' : Fin k → Ec d, h (Fin.snoc x' t) :=
          lintegral_prod _ (by fun_prop)
    _ = ∫⁻ x' : Fin k → Ec d, ∫⁻ t : Ec d, h (Fin.snoc x' t) :=
          lintegral_lintegral_swap (by fun_prop)

/-! ## The unit-Jacobian substitution -/

/-- Substitution `t ↦ c - t` for `ENNReal`-valued integrals, which preserves Lebesgue measure. -/
theorem lintegral_sub_left_const {d : ℕ} (c : Ec d) (g : Ec d → ENNReal) :
    ∫⁻ t : Ec d, g (c - t) = ∫⁻ t : Ec d, g t :=
  lintegral_sub_left_eq_self g c

/-- **The chart substitution.**  The triangular chart `x ↦ (x_{par i} - x_i)` of a rooted tree
preserves Lebesgue measure, hence pushes `ENNReal`-valued integrals forward unchanged. -/
theorem lintegral_chart_eq {d : ℕ} (k : ℕ) :
    ∀ (T : TreeShape k) (Ψ : (Fin k → Ec d) → ENNReal), Measurable Ψ →
      ∫⁻ x : Fin k → Ec d, Ψ (T.chart x) = ∫⁻ y : Fin k → Ec d, Ψ y := by
  induction k with
  | zero =>
    intro T Ψ hΨ
    refine lintegral_congr (fun x => ?_)
    congr 1
    exact Subsingleton.elim _ _
  | succ k ih =>
    intro T Ψ hΨ
    have h1 : ∫⁻ x : Fin (k + 1) → Ec d, Ψ (T.chart x)
        = ∫⁻ x' : Fin k → Ec d, ∫⁻ t : Ec d, Ψ (T.chart (Fin.snoc x' t)) :=
      lintegral_snoc (fun x => Ψ (T.chart x)) (hΨ.comp T.measurable_chart)
    rw [h1]
    have h2 : ∀ (x' : Fin k → Ec d) (t : Ec d),
        T.chart (Fin.snoc x' t) = Fin.snoc (T.restrict.chart x') (T.lastVal x' - t) :=
      fun x' t => T.chart_snoc x' t
    simp only [h2]
    have h3 : ∀ x' : Fin k → Ec d,
        ∫⁻ t : Ec d, Ψ (Fin.snoc (T.restrict.chart x') (T.lastVal x' - t))
          = ∫⁻ s : Ec d, Ψ (Fin.snoc (T.restrict.chart x') s) := by
      intro x'
      exact lintegral_sub_left_const (T.lastVal x')
        (fun s => Ψ (Fin.snoc (T.restrict.chart x') s))
    simp only [h3]
    have h4 : ∫⁻ x' : Fin k → Ec d, ∫⁻ s : Ec d, Ψ (Fin.snoc (T.restrict.chart x') s)
        = ∫⁻ y' : Fin k → Ec d, ∫⁻ s : Ec d, Ψ (Fin.snoc y' s) :=
      ih T.restrict (fun y' => ∫⁻ s : Ec d, Ψ (Fin.snoc y' s))
        (Measurable.lintegral_prod_left (by fun_prop))
    rw [h4]
    exact (lintegral_snoc (fun y : Fin (k + 1) → Ec d => Ψ y) hΨ).symm

/-- The chart pushes Lebesgue measure forward to Lebesgue measure. -/
theorem map_chart_eq {d : ℕ} {k : ℕ} (T : TreeShape k) :
    Measure.map T.chart (volume : Measure (Fin k → Ec d)) = volume := by
  refine Measure.ext (fun s hs => ?_)
  rw [Measure.map_apply T.measurable_chart hs]
  have h := lintegral_chart_eq k T (s.indicator fun _ => (1 : ENNReal))
    (measurable_const.indicator hs)
  have h1 : ∫⁻ x : Fin k → Ec d, s.indicator (fun _ => (1:ENNReal)) (T.chart x)
      = volume (T.chart ⁻¹' s) := by
    rw [show (fun x : Fin k → Ec d => s.indicator (fun _ => (1:ENNReal)) (T.chart x))
        = (T.chart ⁻¹' s).indicator (fun _ => (1:ENNReal)) from by
      funext x
      by_cases h : T.chart x ∈ s <;> simp [Set.mem_preimage, h]]
    rw [lintegral_indicator (hs.preimage T.measurable_chart)]
    simp
  have h2 : ∫⁻ y : Fin k → Ec d, s.indicator (fun _ => (1:ENNReal)) y = volume s := by
    rw [show (fun y : Fin k → Ec d => s.indicator (fun _ => (1:ENNReal)) y)
        = s.indicator (fun _ => (1:ENNReal)) from rfl]
    rw [lintegral_indicator hs]
    simp
  rw [h1, h2] at h
  exact h

/-- **The chart substitution for real integrals.** -/
theorem integral_chart_eq {d : ℕ} {k : ℕ} (T : TreeShape k)
    (F : (Fin k → Ec d) → ℝ) (hF : Integrable F volume) :
    ∫ x : Fin k → Ec d, F (T.chart x) = ∫ y : Fin k → Ec d, F y := by
  have hmap := map_chart_eq (d := d) T
  have hae : AEStronglyMeasurable F (Measure.map T.chart (volume : Measure (Fin k → Ec d))) := by
    rw [hmap]
    exact hF.aestronglyMeasurable
  have h := integral_map (T.measurable_chart.aemeasurable) hae
  rw [hmap] at h
  exact h.symm

end UltraM6
