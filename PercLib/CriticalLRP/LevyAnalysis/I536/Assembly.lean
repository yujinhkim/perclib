/-
Assembly layer for Lemmas I.5.36 and I.5.37 of Hutchcroft, *Critical long-range percolation I*
(arXiv:2508.18807v1, PDF pp. 97--99), on top of the tree-diagram limit `Core.lean`.

Contents:
* `i536_double_limit`: the shape of Lemma I.5.36 as an iterated limit.  The internal `R → ∞`
  limit at fixed `s` is the source's Theorem I.5.21 asymptotics and is kept as a labelled input;
  the `s → ∞` limit is `tendsto_diagram_integral`.
* `exists_continuousOn_div_of_support_away`: the sharp-level mechanism of the `n = 0` case of
  I.5.37 (also used for the weights `g(µ_R(ℝ^d))` in I.5.33): a bounded continuous `f` on
  `[0,∞)` whose support avoids a neighbourhood of `0` gives a bounded continuous `x ↦ f x / x`.
-/
module
public import PercLib.CriticalLRP.LevyAnalysis.I536.Core

@[expose] public section

namespace UltraM6

open MeasureTheory Filter
open scoped Topology

set_option linter.style.longLine false

/-! ## The iterated-limit shape of Lemma I.5.36 -/

section DoubleLimit

variable {d k : ℕ}

/-- The diagram functional of the kernel `K` against the test functional `Φ`. -/
noncomputable def diagFun (K : Ec d → ℝ) (Φ : (Fin k → Ec d) → ℝ) : ℝ :=
  ∫ y : Fin k → Ec d, (∏ i, K (y i)) * Φ y

/-- **Lemma I.5.36 as an iterated limit.**  If, for each fixed scale `s`, the normalized cluster
moment `M s R` has the internal `R → ∞` limit given by the tree-diagram functional of the kernel
`K s` (the source's Theorem I.5.21 asymptotics together with the regular variation of
`σ⁻¹`, `E|K|` and `Ê|K|`), and if `K s → G` in `L¹` on the boxes of the test functional (Lemma
I.5.35), then the double limit exists in the sense that (i) every internal limit is well defined
for fixed `s` and (ii) these limits converge, as `s → ∞`, to the diagram functional of `G`. -/
theorem i536_double_limit {l : Filter ℝ}
    (M : ℝ → ℝ → ℝ) (K : ℝ → Ec d → ℝ) (G : Ec d → ℝ) (Φ : (Fin k → Ec d) → ℝ)
    (M₀ : ℝ) (B : Fin k → Set (Ec d))
    (hinner : ∀ s : ℝ, Tendsto (fun R => M s R) atTop (𝓝 (diagFun (K s) Φ)))
    (hM : 0 ≤ M₀) (hΦbdd : ∀ y, |Φ y| ≤ M₀) (hΦsupp : ∀ y, Φ y ≠ 0 → ∀ i, y i ∈ B i)
    (hΦmeas : AEStronglyMeasurable Φ volume)
    (hB : ∀ i, MeasurableSet (B i))
    (hKmeas : ∀ t, Measurable (K t)) (hGmeas : Measurable G)
    (hKint : ∀ t i, IntegrableOn (K t) (B i)) (hGint : ∀ i, IntegrableOn G (B i))
    (hconv : ∀ i, Tendsto (fun t => ∫ x in B i, |K t x - G x|) l (𝓝 0)) :
    (∀ s : ℝ, ∃ D : ℝ, Tendsto (fun R => M s R) atTop (𝓝 D))
      ∧ Tendsto (fun s => diagFun (K s) Φ) l (𝓝 (diagFun G Φ)) :=
  ⟨fun s => ⟨diagFun (K s) Φ, hinner s⟩,
    tendsto_diagram_integral K G Φ M₀ B hM hΦbdd hΦsupp hΦmeas hB hKmeas hGmeas hKint hGint
      hconv⟩

end DoubleLimit

/-! ## The sharp-level mechanism of Lemma I.5.37 -/

/-- A bounded continuous function on `[0,∞)` that vanishes on a right-neighbourhood of `0` gives a
bounded continuous `x ↦ f x / x` on `[0,∞)`.  This is the step used in the `n = 0` case of Lemma
I.5.37 (and for the weights `g(µ_R(ℝ^d))` in Lemma I.5.33), where `f` is bounded, continuous and
has support not containing `0`. -/
theorem exists_continuousOn_div_of_support_away (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Ici 0))
    (hε : ∃ ε > 0, ∀ x ∈ Set.Icc 0 ε, f x = 0)
    (hbdd : ∃ C, ∀ x ∈ Set.Ici 0, |f x| ≤ C) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Set.Ici 0)
      ∧ (∀ x ∈ Set.Ici 0, x ≠ 0 → g x = f x / x)
      ∧ ∃ C', ∀ x ∈ Set.Ici 0, |g x| ≤ C' := by
  obtain ⟨ε, hε0, hεf⟩ := hε
  obtain ⟨C, hC⟩ := hbdd
  have hCnn : 0 ≤ C := le_trans (abs_nonneg (f 0)) (hC 0 (Set.mem_Ici.mpr le_rfl))
  have hCle : 0 ≤ C / ε := div_nonneg hCnn hε0.le
  refine ⟨fun x => x⁻¹ * f x, ?_, ?_, C / ε, ?_⟩
  · -- continuity on `[0,∞)`
    intro x hx
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with hx0 | hx0
    · -- at `0`, the function vanishes on `[0,ε)`
      subst hx0
      have hnhds : Set.Iio ε ∈ 𝓝[Set.Ici (0:ℝ)] 0 :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε0)
      refine ContinuousWithinAt.congr_of_eventuallyEq
        (continuousWithinAt_const (b := (0:ℝ))) ?_ ?_
      · filter_upwards [hnhds, self_mem_nhdsWithin] with y hy hyI
        have hy0 : 0 ≤ y := Set.mem_Ici.mp hyI
        have hfy : f y = 0 := hεf y ⟨hy0, le_of_lt hy⟩
        simp [hfy]
      · simp [hεf 0 ⟨le_rfl, hε0.le⟩]
    · -- off `0`, a product of continuous functions
      have hcont : ContinuousAt (fun y => y⁻¹ * f y) x := by
        refine ContinuousAt.mul ?_ (hf.continuousAt (Ici_mem_nhds hx0))
        exact continuousAt_inv₀ (ne_of_gt hx0)
      exact hcont.continuousWithinAt
  · intro x _ _
    rw [div_eq_inv_mul]
  · -- boundedness
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      simpa using hCle
    · have hxpos : 0 < x := lt_of_le_of_ne (Set.mem_Ici.mp hx) (Ne.symm hx0)
      have habs : |x⁻¹ * f x| = |f x| / x := by
        rw [abs_mul, abs_inv, abs_of_pos hxpos, inv_mul_eq_div]
      rw [habs]
      by_cases hεx : ε ≤ x
      · have h2 : C / x ≤ C / ε := by gcongr
        exact le_trans (by gcongr; exact hC x hx) h2
      · have hxε : x < ε := not_le.mp hεx
        have h0 : f x = 0 := hεf x ⟨le_of_lt hxpos, le_of_lt hxε⟩
        rw [h0, abs_zero, zero_div]
        exact hCle

end UltraM6
