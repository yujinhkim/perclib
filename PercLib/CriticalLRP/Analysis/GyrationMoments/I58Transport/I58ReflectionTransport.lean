/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

# Lemma I.5.8: the source's second transport step ("exchange the roles of `0` and `y`")

Source: PDF p. 59, proof of Lemma I.5.8, after the six-term expansion of `⟨z-x,u⟩²`:

> "Using the mass-transport principle again to exchange the roles of `0` and `y` we see that
>  some of these terms are equal, allowing us to write more simply that (I.5.3)."

`VolumeMoments/I58Reflect.lean` shows that this is the point reflection `ρ_y : x ↦ y - x`
in the midpoint of `0` and `y` (a per-site symmetry, not a translation), and proves the two
comparisons `(BC)` and `(DF)` in the abstract finite weighted model, from the hypothesis
`PRefl`.  `I58ReflectionLaw.lean` discharges the *model* content of `PRefl` for the genuine
cutoff law (`(M.cutLaw r).map (reflConfig y) = M.cutLaw r` and the cluster exchange
`K_{y-x}(ρ_y ω) = ρ_y '' K_x(ω)`).

This file proves the comparison **(BC)** itself, at the level of the law, in the
unconditional `ℝ≥0∞` form (no finiteness, no moment hypothesis), for an arbitrary
nonnegative spatial weight `Q` that is *even* (`Q (-v) = Q v`; for the second spatial moment
`Q z = ⟨z,u⟩²` this holds), and an arbitrary displacement weight `χ` (the ball `B_r`):

    ∫ Σ_y χ_y 1(y∉K_0) |K_0| Σ_{z∈K_y} Q z
      = ∫ Σ_y χ_y 1(y∉K_0) |K_y| Σ_{x∈K_0} Q (x - y) .

The two sides are the terms `B` and `C` of `I58Collapse.exchangeDefect`; their equality is
exactly the vanishing of the mean of the exchange defect in the `Q`-weighted (nonnegative)
sub-sum, i.e. the `(BC)` half of the collapse to `(I.5.3)`.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58Transport.I58FluxTransport
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58Transport.I58ReflectionLaw

/-!
# The `(BC)` comparison of Lemma I.5.8 at the level of the cutoff law
-/

@[expose] public section

noncomputable section

open MeasureTheory Measure
open scoped ENNReal

namespace PercLib.CriticalLRP.I58FluxTransport

open PercLib.CriticalLRP.Orchestration

variable {d : ℕ}

/-! ## 1. Measurability and change of variables for the point reflection -/

theorem measurable_reflConfig_apply (y : Lat d) {F : Config (Lat d) → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun ω => F (reflConfig y ω) :=
  hF.comp (measurable_reflConfig y)

/-- Change of variables against the point reflection, for an invariant law. -/
theorem lintegral_comp_refl (μ : Measure (Config (Lat d)))
    (hμ : ∀ y : Lat d, μ.map (reflConfig y) = μ)
    (y : Lat d) {F : Config (Lat d) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F ω ∂μ = ∫⁻ ω, F (reflConfig y ω) ∂μ := by
  conv_lhs => rw [← hμ y]
  rw [lintegral_map hF (measurable_reflConfig y)]

/-- The point reflection as an involution of the lattice, for reindexing sums. -/
def reflLat (y : Lat d) : Lat d ≃ Lat d where
  toFun := reflSite y
  invFun := reflSite y
  left_inv x := reflSite_involutive y x
  right_inv x := reflSite_involutive y x

@[simp] theorem reflLat_apply (y x : Lat d) : reflLat y x = reflSite y x := rfl

@[simp] theorem reflSite_sub_self (y z : Lat d) : y - reflSite y z = z := by
  simp only [reflSite_apply]
  abel

@[simp] theorem reflSite_reflSite (y z : Lat d) : reflSite y (reflSite y z) = z := by
  simp only [reflSite_apply]
  abel

/-- The cluster volume is preserved by the reflection (it is the cardinality of the
reflected cluster). -/
theorem clusterVol_reflConfig (y : Lat d) (ω : Config (Lat d)) (x : Lat d) :
    clusterVol (reflConfig y ω) (reflSite y x) = clusterVol ω x := by
  unfold clusterVol
  have h : PercLib.Percolation.Bond.cluster (reflConfig y ω) (reflSite y x)
      = reflSite y '' PercLib.Percolation.Bond.cluster ω x := cluster_reflConfig y ω x
  rw [h, Set.InjOn.encard_image]
  exact fun a _ b _ hab => reflSite_injective y hab

/-- Under the reflection, the disconnection indicator of `y` from `0` is the disconnection
indicator of `0` from `y`. -/
theorem indN_reflConfig (y : Lat d) (ω : Config (Lat d)) :
    indN y 0 (reflConfig y ω) = indN 0 y ω := by
  by_cases h : Connects (reflConfig y ω) y 0
  · have h0 : Connects ω 0 y := by
      have hh : Connects (reflConfig y ω) (reflSite y 0) (reflSite y y) := by
        simpa using h
      exact (connects_reflConfig_iff y ω 0 y).mp hh
    rw [indN_eq_zero_of h, indN_eq_zero_of h0]
  · have h0 : ¬ Connects ω 0 y := by
      intro hh
      have hc : Connects (reflConfig y ω) (reflSite y 0) (reflSite y y) :=
        (connects_reflConfig_iff y ω 0 y).mpr hh
      exact h (by simpa using hc)
    rw [indN_eq_one_of h, indN_eq_one_of h0]

/-- Under the reflection, `Σ_{z ∈ K_y} Q z` becomes `Σ_{x ∈ K_0} Q (y - x)`. -/
theorem tsum_indC_reflConfig (Q : Lat d → ℝ≥0∞) (y : Lat d) (ω : Config (Lat d)) :
    (∑' z, indC y z (reflConfig y ω) * Q z)
      = ∑' x, indC 0 x ω * Q (y - x) := by
  have hterm : ∀ z : Lat d, indC y z (reflConfig y ω) = indC 0 (reflSite y z) ω := by
    intro z
    by_cases h : Connects (reflConfig y ω) y z
    · have h' : Connects ω 0 (reflSite y z) := by
        have hh : Connects (reflConfig y ω) (reflSite y 0) (reflSite y (reflSite y z)) := by
          simpa using h
        exact (connects_reflConfig_iff y ω 0 (reflSite y z)).mp hh
      rw [indC_eq_one_of h, indC_eq_one_of h']
    · have h' : ¬ Connects ω 0 (reflSite y z) := by
        intro hh
        have hc : Connects (reflConfig y ω) (reflSite y 0) (reflSite y (reflSite y z)) :=
          (connects_reflConfig_iff y ω 0 (reflSite y z)).mpr hh
        exact h (by simpa using hc)
      rw [indC_eq_zero_of h, indC_eq_zero_of h']
  have hreindex : (∑' z, indC 0 (reflSite y z) ω * Q z)
      = ∑' x, indC 0 x ω * Q (y - x) := by
    rw [← Equiv.tsum_eq (reflLat y) (fun x : Lat d => indC 0 x ω * Q (y - x))]
    refine tsum_congr fun z => ?_
    rw [reflLat_apply, reflSite_sub_self]
  simp only [hterm]
  exact hreindex

/-! ## 2. The `(BC)` comparison -/

/-- **The `(BC)` comparison of Lemma I.5.8 at the level of the law.**  For a law invariant
under all point reflections, any displacement weight `χ` (the ball `B_r`) and any even
nonnegative spatial weight `Q` (for the second moment, `Q z = ⟨z,u⟩²`),

    E[ Σ_y χ_y 1(y∉K_0) |K_0| Σ_{z∈K_y} Q z ]
      = E[ Σ_y χ_y 1(y∉K_0) |K_y| Σ_{x∈K_0} Q (x - y) ] .

This is the paper's "exchange the roles of `0` and `y`" in its `(BC)` form. -/
theorem lintegral_BC (μ : Measure (Config (Lat d)))
    (hμ : ∀ y : Lat d, μ.map (reflConfig y) = μ)
    (Q : Lat d → ℝ≥0∞) (hQ : ∀ v : Lat d, Q (-v) = Q v)
    (χ : Lat d → ℝ≥0∞) :
    ∫⁻ ω, (∑' y, χ y * (indN y 0 ω * (clusterVol ω 0 * ∑' z, indC y z ω * Q z))) ∂μ
      = ∫⁻ ω, (∑' y, χ y * (indN y 0 ω * (clusterVol ω y * ∑' x, indC 0 x ω * Q (x - y))))
          ∂μ := by
  have hterm : ∀ y : Lat d,
      ∫⁻ ω, χ y * (indN y 0 ω * (clusterVol ω 0 * ∑' z, indC y z ω * Q z)) ∂μ
        = ∫⁻ ω, χ y * (indN y 0 ω * (clusterVol ω y * ∑' x, indC 0 x ω * Q (x - y))) ∂μ := by
    intro y
    rw [lintegral_comp_refl μ hμ y
      (F := fun ω => χ y * (indN y 0 ω * (clusterVol ω 0 * ∑' z, indC y z ω * Q z))) ?_]
    · refine lintegral_congr fun ω => ?_
      have h1 : indN y 0 (reflConfig y ω) = indN 0 y ω := indN_reflConfig y ω
      have h1' : indN 0 y ω = indN y 0 ω := by
        by_cases h : Connects ω 0 y
        · rw [indN_eq_zero_of h, indN_eq_zero_of (connects_symm h)]
        · rw [indN_eq_one_of h, indN_eq_one_of (fun hh => h (connects_symm hh))]
      have h2 : clusterVol (reflConfig y ω) 0 = clusterVol ω y := by
        have := clusterVol_reflConfig y ω y
        simpa using this
      have h3 : (∑' z, indC y z (reflConfig y ω) * Q z)
          = ∑' x, indC 0 x ω * Q (y - x) := tsum_indC_reflConfig Q y ω
      have h4 : (∑' x, indC 0 x ω * Q (y - x)) = ∑' x, indC 0 x ω * Q (x - y) := by
        refine tsum_congr fun x => ?_
        have : y - x = -(x - y) := by abel
        rw [this, hQ]
      simp only [h1, h1', h2, h3, h4]
    · exact (measurable_const.mul ((measurable_indN y 0).mul
        ((measurable_clusterVol 0).mul
          (Measurable.tsum fun z => (measurable_indC y z).mul measurable_const))))
  have hleft : ∫⁻ ω, (∑' y, χ y * (indN y 0 ω * (clusterVol ω 0 * ∑' z, indC y z ω * Q z)))
        ∂μ
      = ∑' y, ∫⁻ ω, χ y * (indN y 0 ω * (clusterVol ω 0 * ∑' z, indC y z ω * Q z)) ∂μ :=
    lintegral_tsum (f := fun y ω =>
      χ y * (indN y 0 ω * (clusterVol ω 0 * ∑' z, indC y z ω * Q z)))
      (hf := fun y => (measurable_const.mul ((measurable_indN y 0).mul
        ((measurable_clusterVol 0).mul
          (Measurable.tsum fun z => (measurable_indC y z).mul measurable_const)))).aemeasurable)
  have hright : ∫⁻ ω, (∑' y, χ y * (indN y 0 ω * (clusterVol ω y * ∑' x, indC 0 x ω * Q (x - y))))
        ∂μ
      = ∑' y, ∫⁻ ω, χ y * (indN y 0 ω * (clusterVol ω y * ∑' x, indC 0 x ω * Q (x - y))) ∂μ :=
    lintegral_tsum (f := fun y ω =>
      χ y * (indN y 0 ω * (clusterVol ω y * ∑' x, indC 0 x ω * Q (x - y))))
      (hf := fun y => (measurable_const.mul ((measurable_indN y 0).mul
        ((measurable_clusterVol y).mul
          (Measurable.tsum fun x => (measurable_indC 0 x).mul measurable_const)))).aemeasurable)
  rw [hleft, hright]
  exact tsum_congr hterm

/-! ## 3. The `(BC)` comparison at the actual cutoff law of the source model

The displacement weight is the ball `B_r = {y | ρ y ≤ r}` of the source norm and the
spatial weight is `⟨z,u⟩²`, which is even. -/

/-- **`(BC)` of Lemma I.5.8 at the actual cutoff law.**  For every normalized
`SourceModelData`, every radius `r` and every direction `u`:

    E_r[ Σ_{y∈B_r} 1(y∉K_0) |K_0| Σ_{z∈K_y} ⟨z,u⟩² ]
      = E_r[ Σ_{y∈B_r} 1(y∉K_0) |K_y| Σ_{x∈K_0} ⟨x-y,u⟩² ] .

These are the two halves of `I58Collapse.exchangeDefect` whose cancellation the source
attributes to "exchanging the roles of `0` and `y`". -/
theorem cutLaw_lintegral_BC (M : SourceModelData) (r : ℝ) (u : Fin M.d → ℝ) :
    ∫⁻ ω, (∑' y, ballWeight M.S.ρ r y *
        (indN y 0 ω * (clusterVol ω 0 * ∑' z, indC y z ω * qWeight u z))) ∂(M.cutLaw r)
      = ∫⁻ ω, (∑' y, ballWeight M.S.ρ r y *
        (indN y 0 ω * (clusterVol ω y * ∑' x, indC 0 x ω * qWeight u (x - y))))
          ∂(M.cutLaw r) :=
  lintegral_BC (μ := M.cutLaw r) (fun y => cutLaw_map_reflConfig M r y) (qWeight u)
    (fun v => qWeight_neg u v) (ballWeight M.S.ρ r)

/-! ## 4. The real-valued cancellation: the mean of the `(BC)` defect is zero

`VolumeMoments/I58Collapse.exchangeDefect` is the real-valued difference whose vanishing mean
is equivalent to the paper's collapse to (I.5.3).  The `Q`-weighted half of that difference
has zero mean as soon as the two `ℝ≥0∞` means are finite. -/

/-- The `(BC)` half of the exchange defect has zero mean, provided the mean is finite. -/
theorem integral_BC_sub_eq_zero (μ : Measure (Config (Lat d)))
    (hμ : ∀ y : Lat d, μ.map (reflConfig y) = μ)
    (Q : Lat d → ℝ≥0∞) (hQ : ∀ v : Lat d, Q (-v) = Q v) (χ : Lat d → ℝ≥0∞)
    (hfin : ∫⁻ ω, (∑' y, χ y * (indN y 0 ω * (clusterVol ω 0 * ∑' z, indC y z ω * Q z))) ∂μ
      ≠ ⊤) :
    ∫ ω, ((∑' y, χ y * (indN y 0 ω * (clusterVol ω 0 * ∑' z, indC y z ω * Q z))).toReal
        - (∑' y, χ y * (indN y 0 ω * (clusterVol ω y * ∑' x, indC 0 x ω * Q (x - y)))).toReal)
      ∂μ = 0 := by
  classical
  set A : Config (Lat d) → ℝ≥0∞ :=
    fun ω => ∑' y, χ y * (indN y 0 ω * (clusterVol ω 0 * ∑' z, indC y z ω * Q z)) with hA
  set B : Config (Lat d) → ℝ≥0∞ :=
    fun ω => ∑' y, χ y * (indN y 0 ω * (clusterVol ω y * ∑' x, indC 0 x ω * Q (x - y))) with hB
  have hAmeas : Measurable A := by
    rw [hA]
    exact Measurable.tsum fun y => measurable_const.mul ((measurable_indN y 0).mul
      ((measurable_clusterVol 0).mul
        (Measurable.tsum fun z => (measurable_indC y z).mul measurable_const)))
  have hBmeas : Measurable B := by
    rw [hB]
    exact Measurable.tsum fun y => measurable_const.mul ((measurable_indN y 0).mul
      ((measurable_clusterVol y).mul
        (Measurable.tsum fun x => (measurable_indC 0 x).mul measurable_const)))
  have heq : ∫⁻ ω, A ω ∂μ = ∫⁻ ω, B ω ∂μ := lintegral_BC μ hμ Q hQ χ
  have hfinB : ∫⁻ ω, B ω ∂μ ≠ ⊤ := by rw [← heq]; exact hfin
  have hIntA : Integrable (fun ω => (A ω).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hAmeas.aemeasurable hfin
  have hIntB : Integrable (fun ω => (B ω).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hBmeas.aemeasurable hfinB
  have hsub : ∫ ω, ((A ω).toReal - (B ω).toReal) ∂μ
      = (∫ ω, (A ω).toReal ∂μ) - ∫ ω, (B ω).toReal ∂μ := integral_sub hIntA hIntB
  rw [hsub, integral_toReal hAmeas.aemeasurable (ae_lt_top hAmeas hfin),
    integral_toReal hBmeas.aemeasurable (ae_lt_top hBmeas hfinB), heq, sub_self]

end PercLib.CriticalLRP.I58FluxTransport

set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.I58FluxTransport.lintegral_comp_refl
#print axioms PercLib.CriticalLRP.I58FluxTransport.clusterVol_reflConfig
#print axioms PercLib.CriticalLRP.I58FluxTransport.indN_reflConfig
#print axioms PercLib.CriticalLRP.I58FluxTransport.tsum_indC_reflConfig
#print axioms PercLib.CriticalLRP.I58FluxTransport.lintegral_BC
#print axioms PercLib.CriticalLRP.I58FluxTransport.cutLaw_lintegral_BC
#print axioms PercLib.CriticalLRP.I58FluxTransport.integral_BC_sub_eq_zero
