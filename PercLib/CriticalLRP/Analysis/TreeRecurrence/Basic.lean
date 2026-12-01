/-
Accepted and independently rebuilt from Ultramath `smx44ymlk`, member `m7`.
Production review base `9ff4074f180a1c763bcb14feed14f7eaa57bb3cc`;
reviewed scratch source `.ultramath/smx44ymlk/m7/Defs.lean`.

Source: Tom Hutchcroft, *Critical long-range percolation I: High effective dimension*,
arXiv:2508.18807v1, Proposition I.5.30 (PDF p. 87).

Interfaces for ordered finite tree diagrams. The root is vertex `0`, the other vertices
are integrated over `Fin k → E`, and products run over edges oriented by `i < j`.
-/
module

public import Mathlib

/-!
# Conditional recurrence for ordered spatial tree diagrams

The ordered-edge cardinality, exact product and dominated-integral derivative,
and scaling coefficient calculation are proved. The process-scale identity,
stopped-process derivative and source-kernel domination remain explicit inputs.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

namespace PercLib.CriticalLRP.TreeRecurrence

open MeasureTheory Filter
open scoped Topology

/-- Extend an assignment of the non-root vertices by `x₀ = 0`. -/
def rootExtend {E : Type*} [Zero E] {k : ℕ} (x : Fin k → E) : Fin (k + 1) → E :=
  Fin.cases 0 x

/-- The edges of a finite graph, each with its unique orientation `i < j`. -/
noncomputable def orderedEdges {k : ℕ} (G : SimpleGraph (Fin (k + 1))) :
    Finset (Fin (k + 1) × Fin (k + 1)) := by
  classical
  exact Finset.univ.filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2

/-- A spatial tree-diagram integrand, with one kernel factor for every ordered edge. -/
noncomputable def spatialIntegrand {E : Type*} [Zero E] [Sub E] {k : ℕ}
    (G : SimpleGraph (Fin (k + 1))) (κ : E → ℝ) (P : Fin k → E → ℝ)
    (x : Fin k → E) : ℝ := by
  classical
  exact (∏ e ∈ orderedEdges G, κ (rootExtend x e.1 - rootExtend x e.2)) *
    ∏ i, P i (x i)

/-- The same diagram with a parameter-dependent edge kernel. -/
noncomputable def parametricIntegrand {E : Type*} [Zero E] [Sub E] {k : ℕ}
    (G : SimpleGraph (Fin (k + 1))) (K : ℝ → E → ℝ) (P : Fin k → E → ℝ)
    (t : ℝ) (x : Fin k → E) : ℝ := by
  classical
  exact (∏ e ∈ orderedEdges G, K t (rootExtend x e.1 - rootExtend x e.2)) *
    ∏ i, P i (x i)

/-- The summand which replaces edge `e₀` by `R` and leaves every other edge unchanged. -/
noncomputable def replacedIntegrand {E : Type*} [Zero E] [Sub E] {k : ℕ}
    (G : SimpleGraph (Fin (k + 1))) (κ R : E → ℝ) (P : Fin k → E → ℝ)
    (e₀ : Fin (k + 1) × Fin (k + 1)) (x : Fin k → E) : ℝ := by
  classical
  exact R (rootExtend x e₀.1 - rootExtend x e₀.2) *
    (∏ e ∈ (orderedEdges G).erase e₀, κ (rootExtend x e.1 - rootExtend x e.2)) *
      ∏ i, P i (x i)

/-- Parametric version of `replacedIntegrand`; `D` is the derivative kernel. -/
noncomputable def parametricReplacedIntegrand {E : Type*} [Zero E] [Sub E] {k : ℕ}
    (G : SimpleGraph (Fin (k + 1))) (K D : ℝ → E → ℝ) (P : Fin k → E → ℝ)
    (e₀ : Fin (k + 1) × Fin (k + 1)) (t : ℝ) (x : Fin k → E) : ℝ := by
  classical
  exact D t (rootExtend x e₀.1 - rootExtend x e₀.2) *
    (∏ e ∈ (orderedEdges G).erase e₀, K t (rootExtend x e.1 - rootExtend x e.2)) *
      ∏ i, P i (x i)

/-- The integrated tree diagram. -/
noncomputable def spatialIntegral {E : Type*} [Zero E] [Sub E] [MeasurableSpace E] {k : ℕ}
    (G : SimpleGraph (Fin (k + 1))) (κ : E → ℝ) (P : Fin k → E → ℝ)
    (μ : Measure (Fin k → E)) : ℝ :=
  ∫ x, spatialIntegrand G κ P x ∂μ

/-- The integrated parameter-dependent tree diagram. -/
noncomputable def parametricIntegral {E : Type*} [Zero E] [Sub E] [MeasurableSpace E] {k : ℕ}
    (G : SimpleGraph (Fin (k + 1))) (K : ℝ → E → ℝ) (P : Fin k → E → ℝ)
    (μ : Measure (Fin k → E)) (t : ℝ) : ℝ :=
  ∫ x, parametricIntegrand G K P t x ∂μ

/-- The integrated diagram with edge `e₀` replaced. -/
noncomputable def replacedIntegral {E : Type*} [Zero E] [Sub E] [MeasurableSpace E] {k : ℕ}
    (G : SimpleGraph (Fin (k + 1))) (κ R : E → ℝ) (P : Fin k → E → ℝ)
    (μ : Measure (Fin k → E)) (e₀ : Fin (k + 1) × Fin (k + 1)) : ℝ :=
  ∫ x, replacedIntegrand G κ R P e₀ x ∂μ

/-- Real convolution on the additive carrier. -/
noncomputable def conv {E : Type*} [Zero E] [Sub E] [MeasurableSpace E]
    (ν : Measure E) (f g : E → ℝ) (x : E) : ℝ :=
  ∫ y, f (x - y) * g y ∂ν

/-- The closed unit-ball indicator `1_{‖x‖ ≤ 1}` used in (I.5.39). -/
noncomputable def unitBallIndicator {E : Type*} [Zero E] [Norm E] (x : E) : ℝ :=
  if ‖x‖ ≤ 1 then 1 else 0

/-- Product Lebesgue measure on the assignments of the `k` non-root vertices in `ℝᵈ`. -/
noncomputable def piLebesgue (d k : ℕ) : Measure (Fin k → (Fin d → ℝ)) :=
  Measure.pi fun _ : Fin k => volume

/-- A coordinate monomial on `ℝᵈ`. -/
def coordinateMonomial {d : ℕ} (a : Fin d → ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ j, x j ^ a j

/-- Total degree of a coordinate monomial. -/
def monomialDegree {d : ℕ} (a : Fin d → ℕ) : ℕ :=
  ∑ j, a j

@[simp] theorem rootExtend_zero {E : Type*} [Zero E] {k : ℕ} (x : Fin k → E) :
    rootExtend x 0 = 0 := by
  simp [rootExtend]

@[simp] theorem rootExtend_succ {E : Type*} [Zero E] {k : ℕ} (x : Fin k → E) (i : Fin k) :
    rootExtend x i.succ = x i := by
  simp [rootExtend]

@[simp] theorem mem_orderedEdges {k : ℕ} {G : SimpleGraph (Fin (k + 1))}
    {e : Fin (k + 1) × Fin (k + 1)} :
    e ∈ orderedEdges G ↔ e.1 < e.2 ∧ G.Adj e.1 e.2 := by
  classical
  simp [orderedEdges]

/-- Coordinate monomials are homogeneous of their total degree. -/
theorem coordinateMonomial_smul {d : ℕ} (a : Fin d → ℕ) (c : ℝ) (x : Fin d → ℝ) :
    coordinateMonomial a (c • x) = c ^ monomialDegree a * coordinateMonomial a x := by
  classical
  simp [coordinateMonomial, monomialDegree, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

/-- Products of coordinate monomials are homogeneous of the sum of their total degrees.
This is the spatial-weight exponent `p` in Proposition I.5.30. -/
theorem coordinateMonomial_prod_smul {d k : ℕ} (a : Fin k → Fin d → ℕ)
    (c : ℝ) (x : Fin k → (Fin d → ℝ)) :
    (∏ i, coordinateMonomial (a i) ((c • x) i)) =
      c ^ (∑ i, monomialDegree (a i)) * ∏ i, coordinateMonomial (a i) (x i) := by
  classical
  simp only [Pi.smul_apply, coordinateMonomial_smul, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

/-- Differentiating a tree product differentiates one edge at a time, with the exact
ordered-edge indexing and unchanged spatial weights. -/
theorem hasDerivAt_parametricIntegrand {E : Type*} [NormedAddCommGroup E] {k : ℕ}
    (G : SimpleGraph (Fin (k + 1))) (K D : ℝ → E → ℝ) (P : Fin k → E → ℝ)
    (t : ℝ) (x : Fin k → E)
    (hK : ∀ z, HasDerivAt (fun s => K s z) (D t z) t) :
    HasDerivAt (fun s => parametricIntegrand G K P s x)
      (∑ e₀ ∈ orderedEdges G, parametricReplacedIntegrand G K D P e₀ t x) t := by
  classical
  have hprod := HasDerivAt.fun_finsetProd
    (u := orderedEdges G)
    (f := fun e s => K s (rootExtend x e.1 - rootExtend x e.2))
    (f' := fun e => D t (rootExtend x e.1 - rootExtend x e.2))
    (fun e _ => hK (rootExtend x e.1 - rootExtend x e.2))
  unfold parametricIntegrand parametricReplacedIntegrand
  convert hprod.mul_const (∏ i, P i (x i)) using 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e he
  simp only [smul_eq_mul]
  ring

/-- Differentiation under the spatial integral, with the derivative indexed by the
actual tree edges. The hypotheses are the usual measurability and local domination
conditions for the parametric integral theorem, not a recurrence assumption. -/
theorem hasDerivAt_parametricIntegral {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {k : ℕ} (G : SimpleGraph (Fin (k + 1)))
    (K D : ℝ → E → ℝ) (P : Fin k → E → ℝ) (μ : Measure (Fin k → E))
    (s : Set ℝ) (hs : s ∈ 𝓝 1) (bound : (Fin k → E) → ℝ)
    (hF_meas : ∀ᶠ t in 𝓝 1, AEStronglyMeasurable (parametricIntegrand G K P t) μ)
    (hF_int : Integrable (parametricIntegrand G K P 1) μ)
    (hR_int : ∀ e ∈ orderedEdges G,
      Integrable (parametricReplacedIntegrand G K D P e 1) μ)
    (h_bound : ∀ᵐ x ∂μ, ∀ t ∈ s,
      ‖∑ e ∈ orderedEdges G, parametricReplacedIntegrand G K D P e t x‖ ≤ bound x)
    (h_bound_int : Integrable bound μ)
    (hK : ∀ t z, HasDerivAt (fun u => K u z) (D t z) t) :
    HasDerivAt (parametricIntegral G K P μ)
      (∑ e ∈ orderedEdges G, ∫ x, parametricReplacedIntegrand G K D P e 1 x ∂μ) 1 := by
  classical
  have hR_meas : AEStronglyMeasurable
      (fun x => ∑ e ∈ orderedEdges G, parametricReplacedIntegrand G K D P e 1 x) μ := by
    simpa only [Finset.sum_apply] using
      (integrable_finsetSum (orderedEdges G) hR_int).aestronglyMeasurable
  have hdiff : ∀ᵐ x ∂μ, ∀ t ∈ s,
      HasDerivAt (fun u => parametricIntegrand G K P u x)
        (∑ e ∈ orderedEdges G, parametricReplacedIntegrand G K D P e t x) t := by
    exact ae_of_all _ fun x t _ =>
      hasDerivAt_parametricIntegrand G K D P t x (fun z => hK t z)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => parametricIntegrand G K P t x)
    (F' := fun t x => ∑ e ∈ orderedEdges G, parametricReplacedIntegrand G K D P e t x)
    hs hF_meas hF_int hR_meas h_bound h_bound_int hdiff).2
  have hsum := MeasureTheory.integral_finsetSum (μ := μ) (orderedEdges G) hR_int
  rw [hsum] at h
  exact h

/-- If the source scaling identity makes `t ↦ t^(-q) * A t` constant on `t > 0`,
its derivative at one gives `q * A 1 = A' 1`. This is the coefficient calculation in
(I.5.42), separated from the spatial product rule. -/
theorem recurrence_of_scaled_constant (A : ℝ → ℝ) (B q : ℝ)
    (hderiv : HasDerivAt A B 1)
    (hscale : ∀ t : ℝ, 0 < t → A 1 = t ^ (-q) * A t) :
    q * A 1 = B := by
  have heq : (fun t : ℝ => t ^ (-q) * A t) =ᶠ[𝓝 1] fun _ => A 1 := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact (hscale t ht).symm
  have hzero : HasDerivAt (fun t : ℝ => t ^ (-q) * A t) 0 1 :=
    (hasDerivAt_const (x := (1 : ℝ)) (c := A 1)).congr_of_eventuallyEq heq
  have hprod := (Real.hasDerivAt_rpow_const
    (x := (1 : ℝ)) (p := -q) (Or.inl one_ne_zero)).mul hderiv
  have hprod' : HasDerivAt (fun t : ℝ => t ^ (-q) * A t) (-q * A 1 + B) 1 := by
    convert hprod using 1
    simp
  have hz := hprod'.unique hzero
  linarith

/-- Non-vacuity of the scaling interface: every pure power satisfies its hypothesis,
and the lemma recovers the derivative of that power at one. -/
example (q : ℝ) : q * (1 : ℝ) ^ q = q * (1 : ℝ) ^ (q - 1) := by
  apply recurrence_of_scaled_constant (fun t : ℝ => t ^ q) (q * (1 : ℝ) ^ (q - 1)) q
  · exact Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := q) (Or.inl one_ne_zero)
  · intro t ht
    rw [← Real.rpow_add ht]
    simp

/-- At parameter one, the parametric diagram is the original spatial diagram. -/
theorem parametricIntegral_one_eq_spatialIntegral {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {k : ℕ} (G : SimpleGraph (Fin (k + 1)))
    (K : ℝ → E → ℝ) (κ : E → ℝ) (P : Fin k → E → ℝ) (μ : Measure (Fin k → E))
    (hK : K 1 = κ) : parametricIntegral G K P μ 1 = spatialIntegral G κ P μ := by
  classical
  unfold parametricIntegral spatialIntegral parametricIntegrand spatialIntegrand
  simp [hK]

/-- A scalar multiple of the derivative kernel produces the same scalar multiple of
each integrated edge-replacement diagram. -/
theorem parametricReplacedIntegral_one_eq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {k : ℕ} (G : SimpleGraph (Fin (k + 1)))
    (K D : ℝ → E → ℝ) (κ R : E → ℝ) (P : Fin k → E → ℝ)
    (μ : Measure (Fin k → E)) (e : Fin (k + 1) × Fin (k + 1)) (c : ℝ)
    (hK : K 1 = κ) (hD : D 1 = fun z => c * R z) :
    (∫ x, parametricReplacedIntegrand G K D P e 1 x ∂μ) =
      c * replacedIntegral G κ R P μ e := by
  classical
  unfold replacedIntegral replacedIntegrand parametricReplacedIntegrand
  rw [← MeasureTheory.integral_const_mul]
  simp only [hK, hD]
  ring_nf

/-- **Conditional recurrence for the actual spatial tree integrals.** The source's
scaling identity, its derivative-at-one identification `D 1 = c R`, and all ordinary
conditions for differentiating under the integral are explicit separate premises.
The edge sum and the coefficient recurrence are proved rather than assumed. Instantiating
`c = 2`, `R = κ * κ` gives (I.5.38), and `c = α`, `R = κ * 1_B * κ` gives (I.5.39). -/
theorem spatial_recurrence_of_scaling {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {k : ℕ} (G : SimpleGraph (Fin (k + 1))) (_hG : G.IsTree)
    (K D : ℝ → E → ℝ) (κ R : E → ℝ) (P : Fin k → E → ℝ)
    (μ : Measure (Fin k → E)) (c : ℝ) (p : ℕ)
    (s : Set ℝ) (hs : s ∈ 𝓝 1) (bound : (Fin k → E) → ℝ)
    (hF_meas : ∀ᶠ t in 𝓝 1, AEStronglyMeasurable (parametricIntegrand G K P t) μ)
    (hF_int : Integrable (parametricIntegrand G K P 1) μ)
    (hR_int : ∀ e ∈ orderedEdges G,
      Integrable (parametricReplacedIntegrand G K D P e 1) μ)
    (h_bound : ∀ᵐ x ∂μ, ∀ t ∈ s,
      ‖∑ e ∈ orderedEdges G, parametricReplacedIntegrand G K D P e t x‖ ≤ bound x)
    (h_bound_int : Integrable bound μ)
    (hK_deriv : ∀ t z, HasDerivAt (fun u => K u z) (D t z) t)
    (hK_one : K 1 = κ) (hD_one : D 1 = fun z => c * R z)
    (hscale : ∀ t : ℝ, 0 < t → spatialIntegral G κ P μ =
      t ^ (-((p : ℝ) + c * (k : ℝ))) * parametricIntegral G K P μ t) :
    ((p : ℝ) + c * (k : ℝ)) * spatialIntegral G κ P μ =
      c * ∑ e ∈ orderedEdges G, replacedIntegral G κ R P μ e := by
  classical
  have hderiv := hasDerivAt_parametricIntegral G K D P μ s hs bound
    hF_meas hF_int hR_int h_bound h_bound_int hK_deriv
  have hedge (e : Fin (k + 1) × Fin (k + 1)) :
      (∫ x, parametricReplacedIntegrand G K D P e 1 x ∂μ) =
        c * replacedIntegral G κ R P μ e :=
    parametricReplacedIntegral_one_eq G K D κ R P μ e c hK_one hD_one
  have hsum : (∑ e ∈ orderedEdges G,
        ∫ x, parametricReplacedIntegrand G K D P e 1 x ∂μ) =
      c * ∑ e ∈ orderedEdges G, replacedIntegral G κ R P μ e := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => hedge e
  rw [hsum] at hderiv
  have hone := parametricIntegral_one_eq_spatialIntegral G K κ P μ hK_one
  have hscale' := hscale
  rw [← hone] at hscale'
  rw [← hone]
  exact recurrence_of_scaled_constant (parametricIntegral G K P μ) _ _ hderiv hscale'

/-- Orienting each edge by the vertex order is bijective with the native `Sym2`
edge finset. -/
theorem card_orderedEdges {k : ℕ} (G : SimpleGraph (Fin (k + 1))) [Fintype G.edgeSet] :
    (orderedEdges G).card = G.edgeFinset.card := by
  classical
  apply Finset.card_bij (fun e _ => s(e.1, e.2))
  · intro e he
    simpa using (mem_orderedEdges.mp he).2
  · intro e₁ he₁ e₂ he₂ heq
    have ho₁ := (mem_orderedEdges.mp he₁).1
    have ho₂ := (mem_orderedEdges.mp he₂).1
    simp only [Sym2.eq_iff] at heq
    rcases heq with h | h
    · exact Prod.ext h.1 h.2
    · exfalso
      have hbad : e₂.2 < e₂.1 := by simpa only [h.1, h.2] using ho₁
      exact (lt_asymm ho₂) hbad
  · intro z hz
    induction z using Sym2.inductionOn with
    | _ a b =>
      have hab : G.Adj a b := by simpa using hz
      rcases lt_or_gt_of_ne hab.ne with hlt | hgt
      · exact ⟨(a, b), mem_orderedEdges.mpr ⟨hlt, hab⟩, rfl⟩
      · exact ⟨(b, a), mem_orderedEdges.mpr ⟨hgt, hab.symm⟩, Sym2.eq_swap⟩

/-- A tree on `Fin (k+1)` has exactly `k` ordered edges. -/
theorem card_orderedEdges_of_isTree {k : ℕ} {G : SimpleGraph (Fin (k + 1))}
    (hG : G.IsTree) : (orderedEdges G).card = k := by
  classical
  let _ := Fintype.ofFinite G.edgeSet
  have hc : G.edgeFinset.card + 1 = k + 1 := by
    simpa using hG.card_edgeFinset
  rw [card_orderedEdges]
  omega

/-- The two-vertex path is a tree with exactly the ordered edge `(0,1)`. -/
theorem pathGraph_two_isTree : (SimpleGraph.pathGraph 2).IsTree :=
  SimpleGraph.isTree_pathGraph_add_one 1

theorem orderedEdges_pathGraph_two : orderedEdges (SimpleGraph.pathGraph 2) = {(0, 1)} := by
  classical
  ext e
  rcases e with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [orderedEdges, SimpleGraph.pathGraph_adj]

/-- A nonzero compiled witness for every hypothesis of `spatial_recurrence_of_scaling`.
The spatial measure is atomic only to make evaluation elementary; this is an interface
non-vacuity example, not a model of Hutchcroft's continuum kernel. -/
example :
    (((0 : ℕ) : ℝ) + 2 * ((1 : ℕ) : ℝ)) *
        spatialIntegral (SimpleGraph.pathGraph 2) (fun _ : ℝ => 1)
          (fun _ : Fin 1 => fun _ : ℝ => 1)
          (Measure.dirac (fun _ : Fin 1 => (1 : ℝ))) =
      2 * ∑ e ∈ orderedEdges (SimpleGraph.pathGraph 2),
        replacedIntegral (SimpleGraph.pathGraph 2) (fun _ : ℝ => 1) (fun _ : ℝ => 1)
          (fun _ : Fin 1 => fun _ : ℝ => 1)
          (Measure.dirac (fun _ : Fin 1 => (1 : ℝ))) e := by
  refine spatial_recurrence_of_scaling (SimpleGraph.pathGraph 2) pathGraph_two_isTree
    (fun (t : ℝ) (_ : ℝ) => t ^ 2) (fun (t : ℝ) (_ : ℝ) => 2 * t)
    (fun _ : ℝ => 1) (fun _ : ℝ => 1) (fun _ : Fin 1 => fun _ : ℝ => 1)
    (Measure.dirac (fun _ : Fin 1 => (1 : ℝ))) 2 0
    (Set.Ioo 0 2) ?_ (fun _ => 4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩
  · filter_upwards [] with t
    exact aestronglyMeasurable_dirac
  · exact integrable_dirac (by simp)
  · intro e he
    exact integrable_dirac (by simp)
  · filter_upwards [] with x
    intro t ht
    rcases ht with ⟨ht0, ht2⟩
    simp only [orderedEdges_pathGraph_two, Finset.sum_singleton,
      parametricReplacedIntegrand, Finset.erase_singleton, Finset.prod_empty,
      mul_one, Finset.prod_const_one]
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num) ht0)]
    linarith
  · exact integrable_const 4
  · intro t z
    simpa using hasDerivAt_pow 2 t
  · funext z
    norm_num
  · funext z
    norm_num
  · intro t ht
    norm_num [spatialIntegral, parametricIntegral, spatialIntegrand, parametricIntegrand,
      orderedEdges_pathGraph_two, rootExtend]
    exact (inv_mul_cancel₀ (pow_ne_zero 2 ht.ne')).symm

/-- The atomic witness has a genuinely nonzero unmarked diagram integral. -/
example :
    spatialIntegral (SimpleGraph.pathGraph 2) (fun _ : ℝ => 1)
      (fun _ : Fin 1 => fun _ : ℝ => 1)
      (Measure.dirac (fun _ : Fin 1 => (1 : ℝ))) = 1 := by
  norm_num [spatialIntegral, spatialIntegrand, orderedEdges_pathGraph_two, rootExtend]

end PercLib.CriticalLRP.TreeRecurrence

#print axioms PercLib.CriticalLRP.TreeRecurrence.coordinateMonomial_smul
#print axioms PercLib.CriticalLRP.TreeRecurrence.coordinateMonomial_prod_smul
#print axioms PercLib.CriticalLRP.TreeRecurrence.hasDerivAt_parametricIntegrand
#print axioms PercLib.CriticalLRP.TreeRecurrence.hasDerivAt_parametricIntegral
#print axioms PercLib.CriticalLRP.TreeRecurrence.recurrence_of_scaled_constant
#print axioms PercLib.CriticalLRP.TreeRecurrence.spatial_recurrence_of_scaling
#print axioms PercLib.CriticalLRP.TreeRecurrence.card_orderedEdges
#print axioms PercLib.CriticalLRP.TreeRecurrence.card_orderedEdges_of_isTree
