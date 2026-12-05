/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

# Lemma I.5.8 (Hutchcroft, arXiv:2508.18807v1), the spatial Russo flux: definitions

This is the definition layer for the `ℝ≥0∞`-valued objects that occur in the first
two displays of the proof of Lemma I.5.8 (PDF p. 58, TeX `lem:gyration_derivative2`):

    d/dr E_r[ Σ_{x∈K} ⟨x,u⟩² ]
      = β_c |J'(r)| · E_r[ Σ_{x∈K} Σ_{y∈B_r(x)} 1(y∉K) Σ_{z∈K_y} ⟨z,u⟩² ]
      = β_c |J'(r)| · E_r[ Σ_{x∈K} Σ_{y∈B_r}     1(y∉K) Σ_{z∈K_y} ⟨z-x,u⟩² ]

where the second equality is the source's *first* mass-transport step, "using the
mass-transport principle to exchange the roles of `0` and `x`" (this is the step that
turns the `x`-anchored ball `B_r(x)` into the origin-anchored ball `B_r`, and the
absolute weight `⟨z,u⟩²` into the root-relative weight `⟨z-x,u⟩²`).

All objects are `ℝ≥0∞`-valued, so no summability hypothesis is needed:
* `χ` is the displacement weight (for the ball: `χ w = 1` on `B_r`, `0` off it);
* `Q` is the spatial weight (for the second spatial moment: `Q z = ⟨z,u⟩²`).

The ball is *not* required to be a `Finset`: `χ : Lat d → ℝ≥0∞` is an arbitrary
nonnegative weight, which is the faithful form for a ball of the source norm `ρ`
(no finiteness of `{y | ρ y ≤ r}` has to be established here).
-/
module

public import PercLib.CriticalLRP.CountableProduct.MassTransport

/-!
# Lemma I.5.8: definitions of the spatial Russo flux and its transport forms

`ℝ≥0∞`-valued connection indicators, the anchored/shifted/rooted spatial fluxes, the
quadratic weight `⟨z,u⟩²` and the ball weight of the source norm.  See the header of
`I58FluxTransport.lean` for the statement proved from these definitions.
-/

@[expose] public section

noncomputable section

open MeasureTheory Measure
open scoped ENNReal

namespace PercLib.CriticalLRP.I58FluxTransport

/-- Lattice sites of the source model, `Z^d`. -/
abbrev Lat (d : ℕ) := Fin d → ℤ

variable {d : ℕ}

/-! ## 1. Connection indicators -/

/-- The indicator of the connection event `a ↔ b`, as an `ℝ≥0∞`-valued function. -/
noncomputable def indC (a b : Lat d) : Config (Lat d) → ℝ≥0∞ :=
  configIndicator {ω' : Config (Lat d) | Connects ω' a b}

/-- The indicator of the disconnection event `a ↮ b`. -/
noncomputable def indN (a b : Lat d) : Config (Lat d) → ℝ≥0∞ :=
  configIndicator {ω' : Config (Lat d) | ¬ Connects ω' a b}

theorem measurable_indC (a b : Lat d) : Measurable (indC a b) :=
  measurable_configIndicator (measurableSet_connects a b)

theorem measurable_indN (a b : Lat d) : Measurable (indN a b) :=
  measurable_configIndicator (measurableSet_connects a b).compl

/-- Translation of a connection indicator: shifting the configuration by `t` shifts both
arguments by `-t`. -/
theorem indC_shift (a b t : Lat d) (ω : Config (Lat d)) :
    indC a b (shiftConfig t ω) = indC (a - t) (b - t) ω := by
  classical
  have hiff : Connects (shiftConfig t ω) a b ↔ Connects ω (a - t) (b - t) := by
    have := connects_shiftConfig_iff t ω (a - t) (b - t)
    simpa using this
  simp only [indC, configIndicator, Set.indicator_apply, Set.mem_ofPred_eq, hiff]

theorem indN_shift (a b t : Lat d) (ω : Config (Lat d)) :
    indN a b (shiftConfig t ω) = indN (a - t) (b - t) ω := by
  classical
  have hiff : ¬ Connects (shiftConfig t ω) a b ↔ ¬ Connects ω (a - t) (b - t) := by
    have := connects_shiftConfig_iff t ω (a - t) (b - t)
    constructor
    · intro h hc
      exact h (by simpa using this.mpr hc)
    · intro h hc
      exact h (this.mp (by simpa using hc))
  simp only [indN, configIndicator, Set.indicator_apply, Set.mem_ofPred_eq, hiff]

theorem shiftConfig_comp (a b : Lat d) (ω : Config (Lat d)) :
    shiftConfig a (shiftConfig b ω) = shiftConfig (a + b) ω := by
  funext e
  simp only [shiftConfig]
  congr 1
  ext x
  simp [sub_add_eq_sub_sub]

/-! ## 2. The flux of the spatial moment

`fluxA` is the source's *first* display (the Russo flux with the `x`-anchored ball),
`fluxB` its second display (origin-anchored ball, root-relative weight), and
`rootedFlux` is the origin-anchored flux without the cluster sum, i.e. the quantity
that the `|K|`-factor transport produces. -/

/-- The `(x,w,z)` summand of the anchored flux, `1(0↔x)·1(x+w ↮ 0)·1(x+w ↔ z)·Q z`. -/
noncomputable def termA (Q : Lat d → ℝ≥0∞) (x w z : Lat d) (ω : Config (Lat d)) : ℝ≥0∞ :=
  indC 0 x ω * (indN (x + w) 0 ω * (indC (x + w) z ω * Q z))

/-- The `(x,w,z)` summand after the mass-transport step,
`1(0↔x)·1(w ↮ 0)·1(w ↔ z)·Q (z - x)`. -/
noncomputable def termB (Q : Lat d → ℝ≥0∞) (x w z : Lat d) (ω : Config (Lat d)) : ℝ≥0∞ :=
  indC 0 x ω * (indN w 0 ω * (indC w z ω * Q (z - x)))

theorem measurable_termA (Q : Lat d → ℝ≥0∞) (x w z : Lat d) : Measurable (termA Q x w z) :=
  ((measurable_indC (d := d) 0 x).mul ((measurable_indN (d := d) (x + w) 0).mul
    ((measurable_indC (d := d) (x + w) z).mul measurable_const)))

theorem measurable_termB (Q : Lat d → ℝ≥0∞) (x w z : Lat d) : Measurable (termB Q x w z) :=
  ((measurable_indC (d := d) 0 x).mul ((measurable_indN (d := d) w 0).mul
    ((measurable_indC (d := d) w z).mul measurable_const)))

/-- The Russo flux of the spatial moment `Σ_{x∈K} Q x` with the `x`-anchored ball:
`Σ_{x∈K_0} Σ_w χ w 1(x+w ∉ K_0) Σ_{z∈K_{x+w}} Q z`.  This is the first display in the
proof of Lemma I.5.8.  (Written as one iterated sum over `x`, `w`, `z`; the displacement
weight `χ w` is pulled out of the ω-integrand, which is what the `ℝ≥0∞` Fubini steps use.) -/
noncomputable def fluxA (χ : Lat d → ℝ≥0∞) (Q : Lat d → ℝ≥0∞) (ω : Config (Lat d)) :
    ℝ≥0∞ :=
  ∑' x, ∑' w, ∑' z, χ w * termA Q x w z ω

/-- The same flux after the source's mass-transport step: origin-anchored ball `B_r`,
root-relative weight `Q (z - x)`, and `1(w ∉ K_0)` in place of `1(x+w ∉ K_0)`. -/
noncomputable def fluxB (χ : Lat d → ℝ≥0∞) (Q : Lat d → ℝ≥0∞) (ω : Config (Lat d)) :
    ℝ≥0∞ :=
  ∑' x, ∑' w, ∑' z, χ w * termB Q x w z ω

/-- The origin-rooted flux `Σ_w χ w 1(w ∉ K_0) Σ_{z∈K_w} Q z`, i.e. the flux with no
cluster sum in front. -/
noncomputable def rootedFlux (χ : Lat d → ℝ≥0∞) (Q : Lat d → ℝ≥0∞) (ω : Config (Lat d)) :
    ℝ≥0∞ :=
  ∑' w, χ w * (indN w 0 ω * ∑' z, indC w z ω * Q z)

/-! ## 3. Measurability -/

theorem measurable_fluxA (χ Q : Lat d → ℝ≥0∞) : Measurable (fluxA (d := d) χ Q) := by
  refine Measurable.tsum fun x => Measurable.tsum fun w => Measurable.tsum fun z => ?_
  exact measurable_const.mul (measurable_termA Q x w z)

theorem measurable_fluxB (χ Q : Lat d → ℝ≥0∞) : Measurable (fluxB (d := d) χ Q) := by
  refine Measurable.tsum fun x => Measurable.tsum fun w => Measurable.tsum fun z => ?_
  exact measurable_const.mul (measurable_termB Q x w z)

theorem measurable_rootedFlux (χ Q : Lat d → ℝ≥0∞) : Measurable (rootedFlux (d := d) χ Q) := by
  refine Measurable.tsum fun w => measurable_const.mul ?_
  exact ((measurable_indN (d := d) w 0).mul
    (Measurable.tsum fun z => ((measurable_indC (d := d) w z).mul measurable_const)))

/-! ## 4. The spatial weight `Q z = ⟨z,u⟩²` of the second spatial moment -/

/-- The real inner product `⟨x, u⟩` of a lattice site with a direction `u`. -/
noncomputable def dotR {d : ℕ} (u : Fin d → ℝ) (x : Lat d) : ℝ := ∑ i, u i * (x i : ℝ)

/-- The quadratic spatial weight `⟨x,u⟩²` of Lemma I.5.8, as an `ℝ≥0∞`-valued function. -/
noncomputable def qWeight {d : ℕ} (u : Fin d → ℝ) (x : Lat d) : ℝ≥0∞ :=
  ENNReal.ofReal (dotR u x ^ 2)

theorem qWeight_nonneg {d : ℕ} (u : Fin d → ℝ) (x : Lat d) : 0 ≤ dotR u x ^ 2 :=
  sq_nonneg _

theorem dotR_neg {d : ℕ} (u : Fin d → ℝ) (x : Lat d) : dotR u (-x) = -dotR u x := by
  simp only [dotR, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]

/-- The quadratic weight is even, which is what the point-reflection comparison `(BC)` of
Lemma I.5.8 uses. -/
theorem qWeight_neg {d : ℕ} (u : Fin d → ℝ) (x : Lat d) : qWeight u (-x) = qWeight u x := by
  simp only [qWeight, dotR_neg, neg_sq]

/-- The ball of the source norm as an `ℝ≥0∞`-valued weight: `1` on `B_r`, `0` outside.
No finiteness of the ball is needed. -/
noncomputable def ballWeight {d : ℕ} (ρ : (Fin d → ℝ) → ℝ) (r : ℝ) (w : Lat d) : ℝ≥0∞ :=
  if ρ (fun i => (w i : ℝ)) ≤ r then 1 else 0

end PercLib.CriticalLRP.I58FluxTransport
