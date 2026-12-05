/-
Direction B (swarm `smx6qbmks`, member `m2`): Lemma I.5.18 of T. Hutchcroft,
*Critical long-range percolation I: High effective dimension*, arXiv:2508.18807v1,
supplied PDF p. 72--74.

This module fixes the **source-faithful interface** of Lemma I.5.18 at the
actual normalized source model (`SourceModelData`, the cutoff law `M.cutLaw r`,
the infinite-volume cluster of the origin), and proves the *integrand-level*
trinomial decomposition with its explicit odd remainder, for arbitrary `p`.

Source display (I.5.18):

  d/dr E_{βc,r} Σ_{x∈K} ⟨x,u⟩^{2p}
    ∼ (2α/r) E_{βc,r} Σ_{x∈K} ⟨x,u⟩^{2p}
      + βc r^{-α-1} Σ_{a+b+c=p, (a,b,c)≠(p,0,0),(0,p,0)} (2p;2a,2b,2c)
          E_{βc,r}[Σ_{x∈K}⟨x,u⟩^{2a}] E_r[Σ_{x∈K}⟨x,u⟩^{2b}]
            r^{2c} ∫_B ⟨y,u⟩^{2c} dy.

The summand of the derivative formula (I.5.21) is
`Σ_{z∈K_y} ⟨z - x, u⟩^{2p}`, and the identity
`z - x = (z - y) + (y - 0) + (0 - x)` is what produces the trinomial
`(2p;2a,2b,2c)` with `a + b + c = p` (only *even* exponent splits survive; see
`Trinomial.lean`).  Here we prove, on the actual lattice and for arbitrary `p`,
that the replacement of `⟨z-x,u⟩^{2p}` by the even trinomial part costs at most
`2(|A|+|B|+|C|)^{2p}` per site — the algebraic mechanism behind the two error
groups of the paper.
-/

module
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I518.Trinomial
public import PercLib.CriticalLRP.Analysis.GyrationMoments.Defs
public import PercLib.CriticalLRP.Analysis.GyrationMoments.DirectionalCovariance

@[expose] public section

namespace PercLib.CriticalLRP.I518

open MeasureTheory Filter Topology
open scoped Topology

/-! ## §1 The trinomial decomposition of a finite family of powers -/

/-- **Integrand-level trinomial decomposition.**  For any finite family
`f : ι → ℝ`, any `A C : ℝ` and any `p`, the sum of the `2p`-th powers
`(A + f i + C)^{2p}` equals the sum of the source's even trinomial parts plus an
explicit odd tail. -/
theorem finset_sum_pow_eq_evenTri_add_odd {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) (A C : ℝ) (p : ℕ) :
    (∑ i ∈ s, (A + f i + C) ^ (2 * p)) =
      (∑ i ∈ s, evenTri A (f i) C p) +
        ∑ i ∈ s, ((A + f i + C) ^ (2 * p) - evenTri A (f i) C p) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The odd remainder is bounded by the three `2p`-th absolute powers**, per
site.  This is the estimate the paper uses to dominate the odd-exponent terms of
(I.5.21) by `E_r[|K ∩ B_r| |K| Σ_x⟨x,u⟩^{2p}]` and `r^{2p}E_r[|K ∩ B_r| |K|²]`. -/
theorem abs_finset_sum_pow_sub_evenTri_le {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) (A C : ℝ) (p : ℕ) :
    |(∑ i ∈ s, (A + f i + C) ^ (2 * p)) - ∑ i ∈ s, evenTri A (f i) C p| ≤
      2 * ∑ i ∈ s, (|A| + |f i| + |C|) ^ (2 * p) := by
  have hterm : ∀ i ∈ s,
      |(A + f i + C) ^ (2 * p) - evenTri A (f i) C p| ≤
        2 * (|A| + |f i| + |C|) ^ (2 * p) :=
    fun i _ => abs_pow_sub_evenTri_le A (f i) C p
  have h1 : (∑ i ∈ s, (A + f i + C) ^ (2 * p)) - ∑ i ∈ s, evenTri A (f i) C p =
      ∑ i ∈ s, ((A + f i + C) ^ (2 * p) - evenTri A (f i) C p) := by
    rw [Finset.sum_sub_distrib]
  rw [h1]
  calc |∑ i ∈ s, ((A + f i + C) ^ (2 * p) - evenTri A (f i) C p)|
      ≤ ∑ i ∈ s, |(A + f i + C) ^ (2 * p) - evenTri A (f i) C p| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, 2 * (|A| + |f i| + |C|) ^ (2 * p) := Finset.sum_le_sum hterm
    _ = 2 * ∑ i ∈ s, (|A| + |f i| + |C|) ^ (2 * p) := by
        rw [Finset.mul_sum]

/-! ## §2 The lattice displacement identity -/

/-- The lattice inner product of the source model. -/
noncomputable def spDot {d : ℕ} (x : Fin d → ℤ) (u : Fin d → ℝ) : ℝ :=
  ∑ j, (x j : ℝ) * u j

@[simp] theorem spDot_zero {d : ℕ} (u : Fin d → ℝ) : spDot 0 u = 0 := by
  simp [spDot]

theorem spDot_add {d : ℕ} (x y : Fin d → ℤ) (u : Fin d → ℝ) :
    spDot (x + y) u = spDot x u + spDot y u := by
  simp only [spDot, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem spDot_sub {d : ℕ} (x y : Fin d → ℤ) (u : Fin d → ℝ) :
    spDot (x - y) u = spDot x u - spDot y u := by
  have h : x - y + y = x := sub_add_cancel x y
  have h2 := spDot_add (x - y) y u
  rw [h] at h2
  linarith

/-- **The source's displacement split** `z - x = (z - y) + (y - 0) + (0 - x)` in
inner-product form. -/
theorem spDot_sub_eq_neg_add_add {d : ℕ} (x y z : Fin d → ℤ) (u : Fin d → ℝ) :
    spDot (z - x) u = -spDot x u + spDot (z - y) u + spDot y u := by
  rw [spDot_sub]
  have h : z - y + y = z := sub_add_cancel z y
  have h2 : spDot (z - y) u + spDot y u = spDot z u := by
    rw [← spDot_add, h]
  linarith

/-- **The odd remainder on the lattice, in the exact shape of (I.5.21).**  For any
finite cluster `K` (playing the role of `K_y`), any `x`, `y`,
`Σ_{z∈K} ⟨z - x, u⟩^{2p}` differs from the **source's even trinomial sum**
`Σ_{z∈K} Σ_{a+b+c=p} (2p;2a,2b,2c) ⟨x,u⟩^{2a}⟨z-y,u⟩^{2b}⟨y,u⟩^{2c}`
by at most `2 Σ_{z∈K} (|⟨x,u⟩| + |⟨z-y,u⟩| + |⟨y,u⟩|)^{2p}`. -/
theorem abs_lattice_sum_pow_sub_evenTri_le {d : ℕ} (K : Finset (Fin d → ℤ))
    (u : Fin d → ℝ) (x y : Fin d → ℤ) (p : ℕ) :
    |(∑ z ∈ K, (spDot (z - x) u) ^ (2 * p)) -
        ∑ z ∈ K, evenTri (spDot x u) (spDot (z - y) u) (spDot y u) p| ≤
      2 * ∑ z ∈ K, (|spDot x u| + |spDot (z - y) u| + |spDot y u|) ^ (2 * p) := by
  have hpt : ∀ z : Fin d → ℤ,
      (spDot (z - x) u) ^ (2 * p) =
        (-spDot x u + spDot (z - y) u + spDot y u) ^ (2 * p) := by
    intro z
    exact congrArg (fun t => t ^ (2 * p)) (spDot_sub_eq_neg_add_add x y z u)
  have hsum : (∑ z ∈ K, (spDot (z - x) u) ^ (2 * p)) =
      ∑ z ∈ K, (-spDot x u + spDot (z - y) u + spDot y u) ^ (2 * p) :=
    Finset.sum_congr rfl fun z _ => hpt z
  have hrewrite : (∑ z ∈ K, evenTri (spDot x u) (spDot (z - y) u) (spDot y u) p) =
      ∑ z ∈ K, evenTri (-spDot x u) (spDot (z - y) u) (spDot y u) p :=
    Finset.sum_congr rfl fun z _ => (evenTri_neg_left (spDot x u) (spDot (z - y) u)
      (spDot y u) p).symm
  rw [hsum, hrewrite]
  refine (abs_finset_sum_pow_sub_evenTri_le K (fun z => spDot (z - y) u)
    (-spDot x u) (spDot y u) p).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine Finset.sum_le_sum fun z _ => ?_
  rw [abs_neg]

/-! ## §3 The source quantities of Lemma I.5.18 at the actual cutoff law -/

namespace SourceModelData

open PercLib.CriticalLRP.Orchestration

/-- `∫_B ⟨y,u⟩^{2c} dy` over the source unit ball `B = {ρ ≤ 1}`. -/
noncomputable def sourceBallPow (M : SourceModelData) (u : Fin M.d → ℝ) (c : ℕ) : ℝ :=
  ∫ y in PercLib.CriticalLRP.Orchestration.M2.DirectionalCovariance.sourceUnitBall M.S,
    (PercLib.CriticalLRP.Orchestration.M2.dot y u) ^ (2 * c)

/-- The paper's `E_{βc,r}[Σ_{x∈K}⟨x,u⟩^{2p}]` as a real number. -/
noncomputable def higherMoment (M : SourceModelData) (p : ℕ) (r : ℝ)
    (u : Fin M.d → ℝ) : ℝ :=
  (PercLib.CriticalLRP.Orchestration.M2.displacementMoment M p r u).toReal

/-- The second summand of (I.5.18), i.e. the trinomial sum with the two excluded
multi-indices `(p,0,0)` and `(0,p,0)`:
`Σ_{a+b+c=p} (2p;2a,2b,2c) E[Σ⟨x,u⟩^{2a}] E_r[Σ⟨x,u⟩^{2b}] r^{2c}∫_B⟨y,u⟩^{2c}dy`.
At `a = 0` or `b = 0` the factor is `E_r|K|`, which is exactly `higherMoment M 0`. -/
noncomputable def higherTrinomialSum (M : SourceModelData) (p : ℕ) (r : ℝ)
    (u : Fin M.d → ℝ) : ℝ :=
  ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
    if a = p ∨ b = p then 0 else
      triCoeff p a b (p - a - b) * higherMoment M a r u * higherMoment M b r u *
        r ^ (2 * (p - a - b)) * sourceBallPow M u (p - a - b)

/-- The right-hand side of (I.5.18):
`(2α/r) E_r Σ_x⟨x,u⟩^{2p} + βc r^{-α-1}·(trinomial sum)`. -/
noncomputable def higherODERhs (M : SourceModelData) (p : ℕ) (r : ℝ)
    (u : Fin M.d → ℝ) : ℝ :=
  (2 * M.α / r) * higherMoment M p r u +
    (M.betaCrit : ℝ) * r ^ (-M.α - 1) * higherTrinomialSum M p r u

/-- **The statement of Lemma I.5.18** for one direction `u ≠ 0` and one `p ≥ 1`,
at the actual normalized source cutoff law, with the paper's `(HD+)` hypothesis.

The derivative is Mathlib's `deriv`, i.e. the a.e. derivative; the source's
`d/dr` at *every* radius is not available because the cutoff law jumps at the
(countable) corner radii `M.cornerRadii` — the same off-corner correction that
Lemma I.5.8 needs.  `u = 0` is excluded because both sides vanish there and the
source's `∼` convention ("vacuously true") is not a statement about ratios. -/
def Lemma_I_5_18_statement (M : SourceModelData) (p : ℕ) (u : Fin M.d → ℝ) : Prop :=
  1 ≤ p → HDplus M → u ≠ 0 →
    Tendsto (fun r : ℝ => deriv (fun s => higherMoment M p s u) r /
      higherODERhs M p r u) atTop (𝓝 1)

/-- `E_r[Σ_{x∈K}⟨x,u⟩^0] = E_r|K|`, the factor at `a = 0` or `b = 0`. -/
theorem higherMoment_zero (M : SourceModelData) (r : ℝ) (u : Fin M.d → ℝ) :
    higherMoment M 0 r u = (M.cutMoment 1 r).toReal := by
  unfold higherMoment
  rw [PercLib.CriticalLRP.Orchestration.M2.displacementMoment_zero]

end SourceModelData


/-! ## §4 Source-fidelity checks: `p = 1` recovers Lemma I.5.7 -/

namespace SourceModelData

open PercLib.CriticalLRP.Orchestration

/-- **`p = 1` check.**  At `p = 1` the source's trinomial sum collapses to the
single surviving multi-index `(0,0,1)`, giving
`(E_r|K|)² · r² ∫_B⟨y,u⟩² dy`, exactly the second summand of Lemma I.5.7. -/
theorem higherTrinomialSum_one (M : SourceModelData) (r : ℝ) (u : Fin M.d → ℝ) :
    higherTrinomialSum M 1 r u =
      (M.cutMoment 1 r).toReal * (M.cutMoment 1 r).toReal *
        (r ^ 2 * sourceBallPow M u 1) := by
  unfold higherTrinomialSum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    zero_add, higherMoment_zero]
  norm_num [triCoeff]
  ring

/-- **`p = 1` check for the right-hand side of (I.5.18).**  At `p = 1` the
right-hand side of Lemma I.5.18 is
`(2α/r)E_rΣ⟨x,u⟩² + β_c r^{α-1}(E_r|K|)²∫_B⟨y,u⟩²dy`
which is the second summand of Lemma I.5.7, `(α²/β_c)r^{α+1}∫_B⟨y,u⟩²dy`, once
the first-moment normalization `E_r|K| ~ (α/β_c)r^α` is used. -/
theorem higherODERhs_one (M : SourceModelData) (r : ℝ) (u : Fin M.d → ℝ) :
    higherODERhs M 1 r u =
      (2 * M.α / r) * higherMoment M 1 r u +
        (M.betaCrit : ℝ) * r ^ (-M.α - 1) *
          ((M.cutMoment 1 r).toReal * (M.cutMoment 1 r).toReal *
            (r ^ 2 * sourceBallPow M u 1)) := by
  unfold higherODERhs
  rw [higherTrinomialSum_one]

end SourceModelData


/-! ## §5 The weight of the actual model, and the bound on the actual cluster -/

namespace SourceModelData

open PercLib.CriticalLRP.Orchestration

/-- The lattice inner product used in the algebra is the model's own `dot` after
the cast `toVec`. -/
theorem spDot_eq_dot_toVec {d : ℕ} (x : Fin d → ℤ) (u : Fin d → ℝ) :
    spDot x u = PercLib.CriticalLRP.Orchestration.M2.dot
      (PercLib.CriticalLRP.Orchestration.toVec x) u := rfl

/-- **The (I.5.21) trinomial decomposition on the actual cluster of the origin.**
For every configuration `ω` of the source model whose cluster of the origin is
finite, and all `x, y, u, p`, the sum `Σ_{z∈K_0}⟨z-x,u⟩^{2p}` differs from the
source's even trinomial sum by at most
`2 Σ_{z∈K_0}(|⟨x,u⟩| + |⟨z-y,u⟩| + |⟨y,u⟩|)^{2p}`.

This is the integrand-level core of the derivative formula (I.5.21): in the
paper the outer `x` runs over `K_0` and `y` over `B_r(x) \ K_0`. -/
theorem abs_cluster_spatial_pow_sub_evenTri_le (M : SourceModelData)
    (ω : PercLib.CriticalLRP.Config M.V)
    (hK : (PercLib.Percolation.Bond.cluster ω (0 : M.V)).Finite)
    (x y : M.V) (u : Fin M.d → ℝ) (p : ℕ) :
    |(∑ z ∈ hK.toFinset, (spDot (z - x) u) ^ (2 * p)) -
        ∑ z ∈ hK.toFinset,
          evenTri (spDot x u) (spDot (z - y) u) (spDot y u) p| ≤
      2 * ∑ z ∈ hK.toFinset,
        (|spDot x u| + |spDot (z - y) u| + |spDot y u|) ^ (2 * p) :=
  abs_lattice_sum_pow_sub_evenTri_le hK.toFinset u x y p

end SourceModelData


/-! ## §6 Positivity of the source's right-hand side -/

namespace SourceModelData

open PercLib.CriticalLRP.Orchestration

/-- The source ball integral `∫_B⟨y,u⟩^{2c}` is nonnegative. -/
theorem sourceBallPow_nonneg (M : SourceModelData) (u : Fin M.d → ℝ) (c : ℕ) :
    0 ≤ sourceBallPow M u c :=
  integral_nonneg fun _ => by
    rw [mul_comm 2 c, pow_mul]; exact sq_nonneg _

/-- The higher spatial moment is nonnegative by `ENNReal.toReal_nonneg`.
An asymptotic consumer must separately establish
`displacementMoment M p r u ≠ ⊤`; ordinary-moment I.4.20 does not discharge
that displacement-moment finiteness. -/
theorem higherMoment_nonneg (M : SourceModelData) (p : ℕ) (r : ℝ)
    (u : Fin M.d → ℝ) : 0 ≤ higherMoment M p r u :=
  ENNReal.toReal_nonneg

/-- **The trinomial sum of (I.5.18) is nonnegative**, term by term. -/
theorem higherTrinomialSum_nonneg (M : SourceModelData) (p : ℕ) (r : ℝ)
    (u : Fin M.d → ℝ) : 0 ≤ higherTrinomialSum M p r u := by
  unfold higherTrinomialSum
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  by_cases hab : a = p ∨ b = p
  · rw [ite_eq_left hab]
  · rw [ite_eq_right hab]
    have h1 := triCoeff_nonneg p a b (p - a - b)
    have h2 := higherMoment_nonneg M a r u
    have h3 := higherMoment_nonneg M b r u
    have h4 : 0 ≤ r ^ (2 * (p - a - b)) := by
      rw [mul_comm 2 (p - a - b), pow_mul]; exact sq_nonneg _
    have h5 := sourceBallPow_nonneg M u (p - a - b)
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4) h5

/-- The right-hand side of (I.5.18) is nonnegative whenever `r > 0`, `α > 0`. -/
theorem higherODERhs_nonneg (M : SourceModelData) {r : ℝ} (hr : 0 < r)
    (p : ℕ) (u : Fin M.d → ℝ) (hα : 0 < M.α) : 0 ≤ higherODERhs M p r u := by
  unfold higherODERhs
  refine add_nonneg ?_ ?_
  · exact mul_nonneg (div_nonneg (by positivity) hr.le) (higherMoment_nonneg M p r u)
  · exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hr.le _))
      (higherTrinomialSum_nonneg M p r u)


/-- **Strict positivity of the source ball integral** for a nonzero direction:
`∫_B⟨y,u⟩^{2c} > 0`.  The integrand is continuous and nonnegative and is
strictly positive at the interior point `(2ρ(u))⁻¹ • u`. -/
theorem sourceBallPow_pos (M : SourceModelData) {u : Fin M.d → ℝ} (hu : u ≠ 0)
    (c : ℕ) : 0 < sourceBallPow M u c := by
  have hρu : 0 < M.S.ρ u := M.S.ρ_pos u hu
  set t : ℝ := (2 * M.S.ρ u)⁻¹ with ht
  have htpos : 0 < t := by rw [ht]; positivity
  have hρtu : M.S.ρ (t • u) < 1 := by
    rw [M.S.ρ_smul, abs_of_pos htpos, ht, inv_mul_eq_div,
      div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * M.S.ρ u)]
    linarith
  have hval : PercLib.CriticalLRP.Orchestration.M2.dot (t • u) u
      = t * PercLib.CriticalLRP.Orchestration.M2.dot u u := by
    simp only [PercLib.CriticalLRP.Orchestration.M2.dot, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hpos : 0 < PercLib.CriticalLRP.Orchestration.M2.dot (t • u) u := by
    rw [hval]
    exact mul_pos htpos
      (PercLib.CriticalLRP.Orchestration.M2.DirectionalCovariance.dot_self_pos hu)
  refine PercLib.CriticalLRP.Orchestration.M2.DirectionalCovariance.sourceUnitBall_integral_pos
    M.S M.hd ?_ (fun y => ?_) hρtu ?_
  · exact (by unfold PercLib.CriticalLRP.Orchestration.M2.dot; fun_prop :
      Continuous fun y : Fin M.d → ℝ =>
        (PercLib.CriticalLRP.Orchestration.M2.dot y u) ^ (2 * c))
  · rw [mul_comm 2 c, pow_mul]; exact sq_nonneg _
  · rw [mul_comm 2 c, pow_mul]
    exact pow_pos (pow_pos hpos c) 2

/-- **The source's trinomial sum is strictly positive** as soon as `p ≥ 1`, `r > 0`,
the first moment `E_r|K|` is positive and `∫_B⟨y,u⟩^{2p} > 0`: the surviving
multi-index `(0,0,p)` of (I.5.18) contributes
`(E_r|K|)² r^{2p} ∫_B⟨y,u⟩^{2p}`, which is strictly positive. -/
theorem higherTrinomialSum_pos (M : SourceModelData) {p : ℕ} (hp : 1 ≤ p) {r : ℝ}
    (hr : 0 < r) {u : Fin M.d → ℝ}
    (h0 : 0 < higherMoment M 0 r u) (hB : 0 < sourceBallPow M u p) :
    0 < higherTrinomialSum M p r u := by
  have hterm_nonneg : ∀ (a b : ℕ), a ∈ Finset.range (p + 1) → b ∈ Finset.range (p + 1 - a) →
      0 ≤ (if a = p ∨ b = p then (0 : ℝ)
        else triCoeff p a b (p - a - b) * higherMoment M a r u * higherMoment M b r u *
          r ^ (2 * (p - a - b)) * sourceBallPow M u (p - a - b)) := by
    intro a b _ _
    by_cases hab : a = p ∨ b = p
    · rw [ite_eq_left hab]
    · rw [ite_eq_right hab]
      have h1 := triCoeff_nonneg p a b (p - a - b)
      have h2 := higherMoment_nonneg M a r u
      have h3 := higherMoment_nonneg M b r u
      have h4 : 0 ≤ r ^ (2 * (p - a - b)) := by
        rw [mul_comm 2 (p - a - b), pow_mul]; exact sq_nonneg _
      have h5 := sourceBallPow_nonneg M u (p - a - b)
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4) h5
  have hinner_nonneg : ∀ a ∈ Finset.range (p + 1),
      0 ≤ ∑ b ∈ Finset.range (p + 1 - a),
        (if a = p ∨ b = p then (0 : ℝ)
          else triCoeff p a b (p - a - b) * higherMoment M a r u * higherMoment M b r u *
            r ^ (2 * (p - a - b)) * sourceBallPow M u (p - a - b)) :=
    fun a ha => Finset.sum_nonneg fun b hb => hterm_nonneg a b ha hb
  have hz : (0 : ℕ) ∈ Finset.range (p + 1) := by
    simp only [Finset.mem_range]; omega
  have hinner_pos : 0 < ∑ b ∈ Finset.range (p + 1 - 0),
      (if (0 : ℕ) = p ∨ b = p then (0 : ℝ)
        else triCoeff p 0 b (p - 0 - b) * higherMoment M 0 r u * higherMoment M b r u *
          r ^ (2 * (p - 0 - b)) * sourceBallPow M u (p - 0 - b)) := by
    refine Finset.sum_pos' (fun b hb => hterm_nonneg 0 b hz hb)
      ⟨0, by simp only [Finset.mem_range]; omega, ?_⟩
    rw [ite_eq_right (by omega : ¬ ((0 : ℕ) = p ∨ (0 : ℕ) = p))]
    have hsub : p - 0 - 0 = p := by omega
    rw [hsub]
    have hc : triCoeff p 0 0 p = 1 := by
      unfold triCoeff
      simp only [Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
      have hfac : ((Nat.factorial (2 * p) : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero (2 * p)
      rw [one_mul]
      exact div_self hfac
    rw [hc]
    have hrp : 0 < r ^ (2 * p) := by
      rw [mul_comm 2 p, pow_mul]
      exact pow_pos (pow_pos hr p) 2
    have := mul_pos (mul_pos (mul_pos (mul_pos one_pos h0) h0) hrp) hB
    simpa using this
  unfold higherTrinomialSum
  exact Finset.sum_pos' hinner_nonneg ⟨0, hz, hinner_pos⟩

end SourceModelData

end PercLib.CriticalLRP.I518
