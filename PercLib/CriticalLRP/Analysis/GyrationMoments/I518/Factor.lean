/-
Direction B (swarm `smx6qbmks`, member `m2`): the **factorisation of the leading
trinomial sum** of Lemma I.5.18.

The even trinomial part of `⟨z-x,u⟩^{2p}` (see `Trinomial.lean`) factorises over
the two clusters `x ∈ K` and `z ∈ K_y`:

  Σ_{x∈K} Σ_{z∈K_y} evenTri(⟨x,u⟩, ⟨z-y,u⟩, ⟨y,u⟩) p
    = Σ_{a+b+c=p} (2p;2a,2b,2c) (Σ_{x∈K}⟨x,u⟩^{2a}) (Σ_{z∈K_y}⟨z-y,u⟩^{2b}) ⟨y,u⟩^{2c} ,

which is exactly the product structure of the second summand of (I.5.18) (the
paper's `E_r[Σ_{x∈K}⟨x,u⟩^{2a}] · E_r[Σ_{x∈K}⟨x,u⟩^{2b}] · r^{2c}∫_B⟨y,u⟩^{2c}`,
before the decorrelation step replaces the joint expectation by the product).

This file proves the factorisation for arbitrary finite clusters, arbitrary
`p`, arbitrary `u`, and its lattice instantiation.
-/

module
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I518.Defs

@[expose] public section

namespace PercLib.CriticalLRP.I518

open Finset

/-! ## §1 Factorisation of the even trinomial sum over two clusters -/

/-- **The leading trinomial sum factorises over the two clusters.** -/
theorem sum_evenTri_factor {ι κ : Type*} (K : Finset ι) (Ky : Finset κ)
    (A : ι → ℝ) (B : κ → ℝ) (C : ℝ) (p : ℕ) :
    (∑ x ∈ K, ∑ z ∈ Ky, evenTri (A x) (B z) C p) =
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
        triCoeff p a b (p - a - b) * (∑ x ∈ K, A x ^ (2 * a)) *
          (∑ z ∈ Ky, B z ^ (2 * b)) * C ^ (2 * (p - a - b)) := by
  -- Step 1: expand the inner product of sums on the right-hand side.
  have hR : (∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
        triCoeff p a b (p - a - b) * (∑ x ∈ K, A x ^ (2 * a)) *
          (∑ z ∈ Ky, B z ^ (2 * b)) * C ^ (2 * (p - a - b))) =
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a), ∑ x ∈ K, ∑ z ∈ Ky,
        triCoeff p a b (p - a - b) * A x ^ (2 * a) * B z ^ (2 * b) *
          C ^ (2 * (p - a - b)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [show ((triCoeff p a b (p - a - b) * ∑ x ∈ K, A x ^ (2 * a)) *
          ∑ z ∈ Ky, B z ^ (2 * b)) * C ^ (2 * (p - a - b))
        = (triCoeff p a b (p - a - b) * C ^ (2 * (p - a - b))) *
            ((∑ x ∈ K, A x ^ (2 * a)) * (∑ z ∈ Ky, B z ^ (2 * b))) from by ring]
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  rw [hR]
  -- Step 2: commute the two cluster sums past the two index sums.
  have hL : (∑ x ∈ K, ∑ z ∈ Ky, evenTri (A x) (B z) C p) =
      ∑ x ∈ K, ∑ z ∈ Ky, ∑ a ∈ Finset.range (p + 1),
        ∑ b ∈ Finset.range (p + 1 - a),
        triCoeff p a b (p - a - b) * A x ^ (2 * a) * B z ^ (2 * b) *
          C ^ (2 * (p - a - b)) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    unfold evenTri
    rfl
  rw [hL]
  -- Σ_x Σ_z Σ_a Σ_b → Σ_a Σ_b Σ_x Σ_z, in four commutations.
  have hA : (∑ x ∈ K, ∑ z ∈ Ky, ∑ a ∈ Finset.range (p + 1),
        ∑ b ∈ Finset.range (p + 1 - a),
        triCoeff p a b (p - a - b) * A x ^ (2 * a) * B z ^ (2 * b) *
          C ^ (2 * (p - a - b))) =
      ∑ x ∈ K, ∑ a ∈ Finset.range (p + 1), ∑ z ∈ Ky,
        ∑ b ∈ Finset.range (p + 1 - a),
        triCoeff p a b (p - a - b) * A x ^ (2 * a) * B z ^ (2 * b) *
          C ^ (2 * (p - a - b)) :=
    Finset.sum_congr rfl fun x _ =>
      Finset.sum_comm (s := Ky) (t := Finset.range (p + 1))
        (f := fun z a => ∑ b ∈ Finset.range (p + 1 - a),
          triCoeff p a b (p - a - b) * A x ^ (2 * a) * B z ^ (2 * b) *
            C ^ (2 * (p - a - b)))
  rw [hA]
  have hB : (∑ x ∈ K, ∑ a ∈ Finset.range (p + 1), ∑ z ∈ Ky,
        ∑ b ∈ Finset.range (p + 1 - a),
        triCoeff p a b (p - a - b) * A x ^ (2 * a) * B z ^ (2 * b) *
          C ^ (2 * (p - a - b))) =
      ∑ a ∈ Finset.range (p + 1), ∑ x ∈ K, ∑ z ∈ Ky,
        ∑ b ∈ Finset.range (p + 1 - a),
        triCoeff p a b (p - a - b) * A x ^ (2 * a) * B z ^ (2 * b) *
          C ^ (2 * (p - a - b)) :=
    Finset.sum_comm (s := K) (t := Finset.range (p + 1))
      (f := fun x a => ∑ z ∈ Ky, ∑ b ∈ Finset.range (p + 1 - a),
        triCoeff p a b (p - a - b) * A x ^ (2 * a) * B z ^ (2 * b) *
          C ^ (2 * (p - a - b)))
  rw [hB]
  have hC : ∀ a ∈ Finset.range (p + 1),
      (∑ x ∈ K, ∑ z ∈ Ky, ∑ b ∈ Finset.range (p + 1 - a),
        triCoeff p a b (p - a - b) * A x ^ (2 * a) * B z ^ (2 * b) *
          C ^ (2 * (p - a - b))) =
      ∑ x ∈ K, ∑ b ∈ Finset.range (p + 1 - a), ∑ z ∈ Ky,
        triCoeff p a b (p - a - b) * A x ^ (2 * a) * B z ^ (2 * b) *
          C ^ (2 * (p - a - b)) :=
    fun a _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_comm (s := Ky) (t := Finset.range (p + 1 - a))
        (f := fun z b => triCoeff p a b (p - a - b) * A x ^ (2 * a) * B z ^ (2 * b) *
          C ^ (2 * (p - a - b)))
  rw [Finset.sum_congr rfl hC]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Finset.sum_comm (s := K) (t := Finset.range (p + 1 - a))
    (f := fun x b => ∑ z ∈ Ky,
      triCoeff p a b (p - a - b) * A x ^ (2 * a) * B z ^ (2 * b) *
        C ^ (2 * (p - a - b)))

/-! ## §2 The lattice instantiation -/

/-- The factorisation on `Z^d` with the source's inner products: the even
trinomial part summed over `x ∈ K`, `z ∈ K_y` is the source's product of the
three cluster factors. -/
theorem lattice_sum_evenTri_factor {d : ℕ} (K Ky : Finset (Fin d → ℤ))
    (u : Fin d → ℝ) (y : Fin d → ℤ) (p : ℕ) :
    (∑ x ∈ K, ∑ z ∈ Ky, evenTri (spDot x u) (spDot (z - y) u) (spDot y u) p) =
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
        triCoeff p a b (p - a - b) * (∑ x ∈ K, (spDot x u) ^ (2 * a)) *
          (∑ z ∈ Ky, (spDot (z - y) u) ^ (2 * b)) * (spDot y u) ^ (2 * (p - a - b)) :=
  sum_evenTri_factor K Ky (fun x => spDot x u) (fun z => spDot (z - y) u) (spDot y u) p

/-- **The full integrand-level shape of (I.5.21).**  For finite clusters `K`,
`K_y`, the sum `Σ_{x∈K}Σ_{z∈K_y}⟨z-x,u⟩^{2p}` equals the source's factorised
trinomial sum plus an odd remainder bounded by
`2 Σ_{x∈K}Σ_{z∈K_y}(|⟨x,u⟩|+|⟨z-y,u⟩|+|⟨y,u⟩|)^{2p}`. -/
theorem lattice_trinomial_decomposition {d : ℕ} (K Ky : Finset (Fin d → ℤ))
    (u : Fin d → ℝ) (y : Fin d → ℤ) (p : ℕ) :
    |(∑ x ∈ K, ∑ z ∈ Ky, (spDot (z - x) u) ^ (2 * p)) -
        ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
          triCoeff p a b (p - a - b) * (∑ x ∈ K, (spDot x u) ^ (2 * a)) *
            (∑ z ∈ Ky, (spDot (z - y) u) ^ (2 * b)) *
              (spDot y u) ^ (2 * (p - a - b))| ≤
      2 * ∑ x ∈ K, ∑ z ∈ Ky,
        (|spDot x u| + |spDot (z - y) u| + |spDot y u|) ^ (2 * p) := by
  rw [← lattice_sum_evenTri_factor]
  -- sum over `x` of the per-`z` bound
  have hstep : ∀ x ∈ K,
      |(∑ z ∈ Ky, (spDot (z - x) u) ^ (2 * p)) -
          ∑ z ∈ Ky, evenTri (spDot x u) (spDot (z - y) u) (spDot y u) p| ≤
        2 * ∑ z ∈ Ky, (|spDot x u| + |spDot (z - y) u| + |spDot y u|) ^ (2 * p) :=
    fun x _ => abs_lattice_sum_pow_sub_evenTri_le Ky u x y p
  have hdiff : (∑ x ∈ K, ∑ z ∈ Ky, (spDot (z - x) u) ^ (2 * p)) -
        ∑ x ∈ K, ∑ z ∈ Ky, evenTri (spDot x u) (spDot (z - y) u) (spDot y u) p =
      ∑ x ∈ K, ((∑ z ∈ Ky, (spDot (z - x) u) ^ (2 * p)) -
        ∑ z ∈ Ky, evenTri (spDot x u) (spDot (z - y) u) (spDot y u) p) := by
    rw [Finset.sum_sub_distrib]
  rw [hdiff]
  calc |∑ x ∈ K, ((∑ z ∈ Ky, (spDot (z - x) u) ^ (2 * p)) -
          ∑ z ∈ Ky, evenTri (spDot x u) (spDot (z - y) u) (spDot y u) p)|
      ≤ ∑ x ∈ K, |(∑ z ∈ Ky, (spDot (z - x) u) ^ (2 * p)) -
          ∑ z ∈ Ky, evenTri (spDot x u) (spDot (z - y) u) (spDot y u) p| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ K, 2 * ∑ z ∈ Ky,
          (|spDot x u| + |spDot (z - y) u| + |spDot y u|) ^ (2 * p) :=
        Finset.sum_le_sum hstep
    _ = 2 * ∑ x ∈ K, ∑ z ∈ Ky,
          (|spDot x u| + |spDot (z - y) u| + |spDot y u|) ^ (2 * p) := by
        rw [Finset.mul_sum]


/-! ## §3 The `B_r`-summed form: the two groups of (I.5.21) verbatim -/

/-- **The two groups of (I.5.21), summed over the ball.**  For a finite cluster
`K` (the root cluster), a family of finite clusters `K_y`, and a finite set `S`
of displacements (the paper's `B_r`), the sum `Σ_{y∈S}Σ_{x∈K}Σ_{z∈K_y}⟨z-x,u⟩^{2p}`
equals the source's factorised trinomial group

`Σ_{y∈S} Σ_{a+b+c=p} (2p;2a,2b,2c) (Σ_{x∈K}⟨x,u⟩^{2a}) (Σ_{z∈K_y}⟨z-y,u⟩^{2b}) ⟨y,u⟩^{2c}`

up to the odd group, which is bounded by
`2 Σ_{y∈S}Σ_{x∈K}Σ_{z∈K_y}(|⟨x,u⟩|+|⟨z-y,u⟩|+|⟨y,u⟩|)^{2p}`.

In the proof of Lemma I.5.18 the outer `Σ_{y∈S}` carries the indicator
`1(y ∉ K)` and the weight `⟨y,u⟩^{2c}` of the third factor; those are
multiplicative and do not enter the algebra. -/
theorem lattice_trinomial_decomposition_sum {d : ℕ} (K : Finset (Fin d → ℤ))
    (Ky : (Fin d → ℤ) → Finset (Fin d → ℤ)) (S : Finset (Fin d → ℤ))
    (u : Fin d → ℝ) (p : ℕ) :
    |(∑ y ∈ S, ∑ x ∈ K, ∑ z ∈ Ky y, (spDot (z - x) u) ^ (2 * p)) -
        ∑ y ∈ S, ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
          triCoeff p a b (p - a - b) * (∑ x ∈ K, (spDot x u) ^ (2 * a)) *
            (∑ z ∈ Ky y, (spDot (z - y) u) ^ (2 * b)) *
              (spDot y u) ^ (2 * (p - a - b))| ≤
      2 * ∑ y ∈ S, ∑ x ∈ K, ∑ z ∈ Ky y,
        (|spDot x u| + |spDot (z - y) u| + |spDot y u|) ^ (2 * p) := by
  have hstep : ∀ y ∈ S,
      |(∑ x ∈ K, ∑ z ∈ Ky y, (spDot (z - x) u) ^ (2 * p)) -
          ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
            triCoeff p a b (p - a - b) * (∑ x ∈ K, (spDot x u) ^ (2 * a)) *
              (∑ z ∈ Ky y, (spDot (z - y) u) ^ (2 * b)) *
                (spDot y u) ^ (2 * (p - a - b))| ≤
        2 * ∑ x ∈ K, ∑ z ∈ Ky y,
          (|spDot x u| + |spDot (z - y) u| + |spDot y u|) ^ (2 * p) :=
    fun y _ => lattice_trinomial_decomposition K (Ky y) u y p
  have hdiff : (∑ y ∈ S, ∑ x ∈ K, ∑ z ∈ Ky y, (spDot (z - x) u) ^ (2 * p)) -
        ∑ y ∈ S, ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
          triCoeff p a b (p - a - b) * (∑ x ∈ K, (spDot x u) ^ (2 * a)) *
            (∑ z ∈ Ky y, (spDot (z - y) u) ^ (2 * b)) *
              (spDot y u) ^ (2 * (p - a - b)) =
      ∑ y ∈ S, ((∑ x ∈ K, ∑ z ∈ Ky y, (spDot (z - x) u) ^ (2 * p)) -
        ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
          triCoeff p a b (p - a - b) * (∑ x ∈ K, (spDot x u) ^ (2 * a)) *
            (∑ z ∈ Ky y, (spDot (z - y) u) ^ (2 * b)) *
              (spDot y u) ^ (2 * (p - a - b))) := by
    rw [Finset.sum_sub_distrib]
  rw [hdiff]
  calc |∑ y ∈ S, ((∑ x ∈ K, ∑ z ∈ Ky y, (spDot (z - x) u) ^ (2 * p)) -
          ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
            triCoeff p a b (p - a - b) * (∑ x ∈ K, (spDot x u) ^ (2 * a)) *
              (∑ z ∈ Ky y, (spDot (z - y) u) ^ (2 * b)) *
                (spDot y u) ^ (2 * (p - a - b)))|
      ≤ ∑ y ∈ S, |(∑ x ∈ K, ∑ z ∈ Ky y, (spDot (z - x) u) ^ (2 * p)) -
          ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
            triCoeff p a b (p - a - b) * (∑ x ∈ K, (spDot x u) ^ (2 * a)) *
              (∑ z ∈ Ky y, (spDot (z - y) u) ^ (2 * b)) *
                (spDot y u) ^ (2 * (p - a - b))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y ∈ S, 2 * ∑ x ∈ K, ∑ z ∈ Ky y,
          (|spDot x u| + |spDot (z - y) u| + |spDot y u|) ^ (2 * p) :=
        Finset.sum_le_sum hstep
    _ = 2 * ∑ y ∈ S, ∑ x ∈ K, ∑ z ∈ Ky y,
          (|spDot x u| + |spDot (z - y) u| + |spDot y u|) ^ (2 * p) := by
        rw [Finset.mul_sum]


/-! ## §4 Source-fidelity checks -/

/-- **`p = 1` recovers the three-term structure of (I.5.3).**  At `p = 1` the
factorised trinomial group collapses to the paper's second-moment identity

`Σ_{x∈K}Σ_{z∈K_y}⟨z-x,u⟩² = |K_y| Σ_{x∈K}⟨x,u⟩² + |K| Σ_{z∈K_y}⟨z-y,u⟩² + |K||K_y|⟨y,u⟩²`,

i.e. the trinomial expansion of the source's first display in the proof of
Lemma I.5.7 (paper eq. (I.5.3)) with the three terms `|K_y|⟨y,u⟩²`,
`|K|⟨z-y,u⟩²` and `|K||K_y|⟨y,u⟩²`. -/
theorem sum_evenTri_factor_one {ι κ : Type*} (K : Finset ι) (Ky : Finset κ)
    (A : ι → ℝ) (B : κ → ℝ) (C : ℝ) :
    (∑ x ∈ K, ∑ z ∈ Ky, evenTri (A x) (B z) C 1) =
      (Ky.card : ℝ) * (∑ x ∈ K, A x ^ 2) + (K.card : ℝ) * (∑ z ∈ Ky, B z ^ 2) +
        (K.card : ℝ) * (Ky.card : ℝ) * C ^ 2 := by
  have h1 : (∑ x ∈ K, ∑ _z ∈ Ky, A x ^ 2) = (Ky.card : ℝ) * ∑ x ∈ K, A x ^ 2 := by
    have hinner : ∀ x : ι, (∑ _z ∈ Ky, A x ^ 2) = (Ky.card : ℝ) * A x ^ 2 := by
      intro x
      rw [Finset.sum_const, nsmul_eq_mul]
    simp only [hinner]
    rw [← Finset.mul_sum]
  have h2 : (∑ _x ∈ K, ∑ z ∈ Ky, B z ^ 2) = (K.card : ℝ) * ∑ z ∈ Ky, B z ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have h3 : (∑ _x ∈ K, ∑ _z ∈ Ky, C ^ 2) = (K.card : ℝ) * (Ky.card : ℝ) * C ^ 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  calc (∑ x ∈ K, ∑ z ∈ Ky, evenTri (A x) (B z) C 1)
      = ∑ x ∈ K, ∑ z ∈ Ky, (A x ^ 2 + B z ^ 2 + C ^ 2) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => evenTri_one ..
    _ = ∑ x ∈ K, ((∑ z ∈ Ky, A x ^ 2) + (∑ z ∈ Ky, B z ^ 2) + (∑ z ∈ Ky, C ^ 2)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = (∑ x ∈ K, ∑ z ∈ Ky, A x ^ 2) + (∑ x ∈ K, ∑ z ∈ Ky, B z ^ 2) +
          (∑ x ∈ K, ∑ z ∈ Ky, C ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = (Ky.card : ℝ) * (∑ x ∈ K, A x ^ 2) + (K.card : ℝ) * (∑ z ∈ Ky, B z ^ 2) +
          (K.card : ℝ) * (Ky.card : ℝ) * C ^ 2 := by
        rw [h1, h2, h3]

/-- **Weighted form of the two groups of (I.5.21).**  The paper's outer sum over
`y ∈ B_r` carries the nonnegative weight `⟨y,u⟩^{2c} 1(y ∉ K)`; it is
multiplicative and does not enter the algebra.  For any weight `w : V → ℝ`,

`|Σ_y w y (F y - G y)| ≤ Σ_y |w y| |F y - G y| ≤ 2 Σ_y |w y| (odd majorant y)`. -/
theorem lattice_trinomial_decomposition_weighted {d : ℕ} (K : Finset (Fin d → ℤ))
    (Ky : (Fin d → ℤ) → Finset (Fin d → ℤ)) (S : Finset (Fin d → ℤ))
    (u : Fin d → ℝ) (w : (Fin d → ℤ) → ℝ) (p : ℕ) :
    |(∑ y ∈ S, w y * ∑ x ∈ K, ∑ z ∈ Ky y, (spDot (z - x) u) ^ (2 * p)) -
        ∑ y ∈ S, w y * ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
          triCoeff p a b (p - a - b) * (∑ x ∈ K, (spDot x u) ^ (2 * a)) *
            (∑ z ∈ Ky y, (spDot (z - y) u) ^ (2 * b)) *
              (spDot y u) ^ (2 * (p - a - b))| ≤
      2 * ∑ y ∈ S, |w y| * ∑ x ∈ K, ∑ z ∈ Ky y,
        (|spDot x u| + |spDot (z - y) u| + |spDot y u|) ^ (2 * p) := by
  have hsub : (∑ y ∈ S, w y * ∑ x ∈ K, ∑ z ∈ Ky y, (spDot (z - x) u) ^ (2 * p)) -
        ∑ y ∈ S, w y * ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
          triCoeff p a b (p - a - b) * (∑ x ∈ K, (spDot x u) ^ (2 * a)) *
            (∑ z ∈ Ky y, (spDot (z - y) u) ^ (2 * b)) *
              (spDot y u) ^ (2 * (p - a - b)) =
      ∑ y ∈ S, (w y * ∑ x ∈ K, ∑ z ∈ Ky y, (spDot (z - x) u) ^ (2 * p) -
        w y * ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
          triCoeff p a b (p - a - b) * (∑ x ∈ K, (spDot x u) ^ (2 * a)) *
            (∑ z ∈ Ky y, (spDot (z - y) u) ^ (2 * b)) *
              (spDot y u) ^ (2 * (p - a - b))) := by
    rw [← Finset.sum_sub_distrib]
  rw [hsub]
  calc |∑ y ∈ S, (w y * ∑ x ∈ K, ∑ z ∈ Ky y, (spDot (z - x) u) ^ (2 * p) -
        w y * ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
          triCoeff p a b (p - a - b) * (∑ x ∈ K, (spDot x u) ^ (2 * a)) *
            (∑ z ∈ Ky y, (spDot (z - y) u) ^ (2 * b)) *
              (spDot y u) ^ (2 * (p - a - b)))|
      ≤ ∑ y ∈ S, |w y * ∑ x ∈ K, ∑ z ∈ Ky y, (spDot (z - x) u) ^ (2 * p) -
        w y * ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
          triCoeff p a b (p - a - b) * (∑ x ∈ K, (spDot x u) ^ (2 * a)) *
            (∑ z ∈ Ky y, (spDot (z - y) u) ^ (2 * b)) *
              (spDot y u) ^ (2 * (p - a - b))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y ∈ S, |w y| * (2 * ∑ x ∈ K, ∑ z ∈ Ky y,
          (|spDot x u| + |spDot (z - y) u| + |spDot y u|) ^ (2 * p)) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [← mul_sub, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact lattice_trinomial_decomposition K (Ky y) u y p
    _ = 2 * ∑ y ∈ S, |w y| * ∑ x ∈ K, ∑ z ∈ Ky y,
          (|spDot x u| + |spDot (z - y) u| + |spDot y u|) ^ (2 * p) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring

end PercLib.CriticalLRP.I518
