/-
Direction B (swarm `smx6qbmks`, member `m2`): Lemma I.5.18 of
T. Hutchcroft, *Critical long-range percolation I: High effective dimension*,
arXiv:2508.18807v1.

This file contains the **pure algebra** of the trinomial expansion (I.5.21) of
the proof of Lemma I.5.18 (supplied PDF p. 73).

The paper writes `z - x = (z - y) + (y - 0) + (0 - x)` and expands
`⟨z - x, u⟩^{2p}`.  Only the *even* exponent splits survive in the leading
trinomial sum, with coefficient `(2p)! / ((2a)!(2b)!(2c)!)` for `a + b + c = p`;
the remaining (odd) splits are the terms the paper bounds by the BK/tree
inequality.  The reason only even splits appear is a *reflection* identity: the
even part of the multinomial expansion is the average of the eight signed
versions `(±A ± B ± C)^{2p}`.

Everything here is elementary real algebra; no probabilistic input is used.
-/

module
public import Mathlib

@[expose] public section

namespace PercLib.CriticalLRP.I518

open Finset

/-! ## §1 The source coefficient `(2p choose 2a,2b,2c)` -/

/-- The source trinomial coefficient
`(2p choose 2a, 2b, 2c) = (2p)! / ((2a)! (2b)! (2c)!)`. -/
noncomputable def triCoeff (p a b c : ℕ) : ℝ :=
  ((Nat.factorial (2 * p) : ℕ) : ℝ) /
    (((Nat.factorial (2 * a) : ℕ) : ℝ) * ((Nat.factorial (2 * b) : ℕ) : ℝ) *
      ((Nat.factorial (2 * c) : ℕ) : ℝ))

/-- The binomial coefficient `(n choose k)` as a real number. -/
noncomputable def rchoose (n k : ℕ) : ℝ := ((Nat.choose n k : ℕ) : ℝ)

/-- **Arithmetic core of the trinomial coefficient**: a product of two binomial
coefficients is exactly the source trinomial coefficient. -/
theorem rchoose_mul_rchoose {p a b : ℕ} (hb : a + b ≤ p) :
    rchoose (2 * p) (2 * a) * rchoose (2 * p - 2 * a) (2 * b) =
      triCoeff p a b (p - a - b) := by
  have ha : a ≤ p := by omega
  have h2a : 2 * a ≤ 2 * p := by omega
  have h2b : 2 * b ≤ 2 * p - 2 * a := by omega
  have hc : 2 * (p - a - b) = 2 * p - 2 * a - 2 * b := by omega
  have hfa : (Nat.factorial (2 * p) : ℕ) =
      Nat.choose (2 * p) (2 * a) * Nat.factorial (2 * a) *
        Nat.factorial (2 * p - 2 * a) := by
    have h := Nat.choose_mul_factorial_mul_factorial h2a
    linarith [h]
  have hfb : (Nat.factorial (2 * p - 2 * a) : ℕ) =
      Nat.choose (2 * p - 2 * a) (2 * b) * Nat.factorial (2 * b) *
        Nat.factorial (2 * p - 2 * a - 2 * b) := by
    have h := Nat.choose_mul_factorial_mul_factorial h2b
    linarith [h]
  have h2am : ((Nat.factorial (2 * a) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (2 * a)
  have h2bm : ((Nat.factorial (2 * b) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (2 * b)
  have hd : ((Nat.factorial (2 * p - 2 * a) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (2 * p - 2 * a)
  have hc0 : ((Nat.factorial (2 * p - 2 * a - 2 * b) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (2 * p - 2 * a - 2 * b)
  unfold rchoose triCoeff
  rw [hc, hfa, hfb]
  push_cast
  field_simp

/-! ## §2 The even part of the trinomial expansion -/

/-- The **even trinomial part** of `(A + B + C)^{2p}`:
`∑_{a+b+c=p} (2p)!/((2a)!(2b)!(2c)!) A^{2a} B^{2b} C^{2c}`,
which is exactly the multi-index set appearing in (I.5.18) and (I.5.21). -/
noncomputable def evenTri (A B C : ℝ) (p : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (p + 1 - a),
    triCoeff p a b (p - a - b) * A ^ (2 * a) * B ^ (2 * b) * C ^ (2 * (p - a - b))

/-- The sign character of `Bool`. -/
def sgn : Bool → ℝ
  | true => 1
  | false => -1

theorem sgn_true : sgn true = 1 := rfl

theorem sgn_false : sgn false = -1 := rfl

theorem sgn_pow_even (b : Bool) (k : ℕ) : (sgn b) ^ (2 * k) = 1 := by
  rw [pow_mul]
  cases b <;> simp [sgn]

/-! ## §3 The reflection (parity) identity -/

/-- Reindexing the even elements of `range (n+1)` by `a ↦ 2a`. -/
theorem sum_range_filter_even_two_mul (F : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ (Finset.range (n + 1)).filter Even, F k) =
      ∑ a ∈ Finset.range (n / 2 + 1), F (2 * a) := by
  refine (Finset.sum_bij (s := Finset.range (n / 2 + 1))
    (t := (Finset.range (n + 1)).filter Even) (f := fun a => F (2 * a)) (g := F)
    (i := fun a _ => 2 * a) ?_ ?_ ?_ ?_).symm
  · intro a ha
    have ha' : a < n / 2 + 1 := Finset.mem_range.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), even_two_mul a⟩
  · intro a1 _ a2 _ h
    omega
  · intro b hb
    obtain ⟨hbr, hbe⟩ := Finset.mem_filter.mp hb
    have hblt : b < n + 1 := Finset.mem_range.mp hbr
    obtain ⟨a, ha⟩ : ∃ a, b = a + a := hbe
    exact ⟨a, Finset.mem_range.mpr (by omega), by omega⟩
  · intro a _
    rfl

/-- **Two-term reflection identity.**  The sum of the two reflected `2m`-th
powers is twice the even part of the expansion. -/
theorem add_pow_add_neg_pow_even (X D : ℝ) (m : ℕ) :
    (X + D) ^ (2 * m) + (-X + D) ^ (2 * m) =
      2 * (∑ a ∈ Finset.range (m + 1),
        rchoose (2 * m) (2 * a) * X ^ (2 * a) * D ^ (2 * m - 2 * a)) := by
  have hpos : (X + D) ^ (2 * m) =
      ∑ k ∈ Finset.range (2 * m + 1), X ^ k * D ^ (2 * m - k) * rchoose (2 * m) k := by
    simpa only [rchoose] using add_pow X D (2 * m)
  have hneg : (-X + D) ^ (2 * m) =
      ∑ k ∈ Finset.range (2 * m + 1), (-X) ^ k * D ^ (2 * m - k) * rchoose (2 * m) k := by
    simpa only [rchoose] using add_pow (-X) D (2 * m)
  have hterm : ∀ k ∈ Finset.range (2 * m + 1),
      X ^ k * D ^ (2 * m - k) * rchoose (2 * m) k +
        (-X) ^ k * D ^ (2 * m - k) * rchoose (2 * m) k =
      (if Even k then 2 * (rchoose (2 * m) k * X ^ k * D ^ (2 * m - k)) else 0) := by
    intro k _
    by_cases hk : Even k
    · rw [ite_eq_left hk, hk.neg_pow]
      ring
    · rw [ite_eq_right hk]
      have ho : Odd k := Nat.not_even_iff_odd.mp hk
      rw [ho.neg_pow]
      ring
  rw [hpos, hneg, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl hterm, ← Finset.sum_filter, sum_range_filter_even_two_mul]
  rw [show 2 * m / 2 = m by omega, Finset.mul_sum]

/-- **The reflection formula for the signed average.**  Summing
`(±X + D)^{2m}` over the two signs. -/
theorem sum_bool_add_pow (X D : ℝ) (m : ℕ) :
    (∑ i : Bool, (sgn i * X + D) ^ (2 * m)) =
      2 * (∑ a ∈ Finset.range (m + 1),
        rchoose (2 * m) (2 * a) * X ^ (2 * a) * D ^ (2 * m - 2 * a)) := by
  rw [Fintype.sum_bool, sgn_true, sgn_false]
  simpa using add_pow_add_neg_pow_even X D m

/-- Summing an even power of `±C` over the two signs. -/
theorem sum_bool_sgn_mul_pow (C : ℝ) (k : ℕ) :
    (∑ i : Bool, (sgn i * C) ^ (2 * k)) = 2 * C ^ (2 * k) := by
  rw [Fintype.sum_bool, sgn_true, sgn_false]
  rw [show (-1 : ℝ) * C = -(1 * C) by ring, Even.neg_pow (even_two_mul k)]
  ring


/-! ## §4 The double sign sum (the `a` and `b` indices of the source display) -/

/-- Pulling a constant out of a double `Bool` sum. -/
theorem bool_sum_const_mul (k : ℝ) (g : Bool → Bool → ℝ) :
    (∑ j : Bool, ∑ k' : Bool, k * g j k') = k * (∑ j : Bool, ∑ k' : Bool, g j k') := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (Finset.mul_sum Finset.univ (fun k' => g j k') k).symm

/-- Pulling a constant out of a single `Bool` sum. -/
theorem bool_sum_one_const_mul (k : ℝ) (g : Bool → ℝ) :
    (∑ j : Bool, k * g j) = k * (∑ j : Bool, g j) :=
  (Finset.mul_sum Finset.univ g k).symm

/-- Pulling a constant out of a sum over a range. -/
theorem range_sum_const_mul (k : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    (∑ a ∈ Finset.range n, k * f a) = k * (∑ a ∈ Finset.range n, f a) :=
  (Finset.mul_sum (Finset.range n) f k).symm

/-- **Double reflection identity.**  Summing `(±B ± C)^{2m}` over the four sign
pairs is four times the even binomial part. -/
theorem sum_bool_bool_add_pow (B C : ℝ) (m : ℕ) :
    (∑ j : Bool, ∑ k : Bool, (sgn j * B + sgn k * C) ^ (2 * m)) =
      4 * (∑ b ∈ Finset.range (m + 1),
        rchoose (2 * m) (2 * b) * B ^ (2 * b) * C ^ (2 * m - 2 * b)) := by
  have hstep : ∀ k : Bool,
      (∑ j : Bool, (sgn j * B + sgn k * C) ^ (2 * m)) =
        2 * (∑ b ∈ Finset.range (m + 1),
          rchoose (2 * m) (2 * b) * B ^ (2 * b) * (sgn k * C) ^ (2 * m - 2 * b)) :=
    fun k => sum_bool_add_pow B (sgn k * C) m
  have hinner : ∀ b ∈ Finset.range (m + 1),
      (∑ k : Bool, (sgn k * C) ^ (2 * m - 2 * b)) = 2 * C ^ (2 * m - 2 * b) := by
    intro b hb
    have hb' : b ≤ m := by simpa using hb
    rw [show 2 * m - 2 * b = 2 * (m - b) by omega]
    exact sum_bool_sgn_mul_pow C (m - b)
  have hfactor : ∀ b ∈ Finset.range (m + 1),
      (∑ k : Bool, rchoose (2 * m) (2 * b) * B ^ (2 * b) * (sgn k * C) ^ (2 * m - 2 * b)) =
        rchoose (2 * m) (2 * b) * B ^ (2 * b) *
          (∑ k : Bool, (sgn k * C) ^ (2 * m - 2 * b)) := by
    intro b _
    exact (Finset.mul_sum Finset.univ (fun k => (sgn k * C) ^ (2 * m - 2 * b))
      (rchoose (2 * m) (2 * b) * B ^ (2 * b))).symm
  have hpush : (∑ b ∈ Finset.range (m + 1),
        rchoose (2 * m) (2 * b) * B ^ (2 * b) * (2 * C ^ (2 * m - 2 * b))) =
      2 * (∑ b ∈ Finset.range (m + 1),
        rchoose (2 * m) (2 * b) * B ^ (2 * b) * C ^ (2 * m - 2 * b)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun b _ => by ring)
  calc (∑ j : Bool, ∑ k : Bool, (sgn j * B + sgn k * C) ^ (2 * m))
      = ∑ k : Bool, ∑ j : Bool, (sgn j * B + sgn k * C) ^ (2 * m) := Finset.sum_comm
    _ = ∑ k : Bool, 2 * (∑ b ∈ Finset.range (m + 1),
          rchoose (2 * m) (2 * b) * B ^ (2 * b) * (sgn k * C) ^ (2 * m - 2 * b)) :=
        Finset.sum_congr rfl (fun k _ => hstep k)
    _ = 2 * (∑ k : Bool, ∑ b ∈ Finset.range (m + 1),
          rchoose (2 * m) (2 * b) * B ^ (2 * b) * (sgn k * C) ^ (2 * m - 2 * b)) := by
        rw [bool_sum_one_const_mul]
    _ = 2 * (∑ b ∈ Finset.range (m + 1), ∑ k : Bool,
          rchoose (2 * m) (2 * b) * B ^ (2 * b) * (sgn k * C) ^ (2 * m - 2 * b)) := by
        rw [Finset.sum_comm]
    _ = 2 * (∑ b ∈ Finset.range (m + 1), rchoose (2 * m) (2 * b) * B ^ (2 * b) *
          (∑ k : Bool, (sgn k * C) ^ (2 * m - 2 * b))) := by
        rw [Finset.sum_congr rfl hfactor]
    _ = 2 * (∑ b ∈ Finset.range (m + 1), rchoose (2 * m) (2 * b) * B ^ (2 * b) *
          (2 * C ^ (2 * m - 2 * b))) := by
        rw [Finset.sum_congr rfl (fun b hb => by rw [hinner b hb])]
    _ = 4 * (∑ b ∈ Finset.range (m + 1),
          rchoose (2 * m) (2 * b) * B ^ (2 * b) * C ^ (2 * m - 2 * b)) := by
        rw [hpush]; ring

/-! ## §5 The main trinomial identity -/

/-- Pulling a constant out of a double `Bool` sum (constant on the left). -/
theorem bool_bool_sum_const_mul (c : ℝ) (g : Bool → Bool → ℝ) :
    (∑ j : Bool, ∑ k : Bool, c * g j k) = c * (∑ j : Bool, ∑ k : Bool, g j k) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]

/-- Commuting a double `Bool` sum past a sum over a range. -/
theorem bool_bool_range_sum_comm (g : ℕ → Bool → Bool → ℝ) (n : ℕ) :
    (∑ j : Bool, ∑ k : Bool, ∑ a ∈ Finset.range n, g a j k) =
      ∑ a ∈ Finset.range n, ∑ j : Bool, ∑ k : Bool, g a j k := by
  have h1 : (∑ j : Bool, ∑ k : Bool, ∑ a ∈ Finset.range n, g a j k)
      = ∑ k : Bool, ∑ j : Bool, ∑ a ∈ Finset.range n, g a j k :=
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (j : Bool) (k : Bool) => ∑ a ∈ Finset.range n, g a j k)
  rw [h1]
  have h2 : ∀ k : Bool, (∑ j : Bool, ∑ a ∈ Finset.range n, g a j k)
      = ∑ a ∈ Finset.range n, ∑ j : Bool, g a j k :=
    fun k => Finset.sum_comm (s := Finset.univ) (t := Finset.range n)
      (f := fun (j : Bool) (a : ℕ) => g a j k)
  rw [Finset.sum_congr rfl (fun k _ => h2 k)]
  have h3 : (∑ k : Bool, ∑ a ∈ Finset.range n, ∑ j : Bool, g a j k)
      = ∑ a ∈ Finset.range n, ∑ k : Bool, ∑ j : Bool, g a j k :=
    Finset.sum_comm (s := Finset.univ) (t := Finset.range n)
      (f := fun (k : Bool) (a : ℕ) => ∑ j : Bool, g a j k)
  rw [h3]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (k : Bool) (j : Bool) => g a j k)

/-- **The source trinomial sum is the reflection average.**  For every `p ≥ 0`
and every `A B C : ℝ`,
`∑_{a+b+c=p} (2p)!/((2a)!(2b)!(2c)!) A^{2a}B^{2b}C^{2c}`
equals `(1/8) ∑_{ε₁,ε₂,ε₃ = ±1} (ε₁A + ε₂B + ε₃C)^{2p}`. -/
theorem evenTri_eq_signAvg (A B C : ℝ) (p : ℕ) :
    evenTri A B C p =
      (1 / 8) * (∑ i : Bool, ∑ j : Bool, ∑ k : Bool,
        (sgn i * A + sgn j * B + sgn k * C) ^ (2 * p)) := by
  have hswap : (∑ i : Bool, ∑ j : Bool, ∑ k : Bool,
        (sgn i * A + sgn j * B + sgn k * C) ^ (2 * p)) =
      ∑ j : Bool, ∑ k : Bool, ∑ i : Bool,
        (sgn i * A + (sgn j * B + sgn k * C)) ^ (2 * p) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by simp only [add_assoc]
  have hstep : ∀ j k : Bool,
      (∑ i : Bool, (sgn i * A + (sgn j * B + sgn k * C)) ^ (2 * p)) =
        2 * (∑ a ∈ Finset.range (p + 1), rchoose (2 * p) (2 * a) * A ^ (2 * a) *
          (sgn j * B + sgn k * C) ^ (2 * p - 2 * a)) :=
    fun j k => sum_bool_add_pow A (sgn j * B + sgn k * C) p
  have hfac : ∀ a ∈ Finset.range (p + 1),
      (∑ j : Bool, ∑ k : Bool, rchoose (2 * p) (2 * a) * A ^ (2 * a) *
          (sgn j * B + sgn k * C) ^ (2 * p - 2 * a)) =
        rchoose (2 * p) (2 * a) * A ^ (2 * a) *
          (∑ j : Bool, ∑ k : Bool, (sgn j * B + sgn k * C) ^ (2 * p - 2 * a)) :=
    fun a _ => bool_bool_sum_const_mul (rchoose (2 * p) (2 * a) * A ^ (2 * a))
      (fun j k => (sgn j * B + sgn k * C) ^ (2 * p - 2 * a))
  have hinner : ∀ a ∈ Finset.range (p + 1),
      (∑ j : Bool, ∑ k : Bool, (sgn j * B + sgn k * C) ^ (2 * p - 2 * a)) =
        4 * (∑ b ∈ Finset.range (p - a + 1),
          rchoose (2 * p - 2 * a) (2 * b) * B ^ (2 * b) * C ^ (2 * p - 2 * a - 2 * b)) := by
    intro a ha
    have ha' : a ≤ p := by simpa using ha
    rw [show 2 * p - 2 * a = 2 * (p - a) by omega]
    exact sum_bool_bool_add_pow B C (p - a)
  have key : (∑ j : Bool, ∑ k : Bool, ∑ i : Bool,
        (sgn i * A + (sgn j * B + sgn k * C)) ^ (2 * p)) =
      8 * evenTri A B C p := by
    rw [Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => hstep j k)),
      bool_bool_sum_const_mul (2 : ℝ)
        (fun j k => ∑ a ∈ Finset.range (p + 1), rchoose (2 * p) (2 * a) * A ^ (2 * a) *
          (sgn j * B + sgn k * C) ^ (2 * p - 2 * a)),
      bool_bool_range_sum_comm (fun a j k => rchoose (2 * p) (2 * a) * A ^ (2 * a) *
          (sgn j * B + sgn k * C) ^ (2 * p - 2 * a)) (p + 1),
      Finset.sum_congr rfl (fun a ha => hfac a ha),
      Finset.sum_congr rfl (fun a ha => by rw [hinner a ha])]
    have h1 : (∑ a ∈ Finset.range (p + 1), rchoose (2 * p) (2 * a) * A ^ (2 * a) *
          (4 * (∑ b ∈ Finset.range (p - a + 1),
            rchoose (2 * p - 2 * a) (2 * b) * B ^ (2 * b) * C ^ (2 * p - 2 * a - 2 * b)))) =
        4 * (∑ a ∈ Finset.range (p + 1), rchoose (2 * p) (2 * a) * A ^ (2 * a) *
          (∑ b ∈ Finset.range (p - a + 1),
            rchoose (2 * p - 2 * a) (2 * b) * B ^ (2 * b) * C ^ (2 * p - 2 * a - 2 * b))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    have h2 : evenTri A B C p =
        ∑ a ∈ Finset.range (p + 1), rchoose (2 * p) (2 * a) * A ^ (2 * a) *
          (∑ b ∈ Finset.range (p - a + 1),
            rchoose (2 * p - 2 * a) (2 * b) * B ^ (2 * b) * C ^ (2 * p - 2 * a - 2 * b)) := by
      unfold evenTri
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' : a ≤ p := by simpa using ha
      rw [Finset.mul_sum, show p + 1 - a = p - a + 1 by omega]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hb' : b ≤ p - a := by simpa using hb
      rw [show 2 * (p - a - b) = 2 * p - 2 * a - 2 * b by omega,
        ← rchoose_mul_rchoose (p := p) (a := a) (b := b) (by omega)]
      ring
    rw [h1, h2]
    ring
  rw [hswap, key]
  ring


/-! ## §6 The source's excluded indices, positivity, and the odd remainder bound -/

/-- The coefficient is nonnegative. -/
theorem triCoeff_nonneg (p a b c : ℕ) : 0 ≤ triCoeff p a b c :=
  div_nonneg (Nat.cast_nonneg _)
    (by positivity)

/-- The even trinomial part is nonnegative. -/
theorem evenTri_nonneg (A B C : ℝ) (p : ℕ) : 0 ≤ evenTri A B C p := by
  unfold evenTri
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  have h1 := triCoeff_nonneg p a b (p - a - b)
  have h2 : 0 ≤ A ^ (2 * a) := by
    rw [mul_comm 2 a, pow_mul]; exact sq_nonneg _
  have h3 : 0 ≤ B ^ (2 * b) := by
    rw [mul_comm 2 b, pow_mul]; exact sq_nonneg _
  have h4 : 0 ≤ C ^ (2 * (p - a - b)) := by
    rw [mul_comm 2 (p - a - b), pow_mul]; exact sq_nonneg _
  exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4

/-- The even trinomial part only sees even powers of the first argument. -/
theorem evenTri_neg_left (A B C : ℝ) (p : ℕ) : evenTri (-A) B C p = evenTri A B C p := by
  unfold evenTri
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Even.neg_pow (even_two_mul a)]

/-- The **mixed** trinomial sum of (I.5.18) and (I.5.21): the source excludes the
multi-indices `(p,0,0)` and `(0,p,0)`, whose coefficients are both `1` and whose
terms are `A^{2p}` and `B^{2p}`. -/
noncomputable def evenTriMixed (A B C : ℝ) (p : ℕ) : ℝ :=
  evenTri A B C p - A ^ (2 * p) - B ^ (2 * p)

/-- At `p = 1` the source's trinomial sum retains exactly the single term
`C² = ⟨y,u⟩²`, as in the display of Lemma I.5.7. -/
theorem evenTri_one (A B C : ℝ) : evenTri A B C 1 = A ^ 2 + B ^ 2 + C ^ 2 := by
  rw [evenTri_eq_signAvg]
  simp only [Fintype.sum_bool, sgn_true, sgn_false]
  norm_num
  ring

/-- At `p = 1` the mixed sum is the single term `C²`. -/
theorem evenTriMixed_one (A B C : ℝ) : evenTriMixed A B C 1 = C ^ 2 := by
  unfold evenTriMixed
  rw [evenTri_one]
  ring

/-- **Boundedness of the even trinomial part.**  It is at most the `2p`-th power
of the sum of absolute values. -/
theorem abs_evenTri_le (A B C : ℝ) (p : ℕ) :
    |evenTri A B C p| ≤ (|A| + |B| + |C|) ^ (2 * p) := by
  have hS : ∀ i j k : Bool,
      |(sgn i * A + sgn j * B + sgn k * C) ^ (2 * p)| ≤ (|A| + |B| + |C|) ^ (2 * p) := by
    intro i j k
    have h1 : |sgn i * A + sgn j * B + sgn k * C| ≤ |A| + |B| + |C| := by
      refine (abs_add_three _ _ _).trans ?_
      have hA : |sgn i * A| = |A| := by cases i <;> simp [sgn]
      have hB : |sgn j * B| = |B| := by cases j <;> simp [sgn]
      have hC : |sgn k * C| = |C| := by cases k <;> simp [sgn]
      rw [hA, hB, hC]
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 (2 * p)
  rw [evenTri_eq_signAvg]
  have htri : ∀ i j k : Bool,
      |(1 / 8 : ℝ) * (sgn i * A + sgn j * B + sgn k * C) ^ (2 * p)| ≤
        (1 / 8 : ℝ) * (|A| + |B| + |C|) ^ (2 * p) := by
    intro i j k
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    exact mul_le_mul_of_nonneg_left (hS i j k) (by norm_num)
  have hconst : (∑ i : Bool, ∑ j : Bool, ∑ k : Bool,
      (1 / 8 : ℝ) * (|A| + |B| + |C|) ^ (2 * p)) = (|A| + |B| + |C|) ^ (2 * p) := by
    simp only [Fintype.sum_bool]
    ring
  calc |(1 / 8) * (∑ i : Bool, ∑ j : Bool, ∑ k : Bool,
          (sgn i * A + sgn j * B + sgn k * C) ^ (2 * p))|
      = |∑ i : Bool, ∑ j : Bool, ∑ k : Bool,
          (1 / 8 : ℝ) * (sgn i * A + sgn j * B + sgn k * C) ^ (2 * p)| := by
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ i : Bool, ∑ j : Bool, ∑ k : Bool,
          |(1 / 8 : ℝ) * (sgn i * A + sgn j * B + sgn k * C) ^ (2 * p)| := by
        refine (Finset.abs_sum_le_sum_abs
          (fun i : Bool => ∑ j : Bool, ∑ k : Bool,
            (1 / 8 : ℝ) * (sgn i * A + sgn j * B + sgn k * C) ^ (2 * p))
          Finset.univ).trans ?_
        refine Finset.sum_le_sum fun i _ => ?_
        refine (Finset.abs_sum_le_sum_abs
          (fun j : Bool => ∑ k : Bool,
            (1 / 8 : ℝ) * (sgn i * A + sgn j * B + sgn k * C) ^ (2 * p))
          Finset.univ).trans ?_
        refine Finset.sum_le_sum fun j _ => ?_
        exact Finset.abs_sum_le_sum_abs (fun k : Bool =>
          (1 / 8 : ℝ) * (sgn i * A + sgn j * B + sgn k * C) ^ (2 * p)) Finset.univ
    _ ≤ ∑ i : Bool, ∑ j : Bool, ∑ k : Bool,
          (1 / 8 : ℝ) * (|A| + |B| + |C|) ^ (2 * p) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun k _ => htri i j k
    _ = (|A| + |B| + |C|) ^ (2 * p) := hconst

/-- **The odd remainder bound of (I.5.21).**  The difference between the full
power and the even trinomial part is the odd-exponent tail, and it is bounded by
the *three* `2p`-th absolute powers.  This is the algebraic mechanism behind the
paper's two error groups `E_r[|K ∩ B_r| |K| Σ_x ⟨x,u⟩^{2p}]` and
`r^{2p} E_r[|K ∩ B_r| |K|²]`. -/
theorem abs_pow_sub_evenTri_le (A B C : ℝ) (p : ℕ) :
    |(A + B + C) ^ (2 * p) - evenTri A B C p| ≤
      2 * (|A| + |B| + |C|) ^ (2 * p) := by
  have h1 : |(A + B + C) ^ (2 * p)| ≤ (|A| + |B| + |C|) ^ (2 * p) := by
    have h2 : |A + B + C| ≤ |A| + |B| + |C| := abs_add_three A B C
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 (2 * p)
  calc |(A + B + C) ^ (2 * p) - evenTri A B C p|
      ≤ |(A + B + C) ^ (2 * p)| + |evenTri A B C p| := abs_sub _ _
    _ ≤ 2 * (|A| + |B| + |C|) ^ (2 * p) := by
        linarith [abs_evenTri_le A B C p]


/-! ## §7 The odd part as the *reflected* part (source's third group of (I.5.21)) -/

/-- The odd-exponent tail of `(I.5.21)`, defined as the complement of the even
trinomial part.  (The paper's third group is exactly this complement, displayed
with the multinomial coefficients.) -/
noncomputable def oddTri (A B C : ℝ) (p : ℕ) : ℝ :=
  (A + B + C) ^ (2 * p) - evenTri A B C p

/-- **The odd part is the reflected part.**  Averaging
`(A+B+C)^{2p} - (ε₁A+ε₂B+ε₃C)^{2p}` over the eight sign choices isolates exactly
the odd-exponent tail; this is the `(-1)^a` sign structure of the source's third
group in (I.5.21). -/
theorem oddTri_eq_reflection (A B C : ℝ) (p : ℕ) :
    oddTri A B C p =
      (1 / 8) * (∑ i : Bool, ∑ j : Bool, ∑ k : Bool,
        ((A + B + C) ^ (2 * p) - (sgn i * A + sgn j * B + sgn k * C) ^ (2 * p))) := by
  unfold oddTri
  rw [evenTri_eq_signAvg]
  have hconst : (∑ i : Bool, ∑ j : Bool, ∑ k : Bool, (A + B + C) ^ (2 * p)) =
      8 * (A + B + C) ^ (2 * p) := by
    simp only [Fintype.sum_bool]
    ring
  simp only [Finset.sum_sub_distrib, hconst]
  ring

/-- An explicit form of the odd part: `(A+B+C)^{2p} - evenTri`. -/
theorem pow_eq_evenTri_add_oddTri (A B C : ℝ) (p : ℕ) :
    (A + B + C) ^ (2 * p) = evenTri A B C p + oddTri A B C p := by
  unfold oddTri
  ring


/-- Jensen's inequality for three nonnegative terms, in the `2p`-th power:
`(a+b+c)^{2p} ≤ 3^{2p-1}(a^{2p}+b^{2p}+c^{2p})`. -/
theorem add_three_pow_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {p : ℕ} (hp : 1 ≤ p) :
    (a + b + c) ^ (2 * p) ≤
      3 ^ (2 * p - 1) * (a ^ (2 * p) + b ^ (2 * p) + c ^ (2 * p)) := by
  have h := pow_sum_le_card_mul_sum_pow (s := Finset.univ)
    (f := fun i : Fin 3 => ![a, b, c] i)
    (fun i _ => by fin_cases i <;> simp [ha, hb, hc]) (2 * p - 1)
  have h2 : 2 * p - 1 + 1 = 2 * p := Nat.sub_add_cancel (by omega)
  simpa [Fin.sum_univ_three, h2] using h

/-- **The odd remainder in the shape of the two error groups of I.5.18**: the odd
tail is dominated by the three `2p`-th powers, i.e. by
`|⟨x,u⟩|^{2p}`, `|⟨z-y,u⟩|^{2p}` and `|⟨y,u⟩|^{2p}` — the quantities that the
paper bounds by `E_r[|K ∩ B_r| |K| Σ_x⟨x,u⟩^{2p}]` and
`r^{2p}E_r[|K ∩ B_r| |K|²]`. -/
theorem abs_pow_sub_evenTri_le_pow (A B C : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    |(A + B + C) ^ (2 * p) - evenTri A B C p| ≤
      2 * 3 ^ (2 * p - 1) * (|A| ^ (2 * p) + |B| ^ (2 * p) + |C| ^ (2 * p)) := by
  refine (abs_pow_sub_evenTri_le A B C p).trans ?_
  have h := add_three_pow_le (abs_nonneg A) (abs_nonneg B) (abs_nonneg C) hp
  nlinarith [h]

end PercLib.CriticalLRP.I518
