/-
Accepted and independently rebuilt from Ultramath `smx434dkv`, member `m1`.
Production review base `e6e1939aa3f80ee19b5a921ee9540a6982690476`;
reviewed scratch source `.ultramath/smx434dkv/m1/Basic.lean`.

Dimension-one component for Hutchcroft, arXiv:2404.07276, Lemma 2.2.
No source target is assumed as an input.
-/
module

public import PercLib.Percolation.Bond.BoundaryContraction
public import PercLib.CriticalLRP.Analysis.Cutoff.Defs

/-!
# Dimension-one random-box exit decomposition

The finite-box first-exit bound is summed over translated intervals, with an
exact interval-difference centre count. This is a component toward I.2.14, not
the arbitrary-dimensional estimate or the critical pointwise theorem.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace PercLib.CriticalLRP.RandomBoxExit

open PercLib.Percolation.Bond

noncomputable section

variable {V : Type*}

/-- The internal-connection probability in the whole vertex space is the ordinary
two-point probability. -/
theorem law_localConn_univ (q : Sym2 V → unitInterval) (a b : V) :
    law q {ω : Config V | ∃ ha : a ∈ (Set.univ : Set V), ∃ hb : b ∈ Set.univ,
      ((openGraph ω).induce Set.univ).Reachable ⟨a, ha⟩ ⟨b, hb⟩} = tau q a b := by
  rw [tau]
  congr 1
  ext ω
  constructor
  · rintro ⟨ha, hb, h⟩
    exact conn_of_localConn ω Set.univ ⟨a, ha⟩ ⟨b, hb⟩ h
  · intro h
    refine ⟨Set.mem_univ a, Set.mem_univ b, ?_⟩
    obtain ⟨p⟩ := h
    exact ⟨p.induce _ (fun z _ => Set.mem_univ z)⟩

/-- A connection from a point of a finite set to a point outside it is bounded by
the exact first-exit sum.  Internal connection events are then enlarged to the
uncut connection events; no finite-window law is substituted for the target. -/
theorem tau_le_firstExit [Countable V] [DecidableEq V]
    (q : Sym2 V → unitInterval) (S : Finset V) {a x : V}
    (ha : a ∈ S) (hx : x ∉ S) :
    tau q a x ≤ ∑ u ∈ S, ∑' v : V, if v ∈ S then 0 else
      tau q a u * (unitInterval.toNNReal (q s(u, v)) : ℝ≥0∞) * tau q v x := by
  classical
  have h := law_reach_not_localConn_le_firstExit q S Set.univ ({x} : Set V) ha
  have hleft : {ω : Config V | ∃ b ∈ ({x} : Set V),
      (∃ ha' : a ∈ (Set.univ : Set V), ∃ hb : b ∈ Set.univ,
        ((openGraph ω).induce Set.univ).Reachable ⟨a, ha'⟩ ⟨b, hb⟩) ∧
      ¬ ∃ ha' : a ∈ (S : Set V), ∃ hb : b ∈ (S : Set V),
        ((openGraph ω).induce (S : Set V)).Reachable ⟨a, ha'⟩ ⟨b, hb⟩} = conn a x := by
    ext ω
    constructor
    · rintro ⟨b, hb, huniv, -⟩
      have hbx : b = x := Set.mem_singleton_iff.mp hb
      subst b
      obtain ⟨ha', hb', hconn⟩ := huniv
      exact conn_of_localConn ω Set.univ ⟨a, ha'⟩ ⟨x, hb'⟩ hconn
    · intro hconn
      refine ⟨x, Set.mem_singleton x, ⟨Set.mem_univ a, Set.mem_univ x, ?_⟩, ?_⟩
      · obtain ⟨p⟩ := hconn
        exact ⟨p.induce _ (fun z _ => Set.mem_univ z)⟩
      · rintro ⟨ha', hx', -⟩
        exact hx hx'
  rw [hleft] at h
  refine h.trans (Finset.sum_le_sum fun u hu => ENNReal.tsum_le_tsum fun v => ?_)
  by_cases hv : v ∈ S
  · simp [hv]
  · simp only [hv, ↓reduceIte]
    have hA : law q {ω : Config V | ∃ ha' : a ∈ (S : Set V), ∃ hu' : u ∈ (S : Set V),
        ((openGraph ω).induce (S : Set V)).Reachable ⟨a, ha'⟩ ⟨u, hu'⟩} ≤ tau q a u := by
      apply measure_mono
      rintro ω ⟨ha', hu', hconn⟩
      exact conn_of_localConn ω (S : Set V) ⟨a, ha'⟩ ⟨u, hu'⟩ hconn
    have hB : law q {ω : Config V | ∃ b ∈ ({x} : Set V), ∃ hv' : v ∈ Set.univ,
        ∃ hb : b ∈ Set.univ, ((openGraph ω).induce Set.univ).Reachable ⟨v, hv'⟩ ⟨b, hb⟩} ≤
        tau q v x := by
      apply measure_mono
      rintro ω ⟨b, hb, hv', hb', hconn⟩
      have hbx : b = x := Set.mem_singleton_iff.mp hb
      subst b
      exact conn_of_localConn ω Set.univ ⟨v, hv'⟩ ⟨x, hb'⟩ hconn
    exact mul_le_mul' (mul_le_mul' hA le_rfl) hB

open PercLib.CriticalLRP Orchestration

/-- The open probability of the long-range edge is at most its intensity `β J`. -/
theorem bernoulliEdgeProb_le_ofReal (M : SourceModelData) (β : ℝ≥0) (e : Sym2 M.V) :
    (unitInterval.toNNReal (bernoulliEdgeProb M.kernel M.kernel_nonneg β e) : ℝ≥0∞) ≤
      ENNReal.ofReal ((β : ℝ) * M.kernel e) := by
  rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, bernoulliEdgeProb_coe]
  apply ENNReal.ofReal_le_ofReal
  have h := Real.add_one_le_exp (-((β : ℝ) * M.kernel e))
  linarith

/-- The fixed-box first-exit inequality at the configured uncut long-range law. -/
theorem twoPointE_le_firstExit (M : SourceModelData) (β : ℝ≥0) (S : Finset M.V)
    {a x : M.V} (ha : a ∈ S) (hx : x ∉ S) :
    M.twoPointE β a x ≤ ∑ u ∈ S, ∑' v : M.V, if v ∈ S then 0 else
      M.twoPointE β a u * ENNReal.ofReal ((β : ℝ) * M.kernel s(u, v)) *
        M.twoPointE β v x := by
  let q := bernoulliEdgeProb M.kernel M.kernel_nonneg β
  change tau q a x ≤ ∑ u ∈ S, ∑' v : M.V, if v ∈ S then 0 else
    tau q a u * ENNReal.ofReal ((β : ℝ) * M.kernel s(u, v)) * tau q v x
  refine (tau_le_firstExit q S ha hx).trans
    (Finset.sum_le_sum fun u hu => ENNReal.tsum_le_tsum fun v => ?_)
  by_cases hv : v ∈ S
  · simp [hv]
  · simp only [hv, ↓reduceIte]
    exact mul_le_mul' (mul_le_mul' le_rfl (bernoulliEdgeProb_le_ofReal M β s(u, v))) le_rfl

/-- The integer interval `[-n,n]`, transported to the source carrier `Fin 1 → ℤ`. -/
def box1 (n : ℕ) : Finset (Fin 1 → ℤ) :=
  (Finset.Icc (-(n : ℤ)) (n : ℤ)).image (fun a => fun _ => a)

/-- The translate of `box1 n` by `z` on the source carrier. -/
def translatedBox1 (z : Fin 1 → ℤ) (n : ℕ) : Finset (Fin 1 → ℤ) :=
  (box1 n).image (fun y => y + z)

/-- The centre choices whose translated box separates `u` from `v`. -/
def crossing1 (m n : ℕ) (u v : Fin 1 → ℤ) : Finset (Fin 1 → ℤ) :=
  (box1 m).filter (fun z => u ∈ translatedBox1 z n ∧ v ∉ translatedBox1 z n)

@[simp] theorem mem_box1 {n : ℕ} {x : Fin 1 → ℤ} :
    x ∈ box1 n ↔ ∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ (n : ℤ) := by
  rw [box1, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩ i
    exact Finset.mem_Icc.mp ha
  · intro h
    refine ⟨x 0, Finset.mem_Icc.mpr (h 0), ?_⟩
    funext i
    fin_cases i
    rfl

@[simp] theorem mem_translatedBox1 {z x : Fin 1 → ℤ} {n : ℕ} :
    x ∈ translatedBox1 z n ↔ x - z ∈ box1 n := by
  rw [translatedBox1, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨x - z, h, by abel⟩

theorem card_box1 (n : ℕ) : (box1 n).card = 2 * n + 1 := by
  rw [box1, Finset.card_image_of_injective]
  · rw [Int.card_Icc]
    omega
  · intro a b h
    exact congrFun h 0

theorem card_translatedBox1 (z : Fin 1 → ℤ) (n : ℕ) :
    (translatedBox1 z n).card = 2 * n + 1 := by
  rw [translatedBox1, Finset.card_image_of_injective _ (add_left_injective z), card_box1]

theorem zero_mem_translatedBox1 {m n : ℕ} (hmn : m ≤ n) {z : Fin 1 → ℤ}
    (hz : z ∈ box1 m) : (0 : Fin 1 → ℤ) ∈ translatedBox1 z n := by
  rw [mem_translatedBox1, mem_box1]
  intro i
  have hi := (mem_box1.mp hz) i
  simp only [Pi.zero_apply, Pi.sub_apply, zero_sub]
  have hmn' : (m : ℤ) ≤ (n : ℤ) := by exact_mod_cast hmn
  omega

theorem mem_box1_of_mem_translatedBox1 {m n N : ℕ} (hnN : n + m ≤ N)
    {z x : Fin 1 → ℤ} (hz : z ∈ box1 m) (hx : x ∈ translatedBox1 z n) :
    x ∈ box1 N := by
  rw [mem_translatedBox1] at hx
  rw [mem_box1]
  intro i
  have hzi := (mem_box1.mp hz) i
  have hxi := (mem_box1.mp hx) i
  have hnN' : (n : ℤ) + (m : ℤ) ≤ (N : ℤ) := by exact_mod_cast hnN
  simp only [Pi.sub_apply] at hxi
  have hxeq : x i = (x - z) i + z i := by simp [Pi.sub_apply]
  omega

theorem mem_translatedBox1_of_mem_box1 {m n : ℕ} (hmn : 2 * m ≤ n)
    {z v : Fin 1 → ℤ} (hz : z ∈ box1 m) (hv : v ∈ box1 m) :
    v ∈ translatedBox1 z n := by
  rw [mem_translatedBox1, mem_box1]
  intro i
  have hzi := (mem_box1.mp hz) i
  have hvi := (mem_box1.mp hv) i
  have hmn' : 2 * (m : ℤ) ≤ (n : ℤ) := by exact_mod_cast hmn
  simp only [Pi.sub_apply]
  omega

/-- The crossing count is at most the coordinate distance between `u 0` and `v 0`.
The centre set is a difference of two equal-length integer intervals, so its cardinal
is bounded by their displacement. -/
theorem card_crossing1_le (m n : ℕ) (u v : Fin 1 → ℤ) :
    (crossing1 m n u v).card ≤ (max (u 0) (v 0) - min (u 0) (v 0)).toNat := by
  let I : Finset ℤ := if u 0 ≤ v 0 then
    Finset.Ico (u 0 - (n : ℤ)) (v 0 - (n : ℤ)) else
    Finset.Ioc (v 0 + (n : ℤ)) (u 0 + (n : ℤ))
  have hmaps : Set.MapsTo (fun z : Fin 1 → ℤ => z 0) (crossing1 m n u v : Set (Fin 1 → ℤ)) I := by
    intro z hz
    have hz' := Finset.mem_filter.mp hz
    have hu := hz'.2.1
    have hv := hz'.2.2
    rw [mem_translatedBox1] at hu hv
    have hu' := (mem_box1.mp hu) 0
    simp only [Pi.sub_apply] at hu'
    have hv' : ¬ (-(n : ℤ) ≤ v 0 - z 0 ∧ v 0 - z 0 ≤ (n : ℤ)) := by
      intro h
      exact hv (mem_box1.mpr (fun i => by
        have hi : i = 0 := Subsingleton.elim i 0
        subst i
        exact h))
    have hν : v 0 - z 0 < -(n : ℤ) ∨ (n : ℤ) < v 0 - z 0 := by omega
    by_cases huv : u 0 ≤ v 0
    · have hzI : z 0 ∈ Finset.Ico (u 0 - (n : ℤ)) (v 0 - (n : ℤ)) := by
        rw [Finset.mem_Ico]
        omega
      simpa only [I, huv, ↓reduceIte, Finset.mem_coe] using hzI
    · have hvu : v 0 ≤ u 0 := le_of_not_ge huv
      have hzI : z 0 ∈ Finset.Ioc (v 0 + (n : ℤ)) (u 0 + (n : ℤ)) := by
        rw [Finset.mem_Ioc]
        omega
      simpa only [I, huv, ↓reduceIte, Finset.mem_coe] using hzI
  have hinj : Set.InjOn (fun z : Fin 1 → ℤ => z 0) (crossing1 m n u v : Set (Fin 1 → ℤ)) := by
    intro a _ b _ hab
    funext i
    fin_cases i
    exact hab
  calc (crossing1 m n u v).card ≤ I.card :=
        Finset.card_le_card_of_injOn (fun z : Fin 1 → ℤ => z 0) hmaps hinj
    _ = (max (u 0) (v 0) - min (u 0) (v 0)).toNat := by
      by_cases huv : u 0 ≤ v 0
      · simp only [I, huv, ↓reduceIte, Int.card_Ico, max_eq_right huv, min_eq_left huv]
        congr 1
        ring
      · have hvu : v 0 ≤ u 0 := le_of_not_ge huv
        simp only [I, huv, ↓reduceIte, Int.card_Ioc, max_eq_left hvu, min_eq_right hvu]
        congr 1
        ring


/-- Reindexing a finite family of first-exit sums into one weighted sum over
centre choices.  All infinite sums are in `ℝ≥0∞`, so no summability hypothesis is needed. -/
theorem sum_firstExit_eq {V : Type*} [DecidableEq V]
    (T U : Finset V) (S : V → Finset V) (K : V → V → ℝ≥0∞) :
    (∑ z ∈ T, ∑ u ∈ U, ∑' v : V, if u ∈ S z ∧ v ∉ S z then K u v else 0) =
      ∑ u ∈ U, ∑' v : V, ∑ z ∈ T, if u ∈ S z ∧ v ∉ S z then K u v else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Summable.tsum_finsetSum (s := T)
    (f := fun z v => if u ∈ S z ∧ v ∉ S z then K u v else 0)
    (fun _ _ => ENNReal.summable)]

/-- **Dimension-one random-box exit decomposition.**  Summing the actual uncut
first-exit inequality over every translated box and applying the exact interval
count bounds the centre multiplicity by the displacement of `u` and `v`. -/
theorem twoPointFunction_sum_translatedBox1_le {J : Sym2 (Fin 1 → ℤ) → ℝ}
    (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) {m n N : ℕ}
    (hmn : m ≤ n) (hcentre : 2 * m ≤ n) (hnN : n + m ≤ N)
    {x : Fin 1 → ℤ} (hx : x ∉ box1 N) :
    (∑ _z ∈ box1 m, twoPointFunction J hJ β 0 x) ≤
      ∑ u ∈ box1 N, ∑' v : Fin 1 → ℤ,
        (min ((max (u 0) (v 0) - min (u 0) (v 0)).toNat) (2 * m + 1) : ℕ) *
          (if v ∈ box1 m then 0 else
            twoPointFunction J hJ β 0 u * ENNReal.ofReal ((β : ℝ) * J s(u, v)) *
              twoPointFunction J hJ β v x) := by
  have hprob : ∀ e : Sym2 (Fin 1 → ℤ),
      (unitInterval.toNNReal (bernoulliEdgeProb J hJ β e) : ℝ≥0∞) ≤
        ENNReal.ofReal ((β : ℝ) * J e) := by
    intro e
    rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, bernoulliEdgeProb_coe]
    apply ENNReal.ofReal_le_ofReal
    have h := Real.add_one_le_exp (-((β : ℝ) * J e))
    linarith
  let S : (Fin 1 → ℤ) → Finset (Fin 1 → ℤ) := fun z => translatedBox1 z n
  let K : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℝ≥0∞ := fun u v =>
    if v ∈ box1 m then 0 else
      twoPointFunction J hJ β 0 u * ENNReal.ofReal ((β : ℝ) * J s(u, v)) *
        twoPointFunction J hJ β v x
  have hstep : ∀ z ∈ box1 m, twoPointFunction J hJ β 0 x ≤
      ∑ u ∈ box1 N, ∑' v : Fin 1 → ℤ, if u ∈ S z ∧ v ∉ S z then K u v else 0 := by
    intro z hz
    have h0 : (0 : Fin 1 → ℤ) ∈ S z := zero_mem_translatedBox1 hmn hz
    have hxS : x ∉ S z := by
      intro hzx
      exact hx (mem_box1_of_mem_translatedBox1 hnN hz hzx)
    let q := bernoulliEdgeProb J hJ β
    have hfixed : tau q 0 x ≤ ∑ u ∈ S z, ∑' v : Fin 1 → ℤ,
        if v ∈ S z then 0 else
          tau q 0 u * ENNReal.ofReal ((β : ℝ) * J s(u, v)) * tau q v x := by
      refine (tau_le_firstExit q (S z) h0 hxS).trans
        (Finset.sum_le_sum fun u _ => ENNReal.tsum_le_tsum fun v => ?_)
      by_cases hv : v ∈ S z
      · simp [hv]
      · simp only [hv, ↓reduceIte]
        exact mul_le_mul' (mul_le_mul' le_rfl (hprob s(u, v))) le_rfl
    calc twoPointFunction J hJ β 0 x = tau q 0 x := rfl
      _ ≤ _ := hfixed
      _ = ∑ u ∈ S z, ∑' v : Fin 1 → ℤ, if u ∈ S z ∧ v ∉ S z then K u v else 0 := by
          refine Finset.sum_congr rfl fun u hu => tsum_congr fun v => ?_
          have huS : u ∈ S z := hu
          by_cases hv : v ∈ box1 m
          · have hvS : v ∈ S z := mem_translatedBox1_of_mem_box1 hcentre hz hv
            simp only [huS, hvS, not_true, and_false, ↓reduceIte, K]
          · by_cases hvS : v ∈ S z
            · simp only [huS, hvS, not_true, and_false, ↓reduceIte, K]
            · simp only [huS, hvS, not_false_eq_true, and_true, ↓reduceIte, K, hv,
                q, tau, twoPointFunction, longRangeMeasure, conn]
      _ ≤ ∑ u ∈ box1 N, ∑' v : Fin 1 → ℤ, if u ∈ S z ∧ v ∉ S z then K u v else 0 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro u hu
            exact mem_box1_of_mem_translatedBox1 hnN hz hu
          · intro u _ _
            exact zero_le
  calc (∑ z ∈ box1 m, twoPointFunction J hJ β 0 x) ≤
        ∑ z ∈ box1 m, ∑ u ∈ box1 N, ∑' v : Fin 1 → ℤ,
          if u ∈ S z ∧ v ∉ S z then K u v else 0 :=
      Finset.sum_le_sum hstep
    _ = ∑ u ∈ box1 N, ∑' v : Fin 1 → ℤ,
          ∑ z ∈ box1 m, if u ∈ S z ∧ v ∉ S z then K u v else 0 :=
      sum_firstExit_eq (box1 m) (box1 N) S K
    _ = ∑ u ∈ box1 N, ∑' v : Fin 1 → ℤ, ((crossing1 m n u v).card : ℝ≥0∞) * K u v := by
      refine Finset.sum_congr rfl fun u _ => tsum_congr fun v => ?_
      rw [← Finset.sum_filter]
      change (∑ z ∈ crossing1 m n u v, K u v) = _
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ box1 N, ∑' v : Fin 1 → ℤ,
          (min ((max (u 0) (v 0) - min (u 0) (v 0)).toNat) (2 * m + 1) : ℕ) * K u v := by
      refine Finset.sum_le_sum fun u _ => ENNReal.tsum_le_tsum fun v => ?_
      apply mul_le_mul' _ le_rfl
      exact_mod_cast le_min (card_crossing1_le m n u v)
        (by simpa only [crossing1, card_box1] using
          Finset.card_le_card (Finset.filter_subset (s := box1 m)
            (p := fun z => u ∈ translatedBox1 z n ∧ v ∉ translatedBox1 z n)))
    _ = _ := rfl


/-- Normalized random-box exit decomposition.  The coefficient is the capped
crossing count divided by `2*m+1 = |box1 m|`; in particular it is at most one. -/
theorem twoPointFunction_average_translatedBox1_le {J : Sym2 (Fin 1 → ℤ) → ℝ}
    (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) {m n N : ℕ}
    (hmn : m ≤ n) (hcentre : 2 * m ≤ n) (hnN : n + m ≤ N)
    {x : Fin 1 → ℤ} (hx : x ∉ box1 N) :
    twoPointFunction J hJ β 0 x ≤
      ∑ u ∈ box1 N, ∑' v : Fin 1 → ℤ,
        (((2 * m + 1 : ℕ) : ℝ≥0∞)⁻¹ *
          (min ((max (u 0) (v 0) - min (u 0) (v 0)).toNat) (2 * m + 1) : ℕ)) *
          (if v ∈ box1 m then 0 else
            twoPointFunction J hJ β 0 u * ENNReal.ofReal ((β : ℝ) * J s(u, v)) *
              twoPointFunction J hJ β v x) := by
  have h := twoPointFunction_sum_translatedBox1_le hJ β hmn hcentre hnN hx
  have hleft : (∑ _z ∈ box1 m, twoPointFunction J hJ β 0 x) =
      ((2 * m + 1 : ℕ) : ℝ≥0∞) * twoPointFunction J hJ β 0 x := by
    rw [Finset.sum_const, nsmul_eq_mul, card_box1]
  rw [hleft] at h
  have hA0 : (((2 * m + 1 : ℕ) : ℝ≥0∞)) ≠ 0 := by positivity
  have hAtop : (((2 * m + 1 : ℕ) : ℝ≥0∞)) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hcancel : twoPointFunction J hJ β 0 x =
      (((2 * m + 1 : ℕ) : ℝ≥0∞)⁻¹) *
        (((2 * m + 1 : ℕ) : ℝ≥0∞) * twoPointFunction J hJ β 0 x) := by
    rw [← mul_assoc, ENNReal.inv_mul_cancel hA0 hAtop, one_mul]
  calc twoPointFunction J hJ β 0 x =
        (((2 * m + 1 : ℕ) : ℝ≥0∞)⁻¹) *
          (((2 * m + 1 : ℕ) : ℝ≥0∞) * twoPointFunction J hJ β 0 x) := hcancel
    _ ≤ (((2 * m + 1 : ℕ) : ℝ≥0∞)⁻¹) *
          (∑ u ∈ box1 N, ∑' v : Fin 1 → ℤ,
            (min ((max (u 0) (v 0) - min (u 0) (v 0)).toNat) (2 * m + 1) : ℕ) *
              (if v ∈ box1 m then 0 else
                twoPointFunction J hJ β 0 u * ENNReal.ofReal ((β : ℝ) * J s(u, v)) *
                  twoPointFunction J hJ β v x)) := mul_le_mul' le_rfl h
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun v => ?_
      ring

/-- The normalized decomposition at the source's own critical parameter. -/
theorem twoPointFunction_average_translatedBox1_le_critical {J : Sym2 (Fin 1 → ℤ) → ℝ}
    (hJ : ∀ e, 0 ≤ J e) {m n N : ℕ}
    (hmn : m ≤ n) (hcentre : 2 * m ≤ n) (hnN : n + m ≤ N)
    {x : Fin 1 → ℤ} (hx : x ∉ box1 N) :
    twoPointFunction J hJ (criticalBeta J hJ) 0 x ≤
      ∑ u ∈ box1 N, ∑' v : Fin 1 → ℤ,
        (((2 * m + 1 : ℕ) : ℝ≥0∞)⁻¹ *
          (min ((max (u 0) (v 0) - min (u 0) (v 0)).toNat) (2 * m + 1) : ℕ)) *
          (if v ∈ box1 m then 0 else
            twoPointFunction J hJ (criticalBeta J hJ) 0 u *
              ENNReal.ofReal (((criticalBeta J hJ : ℝ≥0) : ℝ) * J s(u, v)) *
              twoPointFunction J hJ (criticalBeta J hJ) v x) :=
  twoPointFunction_average_translatedBox1_le hJ (criticalBeta J hJ) hmn hcentre hnN hx


/-- The auxiliary betweenness assertion in the prose following Lemma 2.2 is not
valid for centred boxes: a point may be inside on the positive side of the centre
while a farther point on that same side is outside.  The decomposition itself is
unaffected; `card_crossing1_le` uses the correct interval-difference argument. -/
theorem betweenness_counterexample :
    ∃ z u v : Fin 1 → ℤ, z ∈ box1 2 ∧ u ∈ translatedBox1 z 4 ∧
      v ∉ translatedBox1 z 4 ∧
      ¬ ((u 0 ≤ z 0 ∧ z 0 ≤ v 0) ∨ (v 0 ≤ z 0 ∧ z 0 ≤ u 0)) := by
  refine ⟨(fun _ => (-2 : ℤ)), (fun _ => (0 : ℤ)), (fun _ => (10 : ℤ)), ?_, ?_, ?_, ?_⟩
  · rw [mem_box1]
    intro i
    norm_num
  · rw [mem_translatedBox1, mem_box1]
    intro i
    norm_num
  · intro hmem
    have hbox := mem_translatedBox1.mp hmem
    have h0 := (mem_box1.mp hbox) 0
    norm_num at h0
  · norm_num


end

end PercLib.CriticalLRP.RandomBoxExit

#print axioms PercLib.CriticalLRP.RandomBoxExit.law_localConn_univ
#print axioms PercLib.CriticalLRP.RandomBoxExit.tau_le_firstExit
#print axioms PercLib.CriticalLRP.RandomBoxExit.bernoulliEdgeProb_le_ofReal
#print axioms PercLib.CriticalLRP.RandomBoxExit.twoPointE_le_firstExit
#print axioms PercLib.CriticalLRP.RandomBoxExit.card_crossing1_le
#print axioms PercLib.CriticalLRP.RandomBoxExit.twoPointFunction_sum_translatedBox1_le
#print axioms PercLib.CriticalLRP.RandomBoxExit.twoPointFunction_average_translatedBox1_le
#print axioms PercLib.CriticalLRP.RandomBoxExit.twoPointFunction_average_translatedBox1_le_critical
#print axioms PercLib.CriticalLRP.RandomBoxExit.betweenness_counterexample
