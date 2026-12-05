/-
Independently reviewed I.5.29 Cases-2/3 partial component.
See docs/CRITICAL_LRP_CASES23_HIGH_LOOP.md for exact residual obligations.
-/

/-
Weighted path factorization for Lemma I.5.29, Cases 2 and 3.

All matrix powers below are powers of the actual range-truncated two-point
function.  Finite cutoff susceptibility and finite weighted spatial moment are
kept as explicit, mathematical convergence hypotheses.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I529.Cases23.Defs
public import PercLib.CriticalLRP.Analysis.Polygon.SmallRadius

/-!
Actual matrix-power summability and weighted-path bounds for I.5.29,
including the high-loop polygon envelope from the source Cauchy--Schwarz step.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.hashCommand false

@[expose] public section

open scoped BigOperators ENNReal

namespace PercLib.CriticalLRP.I529Cases23

open PercLib.CriticalLRP
open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.I418C
open PercLib.CriticalLRP.KernelPower

attribute [local instance] Classical.propDecidable

/-- Symmetry of extended-real matrix powers, using both recursions of `Kpow`. -/
theorem Kpow_comm_of_comm {V : Type*} (K : V → V → ℝ≥0∞)
    (hK : ∀ a b, K a b = K b a) (n : ℕ) (x y : V) :
    Kpow K n x y = Kpow K n y x := by
  induction n generalizing x y with
  | zero =>
      classical
      simp only [Kpow_zero, deltaE]
      by_cases h : x = y
      · subst y; rfl
      · simp [h, Ne.symm h]
  | succ n ih =>
      calc
        Kpow K (n + 1) x y = ∑' z, K x z * Kpow K n z y := by
          simpa only [Nat.one_add, Kpow_one] using Kpow_add K 1 n x y
        _ = ∑' z, Kpow K n y z * K z x := by
          apply tsum_congr
          intro z
          rw [ih z y, hK x z]
          exact mul_comm _ _
        _ = Kpow K (n + 1) y x := by rw [Kpow_succ]

/-- Real composition of arbitrary cutoff matrix powers. -/
theorem cutPolyK_add (M : SourceModelData) (r : ℝ)
    (hχ : M.cutMassAt r 0 ≠ ⊤) (m n : ℕ) (x y : M.V) :
    polyK (M.cutTwoPoint r) (m + n) x y =
      ∑' z, polyK (M.cutTwoPoint r) m x z * polyK (M.cutTwoPoint r) n z y := by
  rw [← M.cutKpow_toReal_eq_polyK r hχ (m + n) x y, Kpow_add]
  have hfin : ∀ z : M.V, Kpow (M.cutTwoPointE r) m x z *
      Kpow (M.cutTwoPointE r) n z y ≠ ⊤ := fun z =>
    ENNReal.mul_ne_top (M.cutKpow_ne_top_of_chi_ne_top r hχ m x z)
      (M.cutKpow_ne_top_of_chi_ne_top r hχ n z y)
  rw [ENNReal.tsum_toReal_eq hfin]
  apply tsum_congr
  intro z
  rw [ENNReal.toReal_mul, M.cutKpow_toReal_eq_polyK r hχ,
    M.cutKpow_toReal_eq_polyK r hχ]

/-- Every cutoff matrix power is symmetric. -/
theorem cutPolyK_comm (M : SourceModelData) (r : ℝ)
    (hχ : M.cutMassAt r 0 ≠ ⊤) (n : ℕ) (x y : M.V) :
    polyK (M.cutTwoPoint r) n x y = polyK (M.cutTwoPoint r) n y x := by
  rw [← M.cutKpow_toReal_eq_polyK r hχ n x y,
    ← M.cutKpow_toReal_eq_polyK r hχ n y x]
  exact congrArg ENNReal.toReal
    (Kpow_comm_of_comm (M.cutTwoPointE r) (M.cutTwoPointE_comm r) n x y)

/-- Translation invariance persists to every real cutoff matrix power. -/
theorem cutPolyK_translate (M : SourceModelData) (r : ℝ)
    (hχ : M.cutMassAt r 0 ≠ ⊤) (n : ℕ) (a x y : M.V) :
    polyK (M.cutTwoPoint r) n (x + a) (y + a) = polyK (M.cutTwoPoint r) n x y := by
  rw [← M.cutKpow_toReal_eq_polyK r hχ n (x + a) (y + a),
    ← M.cutKpow_toReal_eq_polyK r hχ n x y]
  apply congrArg ENNReal.toReal
  have h := Kpow_add_invariant (K := M.cutTwoPoint r)
    (fun v u v' => M.cutTwoPoint_translate r v u v') n x y a
  have hE : M.cutTwoPointE r = fun a b => ENNReal.ofReal (M.cutTwoPoint r a b) := by
    funext u v
    exact M.cutTwoPointE_eq_ofReal r u v
  rw [hE]
  exact h

/-- Finite susceptibility gives real summability of every matrix-power row. -/
theorem cutPolyK_summable_row (M : SourceModelData) (r : ℝ)
    (hχ : M.cutMassAt r 0 ≠ ⊤) (n : ℕ) (x : M.V) :
    Summable (fun y => polyK (M.cutTwoPoint r) n x y) := by
  have hsum : (∑' y : M.V, Kpow (M.cutTwoPointE r) n x y) ≠ ⊤ := by
    rw [M.cutKpow_rowSum r n x]
    exact ENNReal.pow_ne_top hχ
  have hreal := ENNReal.summable_toReal hsum
  simpa only [M.cutKpow_toReal_eq_polyK r hχ] using hreal

/-- The source entry bound `T^n(x,y) ≤ χ^(n-1)` for positive `n`. -/
theorem cutPolyK_entry_le (M : SourceModelData) (r : ℝ)
    (hχ : M.cutMassAt r 0 ≠ ⊤) {n : ℕ} (hn : 1 ≤ n) (x y : M.V) :
    polyK (M.cutTwoPoint r) n x y ≤ (M.cutMassAt r 0).toReal ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have h := ENNReal.toReal_mono (ENNReal.pow_ne_top hχ) (M.cutKpow_entry r m x y)
  simpa only [M.cutKpow_toReal_eq_polyK r hχ, ENNReal.toReal_pow,
    Nat.succ_sub_one] using h

/-- Squared matrix-power rows are summable from finite susceptibility alone. -/
theorem cutPolyK_summable_sq_row (M : SourceModelData) (r : ℝ)
    (hχ : M.cutMassAt r 0 ≠ ⊤) (n : ℕ) (x : M.V) :
    Summable (fun y => (polyK (M.cutTwoPoint r) n x y) ^ 2) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst n
    apply (cutPolyK_summable_row M r hχ 0 x).congr
    intro y
    by_cases h : x = y <;> simp [polyK_zero, h]
  · have hrow := (cutPolyK_summable_row M r hχ n x).mul_left
      ((M.cutMassAt r 0).toReal ^ (n - 1))
    apply Summable.of_nonneg_of_le (fun y => sq_nonneg _) (fun y => ?_) hrow
    have h0 : 0 ≤ polyK (M.cutTwoPoint r) n x y :=
      polyK_nonneg _ (fun a b => M.cutTwoPoint_nonneg r a b) n x y
    have hle := cutPolyK_entry_le M r hχ hn x y
    nlinarith

/-- Euclidean conversion respects subtraction. -/
theorem latticeEuclidean_sub {d : ℕ} (x y : Fin d → ℤ) :
    latticeEuclidean (x - y) = latticeEuclidean x - latticeEuclidean y := by
  simp only [latticeEuclidean, toVec_sub, map_sub]

/-- Negation does not change the Euclidean weight. -/
theorem euclideanWeight_neg {d : ℕ} (p : ℕ) (x : Fin d → ℤ) :
    euclideanWeight p (-x) = euclideanWeight p x := by
  unfold euclideanWeight latticeEuclidean
  have hv : toVec (-x) = -toVec x := by
    funext i
    simp [toVec]
  rw [hv, map_neg, norm_neg]

/-- The Euclidean weight is invariant under reversing a displacement. -/
theorem euclideanWeight_sub_comm {d : ℕ} (p : ℕ) (a b : Fin d → ℤ) :
    euclideanWeight p (a - b) = euclideanWeight p (b - a) := by
  have h : a - b = -(b - a) := by abel
  rw [h, euclideanWeight_neg]

/-- Weighted cutoff edges are nonnegative. -/
theorem weightedCutEdge_nonneg (M : SourceModelData) (r : ℝ) (p : ℕ) (a b : M.V) :
    0 ≤ weightedCutEdge M r p a b := by
  exact mul_nonneg (pow_nonneg (norm_nonneg _) p) (M.cutTwoPoint_nonneg r a b)

/-- Weighted cutoff edges are symmetric. -/
theorem weightedCutEdge_comm (M : SourceModelData) (r : ℝ) (p : ℕ) (a b : M.V) :
    weightedCutEdge M r p a b = weightedCutEdge M r p b a := by
  rw [weightedCutEdge, weightedCutEdge, euclideanWeight_sub_comm,
    M.cutTwoPoint_comm r a b]

/-- Translation identifies every weighted edge row with the spatial moment. -/
theorem tsum_weightedCutEdge (M : SourceModelData) (r : ℝ) (p : ℕ) (a : M.V) :
    (∑' b : M.V, weightedCutEdge M r p a b) = cutSpatialMoment M r p := by
  rw [← (Equiv.addRight a).tsum_eq (weightedCutEdge M r p a)]
  unfold cutSpatialMoment
  apply tsum_congr
  intro x
  change euclideanWeight p (a - (x + a)) * M.cutTwoPoint r a (x + a) = _
  have hab : a - (x + a) = -x := by abel
  have ht : M.cutTwoPoint r a (x + a) = M.cutTwoPoint r 0 x := by
    simpa using M.cutTwoPoint_translate r a 0 x
  rw [hab, euclideanWeight_neg, ht]

/-- Finite spatial moment is equivalent to weighted-edge row summability. -/
theorem summable_weightedCutEdge (M : SourceModelData) (r : ℝ) (p : ℕ) (a : M.V)
    (hW : Summable (fun x : M.V => euclideanWeight p x * M.cutTwoPoint r 0 x)) :
    Summable (fun b : M.V => weightedCutEdge M r p a b) := by
  have hs : Summable (fun x : M.V => weightedCutEdge M r p a (x + a)) := by
    apply hW.congr
    intro x
    change euclideanWeight p x * M.cutTwoPoint r 0 x =
      euclideanWeight p (a - (x + a)) * M.cutTwoPoint r a (x + a)
    have hab : a - (x + a) = -x := by abel
    have ht : M.cutTwoPoint r a (x + a) = M.cutTwoPoint r 0 x := by
      simpa using M.cutTwoPoint_translate r a 0 x
    rw [hab, euclideanWeight_neg, ht]
  simpa [Function.comp_def, sub_eq_add_neg] using
    hs.comp_injective (Equiv.addRight (-a)).injective

end PercLib.CriticalLRP.I529Cases23

namespace PercLib.CriticalLRP.I529Cases23

open PercLib.CriticalLRP
open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.I418C
open PercLib.CriticalLRP.KernelPower

/-- Infinite Cauchy--Schwarz for nonnegative square-summable families. -/
theorem summable_and_tsum_mul_le_sqrt_mul_sqrt {ι : Type*} {f g : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hf2 : Summable fun i => (f i) ^ 2) (hg2 : Summable fun i => (g i) ^ 2) :
    (Summable fun i => f i * g i) ∧
      (∑' i, f i * g i) ≤ √(∑' i, (f i) ^ 2) * √(∑' i, (g i) ^ 2) := by
  have h := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two hf hg (by simpa only [Real.rpow_two] using hf2)
      (by simpa only [Real.rpow_two] using hg2)
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow,
    show (2 : ℝ)⁻¹ = 1 / 2 by norm_num] using h

/-- The square factor is summable and splits into a squared convolution row and
exactly one copy of the weighted spatial moment. -/
theorem summable_splitSquareTerm_and_splitSquareFactor_eq
    (M : SourceModelData) (r : ℝ) (p ℓ : ℕ) (x : M.V)
    (hχ : M.cutMassAt r 0 ≠ ⊤)
    (hW : Summable (fun x : M.V => euclideanWeight p x * M.cutTwoPoint r 0 x)) :
    (Summable (fun ab : M.V × M.V =>
      (polyK (M.cutTwoPoint r) ℓ x ab.1) ^ 2 * weightedCutEdge M r p ab.1 ab.2)) ∧
    splitSquareFactor M r p ℓ x =
      (∑' a : M.V, (polyK (M.cutTwoPoint r) ℓ x a) ^ 2) * cutSpatialMoment M r p := by
  let F : M.V × M.V → ℝ := fun ab =>
    (polyK (M.cutTwoPoint r) ℓ x ab.1) ^ 2 * weightedCutEdge M r p ab.1 ab.2
  have hF0 : ∀ ab, 0 ≤ F ab := fun ab =>
    mul_nonneg (sq_nonneg _) (weightedCutEdge_nonneg M r p ab.1 ab.2)
  have hrow : ∀ a : M.V, Summable (fun b : M.V => F (a, b)) := by
    intro a
    simpa only [F] using (summable_weightedCutEdge M r p a hW).mul_left
      ((polyK (M.cutTwoPoint r) ℓ x a) ^ 2)
  have hrows : ∀ a : M.V, (∑' b : M.V, F (a, b)) =
      (polyK (M.cutTwoPoint r) ℓ x a) ^ 2 * cutSpatialMoment M r p := by
    intro a
    dsimp only [F]
    rw [tsum_mul_left, tsum_weightedCutEdge]
  have houter : Summable (fun a : M.V => ∑' b : M.V, F (a, b)) := by
    simp_rw [hrows]
    exact (cutPolyK_summable_sq_row M r hχ ℓ x).mul_right _
  have hprod : Summable F := (summable_prod_of_nonneg hF0).2 ⟨hrow, houter⟩
  refine ⟨hprod, ?_⟩
  change (∑' ab, F ab) = _
  rw [hprod.tsum_prod' hrow]
  simp_rw [hrows]
  exact tsum_mul_right

/-- Squared rows of a symmetric matrix power are its `2ℓ` diagonal. -/
theorem tsum_sq_cutPolyK (M : SourceModelData) (r : ℝ)
    (hχ : M.cutMassAt r 0 ≠ ⊤) (ℓ : ℕ) (x : M.V) :
    (∑' a : M.V, (polyK (M.cutTwoPoint r) ℓ x a) ^ 2) =
      polyK (M.cutTwoPoint r) (2 * ℓ) x x := by
  rw [show 2 * ℓ = ℓ + ℓ by omega, cutPolyK_add M r hχ]
  apply tsum_congr
  intro a
  rw [cutPolyK_comm M r hχ ℓ a x]
  ring

/-- The source's exact identification
`∑a,b T^ℓ(x,a)^2 ‖a-b‖₂^p T(a,b) = T^(2ℓ)(x,x) E∑‖z‖₂^p`. -/
theorem splitSquareFactor_eq (M : SourceModelData) (r : ℝ) (p ℓ : ℕ) (x : M.V)
    (hχ : M.cutMassAt r 0 ≠ ⊤)
    (hW : Summable (fun x : M.V => euclideanWeight p x * M.cutTwoPoint r 0 x)) :
    splitSquareFactor M r p ℓ x =
      polyK (M.cutTwoPoint r) (2 * ℓ) x x * cutSpatialMoment M r p := by
  rw [(summable_splitSquareTerm_and_splitSquareFactor_eq M r p ℓ x hχ hW).2,
    tsum_sq_cutPolyK M r hχ]

/-- **The `ℓ ≥ 5` weighted-path Cauchy--Schwarz bound.**  The statement is valid
for every `ℓ₁,ℓ₂`; in the source application both are at least two.  The left
hand side is the actual infinite diagram, not a finite or scalar analogue. -/
theorem splitPathDiagram_le_sqrt_splitSquareFactor
    (M : SourceModelData) (r : ℝ) (p ℓ₁ ℓ₂ : ℕ) (y : M.V)
    (hχ : M.cutMassAt r 0 ≠ ⊤)
    (hW : Summable (fun x : M.V => euclideanWeight p x * M.cutTwoPoint r 0 x)) :
    splitPathDiagram M r p ℓ₁ ℓ₂ y ≤
      √(splitSquareFactor M r p ℓ₁ 0) * √(splitSquareFactor M r p ℓ₂ y) := by
  let q : M.V → M.V → ℝ := weightedCutEdge M r p
  let u : M.V × M.V → ℝ := fun ab =>
    polyK (M.cutTwoPoint r) ℓ₁ 0 ab.1 * √(q ab.1 ab.2)
  let v : M.V × M.V → ℝ := fun ab =>
    polyK (M.cutTwoPoint r) ℓ₂ y ab.2 * √(q ab.1 ab.2)
  have hq : ∀ a b, 0 ≤ q a b := weightedCutEdge_nonneg M r p
  have hu : ∀ ab, 0 ≤ u ab := fun ab => mul_nonneg
    (polyK_nonneg _ (fun a b => M.cutTwoPoint_nonneg r a b) _ _ _) (Real.sqrt_nonneg _)
  have hv : ∀ ab, 0 ≤ v ab := fun ab => mul_nonneg
    (polyK_nonneg _ (fun a b => M.cutTwoPoint_nonneg r a b) _ _ _) (Real.sqrt_nonneg _)
  have hu2 : Summable (fun ab => (u ab) ^ 2) := by
    apply (summable_splitSquareTerm_and_splitSquareFactor_eq M r p ℓ₁ 0 hχ hW).1.congr
    intro ab
    dsimp [u, q]
    rw [mul_pow, Real.sq_sqrt (weightedCutEdge_nonneg M r p _ _)]
  have hswap : Summable (fun ab : M.V × M.V =>
      (polyK (M.cutTwoPoint r) ℓ₂ y ab.2) ^ 2 * q ab.2 ab.1) := by
    have hbase := (summable_splitSquareTerm_and_splitSquareFactor_eq
      M r p ℓ₂ y hχ hW).1.comp_injective (Equiv.prodComm M.V M.V).injective
    simpa only [Function.comp_def, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, q] using hbase
  have hv2 : Summable (fun ab => (v ab) ^ 2) := by
    apply hswap.congr
    intro ab
    dsimp [v]
    rw [mul_pow, Real.sq_sqrt (hq _ _),
      show q ab.1 ab.2 = q ab.2 ab.1 from weightedCutEdge_comm M r p _ _]
  have hcs := summable_and_tsum_mul_le_sqrt_mul_sqrt hu hv hu2 hv2
  have husum : (∑' ab, (u ab) ^ 2) = splitSquareFactor M r p ℓ₁ 0 := by
    rw [splitSquareFactor]
    apply tsum_congr
    intro ab
    dsimp [u, q]
    rw [mul_pow, Real.sq_sqrt (weightedCutEdge_nonneg M r p _ _)]
  have hvsum : (∑' ab, (v ab) ^ 2) = splitSquareFactor M r p ℓ₂ y := by
    calc
      (∑' ab, (v ab) ^ 2) = ∑' ab : M.V × M.V,
          (polyK (M.cutTwoPoint r) ℓ₂ y ab.2) ^ 2 * q ab.2 ab.1 := by
        apply tsum_congr
        intro ab
        dsimp [v]
        rw [mul_pow, Real.sq_sqrt (hq _ _),
          show q ab.1 ab.2 = q ab.2 ab.1 from weightedCutEdge_comm M r p _ _]
      _ = ∑' ab : M.V × M.V,
          (polyK (M.cutTwoPoint r) ℓ₂ y ab.1) ^ 2 * q ab.1 ab.2 := by
        exact (Equiv.prodComm M.V M.V).tsum_eq (fun ab : M.V × M.V =>
          (polyK (M.cutTwoPoint r) ℓ₂ y ab.1) ^ 2 * q ab.1 ab.2)
      _ = splitSquareFactor M r p ℓ₂ y := rfl
  have hdiagram : (∑' ab, u ab * v ab) = splitPathDiagram M r p ℓ₁ ℓ₂ y := by
    rw [splitPathDiagram]
    apply tsum_congr
    intro ab
    rw [cutPolyK_comm M r hχ ℓ₂ ab.2 y]
    dsimp [u, v, q]
    calc
      _ = polyK (M.cutTwoPoint r) ℓ₁ 0 ab.1 * polyK (M.cutTwoPoint r) ℓ₂ y ab.2 *
          (√(weightedCutEdge M r p ab.1 ab.2) * √(weightedCutEdge M r p ab.1 ab.2)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (weightedCutEdge_nonneg M r p _ _)]; ring
  calc
    splitPathDiagram M r p ℓ₁ ℓ₂ y = ∑' ab, u ab * v ab := hdiagram.symm
    _ ≤ √(∑' ab, (u ab) ^ 2) * √(∑' ab, (v ab) ^ 2) := hcs.2
    _ = _ := by rw [husum, hvsum]

end PercLib.CriticalLRP.I529Cases23

namespace PercLib.CriticalLRP.I529Cases23

open PercLib.CriticalLRP
open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.I418C

open Filter
open scoped Topology

/-- Diagonal form of the weighted-path estimate.  Translation moves the second
diagonal back to the origin, exactly as in the source display. -/
theorem splitPathDiagram_le_sqrt_diagonal_mul_spatialMoment
    (M : SourceModelData) (r : ℝ) (p ℓ₁ ℓ₂ : ℕ) (y : M.V)
    (hχ : M.cutMassAt r 0 ≠ ⊤)
    (hW : Summable (fun x : M.V => euclideanWeight p x * M.cutTwoPoint r 0 x)) :
    splitPathDiagram M r p ℓ₁ ℓ₂ y ≤
      √(polyK (M.cutTwoPoint r) (2 * ℓ₁) 0 0 *
        polyK (M.cutTwoPoint r) (2 * ℓ₂) 0 0) * cutSpatialMoment M r p := by
  have hdiag : polyK (M.cutTwoPoint r) (2 * ℓ₂) y y =
      polyK (M.cutTwoPoint r) (2 * ℓ₂) 0 0 := by
    have h := cutPolyK_translate M r hχ (2 * ℓ₂) (-y) y y
    simpa using h.symm
  calc
    splitPathDiagram M r p ℓ₁ ℓ₂ y ≤
        √(splitSquareFactor M r p ℓ₁ 0) * √(splitSquareFactor M r p ℓ₂ y) :=
      splitPathDiagram_le_sqrt_splitSquareFactor M r p ℓ₁ ℓ₂ y hχ hW
    _ = √(polyK (M.cutTwoPoint r) (2 * ℓ₁) 0 0 * cutSpatialMoment M r p) *
        √(polyK (M.cutTwoPoint r) (2 * ℓ₂) y y * cutSpatialMoment M r p) := by
      rw [splitSquareFactor_eq M r p ℓ₁ 0 hχ hW,
        splitSquareFactor_eq M r p ℓ₂ y hχ hW]
    _ = √(polyK (M.cutTwoPoint r) (2 * ℓ₁) 0 0 *
        polyK (M.cutTwoPoint r) (2 * ℓ₂) y y) * cutSpatialMoment M r p := by
      have hD1 : 0 ≤ polyK (M.cutTwoPoint r) (2 * ℓ₁) 0 0 :=
        polyK_nonneg _ (fun a b => M.cutTwoPoint_nonneg r a b) _ _ _
      have hD2 : 0 ≤ polyK (M.cutTwoPoint r) (2 * ℓ₂) y y :=
        polyK_nonneg _ (fun a b => M.cutTwoPoint_nonneg r a b) _ _ _
      have hW0 : 0 ≤ cutSpatialMoment M r p := tsum_nonneg fun x =>
        mul_nonneg (pow_nonneg (norm_nonneg _) p) (M.cutTwoPoint_nonneg r 0 x)
      rw [← Real.sqrt_mul (mul_nonneg hD1 hW0),
        show (polyK (M.cutTwoPoint r) (2 * ℓ₁) 0 0 * cutSpatialMoment M r p) *
          (polyK (M.cutTwoPoint r) (2 * ℓ₂) y y * cutSpatialMoment M r p) =
          (polyK (M.cutTwoPoint r) (2 * ℓ₁) 0 0 *
            polyK (M.cutTwoPoint r) (2 * ℓ₂) y y) *
            (cutSpatialMoment M r p * cutSpatialMoment M r p) by ring,
        Real.sqrt_mul (mul_nonneg hD1 hD2), Real.sqrt_mul_self hW0]
    _ = _ := by rw [hdiag]

/-- **High-loop polygon envelope for the I.5.29 path-edge diagram.**  For
`ℓ₁,ℓ₂ ≥ 2` (hence `ℓ = ℓ₁+ℓ₂+1 ≥ 5`), the actual I.4.18 all-radius bound
turns the preceding Cauchy--Schwarz estimate into

`C E(r) χ^(ℓ-4) E_r∑‖x‖₂^p`, with `E(r)=∇_(r^c)+r^(-c)`.

The first-moment asymptotic and finite open triangle are the existing named
I.4.18 inputs, not a new envelope assumption on the path diagram. -/
theorem exists_splitPathDiagram_polygon_envelope
    (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hTri : PercLib.CriticalLRP.TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤)
    (r : ℝ) (hr : 0 < r) (p ℓ₁ ℓ₂ : ℕ) (y : M.V)
    (hχ : M.cutMassAt r 0 ≠ ⊤)
    (hW : Summable (fun x : M.V => euclideanWeight p x * M.cutTwoPoint r 0 x))
    (hℓ₁ : 2 ≤ ℓ₁) (hℓ₂ : 2 ≤ ℓ₂) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      splitPathDiagram M r p ℓ₁ ℓ₂ y ≤
        C * ((M.nablaTail (r ^ c)).toReal + r ^ (-c)) *
          ((M.cutMassAt r 0).toReal) ^ (ℓ₁ + ℓ₂ + 1 - 4) * cutSpatialMoment M r p := by
  obtain ⟨c, C, hc, hC, hpoly⟩ :=
    exists_uniform_source_polygon_bound_of_triangle_first_moment_all_radii M hP hTri
  refine ⟨c, C, hc, hC, ?_⟩
  let χ : ℝ := (M.cutMassAt r 0).toReal
  let E : ℝ := (M.nablaTail (r ^ c)).toReal + r ^ (-c)
  let A₁ : ℝ := C * E * χ ^ (2 * ℓ₁ - 3)
  let A₂ : ℝ := C * E * χ ^ (2 * ℓ₂ - 3)
  let X : ℝ := C * E * χ ^ (ℓ₁ + ℓ₂ + 1 - 4)
  have hD1 := (hpoly (ell := 2 * ℓ₁) (by omega) r hr (0 : M.V)).2
  have hD2 := (hpoly (ell := 2 * ℓ₂) (by omega) r hr (0 : M.V)).2
  change polyK (M.cutTwoPoint r) (2 * ℓ₁) 0 0 ≤ A₁ at hD1
  change polyK (M.cutTwoPoint r) (2 * ℓ₂) 0 0 ≤ A₂ at hD2
  have hE0 : 0 ≤ E := add_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hr.le _)
  have hχ0 : 0 ≤ χ := ENNReal.toReal_nonneg
  have hA10 : 0 ≤ A₁ := mul_nonneg (mul_nonneg hC.le hE0) (pow_nonneg hχ0 _)
  have hA20 : 0 ≤ A₂ := mul_nonneg (mul_nonneg hC.le hE0) (pow_nonneg hχ0 _)
  have hP20 : 0 ≤ polyK (M.cutTwoPoint r) (2 * ℓ₂) 0 0 :=
    polyK_nonneg _ (fun a b => M.cutTwoPoint_nonneg r a b) _ _ _
  have hprod : polyK (M.cutTwoPoint r) (2 * ℓ₁) 0 0 *
      polyK (M.cutTwoPoint r) (2 * ℓ₂) 0 0 ≤ A₁ * A₂ :=
    mul_le_mul hD1 hD2 hP20 hA10
  have hexp : (2 * ℓ₁ - 3) + (2 * ℓ₂ - 3) = 2 * (ℓ₁ + ℓ₂ + 1 - 4) := by omega
  have hX0 : 0 ≤ X := mul_nonneg (mul_nonneg hC.le hE0) (pow_nonneg hχ0 _)
  have hsq : A₁ * A₂ = X ^ 2 := by
    dsimp [A₁, A₂, X]
    calc
      C * E * χ ^ (2 * ℓ₁ - 3) * (C * E * χ ^ (2 * ℓ₂ - 3)) =
          (C * E) ^ 2 * (χ ^ (2 * ℓ₁ - 3) * χ ^ (2 * ℓ₂ - 3)) := by ring
      _ = (C * E) ^ 2 * χ ^ ((2 * ℓ₁ - 3) + (2 * ℓ₂ - 3)) := by rw [pow_add]
      _ = _ := by rw [hexp]; ring
  have hsqrt : √(A₁ * A₂) = X := by rw [hsq, Real.sqrt_sq hX0]
  have hW0 : 0 ≤ cutSpatialMoment M r p := tsum_nonneg fun x =>
    mul_nonneg (pow_nonneg (norm_nonneg _) p) (M.cutTwoPoint_nonneg r 0 x)
  calc
    splitPathDiagram M r p ℓ₁ ℓ₂ y ≤
        √(polyK (M.cutTwoPoint r) (2 * ℓ₁) 0 0 *
          polyK (M.cutTwoPoint r) (2 * ℓ₂) 0 0) * cutSpatialMoment M r p :=
      splitPathDiagram_le_sqrt_diagonal_mul_spatialMoment M r p ℓ₁ ℓ₂ y hχ hW
    _ ≤ √(A₁ * A₂) * cutSpatialMoment M r p :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hprod) hW0
    _ = X * cutSpatialMoment M r p := by rw [hsqrt]
    _ = _ := rfl

end PercLib.CriticalLRP.I529Cases23

#print axioms PercLib.CriticalLRP.I529Cases23.splitPathDiagram_le_sqrt_splitSquareFactor
#print axioms PercLib.CriticalLRP.I529Cases23.splitPathDiagram_le_sqrt_diagonal_mul_spatialMoment
#print axioms PercLib.CriticalLRP.I529Cases23.exists_splitPathDiagram_polygon_envelope
