module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I527.SourceMono.Basic

/-! # Arbitrary source monomials for the I.5.27 middle estimate -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false
set_option linter.style.haveILetI false

@[expose] public section

open scoped ENNReal NNReal BigOperators
open MeasureTheory

namespace PercLib.CriticalLRP.I527

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I59
open PercLib.CriticalLRP.Orchestration

noncomputable section

/-- A monomial on the source lattice, represented by its ordered family of
linear directions.  The empty family is the constant monomial `1`. -/
structure SourceMonomial (d : ℕ) where
  degree : ℕ
  direction : Fin degree → Fin d → ℝ

namespace SourceMonomial

variable {d : ℕ}

/-- Evaluation of the represented monomial. -/
noncomputable def eval (P : SourceMonomial d) (x : Fin d → ℤ) : ℝ :=
  ∏ j, latticeDot x (P.direction j)

/-- The additive envelope used in the AM–GM comparison. -/
noncomputable def envelope (P : SourceMonomial d) (x : Fin d → ℤ) : ℝ :=
  ∑ j, |latticeDot x (P.direction j)|

theorem envelope_nonneg (P : SourceMonomial d) (x : Fin d → ℤ) :
    0 ≤ P.envelope x := by
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Absolute value of a monomial is bounded by the degree power of its
additive envelope. -/
theorem abs_eval_le (P : SourceMonomial d) (x : Fin d → ℤ) :
    |P.eval x| ≤ P.envelope x ^ (P.degree : ℝ) := by
  have hterm : ∀ j, |latticeDot x (P.direction j)| ≤ P.envelope x := by
    intro j
    exact Finset.single_le_sum (fun k _ => abs_nonneg (latticeDot x (P.direction k)))
      (Finset.mem_univ j)
  have hprod : (∏ j, |latticeDot x (P.direction j)|) ≤ P.envelope x ^ P.degree := by
    calc
      (∏ j, |latticeDot x (P.direction j)|) ≤ ∏ _j : Fin P.degree, P.envelope x :=
        Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => hterm j)
      _ = P.envelope x ^ P.degree := by simp
  rw [eval, Finset.abs_prod, Real.rpow_natCast]
  exact hprod

end SourceMonomial

variable (M : SourceModelData)

/-- Total degree of a finite family of source monomials. -/
noncomputable def totalDegree {n : ℕ} (P : Fin n → SourceMonomial M.d) : ℕ :=
  ∑ i, (P i).degree

/-- **Arbitrary normalized-source monomial estimate.**  This is the exact
positive-degree middle piece of I.5.27.  No asymptotic for the remaining
spatial moment is assumed, and the cutoff law is the actual `M.cutLaw`. -/
theorem source_monomial_amgm_cs_le {n : ℕ} (hn : 1 ≤ n) (r : ℝ)
    (P : Fin n → SourceMonomial M.d) (hP : 0 < totalDegree M P) :
    (∫⁻ ω, clusterWeightedSum 0
        (fun x => ∏ i, ENNReal.ofReal |(P i).eval (x i)|) ω ∂(M.cutLaw r)) ≤
      Finset.univ.sup fun i =>
        (∫⁻ ω, Percolation.cardFun (cluster ω 0) ^ (2 * n - 1) ∂(M.cutLaw r)) ^
            (1 / (2 : ℝ)) *
          (∫⁻ ω, clusterSpatialSum
            (fun y => (ENNReal.ofReal ((P i).envelope y ^ (totalDegree M P : ℝ))) ^ 2)
              0 ω ∂(M.cutLaw r)) ^ (1 / (2 : ℝ)) := by
  letI : MeasurableSpace M.V := ⊤
  letI : MeasurableSingletonClass M.V := inferInstance
  let q : Fin n → ℝ := fun i => (P i).degree
  let A : Fin n → M.V → ℝ := fun i x => (P i).envelope x
  have hqr : ∀ i, 0 ≤ q i := fun i => Nat.cast_nonneg _
  have hPr : 0 < ∑ i, q i := by
    change 0 < ∑ i, ((P i).degree : ℝ)
    exact_mod_cast hP
  have hA : ∀ i y, 0 ≤ A i y := fun i y => (P i).envelope_nonneg y
  have hleft : (∫⁻ ω, clusterWeightedSum 0
        (fun x => ∏ i, ENNReal.ofReal |(P i).eval (x i)|) ω ∂(M.cutLaw r)) ≤
      ∫⁻ ω, clusterWeightedSum 0
        (fun x => ∏ i, ENNReal.ofReal (A i (x i) ^ q i)) ω ∂(M.cutLaw r) := by
    apply lintegral_mono
    intro ω
    unfold clusterWeightedSum
    apply ENNReal.tsum_le_tsum
    intro x
    apply mul_le_mul_of_nonneg_right ?_ (zero_le)
    apply Finset.prod_le_prod₀ (fun i _ => zero_le)
    intro i hi
    exact ENNReal.ofReal_le_ofReal ((P i).abs_eval_le (x i))
  have hmain := clusterWeightedSum_amgm_cs_le (M.cutLaw r) 0 hn q A hqr hPr hA
  exact hleft.trans (by simpa only [q, A, totalDegree, Nat.cast_sum] using hmain)

end

end PercLib.CriticalLRP.I527

#print axioms PercLib.CriticalLRP.I527.SourceMonomial.abs_eval_le
#print axioms PercLib.CriticalLRP.I527.source_monomial_amgm_cs_le

namespace PercLib.CriticalLRP.I527

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I59
open PercLib.CriticalLRP.Orchestration

noncomputable section

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The constant labelled weight is exactly the `n`-th extended cluster-volume
power. -/
theorem clusterWeightedSum_const (o : V) {n : ℕ} (ω : Config V) :
    clusterWeightedSum o (n := n) (fun _ => (1 : ℝ≥0∞)) ω =
      Percolation.cardFun (cluster ω o) ^ n := by
  unfold clusterWeightedSum
  calc
    (∑' x : Fin n → V, (1 : ℝ≥0∞) * (I417A.labelEvent o x).indicator
        (fun _ => (1 : ℝ≥0∞)) ω) =
        ∑' x : Fin n → V, ∏ i, (cluster ω o).indicator
          (fun _ => (1 : ℝ≥0∞)) (x i) := by
      apply tsum_congr
      intro x
      simpa only [one_mul] using labelEvent_indicator_eq_prod o x ω
    _ = ∏ _i : Fin n, ∑' y : V, (cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) y :=
      tsum_pi_prod _
    _ = Percolation.cardFun (cluster ω o) ^ n := by
      have h1 : (∑' y : V, (cluster ω o).indicator (fun _ => (1 : ℝ≥0∞)) y) =
          Percolation.cardFun (cluster ω o) := by
        rw [← clusterSpatialSum_one o ω]
        simp [clusterSpatialSum]
      rw [h1]
      simp

variable (M : SourceModelData)

/-- Vanishing total degree forces every factor to be the constant monomial. -/
theorem eval_eq_one_of_totalDegree_eq_zero {n : ℕ} (P : Fin n → SourceMonomial M.d)
    (hP : totalDegree M P = 0) (i : Fin n) (x : M.V) : |(P i).eval x| = 1 := by
  have hsum : ∑ j, (P j).degree = 0 := hP
  have hi : (P i).degree = 0 := by
    have hle := Finset.single_le_sum (fun j _ => Nat.zero_le (P j).degree)
      (Finset.mem_univ i)
    rw [hsum] at hle
    exact Nat.eq_zero_of_le_zero hle
  simp [SourceMonomial.eval, hi]

/-- At total degree zero the source monomial sum is the actual cutoff volume
moment, with no spatial estimate needed. -/
theorem source_monomial_lintegral_eq_cutMoment_of_degree_zero {n : ℕ} (r : ℝ)
    (P : Fin n → SourceMonomial M.d) (hP : totalDegree M P = 0) :
    (∫⁻ ω, clusterWeightedSum 0
        (fun x => ∏ i, ENNReal.ofReal |(P i).eval (x i)|) ω ∂(M.cutLaw r)) =
      M.cutMoment n r := by
  letI : MeasurableSpace M.V := ⊤
  letI : MeasurableSingletonClass M.V := inferInstance
  simp_rw [eval_eq_one_of_totalDegree_eq_zero M P hP]
  simp only [ENNReal.ofReal_one, Finset.prod_const, one_pow]
  unfold SourceModelData.cutMoment
  apply lintegral_congr
  intro ω
  simpa only [Percolation.cardFun_eq_encard, ← clusterVol_eq_encard] using
    clusterWeightedSum_const 0 (n := n) ω

end

end PercLib.CriticalLRP.I527

#print axioms PercLib.CriticalLRP.I527.clusterWeightedSum_const
#print axioms PercLib.CriticalLRP.I527.eval_eq_one_of_totalDegree_eq_zero
#print axioms PercLib.CriticalLRP.I527.source_monomial_lintegral_eq_cutMoment_of_degree_zero

namespace PercLib.CriticalLRP.I527.SourceMonomial

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I59
open PercLib.CriticalLRP.TreeExpansion

noncomputable section

variable {d : ℕ}

/-- Exact directional path bound for the squared envelope power. -/
theorem envelope_rpow_sq_le (P : SourceMonomial d) (x : Fin d → ℤ)
    {p : ℝ} (hp : 0 < p) :
    (P.envelope x ^ p) ^ 2 ≤
      (P.degree : ℝ) ^ (max (2 * p - 1) 0) *
        ∑ j, (|latticeDot x (P.direction j)| ^ p) ^ 2 := by
  by_cases hd : P.degree = 0
  · simp [SourceMonomial.envelope, hd, Real.zero_rpow, hp.ne']
  · have hdeg : 1 ≤ P.degree := Nat.one_le_iff_ne_zero.mpr hd
    have hp2 : 0 ≤ 2 * p := by positivity
    have h := path_rpow_le (V := ℝ) (A := fun a : ℝ => |a|)
      (fun a => abs_nonneg a) (by simp) (fun a b => abs_add_le a b) hp2 hdeg
      (fun j => |latticeDot x (P.direction j)|)
    have hsumabs : |(∑ j, |latticeDot x (P.direction j)|)| = P.envelope x :=
      abs_of_nonneg (P.envelope_nonneg x)
    have hcomm : (2 : ℝ) * p = p * 2 := mul_comm _ _
    rw [hcomm]
    rw [hsumabs, hcomm] at h
    simp only [abs_abs] at h
    have heq := Real.rpow_mul_natCast (P.envelope_nonneg x) p 2
    rw [← heq]
    have hs : (∑ j, (|latticeDot x (P.direction j)| ^ p) ^ 2) =
        ∑ j, |latticeDot x (P.direction j)| ^ (p * 2) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact (Real.rpow_mul_natCast (abs_nonneg (latticeDot x (P.direction j))) p 2).symm
    rw [hs]
    exact h

end

end PercLib.CriticalLRP.I527.SourceMonomial

#print axioms PercLib.CriticalLRP.I527.SourceMonomial.envelope_rpow_sq_le
