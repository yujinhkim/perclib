/-
Case 1 (`d > 3α`) of Proposition I.4.20: the moment order bounds
`E_{β_c,r}|K|^m ≍ r^{(2m-1)α}`.

Source: Hutchcroft, arXiv:2508.18807v1, proof of Proposition I.4.20, Case 1:
"since `E_r|K| ≍ r^α` and `E_r|K|² ≍ r^{3α}`, it follows from the tree-graph
inequality and Hölder's inequality that `E_r|K|^p ≍_p r^{(2p-1)α}`".

The upper bound is the ordinary tree-graph bound (`cutMoment_le_dfactorial`,
the production form of Lemma I.4.16 at `k = 0`); the lower bound is the
Lyapunov/log-convexity inequality `(E|K|²)^{m-1} E|K| ≤ E|K|^m (E|K|)^{m-1}`
(`I420Case3.MomentLogConvex.momR_two_pow_mul_le`).  No Case-2 or Case-3 input
(triangle condition, hydrodynamics) is used.
-/
module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I420.CaseOne.Defs

/-!
Case-1 moment order bounds `E_{β_c,r}|K|^m ≍ r^{(2m-1)α}` for
Proposition I.4.20, from the first/second moment asymptotics, the ordinary
tree-graph bound and Lyapunov log-convexity.
-/

set_option linter.hashCommand false

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP

namespace CaseOne

open PercLib.CriticalLRP.Orchestration

variable {M : SourceModelData}

/-- The normalization constant `κ = α/β_c` of the first-moment asymptotic. -/
public def case1Kap (M : SourceModelData) : ℝ := M.α / (M.betaCrit : ℝ)

public theorem case1Kap_pos (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) : 0 < case1Kap M :=
  div_pos M.hα (M.betaCrit_coe_pos (M.betaCrit_coe_ne_zero_of_hP hP))

/-- **Upper half of the first-moment order bound** from `hP`. -/
theorem eventually_case1Mom_one_le
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) :
    ∀ᶠ r : ℝ in atTop, M.case1Mom 1 r ≤ 2 * case1Kap M * r ^ M.α := by
  have hκ := case1Kap_pos hP
  have hlt : ∀ᶠ r : ℝ in atTop,
      (M.cutMassAt r 0).toReal / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α) < 2 :=
    (tendsto_order.1 hP).2 2 (by norm_num)
  filter_upwards [hlt, eventually_gt_atTop (0 : ℝ)] with r hr hr0
  have hpos : 0 < (M.α / (M.betaCrit : ℝ)) * r ^ M.α :=
    mul_pos (case1Kap_pos hP) (Real.rpow_pos_of_pos hr0 _)
  have h2 : (M.cutMassAt r 0).toReal < 2 * ((M.α / (M.betaCrit : ℝ)) * r ^ M.α) := by
    rw [div_lt_iff₀ hpos] at hr
    linarith
  rw [M.case1Mom_one_eq_cutMassAt]
  calc (M.cutMassAt r 0).toReal
      ≤ 2 * ((M.α / (M.betaCrit : ℝ)) * r ^ M.α) := le_of_lt h2
    _ = 2 * case1Kap M * r ^ M.α := by rw [case1Kap]; ring

/-- **Lower half of the first-moment order bound** from `hP`. -/
theorem eventually_case1Mom_one_ge
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) :
    ∀ᶠ r : ℝ in atTop, case1Kap M / 2 * r ^ M.α ≤ M.case1Mom 1 r := by
  have hκ := case1Kap_pos hP
  have hlt : ∀ᶠ r : ℝ in atTop,
      (1 / 2 : ℝ) < (M.cutMassAt r 0).toReal / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α) :=
    (tendsto_order.1 hP).1 (1 / 2) (by norm_num)
  filter_upwards [hlt, eventually_gt_atTop (0 : ℝ)] with r hr hr0
  have hpos : 0 < (M.α / (M.betaCrit : ℝ)) * r ^ M.α :=
    mul_pos (case1Kap_pos hP) (Real.rpow_pos_of_pos hr0 _)
  have h2 : (1 / 2) * ((M.α / (M.betaCrit : ℝ)) * r ^ M.α) < (M.cutMassAt r 0).toReal := by
    rw [lt_div_iff₀ hpos] at hr
    linarith
  rw [M.case1Mom_one_eq_cutMassAt]
  calc case1Kap M / 2 * r ^ M.α = (1 / 2) * ((M.α / (M.betaCrit : ℝ)) * r ^ M.α) := by
        rw [case1Kap]; ring
    _ ≤ (M.cutMassAt r 0).toReal := le_of_lt h2

end CaseOne

end PercLib.CriticalLRP

namespace PercLib.CriticalLRP

namespace CaseOne

open PercLib.CriticalLRP.Orchestration

variable {M : SourceModelData}

/-- **The ordinary tree-graph bound of Lemma I.4.16 (`k = 0`)** in real form:
`E|K|^m ≤ (2m-3)!! (E|K|)^{2m-1}`. -/
theorem case1Mom_le_treeGraph {r : ℝ} (h1 : M.cutMoment 1 r ≠ ⊤) {m : ℕ} (hm : 1 ≤ m) :
    M.case1Mom m r ≤ (VolumeMoments.M (m - 1) : ℝ) * (M.case1Mom 1 r) ^ (2 * m - 1) := by
  have h := cutMoment_le_dfactorial M r hm
  have htop : ((VolumeMoments.M (m - 1) : ℝ≥0∞) * (M.cutMoment 1 r) ^ (2 * m - 1)) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top h1)
  have hreal := ENNReal.toReal_mono htop h
  simpa only [M.case1Mom_eq_toReal_cutMoment, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_natCast] using hreal

/-- **Case-1 upper moment order bound**: `E|K|^m ⪯ r^{(2m-1)α}`. -/
theorem exists_eventually_case1Mom_le
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      M.case1Mom m r ≤ C * r ^ ((2 * (m : ℝ) - 1) * M.α) := by
  have h1 : ∀ r : ℝ, M.cutMoment 1 r ≠ ⊤ := M.cutMoment_one_ne_top_of_asymptotic hP
  have hK0 : 0 ≤ (VolumeMoments.M (m - 1) : ℝ) * (2 * case1Kap M) ^ (2 * m - 1) := by
    have hMpos : (0 : ℝ) ≤ (VolumeMoments.M (m - 1) : ℝ) := by
      exact_mod_cast (VolumeMoments.M_pos (m - 1)).le
    have hkp := case1Kap_pos (M := M) hP
    exact mul_nonneg hMpos (pow_nonneg (by positivity) _)
  refine ⟨max 1 ((VolumeMoments.M (m - 1) : ℝ) * (2 * case1Kap M) ^ (2 * m - 1)),
    lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  have hcast : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
    have h2m : 1 ≤ 2 * m := by omega
    rw [Nat.cast_sub h2m]
    push_cast
    ring
  filter_upwards [eventually_case1Mom_one_le (M := M) hP, eventually_gt_atTop (0 : ℝ)]
    with r hr hr0
  have hnn : (0 : ℝ) ≤ M.case1Mom 1 r := by
    rw [M.case1Mom_eq_toReal_cutMoment]; exact ENNReal.toReal_nonneg
  have hbase0 : (0 : ℝ) ≤ 2 * case1Kap M * r ^ M.α := by
    have hkp := case1Kap_pos (M := M) hP
    positivity
  have hpow : (r ^ M.α) ^ (2 * m - 1) = r ^ ((2 * (m : ℝ) - 1) * M.α) := by
    calc (r ^ M.α) ^ (2 * m - 1)
        = (r ^ M.α) ^ (((2 * m - 1 : ℕ) : ℝ)) :=
          (Real.rpow_natCast (r ^ M.α) (2 * m - 1)).symm
      _ = r ^ (M.α * (((2 * m - 1 : ℕ) : ℝ))) :=  (Real.rpow_mul (le_of_lt hr0) _ _).symm
      _ = r ^ ((2 * (m : ℝ) - 1) * M.α) := by
          rw [hcast]
          congr 1
          ring
  calc M.case1Mom m r
      ≤ (VolumeMoments.M (m - 1) : ℝ) * (M.case1Mom 1 r) ^ (2 * m - 1) :=
        case1Mom_le_treeGraph (h1 r) hm
    _ ≤ (VolumeMoments.M (m - 1) : ℝ) * (2 * case1Kap M * r ^ M.α) ^ (2 * m - 1) := by
        have hstep : (M.case1Mom 1 r) ^ (2 * m - 1)
            ≤ (2 * case1Kap M * r ^ M.α) ^ (2 * m - 1) :=
          pow_le_pow_left₀ hnn hr _
        have hMnn : (0 : ℝ) ≤ (VolumeMoments.M (m - 1) : ℝ) := by
          exact_mod_cast (VolumeMoments.M_pos (m - 1)).le
        exact mul_le_mul_of_nonneg_left hstep hMnn
    _ = ((VolumeMoments.M (m - 1) : ℝ) * (2 * case1Kap M) ^ (2 * m - 1))
          * r ^ ((2 * (m : ℝ) - 1) * M.α) := by
        rw [mul_pow, hpow]
        ring
    _ ≤ max 1 ((VolumeMoments.M (m - 1) : ℝ) * (2 * case1Kap M) ^ (2 * m - 1))
          * r ^ ((2 * (m : ℝ) - 1) * M.α) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg (le_of_lt hr0) _)

end CaseOne

end PercLib.CriticalLRP

namespace PercLib.CriticalLRP

namespace CaseOne

open PercLib.CriticalLRP.Orchestration

variable {M : SourceModelData}

/-- The Lyapunov inequality of Lemma I.4.16's proof, in the divided form used
below: `(E|K|²)^n ≤ E|K|^{n+1} (E|K|)^{n-1}` for `n ≥ 1`. -/
theorem case1Mom_lyapunov (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) {r : ℝ}
    {n : ℕ} (hn : 1 ≤ n) :
    (M.case1Mom 2 r) ^ n ≤ M.case1Mom (n + 1) r * (M.case1Mom 1 r) ^ (n - 1) := by
  have h1 : ∀ i : ℕ, M.cutMoment i r ≠ ⊤ := fun i =>
    cutMoment_ne_top_of_one M r (M.cutMoment_one_ne_top_of_asymptotic hP r) i
  have hfin : ∀ i : ℕ, 1 ≤ i → i ≤ n + 2 →
      I420Case1.powMomentAt (M.cutProb r) i (0 : M.V) ≠ ⊤ := by
    intro i _ _
    rw [M.powMomentAt_cutProb_eq_cutMoment]
    exact h1 i
  have h := I420Case3.MomentLogConvex.momR_two_pow_mul_le (π := M.cutProb r) (0 : M.V) n hfin
  have h1pos : (0 : ℝ) < M.case1Mom 1 r := by
    rw [M.case1Mom_eq_toReal_cutMoment]
    exact ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le one_pos (M.one_le_cutMoment 1 r)))
      (M.cutMoment_one_ne_top_of_asymptotic hP r)
  have h1ne : M.case1Mom 1 r ≠ 0 := h1pos.ne'
  have h' : (M.case1Mom 2 r) ^ n * M.case1Mom 1 r ≤
      M.case1Mom (n + 1) r * (M.case1Mom 1 r) ^ n := h
  have hdiv : (M.case1Mom 2 r) ^ n * M.case1Mom 1 r / M.case1Mom 1 r ≤
      M.case1Mom (n + 1) r * (M.case1Mom 1 r) ^ n / M.case1Mom 1 r :=
    div_le_div_of_nonneg_right h' h1pos.le
  have hleft : (M.case1Mom 2 r) ^ n * M.case1Mom 1 r / M.case1Mom 1 r
      = (M.case1Mom 2 r) ^ n := mul_div_cancel_right₀ _ h1ne
  have hright : M.case1Mom (n + 1) r * (M.case1Mom 1 r) ^ n / M.case1Mom 1 r
      = M.case1Mom (n + 1) r * (M.case1Mom 1 r) ^ (n - 1) := by
    have hsplit : (M.case1Mom 1 r) ^ n = (M.case1Mom 1 r) ^ (n - 1) * M.case1Mom 1 r := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [hsplit, ← mul_assoc, mul_div_cancel_right₀ _ h1ne]
  rwa [hleft, hright] at hdiv

/-- The second-moment lower order bound from the Case-1 second-moment
asymptotic `E|K|² ∼ A r^{3α}` (Proposition I.4.15). -/
theorem eventually_case1Mom_two_ge {A : ℝ} (hA : 0 < A)
    (h2 : Tendsto (fun r : ℝ => M.case1Mom 2 r / (A * r ^ (3 * M.α))) atTop (𝓝 1)) :
    ∀ᶠ r : ℝ in atTop, A / 2 * r ^ (3 * M.α) ≤ M.case1Mom 2 r := by
  have hlt : ∀ᶠ r : ℝ in atTop, (1 / 2 : ℝ) < M.case1Mom 2 r / (A * r ^ (3 * M.α)) :=
    (tendsto_order.1 h2).1 (1 / 2) (by norm_num)
  filter_upwards [hlt, eventually_gt_atTop (0 : ℝ)] with r hr hr0
  have hpos : 0 < A * r ^ (3 * M.α) := mul_pos hA (Real.rpow_pos_of_pos hr0 _)
  have h2' : (1 / 2) * (A * r ^ (3 * M.α)) < M.case1Mom 2 r := by
    rw [lt_div_iff₀ hpos] at hr
    linarith
  calc A / 2 * r ^ (3 * M.α) = (1 / 2) * (A * r ^ (3 * M.α)) := by ring
    _ ≤ M.case1Mom 2 r := le_of_lt h2'

/-- **Case-1 lower moment order bound**: `c r^{(2m-1)α} ≤ E|K|^m`, from
`E|K| ≍ r^α`, `E|K|² ≍ r^{3α}` and Lyapunov's inequality. -/
theorem exists_eventually_case1Mom_ge
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    {A : ℝ} (hA : 0 < A)
    (h2 : Tendsto (fun r : ℝ => M.case1Mom 2 r / (A * r ^ (3 * M.α))) atTop (𝓝 1))
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in atTop,
      c * r ^ ((2 * (m : ℝ) - 1) * M.α) ≤ M.case1Mom m r := by
  rcases eq_or_lt_of_le hm with hm1 | hm2
  · -- `m = 1`: the first-moment asymptotic itself
    have hm1' : m = 1 := hm1.symm
    subst hm1'
    refine ⟨case1Kap M / 2, by have := case1Kap_pos (M := M) hP; positivity, ?_⟩
    have h := eventually_case1Mom_one_ge (M := M) hP
    have hexp : ((2 * ((1 : ℕ) : ℝ) - 1) * M.α) = M.α := by norm_num
    filter_upwards [h] with r hr
    rwa [hexp]
  · -- `m ≥ 2`: Lyapunov
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hn : 1 ≤ n := by omega
    have hKpos : 0 < (2 * case1Kap M) ^ (n - 1) :=
      pow_pos (by have := case1Kap_pos (M := M) hP; positivity) _
    refine ⟨(A / 2) ^ n / (2 * case1Kap M) ^ (n - 1),
      div_pos (pow_pos (by positivity) _) hKpos, ?_⟩
    have hmom1le := eventually_case1Mom_one_le (M := M) hP
    have hmom2ge := eventually_case1Mom_two_ge (M := M) hA h2
    filter_upwards [hmom1le, hmom2ge, eventually_gt_atTop (0 : ℝ)] with r hle hge hr
    have hlyap : (M.case1Mom 2 r) ^ n ≤ M.case1Mom (n + 1) r * (M.case1Mom 1 r) ^ (n - 1) :=
      case1Mom_lyapunov (M := M) hP hn
    have hpow1 : (0 : ℝ) ≤ (A / 2) * r ^ (3 * M.α) := by positivity
    have hstep1 : ((A / 2) * r ^ (3 * M.α)) ^ n ≤ (M.case1Mom 2 r) ^ n :=
      pow_le_pow_left₀ hpow1 hge n
    have hmom1nn' : (0 : ℝ) ≤ M.case1Mom 1 r := by
      rw [M.case1Mom_eq_toReal_cutMoment]; exact ENNReal.toReal_nonneg
    have hstep2 : (M.case1Mom 1 r) ^ (n - 1) ≤ (2 * case1Kap M * r ^ M.α) ^ (n - 1) :=
      pow_le_pow_left₀ hmom1nn' hle _
    have hmomnn : (0 : ℝ) ≤ M.case1Mom (n + 1) r := by
      rw [M.case1Mom_eq_toReal_cutMoment]; exact ENNReal.toReal_nonneg
    have hstep3 : M.case1Mom (n + 1) r * (M.case1Mom 1 r) ^ (n - 1)
        ≤ M.case1Mom (n + 1) r * (2 * case1Kap M * r ^ M.α) ^ (n - 1) :=
      mul_le_mul_of_nonneg_left hstep2 hmomnn
    have hmain : ((A / 2) * r ^ (3 * M.α)) ^ n
        ≤ M.case1Mom (n + 1) r * (2 * case1Kap M * r ^ M.α) ^ (n - 1) :=
      le_trans hstep1 (le_trans hlyap hstep3)
    -- rewrite both sides as a constant times a power
    have hcast2 : (((n - 1 : ℕ)) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn]; simp
    have hpow3 : (r ^ (3 * M.α)) ^ n = r ^ (3 * M.α * n) := by
      calc (r ^ (3 * M.α)) ^ n
          = (r ^ (3 * M.α)) ^ ((n : ℕ) : ℝ) :=
            (Real.rpow_natCast (r ^ (3 * M.α)) n).symm
        _ = r ^ (3 * M.α * ((n : ℕ) : ℝ)) := (Real.rpow_mul (le_of_lt hr) _ _).symm
        _ = r ^ (3 * M.α * n) := by norm_num
    have hpowα : (r ^ M.α) ^ (n - 1) = r ^ (M.α * ((n : ℝ) - 1)) := by
      calc (r ^ M.α) ^ (n - 1)
          = (r ^ M.α) ^ (((n - 1 : ℕ)) : ℝ) :=
            (Real.rpow_natCast (r ^ M.α) (n - 1)).symm
        _ = r ^ (M.α * (((n - 1 : ℕ)) : ℝ)) := (Real.rpow_mul (le_of_lt hr) _ _).symm
        _ = r ^ (M.α * ((n : ℝ) - 1)) := by rw [hcast2]
    have hrewrite : ((A / 2) * r ^ (3 * M.α)) ^ n = (A / 2) ^ n * r ^ (3 * M.α * n) := by
      rw [mul_pow, hpow3]
    have hrewrite2 : M.case1Mom (n + 1) r * (2 * case1Kap M * r ^ M.α) ^ (n - 1)
        = M.case1Mom (n + 1) r * ((2 * case1Kap M) ^ (n - 1) * r ^ (M.α * ((n : ℝ) - 1))) := by
      rw [mul_pow, hpowα]
    rw [hrewrite, hrewrite2] at hmain
    -- the exponent arithmetic
    have hexpsum : (2 * ((n : ℝ) + 1) - 1) * M.α + M.α * ((n : ℝ) - 1) = 3 * M.α * n := by
      ring
    rw [div_mul_eq_mul_div, div_le_iff₀ hKpos]
    have hrψ : 0 < r ^ (M.α * ((n : ℝ) - 1)) := Real.rpow_pos_of_pos hr _
    refine le_of_mul_le_mul_right ?_ hrψ
    calc (A / 2) ^ n * r ^ ((2 * ((n + 1 : ℕ) : ℝ) - 1) * M.α) * r ^ (M.α * ((n : ℝ) - 1))
        = (A / 2) ^ n * r ^ ((2 * ((n : ℝ) + 1) - 1) * M.α + M.α * ((n : ℝ) - 1)) := by
          rw [mul_assoc, ← Real.rpow_add hr]
          push_cast
          ring
      _ = (A / 2) ^ n * r ^ (3 * M.α * n) := by rw [hexpsum]
      _ ≤ M.case1Mom (n + 1) r * ((2 * case1Kap M) ^ (n - 1) * r ^ (M.α * ((n : ℝ) - 1))) :=
          hmain
      _ = M.case1Mom (n + 1) r * (2 * case1Kap M) ^ (n - 1) * r ^ (M.α * ((n : ℝ) - 1)) := by
          ring

end CaseOne

end PercLib.CriticalLRP
