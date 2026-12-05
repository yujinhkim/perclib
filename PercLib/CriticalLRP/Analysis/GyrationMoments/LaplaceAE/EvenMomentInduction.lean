/-
# Even spatial moments of the cutoff cluster: the `α ≥ 2` Laplace-coefficient induction

Source: T. Hutchcroft, *Critical long-range percolation I*, arXiv:2508.18807v1,
Proposition I.5.14 (statement, p. 68) and its proof (pp. 74-75), together with
Lemma I.5.18 (the even-moment ODE, p. 72) and Lemma I.4.21 (the driven ODE,
already integrated in production as `Analysis/Lemma_I_4_21`).

The paper's Proposition I.5.14 in the regime `α ≥ 2` asserts

  E_{βc,r}[Σ_{x∈K}⟨x,u⟩^{2p}]
    ~ (2p)!/2^p * (E_{βc,r}[Σ_{x∈K}⟨x,u⟩²] / E_{βc,r}|K|)^p * E_{βc,r}|K| .

The proof is an induction on `p`.  Its two ingredients are

* (I.5.22)/(I.5.23): the asymptotic ODE for the `p`-th moment, whose driving
  term is a fixed linear combination of products `F_a F_{p-a}` of *lower*
  moments (so the induction hypothesis can substitute the corresponding
  coefficients), and
* Lemma I.4.21 applied with driver `h = α K_p H_p`, scale exponent
  `b = α(p+1)` and `a = 2α`.

The coefficient `K_p / (p-1)` produced by the ODE is exactly `(2p)!/2^p`; that
identity is what makes the induction close ("the recurrence relations determine
the constants").  This file formalizes precisely that step, with no percolation
premises: the retained analytic input is the paper's ODE (I.5.22)-(I.5.23) with
its relative error, stated as an explicit ratio limit.  Nothing here assumes any
part of Proposition I.5.14 itself.
-/
module
public import PercLib.CriticalLRP.Analysis.Lemma_I_4_21_Signed.I421Signed
public import PercLib.CriticalLRP.Analysis.GyrationMoments.Limit
public import PercLib.CriticalLRP.Analysis.RVAlgebra
public import PercLib.CriticalLRP.Analysis.GeneralInverse

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false

@[expose] public section

open Filter Finset
open scoped Topology BigOperators

namespace PercLib.CriticalLRP.Analysis

/-- Eventual equality preserves regular variation. -/
theorem RegularlyVaryingAtTop.congr_ae {f g : ℝ → ℝ} {ρ : ℝ}
    (hf : RegularlyVaryingAtTop f ρ) (h : f =ᶠ[atTop] g) : RegularlyVaryingAtTop g ρ := by
  constructor
  · filter_upwards [hf.1, h] with x hx hxy
    rw [← hxy]
    exact hx
  · intro l hl
    have hscale : Tendsto (fun x : ℝ => l * x) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hl).mpr tendsto_id
    have hcomp : ∀ᶠ x : ℝ in atTop, f (l * x) = g (l * x) := hscale.eventually h
    refine (hf.2 l hl).congr' ?_
    filter_upwards [hcomp, h] with x hx1 hx2
    rw [hx1, hx2]

/-- A nonzero constant is regularly varying of index `0`. -/
theorem regularlyVaryingAtTop_const {c : ℝ} (hc : c ≠ 0) :
    RegularlyVaryingAtTop (fun _ : ℝ => c) 0 := by
  constructor
  · exact Eventually.of_forall fun _ => hc
  · intro l _
    have hconst : (fun x : ℝ => (fun _ : ℝ => c) (l * x) / (fun _ : ℝ => c) x) = fun _ => 1 := by
      funext x
      simpa using div_self hc
    rw [hconst, Real.rpow_zero]
    exact tendsto_const_nhds

end PercLib.CriticalLRP.Analysis

namespace PercLib.CriticalLRP.EvenMoment

open PercLib.CriticalLRP.Analysis
open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.Orchestration.M2

noncomputable section

/-! ## §1 The Laplace/Gaussian even-moment coefficient `(2p)!/2^p` -/

/-- The `p`-th even moment coefficient `(2p)! / 2^p` of the Laplace law of
parameter `√2`, i.e. the moments of `√E · N` for a standard normal `N` and an
independent unit exponential `E` (paper, discussion following Proposition
I.5.14). -/
def dispCoeff (p : ℕ) : ℝ := ((2 * p).factorial : ℝ) / 2 ^ p

theorem dispCoeff_one : dispCoeff 1 = 1 := by
  simp [dispCoeff]

theorem dispCoeff_pos (p : ℕ) : 0 < dispCoeff p := by
  unfold dispCoeff
  have : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  positivity

/-- For `1 ≤ a ≤ p - 1` each summand of the paper's recurrence equals the
single coefficient `(2p)!/2^p`; this is where `C(2p,2a)(2a)!(2(p-a))! = (2p)!`
and `2^a 2^{p-a} = 2^p` are used. -/
theorem dispCoeff_term (p a : ℕ) (_ha : 1 ≤ a) (hap : a ≤ p - 1) :
    ((2 * p).choose (2 * a) : ℝ) * dispCoeff a * dispCoeff (p - a) = dispCoeff p := by
  have hap' : a ≤ p := by omega
  have hle : 2 * a ≤ 2 * p := by omega
  have hfac : (2 * p).choose (2 * a) * (2 * a).factorial * (2 * p - 2 * a).factorial
      = (2 * p).factorial := Nat.choose_mul_factorial_mul_factorial hle
  have hsub : 2 * p - 2 * a = 2 * (p - a) := by omega
  rw [hsub] at hfac
  have hpow : (2 : ℝ) ^ a * 2 ^ (p - a) = 2 ^ p := by
    rw [← pow_add]
    congr 1
    omega
  have hcast : ((2 * p).choose (2 * a) : ℝ) * (((2 * a).factorial : ℕ) : ℝ)
        * (((2 * (p - a)).factorial : ℕ) : ℝ) = (((2 * p).factorial : ℕ) : ℝ) := by
    exact_mod_cast hfac
  simp only [dispCoeff]
  have hzero : (2 : ℝ) ^ a ≠ 0 := by positivity
  have hzero' : (2 : ℝ) ^ (p - a) ≠ 0 := by positivity
  rw [← hpow]
  field_simp
  exact hcast

/-- **The coefficient recurrence closes with `(2p)!/2^p`.**  This is the
algebraic identity that makes the `α ≥ 2` induction of Proposition I.5.14
consistent: the ODE of Lemma I.4.21 delivers the constant `K_p/(p-1)` and that
constant is `(2p)!/2^p`. -/
theorem dispCoeff_recurrence (p : ℕ) (hp : 2 ≤ p) :
    ((p : ℝ) - 1) * dispCoeff p =
      ∑ a ∈ Finset.Icc 1 (p - 1),
        ((2 * p).choose (2 * a) : ℝ) * dispCoeff a * dispCoeff (p - a) := by
  rw [Finset.sum_congr rfl (fun a ha => dispCoeff_term p a (Finset.mem_Icc.mp ha).1
    (Finset.mem_Icc.mp ha).2)]
  rw [Finset.sum_const, Nat.card_Icc]
  have hcard : p - 1 + 1 - 1 = p - 1 := by omega
  rw [hcard, nsmul_eq_mul]
  have : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    have : (1 : ℕ) ≤ p := by omega
    push_cast [this]
    ring
  rw [this]


/-! ## §2 The scale `H_p` and its regular variation -/

/-- The paper's scale `H_p(r) = (F₁(r)/G(r))^p G(r) = F₁(r)^p / G(r)^(p-1)`.
In the source, `F₁` is the second spatial moment `E_{βc,r}[Σ_{x∈K}⟨x,u⟩²]`,
`G = E_{βc,r}|K|`, and `H_p = σ(r)^p (Ê_{βc,r}|K|)^{p-1} E_{βc,r}|K|`. -/
def evenScale (F₁ G : ℝ → ℝ) (p : ℕ) (r : ℝ) : ℝ := (F₁ r) ^ p / (G r) ^ (p - 1)

theorem evenScale_pos {F₁ G : ℝ → ℝ} {p : ℕ} (_hp : 1 ≤ p) {r : ℝ}
    (h₁ : 0 < F₁ r) (hG : 0 < G r) : 0 < evenScale F₁ G p r :=
  div_pos (pow_pos h₁ p) (pow_pos hG (p - 1))

/-- `H_a H_b = G H_{a+b}`: the multiplicativity that lets the paper's ODE driving
sum `Σ_a C(2p,2a) F_a F_{p-a}` be compared termwise with `K_p G H_p`. -/
theorem evenScale_mul {F₁ G : ℝ → ℝ} {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {r : ℝ}
    (hG : G r ≠ 0) :
    evenScale F₁ G a r * evenScale F₁ G b r = G r * evenScale F₁ G (a + b) r := by
  have h1 : a + b - 1 = (a - 1) + (b - 1) + 1 := by omega
  unfold evenScale
  rw [h1, pow_succ, div_mul_div_comm, ← pow_add, ← pow_add]
  field_simp

theorem evenScale_measurable {F₁ G : ℝ → ℝ} (h₁ : Measurable F₁) (hG : Measurable G)
    (p : ℕ) : Measurable (evenScale F₁ G p) :=
  (h₁.pow_const p).div (hG.pow_const (p - 1))


/-- `H_p` is regularly varying of index `α (p+1)` when `F₁` has index `2α` and
`G` has index `α`: this is the paper's "index `pα + α`" (`p α + α`), obtained
from `H_p = F₁^p / G^{p-1}`. -/
theorem evenScale_regularlyVarying {F₁ G : ℝ → ℝ} {α : ℝ} (p : ℕ) (hp : 1 ≤ p)
    (h₁ : RegularlyVaryingAtTop F₁ (2 * α)) (h₁pos : ∀ᶠ r in atTop, 0 < F₁ r)
    (hG : RegularlyVaryingAtTop G α) (hGpos : ∀ᶠ r in atTop, 0 < G r) :
    RegularlyVaryingAtTop (evenScale F₁ G p) (α * ((p : ℝ) + 1)) := by
  have hA : RegularlyVaryingAtTop (fun r => F₁ r ^ (p : ℝ)) ((2 * α) * (p : ℝ)) :=
    RegularlyVaryingAtTop.rpow h₁ h₁pos
  have hB : RegularlyVaryingAtTop (fun r => (G r)⁻¹) (-α) := hG.inv
  have hBpos : ∀ᶠ r in atTop, 0 < (G r)⁻¹ := by
    filter_upwards [hGpos] with r hr using inv_pos.mpr hr
  have hC : RegularlyVaryingAtTop (fun r => ((G r)⁻¹) ^ ((p - 1 : ℕ) : ℝ))
      ((-α) * ((p - 1 : ℕ) : ℝ)) := RegularlyVaryingAtTop.rpow hB hBpos
  have hprod := hA.mul hC
  have hEq : (fun r => F₁ r ^ (p : ℝ) * ((G r)⁻¹) ^ ((p - 1 : ℕ) : ℝ))
      =ᶠ[atTop] evenScale F₁ G p := by
    filter_upwards [h₁pos, hGpos] with r h1r hGr
    unfold evenScale
    rw [Real.rpow_natCast, Real.rpow_natCast, inv_pow, div_eq_mul_inv]
  have hIdx : (2 * α) * (p : ℝ) + (-α) * ((p - 1 : ℕ) : ℝ) = α * ((p : ℝ) + 1) := by
    have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      push_cast [hp]
      ring
    rw [hp1]
    ring
  have := hprod.congr_ae hEq
  rwa [hIdx] at this

/-! ## §3 Ratio-limit plumbing -/

/-- Composing ratio limits: `u/v → 1` and `v/w → 1` give `u/w → 1`. -/
theorem tendsto_div_one_of_div_one {u v w : ℝ → ℝ}
    (hv : ∀ᶠ r in atTop, v r ≠ 0) (hw : ∀ᶠ r in atTop, w r ≠ 0)
    (huv : Tendsto (fun r => u r / v r) atTop (𝓝 1))
    (hvw : Tendsto (fun r => v r / w r) atTop (𝓝 1)) :
    Tendsto (fun r => u r / w r) atTop (𝓝 1) := by
  have hmul : Tendsto (fun r => (u r / v r) * (v r / w r)) atTop (𝓝 (1 * 1)) := huv.mul hvw
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [hv, hw] with r hvr hwr
  field_simp

/-- A driver perturbed by a relatively small correction whose coefficient is
nonnegative and dominated by the driver still has ratio limit `1`. -/
theorem tendsto_perturbed_div {D Dp c S : ℝ → ℝ}
    (hD : ∀ᶠ r in atTop, 0 < D r)
    (hc0 : ∀ᶠ r in atTop, 0 ≤ c r) (hcD : ∀ᶠ r in atTop, c r ≤ D r)
    (hS : Tendsto S atTop (𝓝 1))
    (hform : ∀ᶠ r in atTop, Dp r = D r + c r * (S r - 1)) :
    Tendsto (fun r => Dp r / D r) atTop (𝓝 1) := by
  have hS1 : Tendsto (fun r => S r - 1) atTop (𝓝 0) := by
    simpa using hS.sub_const 1
  have hb : Tendsto (fun r => (c r / D r) * (S r - 1)) atTop (𝓝 0) := by
    have hbdd : ∀ᶠ r in atTop, ‖(c r / D r) * (S r - 1)‖ ≤ ‖S r - 1‖ := by
      filter_upwards [hD, hc0, hcD] with r hDr hc0r hcDr
      have hratio : ‖c r / D r‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hc0r hDr.le)]
        rw [div_le_one hDr]
        exact hcDr
      rw [norm_mul]
      calc ‖c r / D r‖ * ‖S r - 1‖ ≤ 1 * ‖S r - 1‖ := by
            exact mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
        _ = ‖S r - 1‖ := one_mul _
    refine squeeze_zero_norm' hbdd ?_
    simpa using hS1.norm
  have h1 : Tendsto (fun r => 1 + (c r / D r) * (S r - 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hb
  refine h1.congr' ?_
  filter_upwards [hD, hform] with r hDr hfr
  rw [hfr]
  field_simp

/-! ## §4 The `α ≥ 2` induction of Proposition I.5.14 -/

/-- **Generic all-radii form of the `α ≥ 2` Laplace-coefficient moment induction.**

WARNING (scope).  `hFderiv` assumes `HasDerivAt` at *every* positive radius.  The
source does **not** supply that: the cut-off moments have a genuine closed/strict
ball corner at every attained radius (production
`Analysis/Cutoff/OffCorner/I41Counterexample`), so the differential equation is only
available almost everywhere.  This theorem is therefore a *generic all-radii*
analytic statement: it identifies what the induction needs, and it is **not** a claim
that Proposition I.5.14's `α ≥ 2` branch reduces to (R1)+(R2) alone.  The corner-safe
version, with absolute continuity on compacts and an almost-everywhere derivative and
nothing stronger, is `evenMoment_laplace_induction_ae` in `DrivenODEAE.lean`.

`F p` is the `p`-th even spatial moment `E_{βc,r}[Σ_{x∈K}⟨x,u⟩^{2p}]` of the
cutoff cluster and `G = E_{βc,r}|K|`.  Assume

* `G` is regularly varying of index `α` and `F 1` of index `2α` (the gyration
  regularity supplied by the paper's Proposition I.5.2), both eventually
  positive,
* `F p ≥ 0` eventually (it is an even moment),
* the asymptotic ODE (I.5.22), composed with the first-moment normalization
  `β_c r^{-α} ~ α/E_{βc,r}|K|` of Proposition I.4.2: the derivative ratio with
  driving sum `Σ_{a=1}^{p-1} C(2p,2a) F a F (p-a)` tends to `1`.

Then `F p ~ (2p)!/2^p * (F 1/G)^p G` for every `p ≥ 1`.

The induction is over `p`: at step `p` the lower-moment asymptotics replace the
driving sum by `K_p G H_p` (Lemma I.5.27's usage), Lemma I.4.21 (signed form)
produces the constant `K_p/(p-1)`, and `dispCoeff_recurrence` identifies it with
`(2p)!/2^p`.  No part of Proposition I.5.14 is assumed. -/
theorem evenMoment_laplace_induction
    {α : ℝ} (hα : 0 < α)
    {F F' : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hGmeas : Measurable G) (hGrv : RegularlyVaryingAtTop G α)
    (hFmeas : Measurable (F 1)) (hF1rv : RegularlyVaryingAtTop (F 1) (2 * α))
    (hGpos : ∀ᶠ r in atTop, 0 < G r) (hF1pos : ∀ᶠ r in atTop, 0 < F 1 r)
    (hFnonneg : ∀ p, 1 ≤ p → ∀ᶠ r in atTop, 0 ≤ F p r)
    (hFderiv : ∀ p, 1 ≤ p → ∀ r, 0 < r → HasDerivAt (F p) (F' p r) r)
    (hODE : ∀ p, 2 ≤ p → Tendsto (fun r => F' p r /
        ((2 * α / r) * F p r + (α / (r * G r)) *
          (∑ a ∈ Finset.Icc 1 (p - 1),
            ((2 * p).choose (2 * a) : ℝ) * F a r * F (p - a) r)))
      atTop (𝓝 1)) :
    ∀ p, 1 ≤ p →
      Tendsto (fun r => F p r / (dispCoeff p * evenScale (F 1) G p r)) atTop (𝓝 1) := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hp
    rcases eq_or_lt_of_le hp with h1 | h2
    · -- the boundary case `p = 1`
      subst h1
      have hEq : (fun r => F 1 r / (dispCoeff 1 * evenScale (F 1) G 1 r))
          =ᶠ[atTop] fun _ => (1 : ℝ) := by
        filter_upwards [hF1pos] with r hr
        have h1e : evenScale (F 1) G 1 r = F 1 r := by
          unfold evenScale
          simp
        rw [dispCoeff_one, one_mul, h1e, div_self hr.ne']
      exact tendsto_const_nhds.congr' hEq.symm
    · have hp2 : 2 ≤ p := h2
      -- the coefficient sum `K_p` and its positivity
      set K : ℝ := ∑ a ∈ Finset.Icc 1 (p - 1),
        ((2 * p).choose (2 * a) : ℝ) * dispCoeff a * dispCoeff (p - a) with hK
      have hKpos : 0 < K := by
        rw [hK, ← dispCoeff_recurrence p hp2]
        have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
          have h2' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
          linarith
        exact mul_pos hp1 (dispCoeff_pos p)
      have hHpos : ∀ᶠ r in atTop, 0 < evenScale (F 1) G p r := by
        filter_upwards [hGpos, hF1pos] with r hG h1r
        exact evenScale_pos hp h1r hG
      -- the driving sum, term by term
      have hterm : ∀ a ∈ Finset.Icc 1 (p - 1),
          Tendsto (fun r => F a r * F (p - a) r / (G r * evenScale (F 1) G p r))
            atTop (𝓝 (dispCoeff a * dispCoeff (p - a))) := by
        intro a ha
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have hap : a ≤ p - 1 := (Finset.mem_Icc.mp ha).2
        have halt : a < p := by omega
        have hblt : p - a < p := by omega
        have hb1 : 1 ≤ p - a := by omega
        have hρa := ih a halt ha1
        have hρb := ih (p - a) hblt hb1
        have hprod := hρa.mul hρb
        rw [mul_one] at hprod
        have hconst := hprod.const_mul (dispCoeff a * dispCoeff (p - a))
        simp only [mul_one] at hconst
        refine hconst.congr' ?_
        filter_upwards [hGpos, hF1pos] with r hG h1r
        have hHa : evenScale (F 1) G a r ≠ 0 := (evenScale_pos ha1 h1r hG).ne'
        have hHb : evenScale (F 1) G (p - a) r ≠ 0 := (evenScale_pos hb1 h1r hG).ne'
        have hAB : evenScale (F 1) G a r * evenScale (F 1) G (p - a) r
            = G r * evenScale (F 1) G p r := by
          have h := evenScale_mul (F₁ := F 1) (G := G) ha1 hb1 hG.ne'
          rwa [show a + (p - a) = p from by omega] at h
        have hda : dispCoeff a ≠ 0 := (dispCoeff_pos a).ne'
        have hdb : dispCoeff (p - a) ≠ 0 := (dispCoeff_pos (p - a)).ne'
        rw [← hAB]
        field_simp
      -- the sum transfer `Σ_a C F_a F_{p-a} ~ K_p G H_p`
      have hsumlim : Tendsto (fun r => ∑ a ∈ Finset.Icc 1 (p - 1),
          ((2 * p).choose (2 * a) : ℝ) *
            (F a r * F (p - a) r / (G r * evenScale (F 1) G p r)))
          atTop (𝓝 (∑ a ∈ Finset.Icc 1 (p - 1),
            ((2 * p).choose (2 * a) : ℝ) * (dispCoeff a * dispCoeff (p - a)))) := by
        apply tendsto_finsetSum
        intro a ha
        exact tendsto_const_nhds.mul (hterm a ha)
      have hKval : (∑ a ∈ Finset.Icc 1 (p - 1),
            ((2 * p).choose (2 * a) : ℝ) * (dispCoeff a * dispCoeff (p - a))) = K := by
        rw [hK]
        exact Finset.sum_congr rfl fun a _ => by ring
      have hsum : Tendsto (fun r =>
          (∑ a ∈ Finset.Icc 1 (p - 1),
            ((2 * p).choose (2 * a) : ℝ) * F a r * F (p - a) r)
          / (K * (G r) * evenScale (F 1) G p r)) atTop (𝓝 1) := by
        have hdiv := hsumlim.div_const K
        rw [hKval] at hdiv
        rw [div_self hKpos.ne'] at hdiv
        refine hdiv.congr' ?_
        filter_upwards [hGpos, hHpos] with r hG hH
        have hGne : G r ≠ 0 := hG.ne'
        have hHne : evenScale (F 1) G p r ≠ 0 := hH.ne'
        rw [Finset.sum_div]
        rw [Finset.sum_div (Finset.Icc 1 (p - 1))
          (fun a => ((2 * p).choose (2 * a) : ℝ) * F a r * F (p - a) r)
          (K * G r * evenScale (F 1) G p r)]
        apply Finset.sum_congr rfl
        intro a _
        field_simp
      -- the driver and its relatively small correction
      set cfun : ℝ → ℝ := fun r => (α / r) * (K * evenScale (F 1) G p r) with hcdef
      set D : ℝ → ℝ := fun r => (2 * α / r) * F p r + cfun r with hDdef
      have hnonneg2 : ∀ᶠ r in atTop, 0 ≤ (2 * α / r) * F p r := by
        filter_upwards [hFnonneg p hp, eventually_gt_atTop (0 : ℝ)] with r hFn hr
        exact mul_nonneg (div_nonneg (by linarith) hr.le) hFn
      have hcpos : ∀ᶠ r in atTop, 0 < cfun r := by
        filter_upwards [hHpos, eventually_gt_atTop (0 : ℝ)] with r hH hr
        rw [hcdef]
        exact mul_pos (div_pos hα hr) (mul_pos hKpos hH)
      have hDpos : ∀ᶠ r in atTop, 0 < D r := by
        filter_upwards [hnonneg2, hcpos] with r h1 h2
        rw [hDdef]
        linarith
      have hcD : ∀ᶠ r in atTop, cfun r ≤ D r := by
        filter_upwards [hnonneg2] with r h1
        rw [hDdef]
        linarith
      have hDpD : Tendsto (fun r => ((2 * α / r) * F p r + (α / (r * G r)) *
            (∑ a ∈ Finset.Icc 1 (p - 1),
              ((2 * p).choose (2 * a) : ℝ) * F a r * F (p - a) r)) / D r)
          atTop (𝓝 1) := by
        refine tendsto_perturbed_div hDpos (hcpos.mono fun r h => h.le) hcD hsum ?_
        filter_upwards [hGpos, hHpos] with r hG hH
        have hGne : G r ≠ 0 := hG.ne'
        have hHne : evenScale (F 1) G p r ≠ 0 := hH.ne'
        rw [hDdef, hcdef]
        field_simp
        ring
      -- rewrite the driver in the form `(2α F + h)/r` used by Lemma I.4.21
      have hDpW : Tendsto (fun r => ((2 * α / r) * F p r + (α / (r * G r)) *
            (∑ a ∈ Finset.Icc 1 (p - 1),
              ((2 * p).choose (2 * a) : ℝ) * F a r * F (p - a) r))
          / ((2 * α * F p r + α * (K * evenScale (F 1) G p r)) / r)) atTop (𝓝 1) := by
        refine hDpD.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ), hHpos, hGpos] with r hr hH hG
        have hGne : G r ≠ 0 := hG.ne'
        have hHne : evenScale (F 1) G p r ≠ 0 := hH.ne'
        rw [hDdef, hcdef]
        field_simp
      -- regular-variation data for the driver `α K H_p`
      have hHrv : RegularlyVaryingAtTop (evenScale (F 1) G p) (α * ((p : ℝ) + 1)) :=
        evenScale_regularlyVarying p hp hF1rv hF1pos hGrv hGpos
      have hHmeas : Measurable (evenScale (F 1) G p) := evenScale_measurable hFmeas hGmeas p
      have hhrv : RegularlyVaryingAtTop (fun r => α * (K * evenScale (F 1) G p r))
          (α * ((p : ℝ) + 1)) := by
        have hc : RegularlyVaryingAtTop (fun _ : ℝ => α * K) 0 :=
          regularlyVaryingAtTop_const (by positivity)
        have := hc.mul hHrv
        simpa [mul_assoc] using this
      have hhpos : ∀ᶠ r in atTop, 0 < α * (K * evenScale (F 1) G p r) := by
        filter_upwards [hHpos] with r hH
        exact mul_pos hα (mul_pos hKpos hH)
      have hhmeas : Measurable (fun r => α * (K * evenScale (F 1) G p r)) :=
        measurable_const.mul (measurable_const.mul hHmeas)
      have hdata : RVPosData (fun r => α * (K * evenScale (F 1) G p r))
          (α * ((p : ℝ) + 1)) :=
        Classical.choice (RVPosData.nonempty (by positivity) hhmeas hhrv hhpos)
      have hab : 2 * α < α * ((p : ℝ) + 1) := by
        have h2' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        nlinarith [hα]
      have hasym : Tendsto (fun r => F' p r /
          ((2 * α * F p r + α * (K * evenScale (F 1) G p r)) / r)) atTop (𝓝 1) := by
        have hvD : ∀ᶠ r in atTop, D r ≠ 0 := hDpos.mono fun r h => h.ne'
        have hv : ∀ᶠ r in atTop, ((2 * α / r) * F p r + (α / (r * G r)) *
            (∑ a ∈ Finset.Icc 1 (p - 1),
              ((2 * p).choose (2 * a) : ℝ) * F a r * F (p - a) r)) ≠ 0 := by
          have hpos : ∀ᶠ r in atTop, 0 < ((2 * α / r) * F p r + (α / (r * G r)) *
              (∑ a ∈ Finset.Icc 1 (p - 1),
                ((2 * p).choose (2 * a) : ℝ) * F a r * F (p - a) r)) / D r :=
            hDpD.eventually (eventually_gt_nhds zero_lt_one)
          filter_upwards [hpos, hvD] with r h1 h2 hzero
          rw [hzero, zero_div] at h1
          exact lt_irrefl 0 h1
        have hw : ∀ᶠ r in atTop,
            ((2 * α * F p r + α * (K * evenScale (F 1) G p r)) / r) ≠ 0 := by
          have hnum : ∀ᶠ r in atTop, 0 < 2 * α * F p r + α * (K * evenScale (F 1) G p r) := by
            filter_upwards [hFnonneg p hp, hHpos] with r hFn hH
            have hc : 0 < α * (K * evenScale (F 1) G p r) := mul_pos hα (mul_pos hKpos hH)
            have h0 : 0 ≤ 2 * α * F p r := by
              have : 0 ≤ 2 * α := by linarith
              exact mul_nonneg this hFn
            linarith
          filter_upwards [hnum, eventually_gt_atTop (0 : ℝ)] with r hn hr
          exact div_ne_zero hn.ne' hr.ne'
        exact tendsto_div_one_of_div_one hv hw (hODE p hp2) hDpW
      have hmain := PercLib.CriticalLRP.Analysis.I421Signed.lemma_I_4_21_tendsto_of_hasDerivAt
        (a := 2 * α) hdata (by linarith : 0 < 2 * α) hab (hFderiv p hp) hasym
      -- identify the produced constant with `(2p)!/2^p`
      have hba : α * ((p : ℝ) + 1) - 2 * α = α * ((p : ℝ) - 1) := by ring
      have hKv : K = ((p : ℝ) - 1) * dispCoeff p := by
        rw [hK]
        exact (dispCoeff_recurrence p hp2).symm
      refine hmain.congr' ?_
      filter_upwards [hHpos] with r hH
      have hαne : α ≠ 0 := hα.ne'
      have hp1ne : ((p : ℝ) - 1) ≠ 0 := by
        have h2' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        linarith
      have hHne : evenScale (F 1) G p r ≠ 0 := hH.ne'
      rw [hba, hKv]
      field_simp

/-! ## §5 The source-law form: what remains of Proposition I.5.14 at the cutoff law -/

/-- **Generic all-radii source form (see the warning above).**

`hdiff` assumes differentiability of every real displacement moment at *every*
positive radius, which the source does not provide at attained radii.  This is
recorded here only as the all-radii companion; the reachable corner-safe source
form is `source_evenMoment_laplace_induction_ae` in `DrivenODEAE.lean`.

`displacementMoment M p r u` is the paper's `E_{βc,r}[Σ_{x∈K}⟨x,u⟩^{2p}]` and
`M.cutMoment 1 r` is `E_{βc,r}|K|`.  The conclusion is the paper's display

  E_{βc,r}[Σ_{x∈K}⟨x,u⟩^{2p}] ~ (2p)!/2^p · (σ(r))^{2p} · E_{βc,r}|K|,

with `σ(r)² = E_{βc,r}[Σ_{x∈K}⟨x,u⟩²] / E_{βc,r}|K|` the squared gyration
radius, written as `evenScale` to avoid a division that is not needed.

Everything except the two regular-variation inputs (the paper's Proposition
I.5.2 and I.4.2 normalizations), positivity, and the *derivative identity*
(I.5.22) is proved: the derivative identity `hODE` is the single remaining
percolation-side input, i.e. Lemma I.5.18's `α ≥ 2` content once the `c > 0`
terms of the trinomial expansion are shown negligible (Lemma I.5.27's order
bound).  Nothing here assumes any part of Proposition I.5.14. -/
theorem source_evenMoment_laplace_induction
    (M : SourceModelData) (u : Fin M.d → ℝ) (hα : 0 < M.α)
    (hGrv : RegularlyVaryingAtTop (fun r : ℝ => (M.cutMoment 1 r).toReal) M.α)
    (hF1rv : RegularlyVaryingAtTop (fun r : ℝ => (displacementMoment M 1 r u).toReal)
      (2 * M.α))
    (hGpos : ∀ᶠ r in atTop, 0 < (M.cutMoment 1 r).toReal)
    (hF1pos : ∀ᶠ r in atTop, 0 < (displacementMoment M 1 r u).toReal)
    (hdiff : ∀ p, 1 ≤ p → ∀ r, 0 < r →
      DifferentiableAt ℝ (fun s => (displacementMoment M p s u).toReal) r)
    (hODE : ∀ p, 2 ≤ p → Tendsto (fun r =>
        deriv (fun s => (displacementMoment M p s u).toReal) r /
          ((2 * M.α / r) * (displacementMoment M p r u).toReal +
            (M.α / (r * (M.cutMoment 1 r).toReal)) *
              (∑ a ∈ Finset.Icc 1 (p - 1), ((2 * p).choose (2 * a) : ℝ) *
                (displacementMoment M a r u).toReal *
                (displacementMoment M (p - a) r u).toReal)))
      atTop (𝓝 1)) :
    ∀ p, 1 ≤ p → Tendsto (fun r => (displacementMoment M p r u).toReal /
        (dispCoeff p * evenScale (fun s => (displacementMoment M 1 s u).toReal)
          (fun s => (M.cutMoment 1 s).toReal) p r)) atTop (𝓝 1) := by
  have hGmeas : Measurable (fun r : ℝ => (M.cutMoment 1 r).toReal) :=
    ENNReal.measurable_toReal.comp (M.cutMoment_monotone 1).measurable
  have hFmeas : Measurable (fun r : ℝ => (displacementMoment M 1 r u).toReal) :=
    ENNReal.measurable_toReal.comp (Monotone.measurable (f := fun r : ℝ =>
      displacementMoment M 1 r u) (fun a b hab =>
        PercLib.CriticalLRP.Orchestration.M2.displacementMoment_mono M 1 u hab))
  exact evenMoment_laplace_induction (α := M.α)
    (F := fun p r => (displacementMoment M p r u).toReal)
    (F' := fun p r => deriv (fun s => (displacementMoment M p s u).toReal) r)
    (G := fun r => (M.cutMoment 1 r).toReal)
    hα hGmeas hGrv hFmeas hF1rv hGpos hF1pos
    (fun p _ => Eventually.of_forall fun r => ENNReal.toReal_nonneg)
    (fun p hp r hr => (hdiff p hp r hr).hasDerivAt) hODE

/-- **The paper's displayed `σ`-form.**  If `F 1 = σ² G` — in the source,
`σ` is the gyration radius and this is `xi2sq_mul_cutMoment_one` — then the
conclusion of `evenMoment_laplace_induction` reads

`F_p ~ (2p)!/2^p · σ^{2p} · E|K|`,

which is the shape used by Lemma I.5.27's order estimate. -/
theorem evenMoment_laplace_induction_sigma
    {α : ℝ} (hα : 0 < α)
    {F F' : ℕ → ℝ → ℝ} {G σ : ℝ → ℝ}
    (hGmeas : Measurable G) (hGrv : RegularlyVaryingAtTop G α)
    (hFmeas : Measurable (F 1)) (hF1rv : RegularlyVaryingAtTop (F 1) (2 * α))
    (hGpos : ∀ᶠ r in atTop, 0 < G r) (hF1pos : ∀ᶠ r in atTop, 0 < F 1 r)
    (hFnonneg : ∀ p, 1 ≤ p → ∀ᶠ r in atTop, 0 ≤ F p r)
    (hFderiv : ∀ p, 1 ≤ p → ∀ r, 0 < r → HasDerivAt (F p) (F' p r) r)
    (hODE : ∀ p, 2 ≤ p → Tendsto (fun r => F' p r /
        ((2 * α / r) * F p r + (α / (r * G r)) *
          (∑ a ∈ Finset.Icc 1 (p - 1),
            ((2 * p).choose (2 * a) : ℝ) * F a r * F (p - a) r)))
      atTop (𝓝 1))
    (hσ : ∀ᶠ r in atTop, F 1 r = σ r ^ 2 * G r) :
    ∀ p, 1 ≤ p →
      Tendsto (fun r => F p r / (dispCoeff p * σ r ^ (2 * p) * G r)) atTop (𝓝 1) := by
  intro p hp
  refine (evenMoment_laplace_induction hα hGmeas hGrv hFmeas hF1rv hGpos hF1pos
    hFnonneg hFderiv hODE p hp).congr' ?_
  filter_upwards [hσ, hGpos] with r hσr hGr
  have hH : evenScale (F 1) G p r = σ r ^ (2 * p) * G r := by
    have hGp : G r ^ p = G r ^ (p - 1) * G r := by
      conv_lhs => rw [show p = (p - 1) + 1 from by omega]
      rw [pow_succ]
    unfold evenScale
    rw [hσr, mul_pow, pow_mul, hGp]
    field_simp
  rw [hH]
  ring

end

end PercLib.CriticalLRP.EvenMoment

#print axioms PercLib.CriticalLRP.EvenMoment.dispCoeff_recurrence
#print axioms PercLib.CriticalLRP.EvenMoment.evenMoment_laplace_induction
#print axioms PercLib.CriticalLRP.EvenMoment.source_evenMoment_laplace_induction
#print axioms PercLib.CriticalLRP.EvenMoment.evenMoment_laplace_induction_sigma
