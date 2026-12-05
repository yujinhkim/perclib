module

public import PercLib.CriticalLRP.LevyAnalysis.I521.MomentAssembly.Defs

/-!
# Conditional normalized asymptotics from the I.5.44 derivative step

The main theorem is a double induction. At each non-boundary family, the
induction hypothesis supplies the lower-order limits used in (I.5.44). The
signed ODE lemma then identifies the current normalized limit. The desired
cluster-moment limit is never an assumption.
-/

set_option autoImplicit false
set_option linter.style.longLine false

@[expose] public section

noncomputable section

open Filter Finset
open scoped BigOperators Topology

namespace PercLib.CriticalLRP.I521

open PercLib.CriticalLRP.Analysis

/-- A ratio limit with eventually positive denominator is exactly the signed
`(A ± o(1)) h` formulation used in the statement of Theorem I.5.21. -/
theorem isLittleO_of_tendsto_div {f h : ℝ → ℝ} (B : ℝ)
    (hpos : ∀ᶠ r : ℝ in atTop, 0 < h r)
    (hlim : Tendsto (fun r => f r / h r) atTop (𝓝 B)) :
    (fun r => f r - B * h r) =o[atTop] h := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hev : ∀ᶠ r in atTop, |f r / h r - B| < c := by
    have hball := hlim.eventually (Metric.ball_mem_nhds B hc)
    simpa [Real.dist_eq, Metric.mem_ball] using hball
  filter_upwards [hev, hpos] with r hr hhr
  have hkey : f r - B * h r = h r * (f r / h r - B) := by
    field_simp
  rw [hkey, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hhr]
  nlinarith [abs_nonneg (f r / h r - B)]

/-- **The final normalized I.5.21 induction.** `F` and `H` are the unscaled
moments and their source normalizers. `a` is the homogeneous ODE index and `b`
the regular-variation index of `H`. The only asymptotic percolation premise is
`hdriver`, the folded derivative display (I.5.44), universally quantified over
whatever coefficients have already been obtained on lexicographically smaller
families. `hsolve` is the corresponding recurrence of the target diagram
coefficient. No current or final cluster-moment limit is hypothesized.

The eventual bound `hO` is the sole normalized-domination input, corresponding
to conditional I.5.27. It is used only to absorb the homogeneous ODE error. -/
theorem tendsto_of_normalized_derivative_induction {d : ℕ}
    (F F' H : RadialCoeff d) (a b : Coeff d)
    (drive : Coeff d → Coeff d) (B : Coeff d)
    (D : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial d),
      RVPosData (H P) (b P))
    (hderiv : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial d)
      (x : ℝ), 0 < x → HasDerivAt (F P) (F' P x) x)
    (hO : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial d),
      ∃ C : ℝ, ∀ᶠ r : ℝ in atTop, |F P r| ≤ C * H P r)
    (hboundary : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial d),
      IsBoundary P → Tendsto (fun r => F P r / H P r) atTop (𝓝 (B P)))
    (hindex : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial d),
      ¬ IsBoundary P → 0 < a P ∧ a P < b P)
    (hdriver : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial d),
      ¬ IsBoundary P → ∀ A : Coeff d, HasLowerLimits F H A P →
        Tendsto (fun r => (r * F' P r - a P * F P r) / H P r)
          atTop (𝓝 (drive A P)))
    (hsolve : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial d),
      ¬ IsBoundary P → drive B P / (b P - a P) = B P) :
    ∀ {ι : Type} [Fintype ι] (P : ι → Monomial d),
      Tendsto (fun r => F P r / H P r) atTop (𝓝 (B P)) := by
  classical
  have aux : ∀ n p : ℕ, ∀ {τ : Type} [Fintype τ] (Q : τ → Monomial d),
      Fintype.card τ = n → familyDegree Q = p →
        Tendsto (fun r => F Q r / H Q r) atTop (𝓝 (B Q)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ihn =>
      intro p
      induction p using Nat.strong_induction_on with
      | h p ihp =>
        intro τ _ Q hn hp
        by_cases hb : IsBoundary Q
        · exact hboundary Q hb
        · have hn2 : 2 ≤ Fintype.card τ := by
            have hc : ¬ Fintype.card τ ≤ 1 := fun hc => hb (Or.inl hc)
            omega
          have hp1 : 1 ≤ familyDegree Q := by
            have hd : familyDegree Q ≠ 0 := fun hd => hb (Or.inr hd)
            exact Nat.one_le_iff_ne_zero.mpr hd
          have hlower : HasLowerLimits F H B Q := by
            intro κ _ R hR
            rcases hR with hlt | ⟨heq, hdeg⟩
            · exact ihn _ (hn ▸ hlt) _ R rfl rfl
            · exact ihp _ (hp ▸ hdeg) R (heq.trans hn) rfl
          have hd := hdriver Q hb B hlower
          obtain ⟨ha, hab⟩ := hindex Q hb
          obtain ⟨C, hC⟩ := hO Q
          let ε₂ : ℝ → ℝ := fun r =>
            (r * F' Q r - a Q * F Q r) / H Q r - drive B Q
          have hε₂ : Tendsto ε₂ atTop (𝓝 0) := by
            have h := hd.sub_const (drive B Q)
            simpa only [ε₂, sub_self] using h
          have hε₁ : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds
          have hode : ∀ᶠ x : ℝ in atTop,
              F' Q x = ((a Q + (0 : ℝ)) * F Q x +
                (drive B Q + ε₂ x) * H Q x) / x := by
            filter_upwards [eventually_gt_atTop (0 : ℝ),
              eventually_ge_atTop (D Q).threshold] with x hx hxD
            have hx0 : x ≠ 0 := ne_of_gt hx
            have hH0 : H Q x ≠ 0 := ((D Q).pos_above x hxD).ne'
            dsimp only [ε₂]
            field_simp
            ring
          have hlim := lemma_I_5_26_two_errors (D Q) ha hab
            (fun x hx => hderiv Q x hx) hC hε₁ hε₂ hode
          rwa [hsolve Q hb] at hlim
  intro ι _ P
  exact aux (Fintype.card ι) (familyDegree P) P rfl rfl

/-- Little-`o` form of the same conditional induction. -/
theorem isLittleO_of_normalized_derivative_induction {d : ℕ}
    (F F' H : RadialCoeff d) (a b : Coeff d)
    (drive : Coeff d → Coeff d) (B : Coeff d)
    (D : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial d),
      RVPosData (H P) (b P))
    (hderiv : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial d)
      (x : ℝ), 0 < x → HasDerivAt (F P) (F' P x) x)
    (hO : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial d),
      ∃ C : ℝ, ∀ᶠ r : ℝ in atTop, |F P r| ≤ C * H P r)
    (hboundary : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial d),
      IsBoundary P → Tendsto (fun r => F P r / H P r) atTop (𝓝 (B P)))
    (hindex : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial d),
      ¬ IsBoundary P → 0 < a P ∧ a P < b P)
    (hdriver : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial d),
      ¬ IsBoundary P → ∀ A : Coeff d, HasLowerLimits F H A P →
        Tendsto (fun r => (r * F' P r - a P * F P r) / H P r)
          atTop (𝓝 (drive A P)))
    (hsolve : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial d),
      ¬ IsBoundary P → drive B P / (b P - a P) = B P)
    {ι : Type} [Fintype ι] (P : ι → Monomial d) :
    (fun r => F P r - B P * H P r) =o[atTop] H P := by
  apply isLittleO_of_tendsto_div (B P)
  · filter_upwards [eventually_ge_atTop (D P).threshold] with r hr
    exact (D P).pos_above r hr
  · exact tendsto_of_normalized_derivative_induction F F' H a b drive B D
      hderiv hO hboundary hindex hdriver hsolve P

end PercLib.CriticalLRP.I521
