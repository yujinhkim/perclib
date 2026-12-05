module

public import PercLib.CriticalLRP.LevyAnalysis.I521.MomentAssembly.Assembly

/-! # Stable and Brownian specializations of the I.5.21 induction -/

set_option autoImplicit false
set_option linter.style.longLine false

@[expose] public section

noncomputable section

open Filter Finset
open scoped BigOperators Topology

namespace PercLib.CriticalLRP.I521

/-- **Stable regime, (I.5.45).** The percolation input is the folded derivative
limit obtained from (I.5.44), not the moment asymptotic being proved. -/
theorem tendsto_stableRecurrence_of_normalized_derivative {d : ℕ} {α : ℝ}
    (hα : 0 < α) (F F' H : RadialCoeff d) (B : Coeff d)
    (w : {ι : Type} → [Fintype ι] → (P : ι → Monomial d) →
      (I : Finset ι) → ((i : I) → Fin 3 → Monomial d) → ℝ)
    (D : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial d),
      Analysis.RVPosData (H P) (stableIndex d α P))
    (hderiv : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial d)
      (x : ℝ), 0 < x → HasDerivAt (F P) (F' P x) x)
    (hO : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial d),
      ∃ C : ℝ, ∀ᶠ r : ℝ in atTop, |F P r| ≤ C * H P r)
    (hboundary : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial d),
      IsBoundary P → Tendsto (fun r => F P r / H P r) atTop (𝓝 (B P)))
    (hdriver : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial d),
      ¬ IsBoundary P → ∀ A : Coeff d, HasLowerLimits F H A P →
        Tendsto (fun r => (r * F' P r - stableSelf d α P * F P r) / H P r)
          atTop (𝓝 (stableODEDrive α w A P)))
    (hB : StableRecurrence d α B w) :
    ∀ {ι : Type} [Fintype ι] (P : ι → Monomial d),
      Tendsto (fun r => F P r / H P r) atTop (𝓝 (B P)) := by
  classical
  apply tendsto_of_normalized_derivative_induction F F' H
    (stableSelf d α) (stableIndex d α) (stableODEDrive α w) B D hderiv hO hboundary
  · intro ι _ P hb
    have hn2 : 2 ≤ Fintype.card ι := by
      have hc : ¬ Fintype.card ι ≤ 1 := fun hc => hb (Or.inl hc)
      omega
    have hp1 : 1 ≤ familyDegree P := by
      have hd : familyDegree P ≠ 0 := fun hd => hb (Or.inr hd)
      exact Nat.one_le_iff_ne_zero.mpr hd
    have hc : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn2
    have hp : (1 : ℝ) ≤ (familyDegree P : ℝ) := by exact_mod_cast hp1
    constructor
    · dsimp only [stableSelf]
      positivity
    · dsimp only [stableSelf, stableIndex]
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) hα.le]
  · exact hdriver
  · intro ι _ P hb
    have hn2 : 2 ≤ Fintype.card ι := by
      have hc : ¬ Fintype.card ι ≤ 1 := fun hc => hb (Or.inl hc)
      omega
    have hp1 : 1 ≤ familyDegree P := by
      have hd : familyDegree P ≠ 0 := fun hd => hb (Or.inr hd)
      exact Nat.one_le_iff_ne_zero.mpr hd
    have hbrec := hB P hn2 hp1
    change B P = _ at hbrec
    rw [hbrec]
    dsimp only [stableODEDrive, stableSelf, stableIndex, splittingDrive]
    have hba : (familyDegree P : ℝ) + (2 * (Fintype.card ι : ℝ) - 1) * α -
        ((Fintype.card ι : ℝ) + 1) * α =
        (familyDegree P : ℝ) + ((Fintype.card ι : ℝ) - 2) * α := by ring
    rw [hba]
    ring

/-- **Brownian regime, (I.5.46).** The driver keeps precisely the splittings
with zero total bridge degree. -/
theorem tendsto_brownianRecurrence_of_normalized_derivative {d : ℕ}
    (F F' H : RadialCoeff d) (B : Coeff d)
    (w : {ι : Type} → [Fintype ι] → (P : ι → Monomial d) →
      (I : Finset ι) → ((i : I) → Fin 3 → Monomial d) → ℝ)
    (D : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial d),
      Analysis.RVPosData (H P) (brownianIndex d P))
    (hderiv : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial d)
      (x : ℝ), 0 < x → HasDerivAt (F P) (F' P x) x)
    (hO : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial d),
      ∃ C : ℝ, ∀ᶠ r : ℝ in atTop, |F P r| ≤ C * H P r)
    (hboundary : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial d),
      IsBoundary P → Tendsto (fun r => F P r / H P r) atTop (𝓝 (B P)))
    (hdriver : ∀ {ι : Type} [Fintype ι] (P : ι → Monomial d),
      ¬ IsBoundary P → ∀ A : Coeff d, HasLowerLimits F H A P →
        Tendsto (fun r => (r * F' P r - brownianSelf d P * F P r) / H P r)
          atTop (𝓝 (brownianODEDrive w A P)))
    (hB : BrownianRecurrence d B w) :
    ∀ {ι : Type} [Fintype ι] (P : ι → Monomial d),
      Tendsto (fun r => F P r / H P r) atTop (𝓝 (B P)) := by
  classical
  apply tendsto_of_normalized_derivative_induction F F' H
    (brownianSelf d) (brownianIndex d) (brownianODEDrive w) B D hderiv hO hboundary
  · intro ι _ P hb
    have hn2 : 2 ≤ Fintype.card ι := by
      have hc : ¬ Fintype.card ι ≤ 1 := fun hc => hb (Or.inl hc)
      omega
    have hp1 : 1 ≤ familyDegree P := by
      have hd : familyDegree P ≠ 0 := fun hd => hb (Or.inr hd)
      exact Nat.one_le_iff_ne_zero.mpr hd
    have hc : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn2
    have hp : (1 : ℝ) ≤ (familyDegree P : ℝ) := by exact_mod_cast hp1
    constructor
    · dsimp only [brownianSelf]
      positivity
    · dsimp only [brownianSelf, brownianIndex]
      nlinarith
  · exact hdriver
  · intro ι _ P hb
    have hn2 : 2 ≤ Fintype.card ι := by
      have hc : ¬ Fintype.card ι ≤ 1 := fun hc => hb (Or.inl hc)
      omega
    have hp1 : 1 ≤ familyDegree P := by
      have hd : familyDegree P ≠ 0 := fun hd => hb (Or.inr hd)
      exact Nat.one_le_iff_ne_zero.mpr hd
    have hbrec := hB P hn2 hp1
    change B P = _ at hbrec
    rw [hbrec]
    dsimp only [brownianODEDrive, brownianSelf, brownianIndex, brownianSplittingDrive]
    have hba : (familyDegree P : ℝ) + 2 * (2 * (Fintype.card ι : ℝ) - 1) -
        2 * ((Fintype.card ι : ℝ) + 1) =
        2 * ((familyDegree P : ℝ) / 2 + ((Fintype.card ι : ℝ) - 2)) := by ring
    have hc : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn2
    have hp : (1 : ℝ) ≤ (familyDegree P : ℝ) := by exact_mod_cast hp1
    have hden : (familyDegree P : ℝ) / 2 + ((Fintype.card ι : ℝ) - 2) ≠ 0 := by
      nlinarith
    rw [hba]
    field_simp

end PercLib.CriticalLRP.I521
