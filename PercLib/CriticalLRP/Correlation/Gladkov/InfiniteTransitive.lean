/-
Accepted and independently rebuilt from Ultramath `smx55p1yd`, member `m4`.
Production review base `deb0ac22d0d6f02ea59b04ca385bde26cf2a619c`;
current integration base `d815821c3bab8ba642a7df757c35b6f3bf54bcc9`.
Reviewed scratch sources in `.ultramath/smx55p1yd/m4/`.
-/

module

public import PercLib.CriticalLRP.Correlation.Gladkov.InfiniteMoments
public import PercLib.Percolation.Bond.Transport
public import PercLib.Probability.Transport.Reindexing

/-!
# Transitive native form of the Gladkov mixed-moment bound

A vertex permutation preserving a native bond profile preserves its full product
law. Transport of connection events and cluster cardinality along that
permutation gives covariance of `tau` and root independence of `chi`. Combined
with `mixed_moment_le_of_gladkov_native`, this proves I.2.8 on every countable
vertex-transitive native profile. A final corollary starts with transitivity of
the nonnegative intensity `J` and uses its literal `intensityProfile J β` law.

Provenance: new formalization for Hutchcroft, *Critical long-range percolation
I*, arXiv:2508.18807v1, Corollary I.2.8 (paper-tex lines 522--545), against
production base `deb0ac22d0d6f02ea59b04ca385bde26cf2a619c`. The product-law
reindexing and native cluster-transport theorems are existing production
results. No moment-finiteness, subcriticality, positivity, or additional
root-independence premise is introduced.
-/

set_option autoImplicit false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov

open MeasureTheory Set PercLib.Percolation.Bond
open scoped ENNReal NNReal

/-- A profile-preserving vertex permutation preserves the native product law. -/
theorem law_map_image_sym2_of_profile_invariant {V : Type*}
    (π : Sym2 V → unitInterval) (g : V ≃ V)
    (hg : ∀ e, π (Sym2.map g e) = π e) :
    (law π).map (fun ω => Sym2.map g '' ω) = law π := by
  exact PercLib.Probability.prodBernoulli_map_image_sym2_invariant π g hg

/-- Covariance of the native two-point function under a profile automorphism. -/
theorem tau_apply_eq_of_profile_invariant {V : Type*}
    (π : Sym2 V → unitInterval) (g : V ≃ V)
    (hg : ∀ e, π (Sym2.map g e) = π e) (x y : V) :
    tau π (g x) (g y) = tau π x y := by
  exact tau_apply_eq_of_map_law_eq g
    (law_map_image_sym2_of_profile_invariant π g hg) x y

/-- Covariance of native susceptibility under a profile automorphism. -/
theorem chi_apply_eq_of_profile_invariant {V : Type*}
    (π : Sym2 V → unitInterval) (g : V ≃ V)
    (hg : ∀ e, π (Sym2.map g e) = π e) (x : V) :
    chi π (g x) = chi π x := by
  exact chi_apply_eq_of_map_law_eq g
    (law_map_image_sym2_of_profile_invariant π g hg) x

/-- A profile-preserving action transitive at `x` makes susceptibility
root-independent. This is a property of the native law, not an extra premise. -/
theorem chi_eq_of_transitive {V : Type*} (π : Sym2 V → unitInterval) (x : V)
    (htrans : ∀ z : V, ∃ g : V ≃ V,
      (∀ e, π (Sym2.map g e) = π e) ∧ g x = z) :
    ∀ z, chi π z = chi π x := by
  intro z
  obtain ⟨g, hg, hgx⟩ := htrans z
  have h := chi_apply_eq_of_profile_invariant π g hg x
  rwa [hgx] at h

/-- Hutchcroft I.2.8 for an arbitrary countable vertex-transitive native bond
profile, with the Gladkov input discharged by the native infinite-volume
assembly. All extended means are retained without a finiteness hypothesis. -/
theorem mixed_moment_le_of_gladkov_native_of_transitive {V : Type*} [Countable V]
    (π : Sym2 V → unitInterval) (x : V)
    (htrans : ∀ z : V, ∃ g : V ≃ V,
      (∀ e, π (Sym2.map g e) = π e) ∧ g x = z) (W : Finset V) :
    (∫⁻ ω, ((cluster ω x).encard : ℝ≥0∞) *
      (((cluster ω x ∩ (W : Set V)).encard) : ℝ≥0∞) ∂(law π)) ≤
      (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * chi π x *
        ((W.card : ℝ≥0∞) *
          (∫⁻ ω, ((cluster ω x ∩ (W : Set V)).encard : ℝ≥0∞) ∂(law π))) ^
            (1 / 2 : ℝ) := by
  exact mixed_moment_le_of_gladkov_native π x (chi_eq_of_transitive π x htrans) W

/-- Source-intensity form of I.2.8. Transitivity is stated using `J`-preserving
vertex permutations, and the opening probabilities are exactly
`intensityProfile J β`. The prefactor is the printed `2 ^ (3 / 2)`. -/
theorem mixed_moment_le_of_gladkov_intensityProfile_of_transitive
    {V : Type*} [Countable V] (J : Sym2 V → ℝ≥0) (β : ℝ≥0) (x : V)
    (htrans : ∀ z : V, ∃ g : V ≃ V,
      (∀ e, J (Sym2.map g e) = J e) ∧ g x = z) (W : Finset V) :
    (∫⁻ ω, ((cluster ω x).encard : ℝ≥0∞) *
      (((cluster ω x ∩ (W : Set V)).encard) : ℝ≥0∞)
      ∂(law (intensityProfile J β))) ≤
      (2 : ℝ≥0∞) ^ (3 / 2 : ℝ) * chi (intensityProfile J β) x *
        ((W.card : ℝ≥0∞) *
          (∫⁻ ω, ((cluster ω x ∩ (W : Set V)).encard : ℝ≥0∞)
            ∂(law (intensityProfile J β)))) ^ (1 / 2 : ℝ) := by
  rw [← gladkov_constant]
  apply mixed_moment_le_of_gladkov_native_of_transitive
  intro z
  obtain ⟨g, hg, hgx⟩ := htrans z
  refine ⟨g, ?_, hgx⟩
  intro e
  apply Subtype.ext
  simp only [intensityProfile, hg e]

set_option linter.hashCommand false

#print axioms law_map_image_sym2_of_profile_invariant
#print axioms tau_apply_eq_of_profile_invariant
#print axioms chi_apply_eq_of_profile_invariant
#print axioms chi_eq_of_transitive
#print axioms mixed_moment_le_of_gladkov_native_of_transitive
#print axioms mixed_moment_le_of_gladkov_intensityProfile_of_transitive

end PercLib.CriticalLRP.Correlation.Gladkov
