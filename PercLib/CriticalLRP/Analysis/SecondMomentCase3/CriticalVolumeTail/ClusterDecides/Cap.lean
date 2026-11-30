module

public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.ClusterDecides.Fairness

/-! # Canonical cluster-tail exploration and finite witnesses -/

/-
Direction (C) of swarm `smx2xm106`, member `m2`.

# The cap `n` is reached exactly on the cluster-tail event

The source's decision tree "explores the cluster of the origin one edge at a time, stopping if and
when it first finds `n` vertices in `K`".  `S1Fairness` proved that the canonical least-index rule
leaves no incident edge unqueried forever.  This file draws the two consequences:

* if the cap `n` is never reached then the discovered sets stabilise and their limit is closed
  under open edges, hence contains the whole cluster: `|K_root| < n`;
* conversely reaching the cap forces `n ≤ |K_root|`.

Together: `(∃ k, n ≤ #disc k) ↔ n ≤ |K_root|`.  Equivalently the exploration of
`LRP.Reveal.Inf` reaches the cap *exactly* on the cluster-tail event `{|K_root| ≥ n}`; off that
event it either runs forever or stalls with the whole (finite) cluster discovered, and `none`
semantics is never replaced by a fictitious halting claim.

No probability, no `Fintype E`, no finite support and no halting hypothesis is used.
-/

set_option autoImplicit false

@[expose] public section

open Finset

namespace LRP
namespace Reveal
namespace Inf

variable {V E : Type*}

section Cap

variable [DecidableEq V] [DecidableEq E] [Encodable E]
variable (lft rgt : E → V) (n : ℕ) (ω : E → Bool) (root : V)

/-- **Reaching the cap bounds the cluster from below.** -/
theorem encard_le_clusterCard {k : ℕ} (hn : 1 ≤ n)
    (h : n ≤ (idisc lft rgt n ω root k).card) :
    (n : ℕ∞) ≤ clusterCard lft rgt ω root := by
  have hsub : (↑(idisc lft rgt n ω root k) : Set V) ⊆ {v : V | Reach lft rgt ω root v} :=
    fun v hv => idisc_reach hn k v hv
  have hmono : ((↑(idisc lft rgt n ω root k) : Set V).encard) ≤
      ({v : V | Reach lft rgt ω root v} : Set V).encard := Set.encard_mono hsub
  rw [Set.encard_coe_eq_coe_finsetCard] at hmono
  have hcast : (n : ℕ∞) ≤ ((idisc lft rgt n ω root k).card : ℕ∞) :=
    ENat.natCast_le_natCast.2 h
  exact hcast.trans hmono

/-- **If the cap is never reached, the discovered sets stabilise.** -/
theorem exists_disc_stabilizes (hcap : ∀ k, (idisc lft rgt n ω root k).card < n) :
    ∃ k₀, ∀ k, k₀ ≤ k → idisc lft rgt n ω root k = idisc lft rgt n ω root k₀ := by
  obtain ⟨k₀, hk₀⟩ := exists_eventually_eq_of_monotone_bdd
    (fun k => (idisc lft rgt n ω root k).card)
    (fun a b hab => Finset.card_le_card (idisc_mono_le lft rgt n ω root hab))
    (n - 1) (fun k => by have := hcap k; omega)
  refine ⟨k₀, fun k hk => ?_⟩
  refine (Finset.eq_of_subset_of_card_le (idisc_mono_le lft rgt n ω root hk) ?_).symm
  rw [hk₀ k hk]

/-- **If the cap is never reached then the cluster is small.**  The stabilised discovered set is
closed under open edges — an open edge incident to it is queried eventually by `S1Fairness` —
so it contains the whole cluster of the root. -/
theorem clusterCard_le_of_no_cap (hn : 1 ≤ n)
    (hcap : ∀ k, (idisc lft rgt n ω root k).card < n) :
    clusterCard lft rgt ω root ≤ ((n - 1 : ℕ) : ℕ∞) := by
  classical
  obtain ⟨k₀, hstab⟩ := exists_disc_stabilizes lft rgt n ω root hcap
  -- the stabilised set is closed under open adjacencies
  have hstep : ∀ x y : V, x ∈ idisc lft rgt n ω root k₀ → Adj lft rgt ω x y →
      y ∈ idisc lft rgt n ω root k₀ := by
    intro x y hx hadj
    obtain ⟨e, hop, hend⟩ := hadj
    have hinc :
        lft e ∈ idisc lft rgt n ω root k₀ ∨ rgt e ∈ idisc lft rgt n ω root k₀ := by
      rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (h1.symm ▸ hx)
      · exact Or.inr (h2.symm ▸ hx)
    obtain ⟨k, hk⟩ := exists_mem_iquer_of_incident lft rgt n ω root hcap hinc
    obtain ⟨h1, h2⟩ := iquer_open_discovered hn (max k k₀) e
      (iquer_mono_le lft rgt n ω root (Nat.le_max_left k k₀) hk) hop
    rw [hstab (max k k₀) (Nat.le_max_right k k₀)] at h1 h2
    rcases hend with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [← hr]; exact h2
    · rw [← hl]; exact h1
  have hsub : {v : V | Reach lft rgt ω root v} ⊆ (↑(idisc lft rgt n ω root k₀) : Set V) :=
    fun v hv => mem_of_reach_closed (lft := lft) (rgt := rgt) (ω := ω)
      (root_mem_idisc hn k₀) hstep hv
  have hmono : clusterCard lft rgt ω root ≤
      ((↑(idisc lft rgt n ω root k₀) : Set V).encard) := Set.encard_mono hsub
  rw [Set.encard_coe_eq_coe_finsetCard] at hmono
  refine hmono.trans ?_
  have hlt := hcap k₀
  have hcast : ((idisc lft rgt n ω root k₀).card : ℕ∞) ≤ ((n - 1 : ℕ) : ℕ∞) :=
    ENat.natCast_le_natCast.2 (by omega)
  exact hcast

/-- **The cap is reached exactly on the cluster-tail event `n ≤ |K_root|`.** -/
theorem exists_cap_iff :
    (∃ k, n ≤ (idisc lft rgt n ω root k).card) ↔
      (n : ℕ∞) ≤ clusterCard lft rgt ω root := by
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    simp
  constructor
  · rintro ⟨k, hk⟩
    exact encard_le_clusterCard lft rgt n ω root hn hk
  · intro h
    by_contra hcon
    push Not at hcon
    have hle := clusterCard_le_of_no_cap lft rgt n ω root hn hcon
    have hcast : (n : ℕ∞) ≤ ((n - 1 : ℕ) : ℕ∞) := h.trans hle
    have hnat : n ≤ n - 1 := ENat.natCast_le_natCast.1 hcast
    omega

end Cap

end Inf
end Reveal
end LRP
