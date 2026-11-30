module

public import PercLib.CriticalLRP.Analysis.DecisionTree.HaltingDomain

/-! # Canonical cluster-tail exploration and finite witnesses -/

/-
Direction (C) of swarm `smx2xm106`, member `m2`.

# Least-index fairness of the canonical cap-`n` exploration

The canonical exploration of `LRP.Reveal.Inf` queries, at every non-stalled step, the edge of
least enumerative index among the edges incident to the discovered set and not yet queried
(`LRP.Reveal.Inf.nextEdge`).  This file proves the *fairness* property that lets the exploration
decide a tail event:

if an edge is incident to the discovered set at some time `k₀`, and the cap `n` is never reached,
then that edge is queried at *some* time.

The proof is a pigeonhole over enumerative indices: while `e` stays unqueried and incident, it is
a candidate at every time, so the least candidate index is at most `Encodable.encode e`; the
index used at a step is never reused, so the steps inject into `{0, …, encode e}`.

No probability, no `Fintype E`, no finite support and no halting hypothesis is used.
-/

set_option autoImplicit false

@[expose] public section

open Finset

namespace LRP
namespace Reveal
namespace Inf

variable {V E : Type*}

/-! ## A monotone bounded `ℕ`-valued sequence stabilises -/

/-- A monotone sequence of naturals bounded by `B` is eventually constant. -/
theorem exists_eventually_eq_of_monotone_bdd (g : ℕ → ℕ) (hmono : Monotone g) (B : ℕ)
    (hB : ∀ k, g k ≤ B) : ∃ N, ∀ k, N ≤ k → g k = g N := by
  by_contra hcon
  push Not at hcon
  choose φ hφ using hcon
  set iter : ℕ → ℕ := fun j => Nat.rec 0 (fun _ ih => φ ih) j with hiter
  have hiter_succ : ∀ j, iter (j + 1) = φ (iter j) := fun _ => rfl
  have hstep : ∀ j, g (iter j) ≤ g (iter (j + 1)) := by
    intro j
    rw [hiter_succ]
    exact hmono (hφ (iter j)).1
  have hne : ∀ j, g (iter j) ≠ g (iter (j + 1)) := by
    intro j
    rw [hiter_succ]
    exact fun h => (hφ (iter j)).2 h.symm
  have hge : ∀ j, j ≤ g (iter j) := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
        have hlt : g (iter j) < g (iter (j + 1)) := lt_of_le_of_ne (hstep j) (hne j)
        change j + 1 ≤ g (iter (j + 1))
        omega
  have h1 := hge (B + 1)
  have h2 := hB (iter (B + 1))
  omega

section Fair

variable [DecidableEq V] [DecidableEq E] [Encodable E]
variable (lft rgt : E → V) (n : ℕ) (ω : E → Bool) (root : V)

/-- Monotonicity of the discovered set in time. -/
theorem idisc_mono_le {k k' : ℕ} (h : k ≤ k') :
    idisc lft rgt n ω root k ⊆ idisc lft rgt n ω root k' := by
  induction k', h using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ k' _ ih => exact ih.trans (idisc_mono k')

/-- Monotonicity of the queried set in time. -/
theorem iquer_mono_le {k k' : ℕ} (h : k ≤ k') :
    iquer lft rgt n ω root k ⊆ iquer lft rgt n ω root k' := by
  induction k', h using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ k' _ ih => exact ih.trans (iquer_mono k')

/-- **The queried set after a non-stalled step is the previous set plus the chosen edge.** -/
theorem iquer_succ_eq_insert_of_nextEdge {k : ℕ} {e : E}
    (hne : nextEdge lft rgt (idisc lft rgt n ω root k) (iquer lft rgt n ω root k) = some e)
    (hbig : ¬ n ≤ (idisc lft rgt n ω root k).card) :
    iquer lft rgt n ω root (k + 1) = insert e (iquer lft rgt n ω root k) := by
  have hst : istate lft rgt n ω root (k + 1) =
      istepAux lft rgt ω (istate lft rgt n ω root k) (some e) := by
    rw [istate_succ, istep_of_lt hbig, hne]
  rw [iquer, iquer, hst, istepAux_some]
  by_cases hop : ω e = true
  · rw [ite_eq_left hop]
  · rw [ite_eq_right hop]

/-- At a non-stalled step the canonical rule does select an edge, and that edge is a candidate. -/
theorem exists_nextEdge_of_not_stalled {k : ℕ}
    (hns : ¬ Stalled lft rgt n ω root k) :
    ∃ e : E, nextEdge lft rgt (idisc lft rgt n ω root k) (iquer lft rgt n ω root k) = some e ∧
      IsCand lft rgt (idisc lft rgt n ω root k) (iquer lft rgt n ω root k) e := by
  obtain ⟨-, e, he⟩ := not_stalled_iff.1 hns
  have hne : nextEdge lft rgt (idisc lft rgt n ω root k) (iquer lft rgt n ω root k) ≠ none :=
    nextEdge_ne_none he
  cases hx : nextEdge lft rgt (idisc lft rgt n ω root k) (iquer lft rgt n ω root k) with
  | none => exact absurd hx hne
  | some e => exact ⟨e, rfl, nextEdge_isCand hx⟩

/-- **Least-index fairness.**  If the cap `n` is never reached, then no edge incident to the
discovered set at any time can stay unqueried forever: it is queried at some time. -/
theorem exists_mem_iquer_of_incident {k₀ : ℕ} {e : E}
    (hcap : ∀ j, (idisc lft rgt n ω root j).card < n)
    (hinc : lft e ∈ idisc lft rgt n ω root k₀ ∨ rgt e ∈ idisc lft rgt n ω root k₀) :
    ∃ k, e ∈ iquer lft rgt n ω root k := by
  classical
  by_contra hcon
  push Not at hcon
  set m := Encodable.encode e with hm
  have hdec_m : Encodable.decode (α := E) m = some e := by
    rw [hm]; exact Encodable.encodek e
  -- `e` is a candidate at every time `k ≥ k₀`
  have hcand : ∀ k, k₀ ≤ k →
      IsCand lft rgt (idisc lft rgt n ω root k) (iquer lft rgt n ω root k) e := by
    intro k hk
    refine ⟨?_, hcon k⟩
    rcases hinc with h | h
    · exact Or.inl (idisc_mono_le lft rgt n ω root hk h)
    · exact Or.inr (idisc_mono_le lft rgt n ω root hk h)
  -- hence the exploration never stalls
  have hns : ∀ j, ¬ Stalled lft rgt n ω root j := by
    intro j hst
    rcases le_or_gt k₀ j with hjk | hjk
    · rcases hst with hbig | hemp
      · have := hcap j; omega
      · exact nextEdge_ne_none (hcand j hjk) hemp
    · rcases stalled_mono (le_of_lt hjk) hst with hbig | hemp
      · have := hcap k₀; omega
      · exact nextEdge_ne_none (hcand k₀ le_rfl) hemp
  -- the index of the query at each time
  have hsome : ∀ k, k₀ ≤ k → ∃ i : ℕ,
      nextIdx lft rgt (idisc lft rgt n ω root k) (iquer lft rgt n ω root k) = some i := by
    intro k hk
    obtain ⟨f, hne, -⟩ := exists_nextEdge_of_not_stalled lft rgt n ω root (hns k)
    obtain ⟨i, hi, -⟩ := nextEdge_exists_idx hne
    exact ⟨i, hi⟩
  set qIdx : ℕ → ℕ := fun k =>
    (nextIdx lft rgt (idisc lft rgt n ω root k) (iquer lft rgt n ω root k)).getD 0 with hqIdx
  have hqIdx_some : ∀ k, k₀ ≤ k →
      nextIdx lft rgt (idisc lft rgt n ω root k) (iquer lft rgt n ω root k) = some (qIdx k) := by
    intro k hk
    obtain ⟨i, hi⟩ := hsome k hk
    simp only [hqIdx, hi, Option.getD_some]
  -- the bound `qIdx k ≤ encode e`
  have hqIdx_le : ∀ k, k₀ ≤ k → qIdx k ≤ m := by
    intro k hk
    obtain ⟨i, hi⟩ := hsome k hk
    have hpc : candAt lft rgt (idisc lft rgt n ω root k) (iquer lft rgt n ω root k) m = true :=
      (candAt_decode (lft := lft) (rgt := rgt) (S := idisc lft rgt n ω root k)
        (Q := iquer lft rgt n ω root k) hdec_m).2 (hcand k hk)
    have hex : ∃ j, candAt lft rgt (idisc lft rgt n ω root k)
        (iquer lft rgt n ω root k) j = true := ⟨m, hpc⟩
    have hle : Nat.find hex ≤ m := Nat.find_le hpc
    have hspec := nextIdx_eq_some_find hex
    have hik : i = Nat.find hex := by rw [hspec] at hi; exact (Option.some.inj hi).symm
    simp only [hqIdx, hi, Option.getD_some]
    omega
  -- the index is never reused
  have hqIdx_inj :
      ∀ k₁ k₂, k₀ ≤ k₁ → k₀ ≤ k₂ → k₁ < k₂ → qIdx k₁ ≠ qIdx k₂ := by
    intro k₁ k₂ hk₁ hk₂ hlt heq
    have hi₁ := hqIdx_some k₁ hk₁
    have hi₂ := hqIdx_some k₂ hk₂
    obtain ⟨f, hne, -⟩ := exists_nextEdge_of_not_stalled lft rgt n ω root (hns k₁)
    have hdec : Encodable.decode (α := E) (qIdx k₁) = some f := by
      rw [nextEdge, hi₁] at hne
      simpa using hne
    have hbig : ¬ n ≤ (idisc lft rgt n ω root k₁).card := by
      have := hcap k₁; omega
    have hins := iquer_succ_eq_insert_of_nextEdge lft rgt n ω root hne hbig
    have hmem₁ : f ∈ iquer lft rgt n ω root (k₁ + 1) := by
      rw [hins]
      exact Finset.mem_insert_self f _
    have hmem : f ∈ iquer lft rgt n ω root k₂ :=
      iquer_mono_le lft rgt n ω root (by omega) hmem₁
    have hcand₂ : candAt lft rgt (idisc lft rgt n ω root k₂) (iquer lft rgt n ω root k₂)
        (qIdx k₂) = true := nextIdx_spec hi₂
    rw [← heq] at hcand₂
    have hc' : IsCand lft rgt (idisc lft rgt n ω root k₂) (iquer lft rgt n ω root k₂) f := by
      have hh : decide (IsCand lft rgt (idisc lft rgt n ω root k₂) (iquer lft rgt n ω root k₂)
          f) = true := by
        simpa only [candAt, hdec] using hcand₂
      simpa using hh
    exact absurd hmem hc'.2
  -- pigeonhole
  have hinj : Function.Injective
      (fun t : Fin (m + 2) => (⟨qIdx (k₀ + (t : ℕ)), by
        have hb := hqIdx_le (k₀ + (t : ℕ)) (Nat.le_add_right k₀ (t : ℕ))
        have ht : (t : ℕ) < m + 2 := t.isLt
        omega⟩ : Fin (m + 1))) := by
    intro t₁ t₂ h
    have h' : qIdx (k₀ + (t₁ : ℕ)) = qIdx (k₀ + (t₂ : ℕ)) := by simpa using h
    rcases lt_trichotomy (t₁ : ℕ) (t₂ : ℕ) with hlt | heq | hgt
    · exact absurd h' (hqIdx_inj _ _ (Nat.le_add_right _ _) (Nat.le_add_right _ _) (by omega))
    · exact Fin.ext heq
    · exact absurd h'.symm
        (hqIdx_inj _ _ (Nat.le_add_right _ _) (Nat.le_add_right _ _) (by omega))
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hcard
  omega

end Fair

end Inf
end Reveal
end LRP
