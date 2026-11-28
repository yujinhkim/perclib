/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Integrated from the accepted Ultramath candidate `smx0piwjd/m2`, based on production revision
`a7c0592cd8cdeebd55b718d72dde18afaa43fd48`; all candidate proofs are preserved unchanged.
The finite-box scope is not a projective construction across windows.

# An honest law on the full halted transcript space `{0,1,∅}^ℕ`

Source: T. Hutchcroft, *On the derivation of mean-field percolation critical exponents from the
triangle condition* (arXiv:2106.06400), Section 3, Theorem 3.1 and displays (3.5)–(3.7): the
relative entropy of the stopped transcript `X` under `P_{β₁}` against `Y` under `P_{β₂}`, and
the passage from finite transcripts to Borel events by finite-prefix approximation.

The accepted finite halted law `LRP.Reveal.HaltPath` is a law on lawful *finite* halting paths.
The source's transcript, however, is an element of `{0,1,∅}^ℕ`: the answers up to the halting time
and `∅` afterwards.  This file builds that object honestly, with no a.s. halting assumption at
infinite volume and no invented countable atomic support:

* `paddedSeq` is the `∅`-padding of a lawful halted path, and `paddedSeq_injective` shows that a
  padded transcript determines its halting path (the first `∅` is the halting time);
* `haltLaw` is the pushforward of the finite halted law along `paddedSeq`, and `haltLaw_univ`
  proves that it is a probability law; its support is the finite set of padded transcripts of
  halting paths, so it is a genuinely finitely supported law on `{0,1,∅}^ℕ`;
* `haltLaw_atomSet` computes the mass of a transcript atom, and `haltLaw_tail` shows that the
  height-`k` tail of the honest law at `k ≤ N` is *the same number* as the model's root-cluster
  tail `evProb J β {|K_root| ≥ k}` — the accepted `evProb_eq_sum_halted_tail`;
* `klDiv_haltLaw_le` proves `D(haltLaw β₁ ‖ haltLaw β₂) ≤ ofReal (klHalt …)`: the full-depth
  divergence of the honest law is bounded by the accepted halted divergence, by the data
  processing inequality `klDiv_map_le` and the exact finite computation `klDiv_haltFinite`;
* `klDiv_haltLaw_le_of_marginal_budget` re-derives the same bound from the *finite-dimensional*
  data alone: each depth-`n` marginal of `haltLaw β` is the pushforward of the finite halted law
  (`haltLaw_marginal`), its divergence is at most `klHalt` (`klDiv_marginal_le`), the marginals
  are absolutely continuous (`haltLaw_marginal_ac`), and `KLDepth.klDiv_le_of_marginal_budget`
  concludes.  This is the source's finite-prefix approximation, with no limit interchange;
* `unrestricted_padded_mass` is the exact boundary: dropping the halting restriction gives total
  mass `#E + 1` instead of `1`, so the halting restriction is precisely what makes the padded
  family a probability law.

Nothing here is asserted about infinite edge sets: `#E` is finite and `tau ≤ #E`, so halting is a
theorem (`exists_stop`) rather than a hypothesis.  The construction fixes one finite edge type; it
is not a projective limit as `#E` changes.  Extending it to infinite edges or across windows needs
a separate account of law compatibility and the missing exterior exploration data.
-/
module

public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Entropy.HaltedTail
public import PercLib.CriticalLRP.Analysis.RelativeEntropy.Density
public import PercLib.CriticalLRP.Analysis.RelativeEntropy.FiniteDirac

/-!
# The honest `{0,1,∅}^ℕ` halted transcript law
-/

set_option autoImplicit false

open MeasureTheory Finset
open scoped ENNReal

@[expose] public section

namespace LRP
namespace Reveal

/-- The transcript alphabet `{0,1,∅}` carries its discrete measurable structure. -/
instance instMeasurableSpaceOptionBool : MeasurableSpace (Option Bool) := ⊤

/-- Singletons of the transcript alphabet are measurable. -/
instance instMeasurableSingletonClassOptionBool : MeasurableSingletonClass (Option Bool) :=
  ⟨fun _ => trivial⟩

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
  {lft rgt : E → V} {N : ℕ} {root : V} {dflt : E}

/-- The discrete measurable structure on the finite halting-path type. -/
instance instMeasurableSpaceHaltPath : MeasurableSpace (HaltPath lft rgt N root dflt) := ⊤

/-- Every singleton of the halting-path type is measurable. -/
instance instMeasurableSingletonClassHaltPath :
    MeasurableSingletonClass (HaltPath lft rgt N root dflt) :=
  ⟨fun _ => trivial⟩

/-! ## The `∅`-padded transcript of a halted path -/

/-- The halted (`∅`-padded) transcript of a lawful halted path: the answer bits up to the halting
index `i`, and `∅` from then on. -/
noncomputable def paddedSeq (p : HaltPath lft rgt N root dflt) : ℕ → Option Bool :=
  fun k => if h : k < p.1.1.val then some (p.1.2 ⟨k, h⟩) else none

theorem paddedSeq_of_lt {p : HaltPath lft rgt N root dflt} {k : ℕ} (h : k < p.1.1.val) :
    paddedSeq p k = some (p.1.2 ⟨k, h⟩) := dite_eq_left h

theorem paddedSeq_of_not_lt {p : HaltPath lft rgt N root dflt} {k : ℕ} (h : ¬ k < p.1.1.val) :
    paddedSeq p k = none := dite_eq_right h

/-- **A padded transcript determines its halting path.**  The first `∅` is the halting index. -/
theorem paddedSeq_injective :
    Function.Injective (paddedSeq (lft := lft) (rgt := rgt) (N := N) (root := root)
      (dflt := dflt)) := by
  rintro ⟨⟨i, y⟩, hp⟩ ⟨⟨i', y'⟩, hp'⟩ hpq
  have hk : ∀ k, paddedSeq (⟨⟨i, y⟩, hp⟩ : HaltPath lft rgt N root dflt) k
      = paddedSeq (⟨⟨i', y'⟩, hp'⟩ : HaltPath lft rgt N root dflt) k := fun k => congrFun hpq k
  have hi : i = i' := by
    by_contra hne
    have hval : i.val ≠ i'.val := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
    · have h1 := hk i.val
      rw [paddedSeq_of_not_lt (lt_irrefl i.val), paddedSeq_of_lt hlt] at h1
      exact absurd h1 (by simp)
    · have h1 := hk i'.val
      rw [paddedSeq_of_lt hgt, paddedSeq_of_not_lt (lt_irrefl i'.val)] at h1
      exact absurd h1.symm (by simp)
  subst hi
  have hy : y = y' := by
    funext j
    have h1 := hk j.val
    rw [paddedSeq_of_lt j.isLt, paddedSeq_of_lt j.isLt] at h1
    exact Option.some.inj h1
  subst hy
  rfl

/-- The transcript map is measurable into the product space `{0,1,∅}^ℕ`. -/
theorem measurable_paddedSeq :
    Measurable (paddedSeq (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt)) := by
  refine measurable_pi_iff.mpr fun k => ?_
  exact measurable_of_countable _

/-- The set of transcripts of a family of halting paths. -/
noncomputable def atomSet (S : Set (HaltPath lft rgt N root dflt)) : Set (ℕ → Option Bool) :=
  paddedSeq (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) '' S

theorem mem_atomSet {S : Set (HaltPath lft rgt N root dflt)} {p : HaltPath lft rgt N root dflt}
    (hp : p ∈ S) : paddedSeq p ∈ atomSet S := ⟨p, hp, rfl⟩

theorem notMem_atomSet {S : Set (HaltPath lft rgt N root dflt)}
    {p : HaltPath lft rgt N root dflt} (hp : p ∉ S) : paddedSeq p ∉ atomSet S := by
  rintro ⟨q, hq, hqp⟩
  exact hp (paddedSeq_injective hqp.symm ▸ hq)

/-! ## The finite halted law and its mass -/

/-- The weights of the halted law, as nonnegative reals. -/
noncomputable def haltWeight (J : E → ℝ) (β : ℝ) (p : HaltPath lft rgt N root dflt) : NNReal :=
  (haltMass lft rgt N root dflt J β p.1).toNNReal

theorem haltWeight_pos {J : E → ℝ} {β : ℝ} (hJ : ∀ e, 0 < J e) (hβ : 0 < β)
    (p : HaltPath lft rgt N root dflt) :
    0 < haltWeight (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β p :=
  Real.toNNReal_pos.mpr (haltMass_pos hJ hβ p)

theorem coe_haltWeight {J : E → ℝ} {β : ℝ} (hJ : ∀ e, 0 < J e) (hβ : 0 < β)
    (p : HaltPath lft rgt N root dflt) :
    ((haltWeight (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β p : NNReal)
      : ℝ) = haltMass lft rgt N root dflt J β p.1 :=
  Real.coe_toNNReal _ (haltMass_pos hJ hβ p).le

open Classical in
/-- The halted weights are a probability mass function. -/
theorem haltWeight_sum {J : E → ℝ} {β : ℝ} (hJ : ∀ e, 0 < J e) (hβ : 0 < β) :
    (∑ p : HaltPath lft rgt N root dflt,
      haltWeight (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β p) = 1 := by
  classical
  refine NNReal.coe_injective ?_
  rw [NNReal.coe_sum, NNReal.coe_one]
  rw [← sum_haltMass_one (lft := lft) (rgt := rgt) (n := N) (root := root) (dflt := dflt) J β]
  exact Finset.sum_congr rfl fun p _ => coe_haltWeight hJ hβ p

/-! ## The honest transcript law -/

/-- **The honest halted-transcript law on `{0,1,∅}^ℕ`.**  It is the finite halted law pushed
forward along the `∅`-padding; equivalently, the sum of the Dirac masses at the finitely many
padded transcripts of halting paths. -/
noncomputable def haltLaw (J : E → ℝ) (β : ℝ) : Measure (ℕ → Option Bool) :=
  Measure.sum fun p : HaltPath lft rgt N root dflt =>
    ((haltWeight (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β p : NNReal)
      : ℝ≥0∞) • Measure.dirac (paddedSeq (lft := lft) (rgt := rgt) (N := N) (root := root)
        (dflt := dflt) p)

/-- The honest law is the pushforward of the finite halted law. -/
theorem haltLaw_eq_map (J : E → ℝ) (β : ℝ) :
    haltLaw (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β
      = (KLFin.diracSum (haltWeight (lft := lft) (rgt := rgt) (N := N) (root := root)
          (dflt := dflt) J β)).map
        (paddedSeq (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt)) := by
  classical
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply measurable_paddedSeq hs,
    KLFin.diracSum_apply _ (measurable_paddedSeq hs), haltLaw, Measure.sum_apply_of_countable]
  refine tsum_congr fun p => ?_
  rw [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul, Set.indicator_apply,
    Set.mem_preimage]
  rfl

/-- The honest transcript law is a probability law. -/
theorem haltLaw_univ {J : E → ℝ} {β : ℝ} (hJ : ∀ e, 0 < J e) (hβ : 0 < β) :
    haltLaw (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β Set.univ = 1 := by
  classical
  have hterm : ∀ p : HaltPath lft rgt N root dflt,
      (((haltWeight (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β p
          : NNReal) : ℝ≥0∞) • Measure.dirac (paddedSeq (lft := lft) (rgt := rgt) (N := N)
            (root := root) (dflt := dflt) p)) Set.univ
        = ((haltWeight (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β p
            : NNReal) : ℝ≥0∞) := by
    intro p
    rw [Measure.smul_apply, Measure.dirac_apply]
    simp
  rw [haltLaw, Measure.sum_apply_of_countable, tsum_fintype,
    Finset.sum_congr rfl fun p (_ : p ∈ Finset.univ) => hterm p,
    ← ENNReal.ofNNReal_finsetSum, haltWeight_sum hJ hβ, ENNReal.coe_one]

theorem isFiniteMeasure_haltLaw {J : E → ℝ} {β : ℝ} (hJ : ∀ e, 0 < J e) (hβ : 0 < β) :
    IsFiniteMeasure (haltLaw (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt)
      J β) :=
  ⟨by rw [haltLaw_univ hJ hβ]; exact ENNReal.one_lt_top⟩

/-! ## Masses of transcript atoms and the model's tail -/

open Classical in
/-- The mass of the transcript atom of a set of halting paths, as the sum of the halted weights
over that set. -/
theorem haltLaw_atomSet (J : E → ℝ) (β : ℝ) (S : Set (HaltPath lft rgt N root dflt)) :
    haltLaw (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β (atomSet S)
      = ((∑ p ∈ (Finset.univ : Finset (HaltPath lft rgt N root dflt)).filter (fun p => p ∈ S),
            haltWeight (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β p
          : NNReal) : ℝ≥0∞) := by
  classical
  have hL : haltLaw (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β
        (atomSet S)
      = ∑ p : HaltPath lft rgt N root dflt,
          ((if p ∈ S then
            haltWeight (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β p
            else 0 : NNReal) : ℝ≥0∞) := by
    rw [haltLaw, Measure.sum_apply_of_countable, tsum_fintype]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul, Set.indicator_apply]
    by_cases hp : p ∈ S
    · rw [ite_eq_left hp, ite_eq_left (mem_atomSet hp)]
      simp
    · rw [ite_eq_right hp, ite_eq_right (notMem_atomSet hp)]
      simp
  rw [hL, ← ENNReal.ofNNReal_finsetSum, ← Finset.sum_filter]

open Classical in
/-- The real-valued mass of the transcript atom of a set of halting paths. -/
theorem haltLaw_atomSet_toReal (J : E → ℝ) (β : ℝ)
    (S : Set (HaltPath lft rgt N root dflt)) :
    (haltLaw (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β
        (atomSet S)).toReal
      = ∑ p ∈ (Finset.univ : Finset (HaltPath lft rgt N root dflt)).filter (fun p => p ∈ S),
          (haltWeight (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β p
            : ℝ) := by
  classical
  rw [haltLaw_atomSet, ENNReal.coe_toReal, NNReal.coe_sum]

open Classical in
/-- The mass of the transcript event that the hired discovered set has at least `k` vertices is
the real sum of the halted weights of the halting paths whose discovered set has `k` vertices. -/
theorem haltLaw_tail_toReal [Fintype V] {J : E → ℝ} {β : ℝ} {k : ℕ}
    (hJ : ∀ e, 0 < J e) (hβ : 0 < β) (hN : 1 ≤ N) (hkN : k ≤ N) :
    (haltLaw (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β
        (atomSet {p : HaltPath lft rgt N root dflt |
          k ≤ haltVolume lft rgt N root dflt p.1})).toReal
      = evProb J β {ω : E → Bool | k ≤ (clusterF lft rgt ω root).card} := by
  classical
  rw [haltLaw_atomSet_toReal, Finset.sum_filter]
  have hreal : (∑ p : HaltPath lft rgt N root dflt,
      if p ∈ {p : HaltPath lft rgt N root dflt |
          k ≤ haltVolume lft rgt N root dflt p.1} then
        (haltWeight (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β p : ℝ)
      else 0)
      = evProb J β {ω : E → Bool | k ≤ (clusterF lft rgt ω root).card} := by
    rw [← evProb_eq_sum_halted_tail (lft := lft) (rgt := rgt) (N := N) (k := k) (root := root)
      (dflt := dflt) hN hkN J β]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Set.mem_ofPred_eq]
    by_cases hp : k ≤ haltVolume lft rgt N root dflt p.1
    · rw [ite_eq_left hp, ite_eq_left hp]
      exact coe_haltWeight hJ hβ p
    · rw [ite_eq_right hp, ite_eq_right hp]
  refine (Finset.sum_congr rfl fun p (_ : p ∈ Finset.univ) => ?_).trans hreal
  simp only [Set.mem_ofPred_eq]
  by_cases hp : k ≤ haltVolume lft rgt N root dflt p.1 <;> simp [hp]

/-- **The tail of the honest law is the model's root-cluster tail** in `ℝ≥0∞`: for `k ≤ N` the
mass of the transcript event "the halted discovered set has at least `k` vertices" is exactly
`P_β{|K_root| ≥ k}`, by the accepted `evProb_eq_sum_halted_tail`. -/
theorem haltLaw_tail [Fintype V] {J : E → ℝ} {β : ℝ} {k : ℕ}
    (hJ : ∀ e, 0 < J e) (hβ : 0 < β) (hN : 1 ≤ N) (hkN : k ≤ N) :
    haltLaw (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β
        (atomSet {p : HaltPath lft rgt N root dflt |
          k ≤ haltVolume lft rgt N root dflt p.1})
      = ENNReal.ofReal (evProb J β {ω : E → Bool | k ≤ (clusterF lft rgt ω root).card}) := by
  classical
  have hne : haltLaw (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β
      (atomSet {p : HaltPath lft rgt N root dflt |
        k ≤ haltVolume lft rgt N root dflt p.1}) ≠ ⊤ := by
    rw [haltLaw_atomSet]
    exact ENNReal.coe_ne_top
  rw [← ENNReal.ofReal_toReal hne, haltLaw_tail_toReal hJ hβ hN hkN]

/-! ## The exact finite divergence -/

theorem isFiniteMeasure_diracSum (c : HaltPath lft rgt N root dflt → NNReal) :
    IsFiniteMeasure (KLFin.diracSum c) := by
  classical
  constructor
  rw [KLFin.diracSum_univ_eq_sum]
  exact KLFin.sum_coe_lt_top c

/-- The divergence of the finite halted law is exactly the accepted `klHalt`. -/
theorem klDiv_haltFinite {J : E → ℝ} {β₁ β₂ : ℝ} (hJ : ∀ e, 0 < J e) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) :
    InformationTheory.klDiv
        (KLFin.diracSum (haltWeight (lft := lft) (rgt := rgt) (N := N) (root := root)
          (dflt := dflt) J β₁))
        (KLFin.diracSum (haltWeight (lft := lft) (rgt := rgt) (N := N) (root := root)
          (dflt := dflt) J β₂))
      = ENNReal.ofReal (klHalt lft rgt N root dflt J β₁ β₂) := by
  classical
  rw [KLFin.klDiv_diracSum_of_sum_eq _ _ (fun p => haltWeight_pos hJ hβ₂ p)
    (haltWeight_sum hJ hβ₁) (haltWeight_sum hJ hβ₂), ← klHalt_eq_haltMass]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by
    rw [coe_haltWeight hJ hβ₁ p, coe_haltWeight hJ hβ₂ p]

/-- **The full-depth divergence of the honest transcript law is bounded by the accepted halted
transcript divergence.** -/
theorem klDiv_haltLaw_le {J : E → ℝ} {β₁ β₂ : ℝ} (hJ : ∀ e, 0 < J e) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) :
    InformationTheory.klDiv
        (haltLaw (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β₁)
        (haltLaw (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β₂)
      ≤ ENNReal.ofReal (klHalt lft rgt N root dflt J β₁ β₂) := by
  have h1 := isFiniteMeasure_diracSum (lft := lft) (rgt := rgt) (N := N) (root := root)
    (dflt := dflt) (haltWeight (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt)
      J β₁)
  have h2 := isFiniteMeasure_diracSum (lft := lft) (rgt := rgt) (N := N) (root := root)
    (dflt := dflt) (haltWeight (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt)
      J β₂)
  rw [haltLaw_eq_map J β₁, haltLaw_eq_map J β₂]
  exact (InformationTheory.klDiv_map_le _ _ measurable_paddedSeq).trans_eq
    (klDiv_haltFinite hJ hβ₁ hβ₂)

/-! ## Finite-dimensional marginals -/

/-- The depth-`n` restriction of a transcript. -/
def pathPrefix (n : ℕ) (ω : ℕ → Option Bool) : Fin n → Option Bool := fun i => ω i.val

theorem measurable_pathPrefix (n : ℕ) : Measurable (pathPrefix n) := by
  refine measurable_pi_iff.mpr fun i => ?_
  exact measurable_pi_apply i.val

/-- **The depth-`n` marginal of the honest law is the pushforward of the finite halted law.** -/
theorem haltLaw_marginal (J : E → ℝ) (β : ℝ) (n : ℕ) :
    (haltLaw (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β).map
        (pathPrefix n)
      = (KLFin.diracSum (haltWeight (lft := lft) (rgt := rgt) (N := N) (root := root)
          (dflt := dflt) J β)).map
        (fun p => pathPrefix n (paddedSeq (lft := lft) (rgt := rgt) (N := N) (root := root)
          (dflt := dflt) p)) := by
  rw [haltLaw_eq_map, Measure.map_map (measurable_pathPrefix n) measurable_paddedSeq]
  rfl

/-- The depth-`n` marginals of the two honest laws are absolutely continuous. -/
theorem haltLaw_marginal_ac {J : E → ℝ} {β₁ β₂ : ℝ} (hJ : ∀ e, 0 < J e)
    (hβ₂ : 0 < β₂) (n : ℕ) :
    ((haltLaw (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β₁).map
        (pathPrefix n)) ≪
      ((haltLaw (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β₂).map
        (pathPrefix n)) := by
  rw [haltLaw_marginal, haltLaw_marginal]
  exact KLFin.diracSum_map_absolutelyContinuous
    (a := haltWeight (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β₁)
    (b := haltWeight (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β₂)
    (fun p => haltWeight_pos hJ hβ₂ p) ((measurable_pathPrefix n).comp measurable_paddedSeq)

/-- **The depth-`n` marginal divergence is bounded by the accepted halted divergence.** -/
theorem klDiv_marginal_le {J : E → ℝ} {β₁ β₂ : ℝ} (hJ : ∀ e, 0 < J e) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (n : ℕ) :
    InformationTheory.klDiv
        ((haltLaw (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β₁).map
          (pathPrefix n))
        ((haltLaw (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β₂).map
          (pathPrefix n))
      ≤ ENNReal.ofReal (klHalt lft rgt N root dflt J β₁ β₂) := by
  have h1 := isFiniteMeasure_diracSum (lft := lft) (rgt := rgt) (N := N) (root := root)
    (dflt := dflt) (haltWeight (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt)
      J β₁)
  have h2 := isFiniteMeasure_diracSum (lft := lft) (rgt := rgt) (N := N) (root := root)
    (dflt := dflt) (haltWeight (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt)
      J β₂)
  rw [haltLaw_marginal, haltLaw_marginal]
  exact (InformationTheory.klDiv_map_le _ _
    ((measurable_pathPrefix n).comp measurable_paddedSeq)).trans_eq (klDiv_haltFinite hJ hβ₁ hβ₂)

/-- **The full-depth bound from finite-dimensional data.**  If `κ` bounds the accepted halted
divergence, then the honest transcript law's full-depth divergence is at most `κ`: the finite
marginals carry absolutely continuous laws whose divergences are uniformly bounded, and
`KLDepth.klDiv_le_of_marginal_budget` passes to the full depth without any limit interchange. -/
theorem klDiv_haltLaw_le_of_marginal_budget {J : E → ℝ} {β₁ β₂ : ℝ} (hJ : ∀ e, 0 < J e)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) {κ : ℝ} (hκ : klHalt lft rgt N root dflt J β₁ β₂ ≤ κ) :
    InformationTheory.klDiv
        (haltLaw (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β₁)
        (haltLaw (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β₂)
      ≤ ENNReal.ofReal κ := by
  have h1 := isFiniteMeasure_haltLaw (lft := lft) (rgt := rgt) (N := N) (root := root)
    (dflt := dflt) hJ hβ₁
  have h2 := isFiniteMeasure_haltLaw (lft := lft) (rgt := rgt) (N := N) (root := root)
    (dflt := dflt) hJ hβ₂
  refine LRP.KLDepth.klDiv_le_of_marginal_budget _ _ ENNReal.ofReal_ne_top
    (fun n => haltLaw_marginal_ac hJ hβ₂ n) (fun n => ?_)
  exact (klDiv_marginal_le hJ hβ₁ hβ₂ n).trans (ENNReal.ofReal_le_ofReal hκ)

/-! ## The exact boundary: the halting restriction is what normalises the padded law -/

/-- **Dropping the halting restriction destroys normalisation.**  Summing the path weights over
*all* answer prefixes of every depth `i ≤ #E` gives `#E + 1`, not `1`; the lawful halting paths
are exactly the terminal selection whose total mass is one (`sum_haltMass_one`).  So the padding
map cannot be applied to non-terminal prefixes: on a box with at least one edge (`#E + 1 ≠ 1`)
the unrestricted padded family is not a probability law. -/
theorem unrestricted_padded_mass (J : E → ℝ) (β : ℝ) :
    (∑ p : Σ i : Fin (Fintype.card E + 1), Fin i.val → Bool,
        prefMass J β (gp lft rgt N root dflt) p.1 p.2) = ((Fintype.card E + 1 : ℕ) : ℝ) := by
  rw [Fintype.sum_sigma]
  have hinner : ∀ i : Fin (Fintype.card E + 1),
      (∑ y : Fin i.val → Bool, prefMass J β (gp lft rgt N root dflt) i.val y) = 1 := by
    intro i
    exact prefMass_sum J β (gp lft rgt N root dflt) i.val
  rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hinner i]
  simp

end Reveal
end LRP

namespace LRP
namespace Reveal

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
  {lft rgt : E → V} {N : ℕ} {root : V} {dflt : E}

/-! ## Finite support of the honest law -/

/-- The support of the honest law is the finite set of padded transcripts: no countable atomic
support is invented. -/
theorem finite_range_paddedSeq :
    (Set.range (paddedSeq (lft := lft) (rgt := rgt) (N := N) (root := root)
      (dflt := dflt))).Finite :=
  Set.finite_range _

/-- The honest law is carried by the finite set of padded transcripts. -/
theorem haltLaw_range {J : E → ℝ} {β : ℝ} (hJ : ∀ e, 0 < J e) (hβ : 0 < β) :
    haltLaw (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β
      (Set.range (paddedSeq (lft := lft) (rgt := rgt) (N := N) (root := root)
        (dflt := dflt))) = 1 := by
  classical
  have huniv : atomSet (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt)
      (Set.univ : Set (HaltPath lft rgt N root dflt))
      = Set.range (paddedSeq (lft := lft) (rgt := rgt) (N := N) (root := root)
        (dflt := dflt)) := by
    ext ω
    constructor
    · rintro ⟨p, -, rfl⟩
      exact ⟨p, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p, trivial, rfl⟩
  rw [← huniv, haltLaw_atomSet]
  have hkey : ((∑ p : HaltPath lft rgt N root dflt,
      haltWeight (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β p
      : NNReal) : ℝ≥0∞) = 1 := by
    rw [haltWeight_sum hJ hβ, ENNReal.coe_one]
  simpa using hkey

/-! ## Sharp self-comparison: the bound is attained at equal intensities -/

/-- At equal intensities the halted divergence vanishes. -/
theorem klHalt_self {J : E → ℝ} {β : ℝ} (hJ : ∀ e, 0 < J e) (hβ : 0 < β) :
    klHalt lft rgt N root dflt J β β = 0 := by
  classical
  rw [← klHalt_eq_haltMass]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [div_self (haltMass_pos hJ hβ p).ne', Real.log_one, mul_zero]

/-- **Sharp non-vacuity.**  For a finite weighted box with positive weights and positive
intensity the honest transcript law is a probability law and the depth-`N` bound is attained
with equality at `β₁ = β₂`: both sides are `0`.  The constants and the `ofReal` conversion are
therefore not vacuous. -/
theorem klDiv_haltLaw_self_le {J : E → ℝ} {β : ℝ} (hJ : ∀ e, 0 < J e) (hβ : 0 < β) :
    InformationTheory.klDiv
        (haltLaw (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β)
        (haltLaw (lft := lft) (rgt := rgt) (N := N) (root := root) (dflt := dflt) J β)
      ≤ ENNReal.ofReal (klHalt lft rgt N root dflt J β β) := by
  have h1 := isFiniteMeasure_haltLaw (lft := lft) (rgt := rgt) (N := N) (root := root)
    (dflt := dflt) hJ hβ
  rw [klHalt_self hJ hβ, ENNReal.ofReal_zero]
  exact le_of_eq (InformationTheory.klDiv_self _)

end Reveal
end LRP


/-! ### Axiom audit -/

namespace LRP
namespace Reveal

set_option linter.hashCommand false in
#print axioms LRP.Reveal.paddedSeq_injective

set_option linter.hashCommand false in
#print axioms LRP.Reveal.measurable_paddedSeq

set_option linter.hashCommand false in
#print axioms LRP.Reveal.haltLaw_eq_map

set_option linter.hashCommand false in
#print axioms LRP.Reveal.haltLaw_univ

set_option linter.hashCommand false in
#print axioms LRP.Reveal.haltLaw_atomSet

set_option linter.hashCommand false in
#print axioms LRP.Reveal.haltLaw_tail

set_option linter.hashCommand false in
#print axioms LRP.Reveal.klDiv_haltFinite

set_option linter.hashCommand false in
#print axioms LRP.Reveal.klDiv_haltLaw_le

set_option linter.hashCommand false in
#print axioms LRP.Reveal.haltLaw_marginal

set_option linter.hashCommand false in
#print axioms LRP.Reveal.haltLaw_marginal_ac

set_option linter.hashCommand false in
#print axioms LRP.Reveal.klDiv_marginal_le

set_option linter.hashCommand false in
#print axioms LRP.Reveal.klDiv_haltLaw_le_of_marginal_budget

set_option linter.hashCommand false in
#print axioms LRP.Reveal.unrestricted_padded_mass

set_option linter.hashCommand false in
#print axioms LRP.Reveal.haltLaw_range

set_option linter.hashCommand false in
#print axioms LRP.Reveal.klHalt_self

end Reveal
end LRP


/-! ### Axiom audit for the finite divergence -/

namespace LRP
namespace KLFin

set_option linter.hashCommand false in
#print axioms LRP.KLFin.klDiv_diracSum

set_option linter.hashCommand false in
#print axioms LRP.KLFin.klDiv_diracSum_of_sum_eq

set_option linter.hashCommand false in
#print axioms LRP.KLFin.diracSum_map_absolutelyContinuous

end KLFin
end LRP

namespace LRP
namespace Reveal

/-! ## A concrete model: the one-edge box -/

/-- The one-edge box used for non-vacuity: vertices `Bool`, the single edge `()` joining `false`
to `true`, unit weight, budget `N = 2`, root `false`. -/
abbrev exBoxLft : Unit → Bool := fun _ => false

/-- The right endpoint of the one-edge box. -/
abbrev exBoxRgt : Unit → Bool := fun _ => true

/-- The honest transcript law of the one-edge box is a probability law, for every positive
intensity. -/
theorem nonvacuous_oneEdge_univ {β : ℝ} (hβ : 0 < β) :
    haltLaw (lft := exBoxLft) (rgt := exBoxRgt) (N := 2) (root := false) (dflt := ())
      (fun _ => 1) β Set.univ = 1 :=
  haltLaw_univ (fun _ => by norm_num) hβ

/-- **Non-vacuity of the full-depth bound.**  On the one-edge box with unit weight and every
`0 < β₁ ≤ β₂` the hypotheses of `klDiv_haltLaw_le` are met, so the honest transcript law on
`{0,1,∅}^ℕ` obeys the accepted halted-transcript bound.  (The bound is additionally *attained*
at `β₁ = β₂` by `klDiv_haltLaw_self_le`.) -/
theorem nonvacuous_oneEdge {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) :
    InformationTheory.klDiv
        (haltLaw (lft := exBoxLft) (rgt := exBoxRgt) (N := 2) (root := false) (dflt := ())
          (fun _ => 1) β₁)
        (haltLaw (lft := exBoxLft) (rgt := exBoxRgt) (N := 2) (root := false) (dflt := ())
          (fun _ => 1) β₂)
      ≤ ENNReal.ofReal (klHalt (lft := exBoxLft) (rgt := exBoxRgt) (n := 2) (root := false)
          (dflt := ()) (fun _ => 1) β₁ β₂) :=
  klDiv_haltLaw_le (lft := exBoxLft) (rgt := exBoxRgt) (N := 2) (root := false) (dflt := ())
    (J := fun _ => 1) (fun _ => by norm_num) hβ₁ (lt_of_lt_of_le hβ₁ hβ)

/-- **Non-vacuity of the marginal form.**  The finite-marginal form of the bound also holds on
the one-edge box with `κ` any real dominating `klHalt`. -/
theorem nonvacuous_oneEdge_marginal {β₁ β₂ κ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    (hκ : klHalt (lft := exBoxLft) (rgt := exBoxRgt) (n := 2) (root := false) (dflt := ())
      (fun _ => 1) β₁ β₂ ≤ κ) :
    InformationTheory.klDiv
        (haltLaw (lft := exBoxLft) (rgt := exBoxRgt) (N := 2) (root := false) (dflt := ())
          (fun _ => 1) β₁)
        (haltLaw (lft := exBoxLft) (rgt := exBoxRgt) (N := 2) (root := false) (dflt := ())
          (fun _ => 1) β₂)
      ≤ ENNReal.ofReal κ :=
  klDiv_haltLaw_le_of_marginal_budget (lft := exBoxLft) (rgt := exBoxRgt) (N := 2)
    (root := false) (dflt := ()) (J := fun _ => 1) (fun _ => by norm_num) hβ₁
    (lt_of_lt_of_le hβ₁ hβ) hκ

/-- The exact boundary on the one-edge box: the unrestricted prefix family has total mass `2`. -/
theorem unrestricted_padded_mass_oneEdge (J : Unit → ℝ) (β : ℝ) :
    (∑ p : Σ i : Fin (Fintype.card Unit + 1), Fin i.val → Bool,
        prefMass J β (gp exBoxLft exBoxRgt 2 false ()) p.1 p.2) = 2 := by
  rw [unrestricted_padded_mass]
  norm_num

end Reveal
end LRP

namespace LRP
namespace Reveal

set_option linter.hashCommand false in
#print axioms LRP.Reveal.nonvacuous_oneEdge

set_option linter.hashCommand false in
#print axioms LRP.Reveal.nonvacuous_oneEdge_marginal

set_option linter.hashCommand false in
#print axioms LRP.Reveal.nonvacuous_oneEdge_univ

set_option linter.hashCommand false in
#print axioms LRP.Reveal.unrestricted_padded_mass_oneEdge

end Reveal
end LRP
