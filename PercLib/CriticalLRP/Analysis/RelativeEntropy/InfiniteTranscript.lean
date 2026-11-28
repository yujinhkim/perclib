/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.
Integrated from the accepted Ultramath candidate `smx0r4i5b/m3`, based on production revision
`ff6f98be2d0a6737fe0fbde11c5969395c394044`; candidate proof bodies are preserved
unchanged after production-qualified imports.

Candidate for direction (C) of Ultramath run `smx0r4i5b`, member `m3`.
-/
module

public import Mathlib
public import PercLib.CriticalLRP.Analysis.RelativeEntropy.Density

/-!
# An honest infinite-edge full transcript law on `ℕ → Option Bool`, and the cross-box boundary

Source: T. Hutchcroft, *On the derivation of mean-field percolation critical exponents from the
triangle condition* (arXiv:2106.06400), Section 3, Theorem 3.1 and displays (3.5)--(3.7): the
stopped transcript of a Borel decision tree, its relative entropy under `P_{β₁}` against
`P_{β₂}`, and the passage from finite prefixes to Borel events.

The accepted finite-edge law `LRP.Reveal.haltLaw` lives on `{0,1,∅}^ℕ` but is built from a
fixed finite edge type: its halting index is at most `#E`, and
`LRP.Reveal.unrestricted_padded_mass` records that dropping the halting restriction gives total
mass `#E + 1`.  It is not a projective limit as `#E` changes.  This file supplies the missing
infinite-edge object and pins down its exact boundary.

## What is proved here (complete proofs, Mathlib + `LRP.KLDepth` only)

Let `Ω` be a measurable space with a probability `μ` (the ambient law on configurations), let
`X : E → Ω → Bool` be the measurable edge-reading maps, let `e : ℕ → E` be a fixed edge order, and
let `h : Ω → ℕ∞` be the *halting index*, with `⊤` for a nonhalting exploration.  Nothing assumes
`Fintype E`, `Countable E`, finite support or almost-sure halting.

* `transcript X e h ω : ℕ → Option Bool` is the full transcript `{0,1,∅}^ℕ` of the exploration:
  the answer to query `k` while `k < h ω`, and `∅` from the halting index on.
* `measurable_transcript`: the transcript map is measurable.
* `transcript_capped_mass`: the exact cap identity
  `(μ.map (transcript X e h)) {t | CappedFrom m t} = μ {ω | h ω ≤ m}`.
* `transcript_answer_mass`: the exact answer identity
  `(μ.map (transcript X e h)) {t | t k ≠ none} = μ {ω | k < h ω}`.
* `tsum_haltAtoms`, `halt_mass_split`, `transcript_evNone_mass`: the nonhalting mass is carried
  explicitly, `∑' n, μ {h = n} = μ {h < ⊤}` and `μ {h < ⊤} + μ {h = ⊤} = μ univ`, so the honest
  law gives the nonhalting branch exactly the mass `μ {h = ⊤}`.  No invented atomic support, no
  `#E + 1`.
* `map_proj_transcript`: the depth-`n` marginal of the honest law is the pushforward of the
  `n`-step exploration; `klDiv_proj_le`: data processing at every depth.
* `klDiv_eq_of_capped`: if both laws are supported on one cap event, the full-depth divergence
  *equals* the depth-`m` divergence -- no limit interchange.
* `klDiv_transcript_le_of_prefix_budget`: a uniform depth-`n` budget plus marginal absolute
  continuity gives the full-depth bound for the honest law at infinite `E`, by the accepted
  `LRP.KLDepth.klDiv_le_of_marginal_budget`.
* `cappedCoord_of_marginal_eq`, `no_capped_match_of_answer_mass`, `halt_stop_of_match`: the
  cross-box boundary.  A law whose transcript is capped at `M` has the same depth-`n` marginal as
  the honest law only if the ambient exploration gives no answer at any depth `k` with
  `M ≤ k < n`; matching at such a depth *forces* `μ {ω | M < h ω} = 0`.  The exact missing
  coherence premise is therefore a bound on the ambient halting index, not finite support and not
  an invented atom.
* `cappedFrom_of_forall_marginal_eq`: the sharp conversion -- one fixed cap-`M` law matching the
  depth-`n` marginals beyond every coordinate `k ≥ M` forces the law itself to be a cap-`M` law.
  Together with the obstruction this is a dichotomy, not a one-sided bound.
* `capped_marginal_agreement_sharp`: the sharpness counterexample.  Agreeing with cap-`n` laws at
  depth `n` (cap *above* the compared depth) is compatible with never halting, so the inequalities
  `M ≤ k < n` in the boundary theorem are not removable.
* `transcript_capped_one_iff`: the positive side -- the honest law is a cap-`M` law exactly when
  `μ {ω | h ω ≤ M} = 1`, so the cross-box transport is exact precisely in the a.s.-halting case.
* `transcript_mass_split`, `transcript_univ`: the honest law has total mass `1` with the
  nonhalting atom `μ {h = ⊤}` carried explicitly; no `#E + 1`, no invented atomic support.
* `instMeasure`, `instHalt`, `instHalt_le_one_iff`, `instHalt_le_two_iff`: a genuine
  infinite-edge instance (`E = ℕ`, `Ω = ℕ → Bool`, two atoms) with an adaptive halting index (the
  halting event at time `n` is decided by the first `n` revealed bits), positive nonhalting mass
  `1/2`, exact cap masses, and `instLaw_incompatible`.

## What is *not* proved here

Nothing is claimed about the canonical long-range percolation exploration of the paper.  The
premises `hac` (depth-`n` marginal absolute continuity) and `hbudget` (uniform depth-`n`
divergence budget) of `klDiv_transcript_le_of_prefix_budget` are the source's
revealment-weighted per-edge content ((3.5)--(3.7)) and are left visible.  No `n^{-1/2}` tail or
susceptibility bound is inferred.
-/

set_option autoImplicit false

open MeasureTheory Set

open scoped ENNReal

@[expose] public section

/-- The transcript alphabet `{0,1,∅}` carries the discrete measurable structure, the same choice
as `LRP.Reveal.instMeasurableSpaceOptionBool`. -/
instance instMeasurableSpaceOptionBool : MeasurableSpace (Option Bool) := ⊤

instance instMeasurableSingletonClassOptionBool : MeasurableSingletonClass (Option Bool) :=
  ⟨fun _ => trivial⟩

namespace InfiniteEdgeTranscript

/-- Two halves make one, in `ℝ≥0∞`. -/
theorem half_add_half : ((1 : ℝ≥0∞) / 2 + 1 / 2) = 1 := by
  have h : ((1 : ℝ≥0∞) / 2 + 1 / 2) = (1 + 1) / 2 := ENNReal.div_add_div_same ..
  rw [h, show ((1 : ℝ≥0∞) + 1) = 2 from by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]

/-- The same normal form, with `2⁻¹` in place of `1 / 2`. -/
theorem inv_two_add_inv_two : ((2 : ℝ≥0∞)⁻¹ + 2⁻¹) = 1 := by
  simpa using half_add_half

/-! ## The transcript space `ℕ → Option Bool` -/

/-- The first `n` answers of a transcript. -/
def proj (n : ℕ) (t : ℕ → Option Bool) : Fin n → Option Bool := fun i => t i

/-- `CappedFrom m t`: the transcript gives no answer from index `m` on. -/
def CappedFrom (m : ℕ) (t : ℕ → Option Bool) : Prop := ∀ k, m ≤ k → t k = none

theorem CappedFrom.mono {m m' : ℕ} {t : ℕ → Option Bool} (h : m ≤ m')
    (ht : CappedFrom m t) : CappedFrom m' t := fun k hk => ht k (le_trans h hk)

/-- `EvNone t`: a transcript with only finitely many answers. -/
def EvNone (t : ℕ → Option Bool) : Prop := ∃ m, CappedFrom m t

/-- Re-pad a finite prefix by `∅`. -/
def pad (m : ℕ) (u : Fin m → Option Bool) : ℕ → Option Bool :=
  fun k => if hk : k < m then u ⟨k, hk⟩ else none

theorem pad_of_lt {m : ℕ} {u : Fin m → Option Bool} {k : ℕ} (hk : k < m) :
    pad m u k = u ⟨k, hk⟩ := by
  rw [pad]
  exact dite_eq_left hk

theorem pad_of_not_lt {m : ℕ} {u : Fin m → Option Bool} {k : ℕ} (hk : ¬ k < m) :
    pad m u k = none := by
  rw [pad]
  exact dite_eq_right hk

theorem pad_proj_of_capped {m : ℕ} {t : ℕ → Option Bool} (h : CappedFrom m t) :
    pad m (proj m t) = t := by
  funext k
  by_cases hk : k < m
  · exact pad_of_lt hk
  · rw [pad_of_not_lt hk]
    exact (h k (Nat.le_of_not_lt hk)).symm

theorem proj_pad (m : ℕ) (u : Fin m → Option Bool) : proj m (pad m u) = u := by
  funext i
  exact pad_of_lt i.isLt

theorem measurable_proj (n : ℕ) : Measurable (proj n) :=
  Measurable.of_eval (α := ℕ → Option Bool) (X := fun _ : Fin n => Option Bool) (f := proj n)
    fun i => measurable_pi_apply (X := fun _ : ℕ => Option Bool) i

theorem measurableSet_cappedFrom (m : ℕ) :
    MeasurableSet {t : ℕ → Option Bool | CappedFrom m t} := by
  have h : {t : ℕ → Option Bool | CappedFrom m t}
      = ⋂ k : ℕ, {t : ℕ → Option Bool | m ≤ k → t k = none} := by
    ext t
    simp [CappedFrom]
  rw [h]
  refine MeasurableSet.iInter fun k => ?_
  by_cases hk : m ≤ k
  · have h1 : MeasurableSet {t : ℕ → Option Bool | t k = none} :=
      (measurable_pi_apply (X := fun _ : ℕ => Option Bool) k) (measurableSet_singleton none)
    simpa [hk] using h1
  · simp [hk]

theorem measurableSet_evNone : MeasurableSet {t : ℕ → Option Bool | EvNone t} := by
  have h : {t : ℕ → Option Bool | EvNone t}
      = ⋃ m : ℕ, {t : ℕ → Option Bool | CappedFrom m t} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨m, hm⟩ => ⟨m, hm⟩, fun ⟨m, hm⟩ => ⟨m, hm⟩⟩
  rw [h]
  exact MeasurableSet.iUnion fun m => measurableSet_cappedFrom m

theorem measurable_pad (m : ℕ) : Measurable (pad m) := by
  refine Measurable.of_eval (α := Fin m → Option Bool) (X := fun _ : ℕ => Option Bool)
    (f := pad m) fun k => ?_
  by_cases hk : k < m
  · have hfun : (fun u : Fin m → Option Bool => pad m u k) = fun u => u ⟨k, hk⟩ := by
      funext u
      simp [pad, hk]
    rw [hfun]
    exact measurable_pi_apply (X := fun _ : Fin m => Option Bool) ⟨k, hk⟩
  · have hfun : (fun u : Fin m → Option Bool => pad m u k) = fun _ => none := by
      funext u
      simp [pad, hk]
    rw [hfun]
    exact measurable_const

/-! ## The honest transcript -/

section Transcript

variable {Ω : Type*} {E : Type*}

/-- The full transcript of the exploration: the answer to the `k`-th query while `k` is below the
halting index `h ω`, and `∅` afterwards. -/
noncomputable def transcript (X : E → Ω → Bool) (e : ℕ → E) (h : Ω → ℕ∞) (ω : Ω) :
    ℕ → Option Bool :=
  fun k => if (k : ℕ∞) < h ω then some (X (e k) ω) else none

theorem transcript_eq_some_iff {X : E → Ω → Bool} {e : ℕ → E} {h : Ω → ℕ∞} {ω : Ω}
    {k : ℕ} {b : Bool} :
    transcript X e h ω k = some b ↔ (k : ℕ∞) < h ω ∧ X (e k) ω = b := by
  unfold transcript
  split_ifs with hk
  · simp [hk]
  · simp [hk]

theorem transcript_eq_none_iff {X : E → Ω → Bool} {e : ℕ → E} {h : Ω → ℕ∞} {ω : Ω}
    {k : ℕ} : transcript X e h ω k = none ↔ ¬ (k : ℕ∞) < h ω := by
  unfold transcript
  split_ifs with hk
  · simp [hk]
  · simp [hk]

theorem cappedFrom_transcript_iff {X : E → Ω → Bool} {e : ℕ → E} {h : Ω → ℕ∞} {ω : Ω}
    {m : ℕ} : CappedFrom m (transcript X e h ω) ↔ h ω ≤ (m : ℕ∞) := by
  constructor
  · intro hc
    by_contra hle
    have hlt : (m : ℕ∞) < h ω := lt_of_not_ge hle
    have hne : h ω ≠ ⊤ := by
      intro htop
      have h1 := hc m le_rfl
      rw [transcript_eq_none_iff, htop] at h1
      exact h1 (ENat.natCast_lt_top m)
    set j := ENat.toNat (h ω) with hjdef
    have hjeq : (j : ℕ∞) = h ω := ENat.natCast_toNat_eq_self.2 hne
    have hmj : m < j := by
      have h2 : (m : ℕ∞) < (j : ℕ∞) := by rw [hjeq]; exact hlt
      exact ENat.natCast_lt_natCast.1 h2
    have hk : m ≤ j - 1 := by omega
    have hcontr := hc (j - 1) hk
    rw [transcript_eq_none_iff] at hcontr
    refine hcontr ?_
    rw [← hjeq]
    exact ENat.natCast_lt_natCast.2 (by omega)
  · intro hle k hk
    rw [transcript_eq_none_iff]
    intro hlt
    have h1 : h ω ≤ (k : ℕ∞) := le_trans hle (ENat.natCast_le_natCast.2 hk)
    exact absurd (lt_of_lt_of_le hlt h1) (lt_irrefl _)

theorem evNone_transcript_iff {X : E → Ω → Bool} {e : ℕ → E} {h : Ω → ℕ∞} {ω : Ω} :
    EvNone (transcript X e h ω) ↔ h ω < ⊤ := by
  constructor
  · rintro ⟨m, hm⟩
    rw [cappedFrom_transcript_iff] at hm
    exact lt_of_le_of_lt hm (ENat.natCast_lt_top m)
  · intro hlt
    refine ⟨ENat.toNat (h ω), ?_⟩
    rw [cappedFrom_transcript_iff, ENat.natCast_toNat_eq_self.2 (ne_of_lt hlt)]

end Transcript

/-! ## Measurability and the exact masses of the honest law -/

section Measurable

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*}

theorem measurable_transcript {X : E → Ω → Bool} {e : ℕ → E} {h : Ω → ℕ∞}
    (hX : ∀ k, Measurable (X (e k))) (hh : Measurable h) :
    Measurable (transcript X e h) := by
  refine Measurable.of_eval (α := Ω) (X := fun _ : ℕ => Option Bool)
    (f := transcript X e h) fun k => ?_
  have hs : MeasurableSet {ω : Ω | (k : ℕ∞) < h ω} :=
    hh (show MeasurableSet {y : ℕ∞ | (k : ℕ∞) < y} from trivial)
  have hsome : Measurable (some : Bool → Option Bool) := fun _ _ => trivial
  exact Measurable.ite hs (hsome.comp (hX k)) measurable_const

theorem transcript_capped_mass (μ : Measure Ω) {X : E → Ω → Bool} {e : ℕ → E}
    {h : Ω → ℕ∞} (hX : ∀ k, Measurable (X (e k))) (hh : Measurable h) (m : ℕ) :
    (μ.map (transcript X e h)) {t : ℕ → Option Bool | CappedFrom m t}
      = μ {ω : Ω | h ω ≤ (m : ℕ∞)} := by
  have hset : (transcript X e h) ⁻¹' {t : ℕ → Option Bool | CappedFrom m t}
      = {ω : Ω | h ω ≤ (m : ℕ∞)} := by
    ext ω
    rw [Set.mem_preimage, Set.mem_ofPred_eq]
    exact cappedFrom_transcript_iff
  rw [Measure.map_apply (measurable_transcript hX hh) (measurableSet_cappedFrom m), hset]

theorem transcript_answer_mass (μ : Measure Ω) {X : E → Ω → Bool} {e : ℕ → E}
    {h : Ω → ℕ∞} (hX : ∀ k, Measurable (X (e k))) (hh : Measurable h) (k : ℕ) :
    (μ.map (transcript X e h)) {t : ℕ → Option Bool | t k ≠ none}
      = μ {ω : Ω | (k : ℕ∞) < h ω} := by
  have h1 : MeasurableSet {t : ℕ → Option Bool | t k = none} :=
    (measurable_pi_apply (X := fun _ : ℕ => Option Bool) k) (measurableSet_singleton none)
  have hmeas : MeasurableSet {t : ℕ → Option Bool | t k ≠ none} := by
    have hset : {t : ℕ → Option Bool | t k ≠ none}
        = {t : ℕ → Option Bool | t k = none}ᶜ := by
      ext t
      simp [ne_eq]
    rw [hset]
    exact h1.compl
  have hset : (transcript X e h) ⁻¹' {t : ℕ → Option Bool | t k ≠ none}
      = {ω : Ω | (k : ℕ∞) < h ω} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, ne_eq, transcript_eq_none_iff, not_not]
  rw [Measure.map_apply (measurable_transcript hX hh) hmeas, hset]

theorem tsum_haltAtoms (μ : Measure Ω) {h : Ω → ℕ∞} (hh : Measurable h) :
    ∑' n : ℕ, μ {ω : Ω | h ω = (n : ℕ∞)} = μ {ω : Ω | h ω < ⊤} := by
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ => {ω : Ω | h ω = (n : ℕ∞)}) := by
    intro n m hnm
    refine Set.disjoint_left.2 fun ω h1 h2 => ?_
    rw [Set.mem_ofPred_eq] at h1 h2
    exact hnm (ENat.natCast_inj.1 (h1.symm.trans h2))
  have hunion : (⋃ n : ℕ, {ω : Ω | h ω = (n : ℕ∞)}) = {ω : Ω | h ω < ⊤} := by
    ext ω
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      rw [Set.mem_ofPred_eq] at hn
      rw [Set.mem_ofPred_eq, hn]
      exact ENat.natCast_lt_top n
    · intro hlt
      refine ⟨ENat.toNat (h ω), ?_⟩
      rw [Set.mem_ofPred_eq]
      exact (ENat.natCast_toNat_eq_self.2 (ne_of_lt hlt)).symm
  have hmeas : ∀ n : ℕ, MeasurableSet {ω : Ω | h ω = (n : ℕ∞)} := fun n =>
    hh (show MeasurableSet {y : ℕ∞ | y = (n : ℕ∞)} from trivial)
  rw [← hunion]
  exact (measure_iUnion hdisj hmeas).symm

theorem halt_mass_split (μ : Measure Ω) {h : Ω → ℕ∞} (hh : Measurable h) :
    μ {ω : Ω | h ω < ⊤} + μ {ω : Ω | h ω = ⊤} = μ univ := by
  have hmeas : MeasurableSet {ω : Ω | h ω < ⊤} :=
    hh (show MeasurableSet {y : ℕ∞ | y < ⊤} from trivial)
  have hcompl : {ω : Ω | h ω = ⊤} = {ω : Ω | h ω < ⊤}ᶜ := by
    ext ω
    simp
  rw [hcompl, measure_add_measure_compl hmeas]

theorem transcript_evNone_mass (μ : Measure Ω) {X : E → Ω → Bool} {e : ℕ → E}
    {h : Ω → ℕ∞} (hX : ∀ k, Measurable (X (e k))) (hh : Measurable h) :
    (μ.map (transcript X e h)) {t : ℕ → Option Bool | EvNone t}
      = μ {ω : Ω | h ω < ⊤} := by
  have hset : (transcript X e h) ⁻¹' {t : ℕ → Option Bool | EvNone t}
      = {ω : Ω | h ω < ⊤} := by
    ext ω
    rw [Set.mem_preimage, Set.mem_ofPred_eq]
    exact evNone_transcript_iff
  rw [Measure.map_apply (measurable_transcript hX hh) measurableSet_evNone, hset]

/-- The honest law is a probability law: total mass `1`, not `#E + 1`. -/
theorem transcript_univ (mu : Measure Ω) [IsProbabilityMeasure mu] {X : E → Ω → Bool}
    {e : ℕ → E} {h : Ω → ℕ∞} : (mu.map (transcript X e h)) univ = 1 :=
  measure_univ

/-- **The nonhalting atom is explicit and the masses add up.**  The mass the honest law gives to the
eventually-`∅` transcripts plus the ambient nonhalting mass is exactly `1`.  No countable atomic
support is invented and no `#E + 1` total appears. -/
theorem transcript_mass_split (mu : Measure Ω) [IsProbabilityMeasure mu] {X : E → Ω → Bool}
    {e : ℕ → E} {h : Ω → ℕ∞} (hX : ∀ k, Measurable (X (e k))) (hh : Measurable h) :
    (mu.map (transcript X e h)) {t : ℕ → Option Bool | EvNone t} + mu {ω : Ω | h ω = ⊤}
      = 1 := by
  rw [transcript_evNone_mass mu hX hh, halt_mass_split mu hh, measure_univ]

theorem map_proj_transcript (μ : Measure Ω) {X : E → Ω → Bool} {e : ℕ → E} {h : Ω → ℕ∞}
    (hX : ∀ k, Measurable (X (e k))) (hh : Measurable h) (n : ℕ) :
    (μ.map (transcript X e h)).map (proj n)
      = μ.map fun ω => proj n (transcript X e h ω) :=
  Measure.map_map (measurable_proj n) (measurable_transcript hX hh)

end Measurable

/-! ## The cross-box coherence boundary -/

section Boundary

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*}

/-- **The positive side of the boundary.**  The honest law is itself a cap-`M` law exactly when the
ambient exploration halts by `M` almost surely.  Together with
`no_capped_match_of_answer_mass` this pins the cross-box question to the halting bound: transport
to full depth is exact in the a.s.-halting case and impossible otherwise. -/
theorem transcript_capped_one_iff (mu : Measure Ω) [IsProbabilityMeasure mu] {X : E → Ω → Bool}
    {e : ℕ → E} {h : Ω → ℕ∞} (hX : ∀ k, Measurable (X (e k))) (hh : Measurable h) {M : ℕ} :
    (mu.map (transcript X e h)) {t : ℕ → Option Bool | CappedFrom M t} = 1
      ↔ mu {ω : Ω | h ω ≤ (M : ℕ∞)} = 1 := by
  rw [transcript_capped_mass mu hX hh M]

/-- A law capped at `M` whose depth-`n` marginal agrees with `lam`'s, with `M ≤ k < n`, forces
`lam` to give no answer at coordinate `k`.  The hypothesis `k < n` is what makes coordinate `k`
visible in the depth-`n` marginal, and `M ≤ k` is what makes capping at `M` decisive there. -/
theorem cappedCoord_of_marginal_eq {lam kap : Measure (ℕ → Option Bool)}
    [IsProbabilityMeasure lam] [IsProbabilityMeasure kap] {M k n : ℕ} (hMk : M ≤ k) (hkn : k < n)
    (hcap : kap {t : ℕ → Option Bool | CappedFrom M t} = 1)
    (hmarg : lam.map (proj n) = kap.map (proj n)) :
    lam {t : ℕ → Option Bool | t k = none} = 1 := by
  have hmeas : MeasurableSet {u : Fin n → Option Bool | u ⟨k, hkn⟩ = none} :=
    (measurable_pi_apply (X := fun _ : Fin n => Option Bool) ⟨k, hkn⟩)
      (measurableSet_singleton none)
  have hpre : (proj n) ⁻¹' {u : Fin n → Option Bool | u ⟨k, hkn⟩ = none}
      = {t : ℕ → Option Bool | t k = none} := by
    ext t
    simp [proj]
  have h1 : lam {t : ℕ → Option Bool | t k = none}
      = kap {t : ℕ → Option Bool | t k = none} := by
    rw [← hpre, ← Measure.map_apply (measurable_proj n) hmeas, hmarg,
      Measure.map_apply (measurable_proj n) hmeas, hpre]
  rw [h1]
  refine le_antisymm ?_ ?_
  · calc kap {t : ℕ → Option Bool | t k = none} ≤ kap univ := measure_mono (le_top)
      _ = 1 := measure_univ
  · calc (1 : ℝ≥0∞) = kap {t : ℕ → Option Bool | CappedFrom M t} := hcap.symm
      _ ≤ kap {t : ℕ → Option Bool | t k = none} := measure_mono fun t ht => ht k hMk

/-- The honest infinite-edge transcript law cannot be represented at depth `n > k ≥ M` by any law
that halts by `M`, as soon as the ambient exploration still answers at coordinate `k` with positive
probability.  This is the exact cross-`E` obstruction: the finite-box halting law and the ambient
law cannot have compatible finite-prefix marginals unless the ambient halting index is bounded. -/
theorem no_capped_match_of_answer_mass (mu : Measure Ω) [IsProbabilityMeasure mu]
    {X : E → Ω → Bool} {e : ℕ → E} {h : Ω → ℕ∞} (hX : ∀ k, Measurable (X (e k)))
    (hh : Measurable h) {M k n : ℕ} (hMk : M ≤ k) (hkn : k < n)
    (hpos : mu {ω : Ω | (k : ℕ∞) < h ω} ≠ 0) :
    ∀ kap : Measure (ℕ → Option Bool), IsProbabilityMeasure kap →
      kap {t : ℕ → Option Bool | CappedFrom M t} = 1 →
      (mu.map (transcript X e h)).map (proj n) ≠ kap.map (proj n) := by
  intro kap hkap hcap hmarg
  have hnone := cappedCoord_of_marginal_eq (lam := mu.map (transcript X e h)) (kap := kap)
    hMk hkn hcap hmarg
  have hmeas : MeasurableSet {t : ℕ → Option Bool | t k = none} :=
    (measurable_pi_apply (X := fun _ : ℕ => Option Bool) k) (measurableSet_singleton none)
  have hzero : (mu.map (transcript X e h)) {t : ℕ → Option Bool | t k ≠ none} = 0 := by
    have hset : {t : ℕ → Option Bool | t k ≠ none}
        = {t : ℕ → Option Bool | t k = none}ᶜ := by
      ext t
      simp
    rw [hset, prob_compl_eq_one_sub hmeas, hnone, tsub_self]
  rw [transcript_answer_mass mu hX hh k] at hzero
  exact hpos hzero

/-- **The missing coherence premise.**  If some law that halts by `M` matches the honest law at a
depth `n > M`, then the ambient exploration has already stopped by `M` almost surely.  So the
coherence premise a cross-box family of finite halting laws would have to supply is exactly a bound
`mu {ω | M < h ω} = 0` on the ambient halting index. -/
theorem halt_stop_of_match (mu : Measure Ω) [IsProbabilityMeasure mu] {X : E → Ω → Bool}
    {e : ℕ → E} {h : Ω → ℕ∞} (hX : ∀ k, Measurable (X (e k))) (hh : Measurable h)
    {M n : ℕ} (hMn : M < n) (kap : Measure (ℕ → Option Bool)) [IsProbabilityMeasure kap]
    (hcap : kap {t : ℕ → Option Bool | CappedFrom M t} = 1)
    (hmarg : (mu.map (transcript X e h)).map (proj n) = kap.map (proj n)) :
    mu {ω : Ω | (M : ℕ∞) < h ω} = 0 := by
  by_contra hpos
  exact no_capped_match_of_answer_mass mu hX hh le_rfl hMn hpos kap inferInstance hcap hmarg

end Boundary

/-! ## Depth-`n` divergence of the honest law and the marginal budget -/

section KL

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*}

/-- Data processing at depth `n`: the depth-`n` divergence of the honest transcript laws is at most
the full-depth divergence. -/
theorem klDiv_proj_le {mu₁ mu₂ : Measure Ω} [IsProbabilityMeasure mu₁] [IsProbabilityMeasure mu₂]
    {X : E → Ω → Bool} {e : ℕ → E} {h : Ω → ℕ∞} (n : ℕ) :
    InformationTheory.klDiv ((mu₁.map (transcript X e h)).map (proj n))
      ((mu₂.map (transcript X e h)).map (proj n))
      ≤ InformationTheory.klDiv (mu₁.map (transcript X e h)) (mu₂.map (transcript X e h)) :=
  InformationTheory.klDiv_map_le _ _ (measurable_proj n)

/-- **The infinite-edge full-depth bound.**  A uniform bound on the depth-`n` divergences of the
honest transcript laws, together with depth-`n` absolute continuity, gives the full-depth bound at
an arbitrary edge type `E`, with no projective construction and no `Fintype E`.  The two premises
are exactly the source's revealment-weighted per-edge content ((3.5)--(3.7)); they are inputs here,
not consequences of this file. -/
theorem klDiv_transcript_le_of_prefix_budget {mu₁ mu₂ : Measure Ω} [IsProbabilityMeasure mu₁]
    [IsProbabilityMeasure mu₂] {X : E → Ω → Bool} {e : ℕ → E} {h : Ω → ℕ∞}
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hac : ∀ n, ((mu₁.map (transcript X e h)).map (proj n))
      ≪ ((mu₂.map (transcript X e h)).map (proj n)))
    (hbudget : ∀ n, InformationTheory.klDiv ((mu₁.map (transcript X e h)).map (proj n))
      ((mu₂.map (transcript X e h)).map (proj n)) ≤ C) :
    InformationTheory.klDiv (mu₁.map (transcript X e h)) (mu₂.map (transcript X e h)) ≤ C :=
  LRP.KLDepth.klDiv_le_of_marginal_budget _ _ hC hac hbudget

end KL

/-! ## The sharp conversion and the capped-case divergence -/

section Coherence

/-- **The sharp conversion.**  If one fixed law capped at `M` reproduces the depth-`n` marginal of
`lam` beyond every coordinate `k ≥ M`, then `lam` is itself a cap-`M` law.  Combined with
`no_capped_match_of_answer_mass` this is a dichotomy: either the honest law is a cap-`M` law, or no
cap-`M` law matches it at every depth beyond `M`. -/
theorem cappedFrom_of_forall_marginal_eq {lam kap : Measure (ℕ → Option Bool)}
    [IsProbabilityMeasure lam] [IsProbabilityMeasure kap] {M : ℕ}
    (hcap : kap {t : ℕ → Option Bool | CappedFrom M t} = 1)
    (hmarg : ∀ k, M ≤ k → ∃ n, k < n ∧ lam.map (proj n) = kap.map (proj n)) :
    lam {t : ℕ → Option Bool | CappedFrom M t} = 1 := by
  have hcoord : ∀ k : {k : ℕ // M ≤ k}, lam {t : ℕ → Option Bool | t k.1 ≠ none} = 0 := by
    rintro ⟨k, hk⟩
    obtain ⟨n, hkn, hmn⟩ := hmarg k hk
    have hnone : lam {t : ℕ → Option Bool | t k = none} = 1 :=
      cappedCoord_of_marginal_eq hk hkn hcap hmn
    have hmeas : MeasurableSet {t : ℕ → Option Bool | t k = none} :=
      (measurable_pi_apply (X := fun _ : ℕ => Option Bool) k) (measurableSet_singleton none)
    have hset : {t : ℕ → Option Bool | t k ≠ none} = {t : ℕ → Option Bool | t k = none}ᶜ := by
      ext t
      simp
    rw [hset, prob_compl_eq_one_sub hmeas, hnone, tsub_self]
  have hunion : {t : ℕ → Option Bool | ¬ CappedFrom M t}
      = ⋃ k : {k : ℕ // M ≤ k}, {t : ℕ → Option Bool | t k.1 ≠ none} := by
    ext t
    simp only [CappedFrom, not_forall, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists,
      exists_prop]
  have hzero : lam {t : ℕ → Option Bool | ¬ CappedFrom M t} = 0 := by
    rw [hunion]
    refine le_antisymm ?_ zero_le
    calc lam (⋃ k : {k : ℕ // M ≤ k}, {t : ℕ → Option Bool | t k.1 ≠ none})
        ≤ ∑' k : {k : ℕ // M ≤ k}, lam {t : ℕ → Option Bool | t k.1 ≠ none} :=
          measure_iUnion_le _
      _ = ∑' k : {k : ℕ // M ≤ k}, (0 : ℝ≥0∞) := tsum_congr hcoord
      _ = 0 := tsum_zero
  have hmeas : MeasurableSet {t : ℕ → Option Bool | CappedFrom M t} := measurableSet_cappedFrom M
  have hcompl : {t : ℕ → Option Bool | CappedFrom M t}ᶜ
      = {t : ℕ → Option Bool | ¬ CappedFrom M t} := rfl
  have hz' : lam {t : ℕ → Option Bool | CappedFrom M t}ᶜ = 0 := by
    rw [hcompl]
    exact hzero
  have hsum := measure_add_measure_compl (μ := lam) hmeas
  rw [hz', measure_univ, add_zero] at hsum
  exact hsum

/-- If both laws are supported on the cap event at `m`, the full-depth divergence *equals* the
depth-`m` divergence: no limit interchange is needed in the capped case. -/
theorem klDiv_eq_of_capped {lam kap : Measure (ℕ → Option Bool)} [IsProbabilityMeasure lam]
    [IsProbabilityMeasure kap] {m : ℕ} (h₁ : lam {t : ℕ → Option Bool | CappedFrom m t} = 1)
    (h₂ : kap {t : ℕ → Option Bool | CappedFrom m t} = 1) :
    InformationTheory.klDiv lam kap
      = InformationTheory.klDiv (lam.map (proj m)) (kap.map (proj m)) := by
  have hmap : ∀ (l : Measure (ℕ → Option Bool)) [IsProbabilityMeasure l],
      l {t : ℕ → Option Bool | CappedFrom m t} = 1 →
      (l.map (proj m)).map (pad m) = l := by
    intro l _ hl
    have hae : (pad m ∘ proj m) =ᵐ[l] id := by
      rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
      have hsub : {t : ℕ → Option Bool | ¬ (pad m ∘ proj m) t = t}
          ⊆ {t : ℕ → Option Bool | CappedFrom m t}ᶜ := by
        intro t ht
        simp only [Function.comp_apply, Set.mem_ofPred_eq, Set.mem_compl_iff] at ht ⊢
        exact fun hc => ht (pad_proj_of_capped hc)
      exact measure_mono_null hsub (by
        rw [prob_compl_eq_one_sub (measurableSet_cappedFrom m), hl, tsub_self])
    rw [Measure.map_map (measurable_pad m) (measurable_proj m), Measure.map_congr hae,
      Measure.map_id]
  have e₁ := hmap lam h₁
  have e₂ := hmap kap h₂
  refine le_antisymm ?_ ?_
  · calc InformationTheory.klDiv lam kap
        = InformationTheory.klDiv ((lam.map (proj m)).map (pad m))
            ((kap.map (proj m)).map (pad m)) := by rw [e₁, e₂]
      _ ≤ InformationTheory.klDiv (lam.map (proj m)) (kap.map (proj m)) :=
          InformationTheory.klDiv_map_le _ _ (measurable_pad m)
  · calc InformationTheory.klDiv (lam.map (proj m)) (kap.map (proj m))
        ≤ InformationTheory.klDiv lam kap :=
          InformationTheory.klDiv_map_le _ _ (measurable_proj m)

end Coherence

/-! ## Sharpness: agreement below the cap does not certify halting -/

section Sharpness

/-- The transcript that answers `true` at every index. -/
def allSomeTrue : ℕ → Option Bool := fun _ => some true

/-- The transcript that answers `false` at every index. -/
def allSomeFalse : ℕ → Option Bool := fun _ => some false

/-- The law of the never-halting exploration whose answers are a fair coin. -/
noncomputable def neverHaltLaw : Measure (ℕ → Option Bool) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac allSomeTrue + (1 / 2 : ℝ≥0∞) • Measure.dirac allSomeFalse

/-- The `∅`-padded copy of the same coin, capped at `n`. -/
noncomputable def cappedLaw (n : ℕ) : Measure (ℕ → Option Bool) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (pad n fun _ => some true)
    + (1 / 2 : ℝ≥0∞) • Measure.dirac (pad n fun _ => some false)

instance instNeverHaltProb : IsProbabilityMeasure neverHaltLaw := by
  constructor
  rw [neverHaltLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply, Measure.dirac_apply]
  simp [inv_two_add_inv_two]

instance instCappedProb (n : ℕ) : IsProbabilityMeasure (cappedLaw n) := by
  constructor
  rw [cappedLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply, Measure.dirac_apply]
  simp [inv_two_add_inv_two]

theorem cappedLaw_capped (n : ℕ) :
    cappedLaw n {t : ℕ → Option Bool | CappedFrom n t} = 1 := by
  have hmem : ∀ u : Fin n → Option Bool, CappedFrom n (pad n u) := by
    intro u k hk
    exact pad_of_not_lt (by omega)
  rw [cappedLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply, Measure.dirac_apply]
  simp [hmem, inv_two_add_inv_two]

theorem not_evNone_allSomeTrue : ¬ EvNone allSomeTrue := by
  rintro ⟨m, hm⟩
  have h1 := hm m le_rfl
  simp [allSomeTrue] at h1

theorem not_evNone_allSomeFalse : ¬ EvNone allSomeFalse := by
  rintro ⟨m, hm⟩
  have h1 := hm m le_rfl
  simp [allSomeFalse] at h1

theorem neverHaltLaw_evNone : neverHaltLaw {t : ℕ → Option Bool | EvNone t} = 0 := by
  rw [neverHaltLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply, Measure.dirac_apply]
  simp [not_evNone_allSomeTrue, not_evNone_allSomeFalse]

theorem neverHaltLaw_marginal (n : ℕ) :
    neverHaltLaw.map (proj n) = (cappedLaw n).map (proj n) := by
  have hT : proj n allSomeTrue = fun _ : Fin n => some true := rfl
  have hF : proj n allSomeFalse = fun _ : Fin n => some false := rfl
  have hPT : proj n (pad n fun _ => some true) = fun _ : Fin n => some true := by
    rw [proj_pad]
  have hPF : proj n (pad n fun _ => some false) = fun _ : Fin n => some false := by
    rw [proj_pad]
  have hm : Measurable (proj n) := measurable_proj n
  rw [neverHaltLaw, cappedLaw,
    Measure.map_add _ _ hm, Measure.map_add _ _ hm,
    Measure.map_smul (1 / 2 : ℝ≥0∞) hm.aemeasurable,
    Measure.map_smul (1 / 2 : ℝ≥0∞) hm.aemeasurable,
    Measure.map_smul (1 / 2 : ℝ≥0∞) hm.aemeasurable,
    Measure.map_smul (1 / 2 : ℝ≥0∞) hm.aemeasurable,
    Measure.map_dirac, Measure.map_dirac, Measure.map_dirac, Measure.map_dirac,
    hT, hF, hPT, hPF]

/-- Both atoms of `cappedLaw n` give no answer at coordinate `n`. -/
theorem cappedLaw_no_answer_at_cap (n : ℕ) :
    cappedLaw n {t : ℕ → Option Bool | t n = none} = 1 := by
  have hmem : ∀ u : Fin n → Option Bool, pad n u n = none := fun u => pad_of_not_lt (by omega)
  rw [cappedLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply, Measure.dirac_apply]
  simp [hmem, inv_two_add_inv_two]

/-- **Sharpness of the obstruction.**  Depth-`n` marginal agreement with a law that is capped at
`n` is compatible with never halting, so the inequalities `M ≤ k < n` in
`cappedCoord_of_marginal_eq` cannot be weakened: the cap has to be at or below the compared
coordinate. -/
theorem capped_marginal_agreement_sharp (n : ℕ) :
    neverHaltLaw.map (proj n) = (cappedLaw n).map (proj n) ∧
      cappedLaw n {t : ℕ → Option Bool | CappedFrom n t} = 1 ∧
      neverHaltLaw {t : ℕ → Option Bool | EvNone t} = 0 :=
  ⟨neverHaltLaw_marginal n, cappedLaw_capped n, neverHaltLaw_evNone⟩

end Sharpness

/-! ## The infinite-edge, adaptive, nonhalting instance -/

section Instance

/-- The all-`true` configuration of `ℕ → Bool`. -/
def cfgTrue : ℕ → Bool := fun _ => true

/-- The configuration which is `false` at index `0` and `true` everywhere else. -/
def cfgFalse : ℕ → Bool := fun k => k ≠ 0

/-- A genuine two-atom probability on the infinite-edge configuration space `ℕ → Bool`. -/
noncomputable def instMeasure : Measure (ℕ → Bool) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac cfgTrue + (1 / 2 : ℝ≥0∞) • Measure.dirac cfgFalse

/-- The adaptive halting index of the instance: reveal edge `0`; stop at `1` if it is closed;
otherwise reveal edge `1`; stop at `2` if that one is closed, and never stop if both are open. -/
noncomputable def instHalt (ω : ℕ → Bool) : ℕ∞ :=
  if ω 0 = false then 1 else if ω 1 = false then 2 else ⊤

/-- The edge-reading maps of the instance: query `k` reveals bit `k`. -/
def instX (k : ℕ) (ω : ℕ → Bool) : Bool := ω k

theorem instX_measurable (k : ℕ) : Measurable (instX k) := measurable_pi_apply k

instance instIsProbabilityMeasure : IsProbabilityMeasure instMeasure := by
  constructor
  rw [instMeasure, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply, Measure.dirac_apply]
  simp [inv_two_add_inv_two]

theorem instHalt_cfgTrue : instHalt cfgTrue = ⊤ := by
  simp [instHalt, cfgTrue]

theorem instHalt_cfgFalse : instHalt cfgFalse = 1 := by
  simp [instHalt, cfgFalse]

theorem instHalt_measurable : Measurable instHalt := by
  unfold instHalt
  exact Measurable.ite ((measurable_pi_apply (X := fun _ : ℕ => Bool) 0)
      (measurableSet_singleton false)) measurable_const
    (Measurable.ite ((measurable_pi_apply (X := fun _ : ℕ => Bool) 1)
      (measurableSet_singleton false)) measurable_const measurable_const)

/-- The halting index of the instance takes one of the three values `1`, `2`, `⊤`.  Its value at
either atom is decided by the revealed bits, which is the adaptivity content. -/
theorem instHalt_values (ω : ℕ → Bool) :
    instHalt ω = 1 ∨ instHalt ω = 2 ∨ instHalt ω = ⊤ := by
  unfold instHalt
  split_ifs <;> simp

/-- Adaptivity, step `1`: the event that the instance halts by time `1` depends only on the first
revealed bit. -/
theorem instHalt_le_one_iff (ω : ℕ → Bool) :
    instHalt ω ≤ ((1 : ℕ) : ℕ∞) ↔ ω 0 = false := by
  unfold instHalt
  split_ifs <;> simp_all

/-- Adaptivity, step `2`: the event that the instance halts by time `2` depends only on the first
two revealed bits. -/
theorem instHalt_le_two_iff (ω : ℕ → Bool) :
    instHalt ω ≤ 2 ↔ (ω 0 = false ∨ ω 1 = false) := by
  unfold instHalt
  split_ifs <;> simp_all

theorem instMeasure_nonhalt : instMeasure {ω : ℕ → Bool | instHalt ω = ⊤} = 1 / 2 := by
  rw [instMeasure, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply,
    Measure.dirac_apply]
  simp [instHalt_cfgTrue, instHalt_cfgFalse]

theorem instMeasure_halt : instMeasure {ω : ℕ → Bool | instHalt ω = 1} = 1 / 2 := by
  rw [instMeasure, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply,
    Measure.dirac_apply]
  simp [instHalt_cfgTrue, instHalt_cfgFalse]

theorem instMeasure_halted : instMeasure {ω : ℕ → Bool | instHalt ω < ⊤} = 1 / 2 := by
  rw [instMeasure, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply,
    Measure.dirac_apply]
  simp [instHalt_cfgTrue, instHalt_cfgFalse]

theorem instMeasure_open_one :
    instMeasure {ω : ℕ → Bool | ((1 : ℕ) : ℕ∞) < instHalt ω} = 1 / 2 := by
  rw [instMeasure, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply,
    Measure.dirac_apply]
  simp [instHalt_cfgTrue, instHalt_cfgFalse]

theorem instMeasure_le_one :
    instMeasure {ω : ℕ → Bool | instHalt ω ≤ ((1 : ℕ) : ℕ∞)} = 1 / 2 := by
  have hset : {ω : ℕ → Bool | instHalt ω ≤ ((1 : ℕ) : ℕ∞)}
      = {ω : ℕ → Bool | instHalt ω = 1} := by
    ext ω
    rcases instHalt_values ω with hv | hv | hv <;> rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hv]
    · simp
    · simp
    · simp
  rw [hset, instMeasure_halt]

/-- The honest transcript law of the instance, with positive nonhalting mass `1/2`. -/
noncomputable def instLaw : Measure (ℕ → Option Bool) :=
  instMeasure.map (transcript instX (fun k => k) instHalt)

theorem instLaw_capped_one : instLaw {t : ℕ → Option Bool | CappedFrom 1 t} = 1 / 2 := by
  rw [instLaw, transcript_capped_mass instMeasure (fun k => instX_measurable k)
    instHalt_measurable 1, instMeasure_le_one]

/-- The nonhalting branch of the honest law carries exactly the ambient nonhalting mass. -/
theorem instLaw_evNone : instLaw {t : ℕ → Option Bool | EvNone t} = 1 / 2 := by
  rw [instLaw, transcript_evNone_mass instMeasure (fun k => instX_measurable k)
    instHalt_measurable, instMeasure_halted]

/-- The instance still answers at coordinate `1` with mass `1/2`. -/
theorem instLaw_answer_one : instLaw {t : ℕ → Option Bool | t 1 ≠ none} = 1 / 2 := by
  rw [instLaw, transcript_answer_mass instMeasure (fun k => instX_measurable k)
    instHalt_measurable 1, instMeasure_open_one]

/-- **The obstruction at the instance.**  No law that halts by `1` has the depth-`2` marginal of the
honest law of the instance, because the honest law still answers at coordinate `1`. -/
theorem instLaw_incompatible :
    ∀ kap : Measure (ℕ → Option Bool), IsProbabilityMeasure kap →
      kap {t : ℕ → Option Bool | CappedFrom 1 t} = 1 →
      instLaw.map (proj 2) ≠ kap.map (proj 2) := by
  have hpos : instMeasure {ω : ℕ → Bool | ((1 : ℕ) : ℕ∞) < instHalt ω} ≠ 0 := by
    rw [instMeasure_open_one]
    norm_num
  exact no_capped_match_of_answer_mass instMeasure (fun k => instX_measurable k)
    instHalt_measurable le_rfl (by norm_num) hpos

end Instance

/-! ## Axiom audit -/

set_option linter.hashCommand false in
#print axioms InfiniteEdgeTranscript.measurable_transcript

set_option linter.hashCommand false in
#print axioms InfiniteEdgeTranscript.cappedFrom_transcript_iff

set_option linter.hashCommand false in
#print axioms InfiniteEdgeTranscript.transcript_capped_mass

set_option linter.hashCommand false in
#print axioms InfiniteEdgeTranscript.tsum_haltAtoms

set_option linter.hashCommand false in
#print axioms InfiniteEdgeTranscript.no_capped_match_of_answer_mass

set_option linter.hashCommand false in
#print axioms InfiniteEdgeTranscript.transcript_mass_split

set_option linter.hashCommand false in
#print axioms InfiniteEdgeTranscript.halt_mass_split

set_option linter.hashCommand false in
#print axioms InfiniteEdgeTranscript.halt_stop_of_match

set_option linter.hashCommand false in
#print axioms InfiniteEdgeTranscript.klDiv_transcript_le_of_prefix_budget

set_option linter.hashCommand false in
#print axioms InfiniteEdgeTranscript.cappedFrom_of_forall_marginal_eq

set_option linter.hashCommand false in
#print axioms InfiniteEdgeTranscript.klDiv_eq_of_capped

set_option linter.hashCommand false in
#print axioms InfiniteEdgeTranscript.capped_marginal_agreement_sharp

set_option linter.hashCommand false in
#print axioms InfiniteEdgeTranscript.instLaw_incompatible

end InfiniteEdgeTranscript
