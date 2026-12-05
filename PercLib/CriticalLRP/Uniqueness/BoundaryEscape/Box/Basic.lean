module
public import PercLib.CriticalLRP.Uniqueness.BoundaryEscape.Source.Basic
public import PercLib.CriticalLRP.Tightness.LemmaI26Averaging
public import PercLib.CriticalLRP.Analysis.LatticeBallAsymptotic

/-!
# The ordinary cubic lattice exhaustion is Følner

The proof uses the exact cardinality `(2n+1)^d` of `FiniteVolume.box d n`.
A displacement of `l∞`-size at most `k` can leave the radius-`n` box only
through the shell between radii `n-k` and `n`.  The shell's exact cardinal
ratio tends to zero, and translated symmetric differences are controlled by
the two corresponding exit sets.
-/

open MeasureTheory Set Filter PercLib.Probability
open scoped ENNReal NNReal Topology Pointwise symmDiff

set_option autoImplicit false

@[expose] public section

namespace BKCount

open PercLib.CriticalLRP
open PercLib.CriticalLRP.FiniteVolume

variable {d : ℕ}

open Classical in
/-- A displacement of size at most `k` can exit the radius-`n` cube only
through its outer shell of thickness `k`. -/
theorem exit_box_subset_sdiff (k n : ℕ) (hk : k ≤ n) (g : Fin d → ℤ)
    (hg : linfNorm g ≤ k) :
    (box d n).filter (fun x => x + g ∉ box d n) ⊆ box d n \ box d (n - k) := by
  intro x hx
  rw [Finset.mem_filter] at hx
  apply Finset.mem_sdiff.mpr
  refine ⟨hx.1, ?_⟩
  intro hxsmall
  apply hx.2
  rw [mem_box_iff] at hxsmall ⊢
  have hadd := Percolation.linfNorm_add_le x g
  omega

/-- Real ratio of the cardinalities of two nested cubes. -/
theorem tendsto_box_card_ratio (k : ℕ) :
    Tendsto (fun n : ℕ => (((2 * (n - k) + 1 : ℕ) : ℝ) ^ d) /
      (((2 * n + 1 : ℕ) : ℝ) ^ d)) atTop (𝓝 1) := by
  let A : ℕ → ℝ := fun n => (2 * (n - k) + 1 : ℕ)
  let B : ℕ → ℝ := fun n => (2 * n + 1 : ℕ)
  have hBtop : Tendsto B atTop atTop := by
    have h := tendsto_natCast_atTop_atTop.const_mul_atTop
      (by norm_num : 0 < (2 : ℝ))
    have h' : Tendsto (fun n : ℕ => (2 : ℝ) * (n : ℝ) + 1) atTop atTop :=
      h.atTop_add (show Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) from
        tendsto_const_nhds)
    simpa [B] using h'
  have hzero : Tendsto (fun n : ℕ => (2 * (k : ℝ)) / B n) atTop (𝓝 0) := by
    have hinv := tendsto_inv_atTop_zero.comp hBtop
    simpa [div_eq_mul_inv] using hinv.const_mul (2 * (k : ℝ))
  have hqevent : (fun n : ℕ => 1 - A n / B n) =ᶠ[atTop]
      (fun n => (2 * (k : ℝ)) / B n) := by
    filter_upwards [eventually_ge_atTop k] with n hn
    have hB : B n ≠ 0 := by
      dsimp [B]
      positivity
    dsimp [A, B]
    push_cast [Nat.cast_sub hn]
    field_simp [hB]
    ring
  have hqzero : Tendsto (fun n : ℕ => 1 - A n / B n) atTop (𝓝 0) :=
    hzero.congr' hqevent.symm
  have hq : Tendsto (fun n : ℕ => A n / B n) atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ => 1 - (1 - A n / B n)) atTop (𝓝 (1 - 0)) :=
      (show Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) from
        tendsto_const_nhds).sub hqzero
    simpa using h
  have hpow := hq.pow d
  have heq : (fun n : ℕ => (((2 * (n - k) + 1 : ℕ) : ℝ) ^ d) /
      (((2 * n + 1 : ℕ) : ℝ) ^ d)) = fun n : ℕ => (A n / B n) ^ d := by
    funext n
    dsimp [A, B]
    rw [div_pow]
  rw [heq]
  simpa using hpow

open Classical in
/-- The shell-to-volume ratio of cubic lattice boxes vanishes. -/
theorem tendsto_box_shell_div_card (k : ℕ) :
    Tendsto (fun n : ℕ => (((box d n \ box d (n - k)).card : ℝ) /
      ((box d n).card : ℝ))) atTop (𝓝 0) := by
  have hmain := (tendsto_box_card_ratio (d := d) k).const_sub 1
  simp only [sub_self] at hmain
  apply hmain.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  have hsub : box d (n - k) ⊆ box d n := box_mono (Nat.sub_le n k)
  have hnz : (((2 * n + 1) ^ d : ℕ) : ℝ) ≠ 0 := by
    positivity
  have hpow : (2 * (n - k) + 1) ^ d ≤ (2 * n + 1) ^ d :=
    pow_le_pow_left₀ (by omega) (by omega) d
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_box, card_box,
    Nat.cast_sub hpow, sub_div, div_self hnz]
  push_cast
  rfl

open Classical in
/-- The normalized exit count vanishes at each fixed displacement. -/
theorem tendsto_exit_box_div_card (g : Fin d → ℤ) :
    Tendsto (fun n : ℕ => (((box d n).filter (fun x => x + g ∉ box d n)).card : ℝ) /
      ((box d n).card : ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) ?_
    (tendsto_box_shell_div_card (d := d) (linfNorm g))
  filter_upwards [eventually_ge_atTop (linfNorm g)] with n hn
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (exit_box_subset_sdiff (linfNorm g) n hn g (Nat.le_refl _))

open Classical in
/-- A translated symmetric difference has at most as many vertices as the two
exit sets for the displacement and its inverse. -/
theorem encard_translate_symmDiff_le (n : ℕ) (g : Fin d → ℤ) :
    ((g +ᵥ (box d n : Set (Fin d → ℤ))) ∆
      (box d n : Set (Fin d → ℤ))).encard ≤
    (((box d n).filter (fun x => x + g ∉ box d n)).card : ℕ∞) +
      (((box d n).filter (fun x => x - g ∉ box d n)).card : ℕ∞) := by
  let B : Set (Fin d → ℤ) := box d n
  let E : Set (Fin d → ℤ) := {x | x ∈ B ∧ x + g ∉ B}
  let E' : Set (Fin d → ℤ) := {x | x ∈ B ∧ x - g ∉ B}
  have hleft : ((g +ᵥ B) \ B).encard = E.encard := by
    have himg : (g +ᵥ B) \ B = (fun x => g + x) '' E := by
      ext z
      constructor
      · rintro ⟨hz, hzB⟩
        obtain ⟨x, hx, rfl⟩ := hz
        exact ⟨x, ⟨hx, by simpa [vadd_eq_add, add_comm] using hzB⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx.1, rfl⟩, by simpa [add_comm] using hx.2⟩
    rw [himg]
    exact (add_right_injective g).encard_image E
  have hright : (B \ (g +ᵥ B)) ⊆ E' := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    intro hxg
    apply hx.2
    exact ⟨x - g, hxg, by simp [vadd_eq_add, sub_eq_add_neg]⟩
  calc
    (((g +ᵥ B) \ B) ∪ (B \ (g +ᵥ B))).encard ≤
        ((g +ᵥ B) \ B).encard + (B \ (g +ᵥ B)).encard := Set.encard_union_le _ _
    _ ≤ E.encard + E'.encard := add_le_add (le_of_eq hleft)
      (Set.encard_le_encard hright)
    _ = _ := by
      have hE : E = (↑((box d n).filter (fun x => x + g ∉ box d n)) : Set (Fin d → ℤ)) := by
        ext x
        simp [E, B]
      have hE' : E' = (↑((box d n).filter (fun x => x - g ∉ box d n)) : Set (Fin d → ℤ)) := by
        ext x
        simp [E', B]
      rw [hE, hE', Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard,
        ← ENat.natCast_add]

open Classical in
/-- Real boundary-ratio bound by the two normalized exit counts. -/
theorem toReal_count_symmDiff_div_le (n : ℕ) (g : Fin d → ℤ) :
    (Measure.count ((g +ᵥ (box d n : Set (Fin d → ℤ))) ∆
      (box d n : Set (Fin d → ℤ)))).toReal / ((box d n).card : ℝ) ≤
    (((box d n).filter (fun x => x + g ∉ box d n)).card : ℝ) /
      ((box d n).card : ℝ) +
    (((box d n).filter (fun x => x - g ∉ box d n)).card : ℝ) /
      ((box d n).card : ℝ) := by
  let T : Set (Fin d → ℤ) := (g +ᵥ (box d n : Set (Fin d → ℤ))) ∆
    (box d n : Set (Fin d → ℤ))
  let E : Set (Fin d → ℤ) := {x | x ∈ box d n ∧ x + g ∉ box d n}
  have hgt : (g +ᵥ (box d n : Set (Fin d → ℤ))).Finite := by
    change ((g + ·) '' (box d n : Set (Fin d → ℤ))).Finite
    exact (box d n).finite_toSet.image _
  have hT : T.Finite := hgt.symmDiff (box d n).finite_toSet
  have hcard := encard_translate_symmDiff_le (d := d) n g
  change T.encard ≤ _ at hcard
  have hle : (T.encard : ℝ≥0∞) ≤
      (((box d n).filter (fun x => x + g ∉ box d n)).card : ℕ∞) +
        (((box d n).filter (fun x => x - g ∉ box d n)).card : ℕ∞) := by
    exact_mod_cast hcard
  have hreal := ENNReal.toReal_mono (by
    exact ENNReal.add_ne_top.mpr ⟨ENat.toENNReal_ne_top.mpr (ENat.natCast_ne_top _),
      ENat.toENNReal_ne_top.mpr (ENat.natCast_ne_top _)⟩) hle
  rw [Measure.count_apply hT.measurableSet]
  calc
    (T.encard : ℝ≥0∞).toReal / ((box d n).card : ℝ) ≤
        ((((box d n).filter (fun x => x + g ∉ box d n)).card : ℕ∞) +
          (((box d n).filter (fun x => x - g ∉ box d n)).card : ℕ∞) : ℝ≥0∞).toReal /
        ((box d n).card : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      change (T.encard : ℝ≥0∞).toReal ≤ _
      exact hreal
    _ = _ := by
      simp [ENNReal.toReal_add, add_div]

/-- **The ordinary centred lattice cubes form a counting-measure Følner
exhaustion of every dimension.** -/
theorem isAddFoelner_box (d : ℕ) :
    IsAddFoelner (Fin d → ℤ) Measure.count atTop (fun n : ℕ => (box d n : Set (Fin d → ℤ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [] with n
    exact (box d n).finite_toSet.measurableSet
  · filter_upwards [] with n
    rw [Measure.count_apply_finset, card_box]
    exact_mod_cast pow_ne_zero d (by omega : 2 * n + 1 ≠ 0)
  · filter_upwards [] with n
    rw [Measure.count_apply_finset]
    exact ENat.toENNReal_ne_top.mpr (ENat.natCast_ne_top _)
  · intro g
    have hleft := tendsto_exit_box_div_card (d := d) g
    have hright := tendsto_exit_box_div_card (d := d) (-g)
    have hsum := hleft.add hright
    simp only [add_zero] at hsum
    apply (ENNReal.tendsto_toReal_zero_iff (fun n => ?_)).mp
    · apply squeeze_zero (fun n => by positivity) (fun n => ?_)
      · exact hsum
      · simpa only [ENNReal.toReal_div, Measure.count_apply_finset,
          ENat.toENNReal_coe, ENNReal.toReal_natCast, sub_eq_add_neg] using
        (toReal_count_symmDiff_div_le (d := d) n g)
    · apply ENNReal.div_ne_top
      · have hgt : (g +ᵥ (box d n : Set (Fin d → ℤ))).Finite := by
          change ((g + ·) '' (box d n : Set (Fin d → ℤ))).Finite
          exact (box d n).finite_toSet.image _
        have hT := hgt.symmDiff (box d n).finite_toSet
        rw [Measure.count_apply hT.measurableSet]
        exact ENat.toENNReal_ne_top.mpr hT.encard_lt_top.ne
      · rw [Measure.count_apply_finset, card_box]
        exact_mod_cast pow_ne_zero d (by omega : 2 * n + 1 ≠ 0)

end BKCount

namespace PercLib.CriticalLRP.Orchestration

open PercLib.CriticalLRP
open PercLib.Percolation.Bond

/-- **Actual arbitrary-normalized source model: cubic-box ordered open
boundary-pair intensity tends to zero.**  No apex-infinitely-many-clusters
hypothesis, finite-cluster conclusion, or cutoff substitute is involved. -/
theorem tendsto_critical_boundary_intensity_box (M : SourceModelData) :
    Tendsto (fun n : ℕ =>
      (∫⁻ ω, ({z : M.V × M.V | z.1 ∈ FiniteVolume.box M.d n ∧
          z.2 ∉ FiniteVolume.box M.d n ∧
          (openGraph ω).Adj z.1 z.2}.encard : ℝ≥0∞) ∂(M.criticalLaw)).toReal /
        ((FiniteVolume.box M.d n).card : ℝ)) atTop (𝓝 0) := by
  exact tendsto_critical_boundary_intensity_of_addFoelner M (BKCount.isAddFoelner_box M.d)

end PercLib.CriticalLRP.Orchestration

end
