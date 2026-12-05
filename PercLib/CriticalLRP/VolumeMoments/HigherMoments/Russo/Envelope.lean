/- A summable higher-order ghost envelope for the ordinary-power Russo flux. -/
module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.Russo.PerEdge
public import PercLib.CriticalLRP.Analysis.Cutoff.SecondMoment.FluxConv.Envelope.Main

/-!
# Higher-moment integrated Russo analysis: Envelope.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.HigherMomentRusso

open Orchestration

variable (M : SourceModelData)

attribute [local instance] Classical.propDecidable

/-- The elementary constant is finite. -/
theorem mergeConst_ne_top (p : ℕ) : mergeConst p ≠ ⊤ := by
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
    (ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top (by norm_num), by norm_num⟩)

/-- Evaluation of the elementary constant in `ℝ`. -/
theorem mergeConst_toReal (p : ℕ) :
    (mergeConst p).toReal = (2 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ (p - 1) + 1) := by
  rw [mergeConst, ENNReal.toReal_mul,
    ENNReal.toReal_add (ENNReal.pow_ne_top (by norm_num)) (by norm_num)]
  simp

/-- Real form of the three-term power bound. -/
theorem add_three_pow_le_mergeConst_toReal (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (p : ℕ) : (a + b + c) ^ p ≤ (mergeConst p).toReal * (a ^ p + b ^ p + c ^ p) := by
  calc
    (a + b + c) ^ p ≤ (2 : ℝ) ^ (p - 1) * ((a + b) ^ p + c ^ p) :=
      add_pow_le (add_nonneg ha hb) hc p
    _ ≤ (2 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) + c ^ p) := by
      gcongr
      exact add_pow_le ha hb p
    _ ≤ (mergeConst p).toReal * (a ^ p + b ^ p + c ^ p) := by
      rw [mergeConst_toReal]
      have hd : 0 ≤ (2 : ℝ) ^ (p - 1) := by positivity
      have h1 : (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) ≤
          (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p + c ^ p) := by
        apply mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hc p]) (mul_nonneg hd hd)
      have h2 : (2 : ℝ) ^ (p - 1) * c ^ p ≤
          (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p + c ^ p) := by
        apply mul_le_mul_of_nonneg_left (by linarith [pow_nonneg ha p, pow_nonneg hb p]) hd
      calc
        (2 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) + c ^ p) =
            (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) +
              (2 : ℝ) ^ (p - 1) * c ^ p := by ring
        _ ≤ (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p + c ^ p) +
              (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p + c ^ p) := add_le_add h1 h2
        _ = (2 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ (p - 1) + 1) *
          (a ^ p + b ^ p + c ^ p) := by ring

/-- A flip is nonnegative at a closed edge with finite clusters. -/
theorem flipDiff_volPow_nonneg {p : ℕ} {e : Sym2 M.V} {γ : Config M.V} (hnot : e ∉ γ)
    (hfin : ∀ v : M.V, clusterVol γ v ≠ ⊤) : 0 ≤ flipDiff (volPow M p) e γ := by
  induction e using Sym2.ind with
  | h x y =>
    have hfinU : clusterVol (γ ∪ {s(x, y)}) (0 : M.V) ≠ ⊤ :=
      ne_top_of_le_ne_top
        (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfin 0, hfin x⟩, hfin y⟩)
        (clusterVol_union_pair_le γ 0 x y)
    rw [flipDiff_volPow_eq, sdiff_singleton_of_notMem hnot]
    apply sub_nonneg.mpr
    apply pow_le_pow_left₀ ENNReal.toReal_nonneg
    exact ENNReal.toReal_mono hfinU (clusterVol_mono (fun _ ha => Set.mem_union_left _ ha) 0)

/-- The generic merge bound for a full flip at a closed edge. -/
theorem flipDiff_volPow_le_bigEdge {p : ℕ} {e : Sym2 M.V} {γ : Config M.V} (hnot : e ∉ γ)
    (hfin : ∀ v : M.V, clusterVol γ v ≠ ⊤) :
    flipDiff (volPow M p) e γ ≤ (bigEdge M p γ e).toReal := by
  induction e using Sym2.ind with
  | h x y =>
    have hfinU : clusterVol (γ ∪ {s(x, y)}) (0 : M.V) ≠ ⊤ :=
      ne_top_of_le_ne_top
        (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfin 0, hfin x⟩, hfin y⟩)
        (clusterVol_union_pair_le γ 0 x y)
    have hmono : (clusterVol γ (0 : M.V)).toReal ≤
        (clusterVol (γ ∪ {s(x, y)}) (0 : M.V)).toReal :=
        ENNReal.toReal_mono hfinU (clusterVol_mono (fun _ ha => Set.mem_union_left _ ha) 0)
    have hle : (clusterVol (γ ∪ {s(x, y)}) (0 : M.V)).toReal ≤
        (clusterVol γ (0 : M.V)).toReal + (clusterVol γ x).toReal + (clusterVol γ y).toReal := by
      have hsum : clusterVol γ (0 : M.V) + clusterVol γ x + clusterVol γ y ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfin 0, hfin x⟩, hfin y⟩
      have h := ENNReal.toReal_mono hsum (clusterVol_union_pair_le γ 0 x y)
      rwa [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin 0, hfin x⟩) (hfin y),
        ENNReal.toReal_add (hfin 0) (hfin x)] at h
    have hbig : (bigEdge M p γ s(x, y)).toReal = (mergeConst p).toReal *
        ((clusterVol γ (0 : M.V)).toReal ^ p + (clusterVol γ x).toReal ^ p +
          (clusterVol γ y).toReal ^ p) := by
      rw [bigEdge_mk]
      simp only [bigPair]
      rw [ENNReal.toReal_mul,
        ENNReal.toReal_add (ENNReal.add_ne_top.mpr
          ⟨ENNReal.pow_ne_top (hfin 0), ENNReal.pow_ne_top (hfin x)⟩)
          (ENNReal.pow_ne_top (hfin y)),
        ENNReal.toReal_add (ENNReal.pow_ne_top (hfin 0)) (ENNReal.pow_ne_top (hfin x))]
      simp only [ENNReal.toReal_pow]
    rw [flipDiff_volPow_eq, sdiff_singleton_of_notMem hnot, hbig]
    calc
      (clusterVol (γ ∪ {s(x, y)}) (0 : M.V)).toReal ^ p - (clusterVol γ (0 : M.V)).toReal ^ p
          ≤ (clusterVol (γ ∪ {s(x, y)}) (0 : M.V)).toReal ^ p :=
        sub_le_self _ (pow_nonneg ENNReal.toReal_nonneg p)
      _ ≤ ((clusterVol γ (0 : M.V)).toReal + (clusterVol γ x).toReal +
          (clusterVol γ y).toReal) ^ p := pow_le_pow_left₀ ENNReal.toReal_nonneg hle p
      _ ≤ _ := add_three_pow_le_mergeConst_toReal _ _ _ ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg ENNReal.toReal_nonneg p

/-- Closed form of a window flip in terms of the closed window configuration. -/
theorem flipDiff_cutFun_volPow_eq (p : ℕ) (S : Finset (Sym2 M.V)) {e : Sym2 M.V}
    (he : e ∈ S) (ω : Config M.V) :
    flipDiff (cutFun S (volPow M p)) e ω =
      (clusterVol (cutConfig S (ω \ {e}) ∪ {e}) (0 : M.V)).toReal ^ p -
        (clusterVol (cutConfig S (ω \ {e})) (0 : M.V)).toReal ^ p := by
  rw [flipDiff, cutFun, cutFun, cutConfig_forceOn_of_mem S he, cutConfig_forceOn_of_mem S he,
    forceOn_singleton_open_eq, forceOn_singleton_closed_eq,
    cutConfig_sdiff_singleton', Set.sdiff_union_self]
  rfl

/-- The exact windowed paper ghost. -/
theorem flipDiff_cutFun_volPow_eq_paperEdgeWeight (p : ℕ) (r : ℝ)
    (S : Finset (Sym2 M.V)) {x y : M.V} (hxy : x ≠ y) (hdist : M.S.dist x y ≤ r)
    (he : s(x, y) ∈ S) (ω : Config M.V) :
    flipDiff (cutFun S (volPow M p)) s(x, y) ω =
      (paperEdgeWeight M p r (cutConfig S (ω \ {s(x, y)})) s(x, y)).toReal := by
  let γ : Config M.V := cutConfig S (ω \ {s(x, y)})
  have hfin : ∀ v : M.V, clusterVol γ v ≠ ⊤ := fun v => clusterVol_cutConfig_ne_top S _ v
  have hnot : s(x, y) ∉ γ := fun h => h.1.2 rfl
  have h := flipDiff_volPow_eq_paperEdgeWeight M p r hxy hdist hfin
  rw [flipDiff_volPow_eq, sdiff_singleton_of_notMem hnot] at h
  rw [flipDiff_cutFun_volPow_eq M p S he ω]
  simpa only [γ] using h

/-- The envelope is just the unexcluded ghost on the derivative support. -/
theorem envelopeE_eq_of_support (p : ℕ) (r : ℝ) (e : Sym2 M.V) (ω : Config M.V)
    (hs : M.cutEdgeDeriv r e ≠ 0) : envelopeE M p r e ω = unexclEdgeWeight M p r (ω \ {e}) e := by
  simp [envelopeE, hs]

/-- A full flip is bounded by the envelope on the derivative support. -/
theorem flipDiff_volPow_le_envelope_of_support (p : ℕ) (r : ℝ) {e : Sym2 M.V}
    (hs : M.cutEdgeDeriv r e ≠ 0) {ω : Config M.V} (hfin : ∀ v : M.V, clusterVol ω v ≠ ⊤) :
    flipDiff (volPow M p) e ω ≤ envelope M p r e ω := by
  obtain ⟨x, y, hxy, rfl, hdist⟩ := M.exists_of_support r hs
  have hfin' : ∀ v : M.V, clusterVol (ω \ {s(x, y)}) v ≠ ⊤ := fun v =>
    ne_top_of_le_ne_top (hfin v) (clusterVol_mono (fun _ ha => Set.mem_of_mem_sdiff ha) v)
  calc
    flipDiff (volPow M p) s(x, y) ω = (paperEdgeWeight M p r (ω \ {s(x, y)}) s(x, y)).toReal :=
      flipDiff_volPow_eq_paperEdgeWeight M p r hxy hdist hfin
    _ ≤ (unexclEdgeWeight M p r (ω \ {s(x, y)}) s(x, y)).toReal :=
      ENNReal.toReal_mono (unexclEdgeWeight_ne_top M p r _ _ hfin')
        (paperEdgeWeight_le_unexclEdgeWeight M p r _ _)
    _ = envelope M p r s(x, y) ω := by rw [envelope, envelopeE_eq_of_support M p r _ _ hs]

/-- A window flip is bounded by the envelope on the derivative support. -/
theorem flipDiff_cutFun_volPow_le_envelope_of_support (p : ℕ) (r : ℝ)
    (S : Finset (Sym2 M.V)) {e : Sym2 M.V} (hs : M.cutEdgeDeriv r e ≠ 0)
    {ω : Config M.V} (hfin : ∀ v : M.V, clusterVol ω v ≠ ⊤) :
    flipDiff (cutFun S (volPow M p)) e ω ≤ envelope M p r e ω := by
  obtain ⟨x, y, hxy, rfl, hdist⟩ := M.exists_of_support r hs
  have hfin' : ∀ v : M.V, clusterVol (ω \ {s(x, y)}) v ≠ ⊤ := fun v =>
    ne_top_of_le_ne_top (hfin v) (clusterVol_mono (fun _ ha => Set.mem_of_mem_sdiff ha) v)
  by_cases he : s(x, y) ∈ S
  · calc
      flipDiff (cutFun S (volPow M p)) s(x, y) ω =
          (paperEdgeWeight M p r (cutConfig S (ω \ {s(x, y)})) s(x, y)).toReal :=
        flipDiff_cutFun_volPow_eq_paperEdgeWeight M p r S hxy hdist he ω
      _ ≤ (unexclEdgeWeight M p r (ω \ {s(x, y)}) s(x, y)).toReal :=
        ENNReal.toReal_mono (unexclEdgeWeight_ne_top M p r _ _ hfin') (by
          exact (paperEdgeWeight_le_unexclEdgeWeight M p r _ _).trans
            (unexclEdgeWeight_mono M p r (fun _ ha => ha.1) hfin' _))
      _ = envelope M p r s(x, y) ω := by rw [envelope, envelopeE_eq_of_support M p r _ _ hs]
  · rw [show flipDiff (cutFun S (volPow M p)) s(x, y) ω = 0 by
      simp [flipDiff, cutFun, cutConfig_forceOn_of_notMem S he]]
    exact envelope_nonneg M p r _ _

/-- Off the derivative support the merge majorant is charged to the envelope. -/
theorem bigEdge_toReal_le_envelope (p : ℕ) (r : ℝ) (e : Sym2 M.V) (ω : Config M.V)
    (hs : M.cutEdgeDeriv r e = 0) (hfin : ∀ v : M.V, clusterVol (ω \ {e}) v ≠ ⊤) :
    (bigEdge M p (ω \ {e}) e).toReal ≤ envelope M p r e ω := by
  have hle : bigEdge M p (ω \ {e}) e ≤ envelopeE M p r e ω := by
    have h := self_le_add_left (bigEdge M p (ω \ {e}) e) (unexclEdgeWeight M p r (ω \ {e}) e)
    simpa only [envelopeE, hs, ite_true] using h
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨unexclEdgeWeight_ne_top M p r _ _ hfin,
      by simp [hs, bigEdge_ne_top M p _ e hfin]⟩) hle

/-- Almost-sure absolute-value domination of the full flip. -/
theorem ae_abs_flipDiff_volPow_le_envelope (p : ℕ) (r : ℝ)
    (h1 : M.cutMassAt r (0 : M.V) ≠ ⊤) (e : Sym2 M.V) :
    ∀ᵐ ω ∂(M.cutLaw r), |flipDiff (volPow M p) e ω| ≤ envelope M p r e ω := by
  filter_upwards [PivotFlux.ae_clusterVol_ne_top M r h1] with ω hfin
  have hnot : e ∉ ω \ {e} := by simp
  have hfin' : ∀ v : M.V, clusterVol (ω \ {e}) v ≠ ⊤ := fun v =>
    ne_top_of_le_ne_top (hfin v) (clusterVol_mono (fun _ ha => Set.mem_of_mem_sdiff ha) v)
  have hcongr : flipDiff (volPow M p) e ω = flipDiff (volPow M p) e (ω \ {e}) := by
    simp [flipDiff, forceOn]
  rw [hcongr, abs_of_nonneg (flipDiff_volPow_nonneg M hnot hfin')]
  by_cases hs : M.cutEdgeDeriv r e = 0
  · exact (flipDiff_volPow_le_bigEdge M hnot hfin').trans
      (bigEdge_toReal_le_envelope M p r e ω hs hfin')
  · rw [← hcongr]
    exact flipDiff_volPow_le_envelope_of_support M p r hs hfin

/-- Almost-sure absolute-value domination of every window flip. -/
theorem ae_abs_flipDiff_cutFun_volPow_le_envelope (p : ℕ) (r : ℝ)
    (h1 : M.cutMassAt r (0 : M.V) ≠ ⊤) (S : Finset (Sym2 M.V)) (e : Sym2 M.V) :
    ∀ᵐ ω ∂(M.cutLaw r), |flipDiff (cutFun S (volPow M p)) e ω| ≤ envelope M p r e ω := by
  filter_upwards [PivotFlux.ae_clusterVol_ne_top M r h1] with ω hfin
  rw [abs_of_nonneg (flipDiff_cutFun_volPow_nonneg M p S e ω)]
  by_cases hs : M.cutEdgeDeriv r e = 0
  · by_cases he : e ∈ S
    · have hnot : e ∉ cutConfig S (ω \ {e}) := fun h => h.1.2 rfl
      have hfin' : ∀ v : M.V, clusterVol (cutConfig S (ω \ {e})) v ≠ ⊤ := fun v =>
        clusterVol_cutConfig_ne_top S (ω \ {e}) v
      have hb := flipDiff_volPow_le_bigEdge (p := p) M hnot hfin'
      rw [flipDiff_volPow_eq, sdiff_singleton_of_notMem hnot] at hb
      rw [flipDiff_cutFun_volPow_eq M p S he ω]
      exact hb.trans (by
        have hle : bigEdge M p (cutConfig S (ω \ {e})) e ≤ bigEdge M p (ω \ {e}) e :=
          bigEdge_mono M p (fun _ ha => ha.1) e
        have hfinFull : ∀ v : M.V, clusterVol (ω \ {e}) v ≠ ⊤ := fun v =>
          ne_top_of_le_ne_top (hfin v)
            (clusterVol_mono (fun _ ha => Set.mem_of_mem_sdiff ha) v)
        exact (ENNReal.toReal_mono (bigEdge_ne_top M p _ e hfinFull) hle).trans
          (bigEdge_toReal_le_envelope M p r e ω hs hfinFull))
    · rw [show flipDiff (cutFun S (volPow M p)) e ω = 0 by
        simp [flipDiff, cutFun, cutConfig_forceOn_of_notMem S he]]
      exact envelope_nonneg M p r e ω
  · exact flipDiff_cutFun_volPow_le_envelope_of_support M p r S hs hfin

end PercLib.CriticalLRP.HigherMomentRusso
