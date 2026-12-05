/-
Integrated from `.ultramath/smx9u3mr3/m4/src/I528M4/Transport.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Imported from the reviewed smx9u3mr3 packet; remaining source inputs stay explicit.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528.SourceAssembly.Cutoff
public import PercLib.CriticalLRP.Analysis.Cutoff.Translation

/-! # Signed oriented mass transport for ordered restored weights -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Topology

namespace PercLib.CriticalLRP.I528.SourceModelData

open PercLib.CriticalLRP
open PercLib.CriticalLRP.Orchestration

/-- **Per-oriented-site signed mass transport on the actual cutoff law.**
`g` may contain the restored-cluster trinomial and the far-endpoint exclusion
indicator.  Translation covariance transports the attachment point to the
origin, while the far endpoint is not discarded or made pairwise-distinct. -/
theorem integral_connects_indicator_shift_real (M : SourceModelData) (r : ℝ)
    (g : M.V → Config M.V → ℝ) (hg : ∀ x, Measurable (g x))
    (hcov : ∀ (x t : M.V) (ω : Config M.V),
      g (x + t) (shiftConfig t ω) = g x ω) (x : M.V) :
    (∫ ω, {ω : Config M.V | Connects ω (0 : M.V) x}.indicator (g x) ω
        ∂(M.cutLaw r)) =
      ∫ ω, {ω : Config M.V | Connects ω (-x) (0 : M.V)}.indicator (g 0) ω
        ∂(M.cutLaw r) := by
  let f : M.V → Config M.V → ℝ := fun z ω =>
    {ω : Config M.V | Connects ω (0 : M.V) z}.indicator (g z) ω
  have hf : ∀ z, Measurable (f z) := by
    intro z
    exact (hg z).indicator (measurableSet_connects (0 : M.V) z)
  have hlin : (∫ ω, f x ω ∂((M.cutLaw r).map (shiftConfig x))) =
      ∫ ω, f x (shiftConfig x ω) ∂(M.cutLaw r) :=
    integral_map (measurable_shiftConfig x).aemeasurable (hf x).aestronglyMeasurable
  have hpt : ∀ ω : Config M.V,
      f x (shiftConfig x ω) =
        {ω : Config M.V | Connects ω (-x) (0 : M.V)}.indicator (g 0) ω := by
    intro ω
    change {ω : Config M.V | Connects ω (0 : M.V) x}.indicator (g x)
      (shiftConfig x ω) = _
    have hs := connects_shiftConfig_iff x ω (0 : M.V) (-x)
    simp only [zero_add, neg_add_cancel] at hs
    have hconn : Connects (shiftConfig x ω) (0 : M.V) x ↔
        Connects ω (-x) (0 : M.V) := by
      constructor
      · intro h
        exact connects_symm (hs.mp (connects_symm h))
      · intro h
        exact connects_symm (hs.mpr (connects_symm h))
    have hval : g x (shiftConfig x ω) = g 0 ω := by
      simpa using hcov 0 x ω
    by_cases hc : Connects (shiftConfig x ω) (0 : M.V) x
    · rw [Set.indicator_of_mem
        (show shiftConfig x ω ∈ {ω : Config M.V | Connects ω (0 : M.V) x} from hc),
        Set.indicator_of_mem
        (show ω ∈ {ω : Config M.V | Connects ω (-x) (0 : M.V)} from hconn.mp hc),
        hval]
    · rw [Set.indicator_of_notMem
        (show shiftConfig x ω ∉ {ω : Config M.V | Connects ω (0 : M.V) x} from hc),
        Set.indicator_of_notMem
        (show ω ∉ {ω : Config M.V | Connects ω (-x) (0 : M.V)} from
          fun hc' => hc (hconn.mpr hc'))]
  calc
    (∫ ω, f x ω ∂(M.cutLaw r)) =
        ∫ ω, f x ω ∂((M.cutLaw r).map (shiftConfig x)) := by
      rw [M.cutLaw_map_shiftConfig r x]
    _ = ∫ ω, f x (shiftConfig x ω) ∂(M.cutLaw r) := hlin
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall hpt)

/-- **Ordered restored-flux mass transport.**  This is deliberately stated at
the raw per-site integral level used by Russo's formula.  It does not exchange a
signed infinite sum with an integral and therefore needs no artificial
moment-summability premise.  Such an interchange remains a separate input when
the integral-of-sums form is wanted. -/
theorem tsum_tsum_integral_connects_indicator_shift_real (M : SourceModelData)
    (r : ℝ) (g : M.V → M.V → Config M.V → ℝ)
    (hg : ∀ x y, Measurable (g x y))
    (hcov : ∀ (x y t : M.V) (ω : Config M.V),
      g (x + t) y (shiftConfig t ω) = g x y ω) :
    (∑' x : M.V, ∑' y : M.V,
      ∫ ω, {ω : Config M.V | Connects ω (0 : M.V) x}.indicator (g x y) ω
        ∂(M.cutLaw r)) =
      ∑' x : M.V, ∑' y : M.V,
        ∫ ω, {ω : Config M.V | Connects ω x (0 : M.V)}.indicator (g 0 y) ω
          ∂(M.cutLaw r) := by
  have hneg : ∀ x : M.V,
      (∑' y : M.V,
        ∫ ω, {ω : Config M.V | Connects ω (0 : M.V) x}.indicator (g x y) ω
          ∂(M.cutLaw r)) =
        ∑' y : M.V,
          ∫ ω, {ω : Config M.V | Connects ω (-x) (0 : M.V)}.indicator (g 0 y) ω
            ∂(M.cutLaw r) := by
    intro x
    apply tsum_congr
    intro y
    exact integral_connects_indicator_shift_real M r (fun z ω => g z y ω) (fun z => hg z y)
      (fun z t ω => hcov z y t ω) x
  calc
    _ = ∑' x : M.V, ∑' y : M.V,
        ∫ ω, {ω : Config M.V | Connects ω (-x) (0 : M.V)}.indicator (g 0 y) ω
          ∂(M.cutLaw r) := tsum_congr hneg
    _ = _ := Equiv.tsum_eq (Equiv.neg M.V) (fun x => ∑' y : M.V,
      ∫ ω, {ω : Config M.V | Connects ω x (0 : M.V)}.indicator (g 0 y) ω
        ∂(M.cutLaw r))

end PercLib.CriticalLRP.I528.SourceModelData

#print axioms
  PercLib.CriticalLRP.I528.SourceModelData.integral_connects_indicator_shift_real
#print axioms
  PercLib.CriticalLRP.I528.SourceModelData.tsum_tsum_integral_connects_indicator_shift_real
