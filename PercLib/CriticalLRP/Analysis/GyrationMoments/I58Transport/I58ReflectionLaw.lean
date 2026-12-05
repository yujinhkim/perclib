/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

# Lemma I.5.8: the point reflection `x ↦ y - x` preserves the cutoff law

Source: PDF p. 59, proof of Lemma I.5.8, first line of the paragraph on the last three terms:

> "Let us now consider the last three terms, which we expect should approximately cancel to
>  zero. ... Using Lemma I.2.2, we can therefore bound ..."

and immediately afterwards

> "Using the mass-transport principle again to exchange the roles of `0` and `y` we see that
>  some of these terms are equal, allowing us to write more simply that (I.5.3)."

`VolumeMoments/I58Reflect.lean` identifies that step correctly: it is *not* a translation but
the point reflection `ρ_y : x ↦ y - x` in the midpoint of `0` and `y`; `(BC)` and `(DF)` are
proved there from the hypothesis `PRefl` (an involution of the finite configuration space that
preserves the weight and exchanges the two clusters).

This file supplies the *model content* of `PRefl` for the genuine cutoff law `M.cutLaw r` of an
arbitrary normalized `SourceModelData`:

* `sym2Refl`, `reflConfig` — the induced involution of the edge set and of the configuration
  space;
* `edgeMeasure_map_refl` — invariance of the independent-edge law under *any* permutation of
  the edge set that preserves the edge-open probability (so the reflection is not special);
* `cutKernel_refl` — the truncated kernel is invariant under the point reflection, because it
  is a function of `‖x - y‖` and `‖y - x - (y - z)‖ = ‖z - x‖`;
* `cutLaw_map_reflConfig` — `(M.cutLaw r).map (reflConfig y) = M.cutLaw r`;
* `connects_reflConfig`, `cluster_reflConfig` — the reflection is a graph isomorphism and
  exchanges the clusters: `K_{ρ x}(ρ ω) = ρ '' K_x(ω)`, in particular `K_y(ρ_y ω) = ρ_y '' K_0(ω)`.

Together these are exactly the two inputs of `PRefl` at the level of the infinite cutoff law,
which is what the paper's "exchange the roles of `0` and `y`" needs.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58Transport.Basic
public import PercLib.CriticalLRP.Analysis.Cutoff.Translation
public import PercLib.CriticalLRP.CountableProduct.MassTransport

/-!
# Point-reflection invariance of the source cutoff law
-/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory unitInterval
open scoped ENNReal

namespace PercLib.CriticalLRP.I58FluxTransport

open PercLib.CriticalLRP.Orchestration

variable {d : ℕ}

/-! ## 1. The point reflection of the lattice and its edge permutation -/

/-- The point reflection of `Z^d` in the midpoint of `0` and `y`: `x ↦ y - x`. -/
def reflSite (y x : Lat d) : Lat d := y - x

theorem reflSite_involutive (y : Lat d) : Function.Involutive (reflSite y) := by
  intro x
  simp [reflSite]

theorem reflSite_injective (y : Lat d) : Function.Injective (reflSite y) :=
  (reflSite_involutive y).injective

@[simp] theorem reflSite_apply (y x : Lat d) : reflSite y x = y - x := rfl

@[simp] theorem reflSite_zero (y : Lat d) : reflSite y 0 = y := by simp [reflSite]

@[simp] theorem reflSite_self (y : Lat d) : reflSite y y = 0 := by simp [reflSite]

/-- The induced permutation of unordered pairs of lattice sites. -/
def sym2Refl (y : Lat d) : Sym2 (Lat d) ≃ Sym2 (Lat d) where
  toFun := Sym2.map (reflSite y)
  invFun := Sym2.map (reflSite y)
  left_inv e := by
    have h : (reflSite y) ∘ (reflSite y) = id := by
      funext x; simp
    calc Sym2.map (reflSite y) (Sym2.map (reflSite y) e)
        = (Sym2.map (reflSite y) ∘ Sym2.map (reflSite y)) e := rfl
      _ = Sym2.map ((reflSite y) ∘ (reflSite y)) e := by rw [← Sym2.map_comp]
      _ = Sym2.map id e := by rw [h]
      _ = e := by rw [Sym2.map_id]; rfl
  right_inv e := by
    have h : (reflSite y) ∘ (reflSite y) = id := by
      funext x; simp
    calc Sym2.map (reflSite y) (Sym2.map (reflSite y) e)
        = (Sym2.map (reflSite y) ∘ Sym2.map (reflSite y)) e := rfl
      _ = Sym2.map ((reflSite y) ∘ (reflSite y)) e := by rw [← Sym2.map_comp]
      _ = Sym2.map id e := by rw [h]
      _ = e := by rw [Sym2.map_id]; rfl

@[simp] theorem sym2Refl_apply (y : Lat d) (e : Sym2 (Lat d)) :
    sym2Refl y e = Sym2.map (reflSite y) e := rfl

theorem sym2Refl_map_map (y : Lat d) (e : Sym2 (Lat d)) :
    Sym2.map (reflSite y) (Sym2.map (reflSite y) e) = e := by
  have h : (reflSite y) ∘ (reflSite y) = id := by
    funext x; simp
  calc Sym2.map (reflSite y) (Sym2.map (reflSite y) e)
      = (Sym2.map (reflSite y) ∘ Sym2.map (reflSite y)) e := rfl
    _ = Sym2.map ((reflSite y) ∘ (reflSite y)) e := by rw [← Sym2.map_comp]
    _ = Sym2.map id e := by rw [h]
    _ = e := by rw [Sym2.map_id]; rfl

/-- The induced involution of the configuration space: the edge `{x,z}` is open in
`reflConfig y ω` iff the reflected edge is open in `ω`. -/
def reflConfig (y : Lat d) (ω : Config (Lat d)) : Config (Lat d) :=
  fun e => ω (sym2Refl y e)

@[simp] theorem reflConfig_apply (y : Lat d) (ω : Config (Lat d)) (e : Sym2 (Lat d)) :
    reflConfig y ω e = ω (Sym2.map (reflSite y) e) := rfl

theorem reflConfig_involutive (y : Lat d) : Function.Involutive (reflConfig y) := by
  intro ω
  funext e
  rw [reflConfig_apply, reflConfig_apply, sym2Refl_map_map]

theorem measurable_reflConfig (y : Lat d) : Measurable (reflConfig y) :=
  Measurable.of_eval fun e => measurable_pi_apply (sym2Refl y e)

/-! ## 2. Invariance of the independent-edge law under a probability-preserving edge
permutation -/

/-- **Invariance of the independent-edge law under an edge permutation.**  This is the
general form of `edgeMeasure_shift_invariant`: the product measure only sees the per-edge
Bernoulli parameter, so any permutation of the (countable) edge set that fixes those
parameters preserves the law. -/
theorem edgeMeasure_map_perm {V : Type*} [Countable V] (π : Sym2 V → unitInterval)
    (ep : Sym2 V ≃ Sym2 V) (hπ : ∀ e, π (ep e) = π e) :
    (edgeMeasure π).map (fun ω : Config V => fun e => ω (ep.symm e)) = edgeMeasure π := by
  have h := Measure.infinitePi_map_piCongrLeft
    (μ := fun e : Sym2 V => bernoulliMeasure (True : Prop) (False : Prop) (π e)) ep
  have hfamilies : (fun i : Sym2 V =>
      bernoulliMeasure (True : Prop) (False : Prop) (π (ep i)))
      = fun i => bernoulliMeasure (True : Prop) (False : Prop) (π i) := by
    funext i
    rw [hπ]
  rw [hfamilies] at h
  have hmap : (fun ω : Config V => fun e => ω (ep.symm e))
      = ⇑(MeasurableEquiv.piCongrLeft (fun _ : Sym2 V => Prop) ep) := by
    funext ω e
    conv_rhs => rw [piCongrLeft_apply_eq (e := ep) (x := ω) (j := e)]
  rw [hmap, edgeMeasure_eq_infinitePi π]
  exact h

/-- Invariance of the independent-edge law under the point reflection. -/
theorem sym2Refl_symm (y : Lat d) : (sym2Refl y).symm = sym2Refl y := rfl

theorem edgeMeasure_map_refl (π : Sym2 (Lat d) → unitInterval) (y : Lat d)
    (hπ : ∀ e, π (sym2Refl y e) = π e) :
    (edgeMeasure π).map (reflConfig y) = edgeMeasure π := by
  have hcfg : reflConfig (d := d) y
      = fun ω : Config (Lat d) => fun e => ω ((sym2Refl y).symm e) := by
    funext ω e
    rw [reflConfig_apply, sym2Refl_symm, sym2Refl_apply]
  rw [hcfg]
  exact edgeMeasure_map_perm π (sym2Refl y) hπ

/-! ## 3. The source model: the truncated kernel and law are reflection invariant -/

/-- The truncated kernel is invariant under the point reflection, because it is a radial
function of `‖x - z‖` and `‖(y-x) - (y-z)‖ = ‖z - x‖`. -/
theorem cutKernel_refl (M : SourceModelData) (r : ℝ) (y : M.V) (e : Sym2 M.V) :
    M.cutKernel r (sym2Refl y e) = M.cutKernel r e := by
  rw [sym2Refl_apply]
  induction e using Sym2.ind with
  | h x z =>
    rw [Sym2.map_mk]
    simp only [SourceModelData.cutKernel, cutRadialSym, radialSym_mk, SourceNormData.dist,
      reflSite_apply, toVec_sub]
    by_cases hxz : x = z
    · subst hxz
      simp
    · have hne : y - x ≠ y - z := by
        intro hh
        exact hxz (by
          have := congrFun hh
          funext i
          have hi := this i
          simp only [Pi.sub_apply] at hi
          omega)
      rw [ite_eq_right hxz, ite_eq_right hne]
      congr 1
      have hv : toVec y - toVec x - (toVec y - toVec z)
          = -(toVec x - toVec z) := by
        abel
      rw [hv, SourceNormData.ρ_neg]

/-- The edge-open probability of the truncated law is invariant under the point
reflection. -/
theorem cutEdgeProb_refl (M : SourceModelData) (r : ℝ) (y : M.V) (e : Sym2 M.V) :
    bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit
        (sym2Refl y e) =
      bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit e := by
  apply Subtype.ext
  rw [bernoulliEdgeProb_coe, bernoulliEdgeProb_coe, cutKernel_refl]

/-- **The truncated law is invariant under the point reflection `x ↦ y - x`.** -/
theorem cutLaw_map_reflConfig (M : SourceModelData) (r : ℝ) (y : M.V) :
    (M.cutLaw r).map (reflConfig (d := M.d) y) = M.cutLaw r := by
  rw [SourceModelData.cutLaw, longRangeMeasure]
  exact edgeMeasure_map_refl _ y (fun e => cutEdgeProb_refl M r y e)

/-! ## 4. The reflection is a graph isomorphism and exchanges the clusters -/

theorem reflConfig_mem {y : Lat d} {ω : Config (Lat d)} {u v : Lat d}
    (h : s(u, v) ∈ ω) : s(reflSite y u, reflSite y v) ∈ reflConfig y ω := by
  have hmap : Sym2.map (reflSite y) s(reflSite y u, reflSite y v) = s(u, v) := by
    rw [Sym2.map_mk]
    simp
  change ω (Sym2.map (reflSite y) s(reflSite y u, reflSite y v))
  rw [hmap]
  exact h

/-- The point reflection as a graph homomorphism from the open graph of `ω` to that of
`reflConfig y ω`, with vertex map `x ↦ y - x`. -/
def reflHom (y : Lat d) (ω : Config (Lat d)) :
    (openGraph ω) →g (openGraph (reflConfig y ω)) where
  toFun u := reflSite y u
  map_rel' := by
    intro u v huv
    rw [openGraph_adj] at huv ⊢
    refine ⟨?_, reflConfig_mem huv.2⟩
    intro hc
    exact huv.1 (reflSite_injective y hc)

/-- The point reflection preserves connectivity. -/
theorem connects_reflConfig {y : Lat d} {ω : Config (Lat d)} {u v : Lat d}
    (h : Connects ω u v) : Connects (reflConfig y ω) (reflSite y u) (reflSite y v) :=
  SimpleGraph.Reachable.map (reflHom y ω) h

/-- The point reflection is an isomorphism of the open graphs. -/
theorem connects_reflConfig_iff (y : Lat d) (ω : Config (Lat d)) (u v : Lat d) :
    Connects (reflConfig y ω) (reflSite y u) (reflSite y v) ↔ Connects ω u v := by
  constructor
  · intro h
    have hb : Connects (reflConfig y (reflConfig y ω)) (reflSite y (reflSite y u))
        (reflSite y (reflSite y v)) := connects_reflConfig h
    rw [reflConfig_involutive y ω] at hb
    simpa using hb
  · exact connects_reflConfig

/-- **The reflection exchanges the clusters**: the cluster of `y - x` in the reflected
configuration is the reflected cluster of `x`.  In particular `K_y(ρ_y ω) = ρ_y '' K_0(ω)`. -/
theorem cluster_reflConfig (y : Lat d) (ω : Config (Lat d)) (x : Lat d) :
    cluster (reflConfig y ω) (reflSite y x) = reflSite y '' cluster ω x := by
  ext w
  rw [mem_cluster_iff, Set.mem_image]
  constructor
  · intro hw
    have hb : Connects (reflConfig y (reflConfig y ω)) (reflSite y (reflSite y x))
        (reflSite y w) := connects_reflConfig hw
    rw [reflConfig_involutive y ω] at hb
    have hx : reflSite y (reflSite y x) = x := by
      simp only [reflSite_apply]
      abel
    rw [hx] at hb
    exact ⟨reflSite y w, (mem_cluster_iff).mpr hb, by simp⟩
  · rintro ⟨z, hz, rfl⟩
    exact connects_reflConfig ((mem_cluster_iff).mp hz)

end PercLib.CriticalLRP.I58FluxTransport

set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.I58FluxTransport.edgeMeasure_map_perm
#print axioms PercLib.CriticalLRP.I58FluxTransport.cutKernel_refl
#print axioms PercLib.CriticalLRP.I58FluxTransport.cutLaw_map_reflConfig
#print axioms PercLib.CriticalLRP.I58FluxTransport.connects_reflConfig_iff
#print axioms PercLib.CriticalLRP.I58FluxTransport.cluster_reflConfig
