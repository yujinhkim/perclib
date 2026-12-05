/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

# Lemma I.5.8 (Hutchcroft, arXiv:2508.18807v1), first mass-transport step

Source: PDF p. 58, proof of Lemma I.5.8 (`lem:gyration_derivative2`), first two displays:

    d/dr E_r[ Σ_{x∈K} ⟨x,u⟩² ]
      = β_c |J'(r)| · E_r[ Σ_{x∈K} Σ_{y∈B_r(x)} 1(y∉K) Σ_{z∈K_y} ⟨z,u⟩² ]
      = β_c |J'(r)| · E_r[ Σ_{x∈K} Σ_{y∈B_r}     1(y∉K) Σ_{z∈K_y} ⟨z-x,u⟩² ]

> "where the second equality follows by using the mass-transport principle to exchange
>  the roles of `0` and `x`."

This file proves that second equality **exactly**, for an arbitrary translation-invariant
law on the configuration space of `Z^d`, an arbitrary displacement weight `χ` (the ball
`B_r`; no finiteness of the ball is required) and an arbitrary nonnegative spatial weight
`Q` (for the second spatial moment, `Q z = ⟨z,u⟩²`), as an identity in `ℝ≥0∞` (so no
summability hypothesis is needed).

The proof is *not* an independence/mass-transport statement about the cluster: it is the
per-`x` change of variables `ω ↦ shiftConfig x ω` (translation invariance of the law),
the one-dimensional cancellation `1(0↔-x)·1(w↮-x) = 1(0↔-x)·1(w↮0)` (a product of
indicators, valid pointwise), and the shear `(x,z) ↦ (-x, z-x)` of the double cluster sum.

Main results (all `#print axioms`-checked at the end of the file):

* `lintegral_fluxA_eq_fluxB` — the source's step `B_r(x) ↩ B_r`, `⟨z,u⟩² ↦ ⟨z-x,u⟩²`.
* `cutLaw_lintegral_fluxA_eq_fluxB` — the same at the genuine cutoff law `M.cutLaw r` of
  an arbitrary normalized `SourceModelData`, with the actual ball `B_r = {y | ρ y ≤ r}`
  of the source norm and the actual weight `⟨z,u⟩²`.
* `ballWeight_closed_eq_strict_of_not_attained` — off the attained radii the closed and
  strict balls define the same displacement weight, so the transported identity is
  insensitive to the closed-vs-strict convention there.

## Why this replaces the "root-blind" transport package

`VolumeMoments/I58Nonvacuity.lean` shows that the abstract finite-model form of the
transport layer (a finite configuration space with one finite cluster map `K` whose pair
function is invariant under *all* lattice translations) is unsatisfiable for `d ≥ 1`.
The identity below is the faithful form: the invariance used is the translation
invariance of the *law* (`μ.map (shiftConfig t) = μ`), and the `x`-dependency is carried
by the re-rooted configuration `shiftConfig x ω`, never by a translation invariance
hypothesis on a finite cluster.

## Erratum recorded, not hidden

The source states the identity for all `r ≥ 1`, and its right-hand side contains the ball
counts `|B_r| = #{y | ρ y ≤ r}` and `Σ_{y∈B_r} ⟨y,u⟩²`, which are step functions of `r`
with jumps at the *attained radii* `{ρ y | y ≠ 0}` (a countable, hence null, set).  The
identity proved here is uniform in the displacement weight `χ`, hence holds for the
closed ball, for the strict ball `{ρ y < r}`, and at every radius; the off-corner /
closed-vs-strict distinction for the *differentiated* statement (I.5.2) is therefore
located exactly in the choice of the displacement weight `χ`, not in this transport step.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58Transport.Basic
public import PercLib.CriticalLRP.Analysis.Cutoff.Translation

/-!
# Lemma I.5.8: the first mass-transport step, proved on the infinite-lattice law
-/

@[expose] public section

noncomputable section

open MeasureTheory Measure
open scoped ENNReal

namespace PercLib.CriticalLRP.I58FluxTransport

open PercLib.CriticalLRP.Orchestration

variable {d : ℕ}

/-! ## 1. Elementary facts about the connection indicators -/

theorem indC_eq_one_of {a b : Lat d} {ω : Config (Lat d)} (h : Connects ω a b) :
    indC a b ω = 1 := by
  classical
  simp only [indC, configIndicator, Set.indicator_apply, Set.mem_ofPred_eq]
  simp [h]

theorem indC_eq_zero_of {a b : Lat d} {ω : Config (Lat d)} (h : ¬ Connects ω a b) :
    indC a b ω = 0 := by
  classical
  simp only [indC, configIndicator, Set.indicator_apply, Set.mem_ofPred_eq]
  simp [h]

theorem indN_eq_zero_of {a b : Lat d} {ω : Config (Lat d)} (h : Connects ω a b) :
    indN a b ω = 0 := by
  classical
  simp only [indN, configIndicator, Set.indicator_apply, Set.mem_ofPred_eq]
  simp [h]

theorem indN_eq_one_of {a b : Lat d} {ω : Config (Lat d)} (h : ¬ Connects ω a b) :
    indN a b ω = 1 := by
  classical
  simp only [indN, configIndicator, Set.indicator_apply, Set.mem_ofPred_eq]
  simp [h]

theorem indC_comm (a b : Lat d) : indC a b = indC b a := by
  funext ω
  by_cases h : Connects ω a b
  · rw [indC_eq_one_of h, indC_eq_one_of (connects_symm h)]
  · rw [indC_eq_zero_of h, indC_eq_zero_of (fun hh => h (connects_symm hh))]

/-- **The decisive cancellation of the transport step.**  Given `0 ↔ -x`, the sites `w`
and `-x` are connected exactly when `w` and `0` are, so `1(w ↮ -x)` and `1(w ↮ 0)` agree;
without that connection both products vanish. -/
theorem indC_mul_indN_collapse (x w : Lat d) (ω : Config (Lat d)) :
    indC 0 (-x) ω * indN w (-x) ω = indC 0 (-x) ω * indN w 0 ω := by
  by_cases h : Connects ω 0 (-x)
  · have hiff : Connects ω w (-x) ↔ Connects ω w 0 := by
      constructor
      · intro hw
        exact connects_trans hw (connects_symm h)
      · intro hw
        exact connects_trans hw h
    rw [indC_eq_one_of h]
    by_cases hw : Connects ω w (-x)
    · rw [indN_eq_zero_of hw, indN_eq_zero_of (hiff.mp hw)]
    · rw [indN_eq_one_of hw, indN_eq_one_of (fun hh => hw (hiff.mpr hh))]
  · simp only [indC_eq_zero_of h, zero_mul]

theorem indC_mul_indN_collapse_nested (x w : Lat d) (A : ℝ≥0∞) (ω : Config (Lat d)) :
    indC 0 (-x) ω * (indN w (-x) ω * A) = indC 0 (-x) ω * (indN w 0 ω * A) := by
  rw [← mul_assoc, ← mul_assoc, indC_mul_indN_collapse]

/-! ## 2. The per-`(x,w,z)` transport identity -/

/-- Translation invariance of the law, applied to a single summand. -/
theorem lintegral_termA_shift (μ : Measure (Config (Lat d)))
    (hμ : ∀ t : Lat d, μ.map (shiftConfig t) = μ)
    (Q : Lat d → ℝ≥0∞) (x w z : Lat d) :
    ∫⁻ ω, termA Q x w z ω ∂μ = ∫⁻ ω, termA Q x w z (shiftConfig x ω) ∂μ := by
  conv_lhs => rw [← hμ x]
  rw [lintegral_map (measurable_termA Q x w z) (measurable_shiftConfig x)]

/-- **The per-term identity** behind the source's "exchange the roles of `0` and `x`":
the `x`-anchored disconnection `1(x+w ↮ 0)` and the absolute weight `Q z` become the
origin-anchored disconnection `1(w ↮ 0)` and the root-relative weight `Q (z-x)`. -/
theorem lintegral_termA_eq (μ : Measure (Config (Lat d)))
    (hμ : ∀ t : Lat d, μ.map (shiftConfig t) = μ)
    (Q : Lat d → ℝ≥0∞) (x w z : Lat d) :
    ∫⁻ ω, termA Q x w z ω ∂μ = ∫⁻ ω, termB Q (-x) w (z - x) ω ∂μ := by
  rw [lintegral_termA_shift μ hμ Q x w z]
  refine lintegral_congr fun ω => ?_
  have e1 : (0 : Lat d) - x = -x := by abel
  have e2 : x - x = (0 : Lat d) := by abel
  have e3 : x + w - x = w := by abel
  have e4 : z - x - (-x) = z := by abel
  have hc : indC (-x) 0 ω = indC 0 (-x) ω := congrFun (indC_comm (-x) 0) ω
  simp only [termA, termB, indC_shift, indN_shift, e1, e2, e3, e4]
  rw [hc, indC_mul_indN_collapse_nested]

/-! ## 3. The shear of the double cluster sum -/

/-- The shear `(x, z) ↦ (-x, z - x)` of the double cluster sum: the reindexing behind the
source's "exchange the roles of `0` and `x`".  It is an involution of `Z^d × Z^d`. -/
def shearPair (G : Type*) [AddCommGroup G] : G × G ≃ G × G where
  toFun p := (-p.1, p.2 - p.1)
  invFun p := (-p.1, p.2 - p.1)
  left_inv := by
    rintro ⟨x, z⟩
    simp only [Prod.mk.injEq, neg_neg, true_and]
    abel
  right_inv := by
    rintro ⟨x, z⟩
    simp only [Prod.mk.injEq, neg_neg, true_and]
    abel

@[simp] theorem shearPair_apply (G : Type*) [AddCommGroup G] (p : G × G) :
    shearPair G p = (-p.1, p.2 - p.1) := rfl

/-! ## 4. The flux identity -/

theorem measurable_rowA (χ Q : Lat d → ℝ≥0∞) (x : Lat d) :
    Measurable (fun ω => ∑' w, ∑' z, χ w * termA Q x w z ω) :=
  Measurable.tsum fun w =>
    Measurable.tsum fun z => measurable_const.mul (measurable_termA Q x w z)

theorem measurable_rowA' (χ Q : Lat d → ℝ≥0∞) (x w : Lat d) :
    Measurable (fun ω => ∑' z, χ w * termA Q x w z ω) :=
  Measurable.tsum fun z => measurable_const.mul (measurable_termA Q x w z)

theorem measurable_rowB (χ Q : Lat d → ℝ≥0∞) (x : Lat d) :
    Measurable (fun ω => ∑' w, ∑' z, χ w * termB Q x w z ω) :=
  Measurable.tsum fun w =>
    Measurable.tsum fun z => measurable_const.mul (measurable_termB Q x w z)

theorem measurable_rowB' (χ Q : Lat d → ℝ≥0∞) (x w : Lat d) :
    Measurable (fun ω => ∑' z, χ w * termB Q x w z ω) :=
  Measurable.tsum fun z => measurable_const.mul (measurable_termB Q x w z)

/-- Expansion of the anchored flux into one integral per `(x,w,z)`. -/
theorem lintegral_fluxA_expand (μ : Measure (Config (Lat d)))
    (χ Q : Lat d → ℝ≥0∞) :
    ∫⁻ ω, fluxA χ Q ω ∂μ = ∑' x, ∑' w, ∑' z, χ w * ∫⁻ ω, termA Q x w z ω ∂μ := by
  have s1 : ∫⁻ ω, fluxA χ Q ω ∂μ
      = ∑' x, ∫⁻ ω, (∑' w, ∑' z, χ w * termA Q x w z ω) ∂μ :=
    lintegral_tsum (f := fun x ω => ∑' w, ∑' z, χ w * termA Q x w z ω)
      (hf := fun x => (measurable_rowA χ Q x).aemeasurable)
  rw [s1]
  refine tsum_congr fun x => ?_
  have s2 : ∫⁻ ω, (∑' w, ∑' z, χ w * termA Q x w z ω) ∂μ
      = ∑' w, ∫⁻ ω, (∑' z, χ w * termA Q x w z ω) ∂μ :=
    lintegral_tsum (f := fun w ω => ∑' z, χ w * termA Q x w z ω)
      (hf := fun w => (measurable_rowA' χ Q x w).aemeasurable)
  rw [s2]
  refine tsum_congr fun w => ?_
  have s3 : ∫⁻ ω, (∑' z, χ w * termA Q x w z ω) ∂μ
      = ∑' z, ∫⁻ ω, χ w * termA Q x w z ω ∂μ :=
    lintegral_tsum (f := fun z ω => χ w * termA Q x w z ω)
      (hf := fun z => (measurable_const.mul (measurable_termA Q x w z)).aemeasurable)
  rw [s3]
  exact tsum_congr fun z => lintegral_const_mul (χ w) (measurable_termA Q x w z)

/-- Expansion of the transported flux into one integral per `(x,w,z)`. -/
theorem lintegral_fluxB_expand (μ : Measure (Config (Lat d)))
    (χ Q : Lat d → ℝ≥0∞) :
    ∫⁻ ω, fluxB χ Q ω ∂μ = ∑' x, ∑' w, ∑' z, χ w * ∫⁻ ω, termB Q x w z ω ∂μ := by
  have s1 : ∫⁻ ω, fluxB χ Q ω ∂μ
      = ∑' x, ∫⁻ ω, (∑' w, ∑' z, χ w * termB Q x w z ω) ∂μ :=
    lintegral_tsum (f := fun x ω => ∑' w, ∑' z, χ w * termB Q x w z ω)
      (hf := fun x => (measurable_rowB χ Q x).aemeasurable)
  rw [s1]
  refine tsum_congr fun x => ?_
  have s2 : ∫⁻ ω, (∑' w, ∑' z, χ w * termB Q x w z ω) ∂μ
      = ∑' w, ∫⁻ ω, (∑' z, χ w * termB Q x w z ω) ∂μ :=
    lintegral_tsum (f := fun w ω => ∑' z, χ w * termB Q x w z ω)
      (hf := fun w => (measurable_rowB' χ Q x w).aemeasurable)
  rw [s2]
  refine tsum_congr fun w => ?_
  have s3 : ∫⁻ ω, (∑' z, χ w * termB Q x w z ω) ∂μ
      = ∑' z, ∫⁻ ω, χ w * termB Q x w z ω ∂μ :=
    lintegral_tsum (f := fun z ω => χ w * termB Q x w z ω)
      (hf := fun z => (measurable_const.mul (measurable_termB Q x w z)).aemeasurable)
  rw [s3]
  exact tsum_congr fun z => lintegral_const_mul (χ w) (measurable_termB Q x w z)

/-- **The source's first mass-transport step**, in unconditional `ℝ≥0∞` form: the flux with
the `x`-anchored ball and the absolute weight equals the flux with the origin-anchored ball
and the root-relative weight. -/
theorem lintegral_fluxA_eq_fluxB (μ : Measure (Config (Lat d)))
    (hμ : ∀ t : Lat d, μ.map (shiftConfig t) = μ)
    (χ Q : Lat d → ℝ≥0∞) :
    ∫⁻ ω, fluxA χ Q ω ∂μ = ∫⁻ ω, fluxB χ Q ω ∂μ := by
  rw [lintegral_fluxA_expand μ χ Q, lintegral_fluxB_expand μ χ Q]
  have key : ∑' x, ∑' w, ∑' z, χ w * ∫⁻ ω, termA Q x w z ω ∂μ
      = ∑' x, ∑' w, ∑' z, χ w * ∫⁻ ω, termB Q x w z ω ∂μ := by
    simp only [lintegral_termA_eq μ hμ Q]
    rw [ENNReal.tsum_comm
      (f := fun x w => ∑' z, χ w * ∫⁻ ω, termB Q (-x) w (z - x) ω ∂μ)]
    rw [ENNReal.tsum_comm
      (f := fun x w => ∑' z, χ w * ∫⁻ ω, termB Q x w z ω ∂μ)]
    refine tsum_congr fun w => ?_
    calc ∑' x, ∑' z, χ w * ∫⁻ ω, termB Q (-x) w (z - x) ω ∂μ
        = ∑' p : Lat d × Lat d, χ w * ∫⁻ ω, termB Q (-p.1) w (p.2 - p.1) ω ∂μ :=
          (ENNReal.tsum_prod' (f := fun p : Lat d × Lat d =>
            χ w * ∫⁻ ω, termB Q (-p.1) w (p.2 - p.1) ω ∂μ)).symm
      _ = ∑' p : Lat d × Lat d,
            (fun q : Lat d × Lat d => χ w * ∫⁻ ω, termB Q q.1 w q.2 ω ∂μ)
              (shearPair (Lat d) p) := by
          refine tsum_congr fun p => ?_
          simp only [shearPair_apply]
      _ = ∑' q : Lat d × Lat d, χ w * ∫⁻ ω, termB Q q.1 w q.2 ω ∂μ :=
          Equiv.tsum_eq (shearPair (Lat d))
            (fun q : Lat d × Lat d => χ w * ∫⁻ ω, termB Q q.1 w q.2 ω ∂μ)
      _ = ∑' x, ∑' z, χ w * ∫⁻ ω, termB Q x w z ω ∂μ :=
          ENNReal.tsum_prod' (f := fun p : Lat d × Lat d =>
            χ w * ∫⁻ ω, termB Q p.1 w p.2 ω ∂μ)
  rw [key]

/-! ## 5. The identity at the source model's cutoff law

The displacement weight is the genuine ball `B_r = {y | ρ y ≤ r}` of the source norm
(written as an `ℝ≥0∞`-valued weight, so no finiteness of the ball is needed), and the
spatial weight is the genuine `⟨z,u⟩²`. -/

/-- **Lemma I.5.8's first transport step at the actual cutoff law** `M.cutLaw r` of an
arbitrary normalized source model: the `x`-anchored ball `B_r(x)` and the absolute weight
`⟨z,u⟩²` may be replaced by the origin-anchored ball `B_r` and the root-relative weight
`⟨z-x,u⟩²`. -/
theorem cutLaw_lintegral_fluxA_eq_fluxB (M : SourceModelData) (r : ℝ)
    (u : Fin M.d → ℝ) :
    ∫⁻ ω, fluxA (d := M.d) (ballWeight M.S.ρ r) (qWeight u) ω ∂(M.cutLaw r)
      = ∫⁻ ω, fluxB (d := M.d) (ballWeight M.S.ρ r) (qWeight u) ω ∂(M.cutLaw r) :=
  lintegral_fluxA_eq_fluxB (μ := M.cutLaw r) (fun t => M.cutLaw_map_shiftConfig r t)
    (ballWeight M.S.ρ r) (qWeight u)

/-- The same identity with the strict ball `{y | ρ y < r}`; the two displacement weights
coincide off the attained radii (`ballWeight_closed_eq_strict_of_not_attained`). -/
theorem cutLaw_lintegral_fluxA_eq_fluxB_strictBall (M : SourceModelData) (r : ℝ)
    (u : Fin M.d → ℝ) :
    ∫⁻ ω, fluxA (d := M.d) (fun w => if M.S.ρ (fun i => (w i : ℝ)) < r then 1 else 0)
        (qWeight u) ω ∂(M.cutLaw r)
      = ∫⁻ ω, fluxB (d := M.d) (fun w => if M.S.ρ (fun i => (w i : ℝ)) < r then 1 else 0)
        (qWeight u) ω ∂(M.cutLaw r) :=
  lintegral_fluxA_eq_fluxB (μ := M.cutLaw r) (fun t => M.cutLaw_map_shiftConfig r t) _ _

/-! ## 6. The off-corner (closed vs strict) statement -/

/-- Off the attained radii the closed and strict balls give the same displacement weight,
so the transported identity is insensitive to the closed-vs-strict convention there. -/
theorem ballWeight_closed_eq_strict_of_not_attained (ρ : (Fin d → ℝ) → ℝ) {r : ℝ}
    (h : ∀ y : Lat d, ρ (fun i => (y i : ℝ)) ≠ r) (w : Lat d) :
    ballWeight ρ r w = (if ρ (fun i => (w i : ℝ)) < r then 1 else 0) := by
  have hw : ρ (fun i => (w i : ℝ)) ≠ r := h w
  unfold ballWeight
  by_cases hle : ρ (fun i => (w i : ℝ)) ≤ r
  · simp only [hle, lt_of_le_of_ne hle hw, ite_true]
  · have hlt : ¬ ρ (fun i => (w i : ℝ)) < r := fun hlt => hle (le_of_lt hlt)
    simp only [hle, hlt, ite_false]

/-- The attained radii `{ρ y | y ≠ 0}` are countable, hence a null set of radii: the
closed-vs-strict discrepancy of Lemma I.5.8 sits on a Lebesgue-null set. -/
theorem attainedRadii_countable (ρ : (Fin d → ℝ) → ℝ) :
    (Set.range fun y : Lat d => ρ (fun i => (y i : ℝ))).Countable :=
  Set.countable_range _

/-! ## 7. The attained radii are Lebesgue-null -/

/-- The set of radii attained by a lattice site (`{ρ y | y ≠ 0}`) is countable, hence a
Lebesgue-null set of radii: the closed-vs-strict discrepancy of Lemma I.5.8 sits on a null
set. -/
theorem volume_attainedRadii (ρ : (Fin d → ℝ) → ℝ) :
    volume (Set.range fun y : Lat d => ρ (fun i => (y i : ℝ))) = 0 :=
  (Set.countable_range _).measure_zero volume

/-- At almost every radius the closed ball and the strict ball produce the *same*
displacement weight, so the transported identity of Lemma I.5.8 is insensitive to the
closed-vs-strict convention at almost every radius. -/
theorem ae_ballWeight_closed_eq_strict (ρ : (Fin d → ℝ) → ℝ) :
    ∀ᵐ r ∂(volume : Measure ℝ),
      ballWeight (d := d) ρ r = fun w => if ρ (fun i => (w i : ℝ)) < r then 1 else 0 := by
  have hmem : ∀ᵐ r ∂(volume : Measure ℝ),
      r ∉ Set.range (fun y : Lat d => ρ (fun i => (y i : ℝ))) := by
    rw [MeasureTheory.ae_iff]
    convert volume_attainedRadii (d := d) ρ using 2
    ext a
    simp
  filter_upwards [hmem] with r hr
  funext w
  exact ballWeight_closed_eq_strict_of_not_attained (d := d) ρ (fun y hy => hr ⟨y, hy⟩) w

end PercLib.CriticalLRP.I58FluxTransport

set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.I58FluxTransport.lintegral_fluxA_eq_fluxB
#print axioms PercLib.CriticalLRP.I58FluxTransport.cutLaw_lintegral_fluxA_eq_fluxB
#print axioms PercLib.CriticalLRP.I58FluxTransport.cutLaw_lintegral_fluxA_eq_fluxB_strictBall
#print axioms PercLib.CriticalLRP.I58FluxTransport.ballWeight_closed_eq_strict_of_not_attained
#print axioms PercLib.CriticalLRP.I58FluxTransport.attainedRadii_countable
#print axioms PercLib.CriticalLRP.I58FluxTransport.volume_attainedRadii
#print axioms PercLib.CriticalLRP.I58FluxTransport.ae_ballWeight_closed_eq_strict
