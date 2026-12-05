/-
Counterexample to the literal two-alternative display in Lemma I.5.10.
Original formalization, integrated from an independently checked packet.
-/

module

public import PercLib.CriticalLRP.Orchestration.Defs
public import PercLib.CriticalLRP.Orchestration.ModelWitness.Defs
public import PercLib.Models.Line
public import PercLib.Percolation.Bond.Transport
public import PercLib.Probability.Transport.Reindexing

/-!
# A source cutoff counterexample to the literal I.5.10 display

The normalized one-dimensional source-model witness at cutoff radius three is
exactly nearest-neighbour percolation on the integer line. At `(0,2,3,1)`, a
small edge parameter makes the squared four-point mass larger than any fixed
constant times either printed alternative.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

noncomputable section

open MeasureTheory Set PercLib.Probability PercLib.Percolation.Bond
open scoped ENNReal NNReal

namespace PercLib.CriticalLRP.I510Cutoff

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.Orchestration.Witness

/-- The coordinate bijection between the integer line and one-dimensional lattice vectors. -/
def vertexEquiv : ℤ ≃ (Fin 1 → ℤ) where
  toFun a := fun _ => a
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := by
    funext i
    exact congrArg x (Subsingleton.elim 0 i)

/-- The integer represented by a one-dimensional lattice vector. -/
def vertex (a : ℤ) : Fin 1 → ℤ := vertexEquiv a

set_option linter.flexible false in
/-- Distances between embedded integers under the normalized witness norm. -/
theorem sourceWitness_dist_vertex (α : ℝ) (hα : 0 < α) (a b : ℤ) :
    (sourceModelWitness 1 le_rfl α hα).S.dist (vertex a) (vertex b) =
      2 * |(a : ℝ) - (b : ℝ)| := by
  simp [SourceNormData.dist, sourceModelWitness, sourceNormWitness, toVec,
    vertex, vertexEquiv, Real.norm_eq_abs, Pi.norm_def]
  exact congrArg abs (Int.cast_sub a b)

/-- The underlying non-dependent form of the source cutoff kernel at radius three. -/
def cutoffKernel (α : ℝ) (hα : 0 < α) : Sym2 (Fin 1 → ℤ) → ℝ :=
  radialSym (sourceModelWitness 1 le_rfl α hα).S
    (FiniteVolume.cutoffProfile (sourceModelWitness 1 le_rfl α hα).K 3)

/-- This is literally `SourceModelData.cutKernel` for the one-dimensional witness. -/
theorem cutoffKernel_eq_source (α : ℝ) (hα : 0 < α) :
    cutoffKernel α hα = fun e => (sourceModelWitness 1 le_rfl α hα).cutKernel 3 e :=
  rfl

/-- Nonnegativity of the normalized source cutoff kernel. -/
theorem cutoffKernel_nonneg (α : ℝ) (hα : 0 < α) :
    ∀ e, 0 ≤ cutoffKernel α hα e :=
  radialSym_nonneg _ (fun _s hs =>
    cutoffProfile_nonneg_on (sourceModelWitness 1 le_rfl α hα).K_antitone hs)

/-- The source cutoff edge law pulled back to the integer coordinate. -/
def cutoffProfile (α : ℝ) (hα : 0 < α) (β : ℝ≥0) : Sym2 ℤ → unitInterval :=
  fun e => bernoulliEdgeProb (cutoffKernel α hα) (cutoffKernel_nonneg α hα) β
    (Sym2.map vertexEquiv e)

/-- At radius three the cutoff lattice kernel is supported exactly on unit bonds. -/
theorem cutKernel_vertex (α : ℝ) (hα : 0 < α) (a b : ℤ) (hab : a ≠ b) :
    cutoffKernel α hα s(vertex a, vertex b) =
      if |b - a| = 1 then cutoffKernel α hα s(vertex 0, vertex 1) else 0 := by
  have hv : vertex a ≠ vertex b := by
    intro h
    apply hab
    exact vertexEquiv.injective h
  by_cases hunit : |b - a| = 1
  · have hreal : |(a : ℝ) - (b : ℝ)| = 1 := by
      rw [abs_sub_comm]
      exact_mod_cast hunit
    have hdist : (sourceModelWitness 1 le_rfl α hα).S.dist (vertex a) (vertex b) =
        (sourceModelWitness 1 le_rfl α hα).S.dist (vertex 0) (vertex 1) := by
      rw [sourceWitness_dist_vertex, sourceWitness_dist_vertex, hreal]
      norm_num
    rw [ite_eq_left hunit]
    change (if vertex a = vertex b then 0 else
      FiniteVolume.cutoffProfile (sourceModelWitness 1 le_rfl α hα).K 3
        ((sourceModelWitness 1 le_rfl α hα).S.dist (vertex a) (vertex b))) =
      FiniteVolume.cutoffProfile (sourceModelWitness 1 le_rfl α hα).K 3
        ((sourceModelWitness 1 le_rfl α hα).S.dist (vertex 0) (vertex 1))
    rw [ite_eq_right hv, hdist]
  · have hpos : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hab))
    have htwo : (2 : ℤ) ≤ |b - a| := by omega
    have hreal : (2 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
      rw [abs_sub_comm]
      exact_mod_cast htwo
    have hdist : 3 < (sourceModelWitness 1 le_rfl α hα).S.dist
        (vertex a) (vertex b) := by
      rw [sourceWitness_dist_vertex]
      nlinarith
    rw [ite_eq_right hunit]
    change (if vertex a = vertex b then 0 else
      FiniteVolume.cutoffProfile (sourceModelWitness 1 le_rfl α hα).K 3
        ((sourceModelWitness 1 le_rfl α hα).S.dist (vertex a) (vertex b))) = 0
    rw [ite_eq_right hv, FiniteVolume.cutoffProfile_of_lt hdist]

/-- At cutoff three, the explicit source law is homogeneous nearest-neighbour percolation. -/
theorem cutoffProfile_apply (α : ℝ) (hα : 0 < α) (β : ℝ≥0) (a b : ℤ)
    (hab : a ≠ b) :
    cutoffProfile α hα β s(a, b) =
      if |b - a| = 1 then cutoffProfile α hα β s(0, 1) else 0 := by
  change bernoulliEdgeProb (cutoffKernel α hα) (cutoffKernel_nonneg α hα) β
      s(vertex a, vertex b) =
    if |b - a| = 1 then bernoulliEdgeProb (cutoffKernel α hα)
      (cutoffKernel_nonneg α hα) β s(vertex 0, vertex 1) else 0
  apply Subtype.ext
  simp only [bernoulliEdgeProb_coe]
  rw [cutKernel_vertex α hα a b hab]
  split_ifs with h
  · rfl
  · simp

/-- The normalized witness profile is strictly smaller at radius three than at radius two. -/
theorem sourceWitness_K_three_lt_two (α : ℝ) (hα : 0 < α) :
    (sourceModelWitness 1 le_rfl α hα).K 3 <
      (sourceModelWitness 1 le_rfl α hα).K 2 := by
  simp only [sourceModelWitness]
  exact div_lt_div_of_pos_right
    (Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by linarith)) (by positivity)

/-- The unit bonds have strictly positive intensity at cutoff radius three. -/
theorem cutKernel_unit_pos (α : ℝ) (hα : 0 < α) :
    0 < cutoffKernel α hα s(vertex 0, vertex 1) := by
  have hv : vertex (0 : ℤ) ≠ vertex 1 := vertexEquiv.injective.ne (by norm_num)
  have hdist : (sourceModelWitness 1 le_rfl α hα).S.dist (vertex 0) (vertex 1) = 2 := by
    rw [sourceWitness_dist_vertex]
    norm_num
  change 0 < if vertex (0 : ℤ) = vertex 1 then 0 else
    FiniteVolume.cutoffProfile (sourceModelWitness 1 le_rfl α hα).K 3
      ((sourceModelWitness 1 le_rfl α hα).S.dist (vertex 0) (vertex 1))
  rw [ite_eq_right hv, FiniteVolume.cutoffProfile_of_le (by rw [hdist]; norm_num), hdist]
  linarith [sourceWitness_K_three_lt_two α hα]

/-- Every non-unit subcritical bond probability is realized at a genuine intensity. -/
theorem exists_cutoffProfile_eq (α : ℝ) (hα : 0 < α) (t : unitInterval)
    (ht : t < 1) :
    ∃ β : ℝ≥0, cutoffProfile α hα β s(0, 1) = t := by
  let a := cutoffKernel α hα s(vertex 0, vertex 1)
  have ha : 0 < a := cutKernel_unit_pos α hα
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) < 1 := ht
  let β : ℝ≥0 := ⟨-Real.log (1 - (t : ℝ)) / a, by
    exact div_nonneg
      (neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))) ha.le⟩
  refine ⟨β, Subtype.ext ?_⟩
  change 1 - Real.exp (-((β : ℝ) * a)) = (t : ℝ)
  have hβ : (β : ℝ) * a = -Real.log (1 - (t : ℝ)) := by
    dsimp [β]
    change (-Real.log (1 - (t : ℝ)) / a) * a = -Real.log (1 - (t : ℝ))
    field_simp [ha.ne']
  rw [hβ, neg_neg, Real.exp_log (by linarith)]
  ring

/-- An increasing integer path with an explicit upper bound on its vertices. -/
theorem exists_hasse_int_path_bounded (a : ℤ) (n : ℕ) :
    ∃ p : (SimpleGraph.hasse ℤ).Path a (a + n), p.1.length = n ∧
      ∀ v ∈ p.1.support, v ≤ a + n := by
  obtain ⟨p, hlen, hsupp⟩ := PercLib.Percolation.Bond.exists_hasse_nat_path
    (m := 0) (n := n) (Nat.zero_le n)
  let f : SimpleGraph.hasse ℕ →g SimpleGraph.hasse ℤ :=
    { toFun := fun m => a + m
      map_rel' := by
        intro m k h
        simp only [SimpleGraph.hasse_adj, Nat.covBy_iff_add_one_eq] at h
        simp only [SimpleGraph.hasse_adj, Order.covBy_iff_add_one_eq]
        rcases h with h | h <;> omega }
  have hf : Function.Injective f := by
    intro m k h
    dsimp [f] at h
    omega
  have hp := p.2.map hf
  refine ⟨⟨(p.1.map f).copy (by simp [f]) rfl, ?_⟩, ?_, ?_⟩
  · exact (SimpleGraph.Walk.isPath_copy _ _ _).mpr hp
  · simpa using hlen
  · intro v hv
    simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map,
      List.mem_map] at hv
    obtain ⟨m, hm, rfl⟩ := hv
    have hmn := hsupp m hm
    dsimp [f]
    omega

variable (q : Sym2 ℤ → unitInterval) (t : unitInterval)
variable (hq : ∀ a b, a ≠ b → q s(a, b) = if |b - a| = 1 then t else 0)

include hq in
/-- On the integer line, connection from zero to three forces connection to two. -/
theorem conn_zero_two_of_conn_zero_three_ae :
    ∀ᵐ ω ∂law q, ω ∈ conn 0 3 → ω ∈ conn 0 2 := by
  obtain ⟨p2, _hp2len, hp2supp⟩ :
      ∃ p : (SimpleGraph.hasse ℤ).Path 0 2, p.1.length = 2 ∧
        ∀ v ∈ p.1.support, v ≤ 2 := by
    simpa using exists_hasse_int_path_bounded 0 2
  have h23 : (SimpleGraph.hasse ℤ).Adj 2 3 := by
    simp only [SimpleGraph.hasse_adj, Order.covBy_iff_add_one_eq]
    omega
  have h3not : 3 ∉ p2.1.support := by
    intro h
    have := hp2supp 3 h
    omega
  let p3 : (SimpleGraph.hasse ℤ).Path 0 3 :=
    ⟨p2.1.concat h23, p2.2.concat h3not h23⟩
  filter_upwards [PercLib.Models.Line.ae_openGraph_le_hasse_int t q hq] with ω hω h03
  have h3edges :=
    (mem_conn_iff_path_edges_of_le (SimpleGraph.isAcyclic_hasse_of_linearOrder ℤ)
      p3 hω).mp h03
  apply (mem_conn_iff_path_edges_of_le
    (SimpleGraph.isAcyclic_hasse_of_linearOrder ℤ) p2 hω).mpr
  intro e he
  apply h3edges
  have he2 : e ∈ p2.1.edges := by simpa using he
  have he3 : e ∈ p3.1.edges := by
    simp [p3, SimpleGraph.Walk.edges_concat, he2]
  simpa using he3

include hq in
/-- On the integer line, connection from zero to two forces connection to one. -/
theorem conn_zero_one_of_conn_zero_two_ae :
    ∀ᵐ ω ∂law q, ω ∈ conn 0 2 → ω ∈ conn 0 1 := by
  obtain ⟨p1, _hp1len, hp1supp⟩ :
      ∃ p : (SimpleGraph.hasse ℤ).Path 0 1, p.1.length = 1 ∧
        ∀ v ∈ p.1.support, v ≤ 1 := by
    simpa using exists_hasse_int_path_bounded 0 1
  have h12 : (SimpleGraph.hasse ℤ).Adj 1 2 := by
    simp only [SimpleGraph.hasse_adj, Order.covBy_iff_add_one_eq]
    omega
  have h2not : 2 ∉ p1.1.support := by
    intro h
    have := hp1supp 2 h
    omega
  let p2 : (SimpleGraph.hasse ℤ).Path 0 2 :=
    ⟨p1.1.concat h12, p1.2.concat h2not h12⟩
  filter_upwards [PercLib.Models.Line.ae_openGraph_le_hasse_int t q hq] with ω hω h02
  have h2edges :=
    (mem_conn_iff_path_edges_of_le (SimpleGraph.isAcyclic_hasse_of_linearOrder ℤ)
      p2 hω).mp h02
  apply (mem_conn_iff_path_edges_of_le
    (SimpleGraph.isAcyclic_hasse_of_linearOrder ℤ) p1 hω).mpr
  intro e he
  apply h2edges
  have he1 : e ∈ p1.1.edges := by simpa using he
  have he2 : e ∈ p2.1.edges := by
    simp [p2, SimpleGraph.Walk.edges_concat, he1]
  simpa using he2

include hq in
/-- Exact real two-point probabilities for the homogeneous integer line. -/
theorem line_tau_real (a b : ℤ) :
    (tau q a b).toReal = (t : ℝ) ^ (b - a).natAbs := by
  rw [PercLib.Models.Line.tau_eq_pow t q hq]
  simp

include hq in
/-- The `(0,2,3)` three-point event is exactly `0 ↔ 3`. -/
theorem law_three_zero_two_three :
    law q (conn (0 : ℤ) 2 ∩ conn 0 3) = tau q 0 3 := by
  apply measure_congr
  filter_upwards [conn_zero_two_of_conn_zero_three_ae q t hq] with ω hω
  exact propext ⟨fun h => h.2, fun h => ⟨hω h, h⟩⟩

include hq in
/-- The `(0,2,1)` three-point event is exactly `0 ↔ 2`. -/
theorem law_three_zero_two_one :
    law q (conn (0 : ℤ) 2 ∩ conn 0 1) = tau q 0 2 := by
  apply measure_congr
  filter_upwards [conn_zero_one_of_conn_zero_two_ae q t hq] with ω hω
  exact propext ⟨fun h => h.1, fun h => ⟨h, hω h⟩⟩

include hq in
/-- The `(0,3,1)` three-point event is exactly `0 ↔ 3`. -/
theorem law_three_zero_three_one :
    law q (conn (0 : ℤ) 3 ∩ conn 0 1) = tau q 0 3 := by
  apply measure_congr
  filter_upwards [conn_zero_two_of_conn_zero_three_ae q t hq,
    conn_zero_one_of_conn_zero_two_ae q t hq] with ω h32 h21
  exact propext ⟨fun h => h.1, fun h => ⟨h, h21 (h32 h)⟩⟩

include hq in
/-- The four-point event at `(0,2,3,1)` is exactly `0 ↔ 3`. -/
theorem law_four_zero_two_three_one :
    law q (conn (0 : ℤ) 2 ∩ conn 0 3 ∩ conn 0 1) = tau q 0 3 := by
  apply measure_congr
  filter_upwards [conn_zero_two_of_conn_zero_three_ae q t hq,
    conn_zero_one_of_conn_zero_two_ae q t hq] with ω h32 h21
  exact propext ⟨fun h => h.1.2, fun h => ⟨⟨h32 h, h⟩, h21 (h32 h)⟩⟩

include hq in
/-- Both printed alternatives at `(0,2,3,1)` evaluate to `t^7`. -/
theorem distinct_majorant_real :
    max
      ((law q (conn (0 : ℤ) 2 ∩ conn 0 3)).toReal * (tau q 3 1).toReal *
        (law q (conn 0 2 ∩ conn 0 1)).toReal)
      ((law q (conn (0 : ℤ) 2 ∩ conn 0 3)).toReal * (tau q 2 1).toReal *
        (law q (conn 0 3 ∩ conn 0 1)).toReal) = (t : ℝ) ^ 7 := by
  rw [law_three_zero_two_three q t hq, law_three_zero_two_one q t hq,
    law_three_zero_three_one q t hq]
  simp_rw [line_tau_real q t hq]
  norm_num
  rw [show (t : ℝ) ^ 3 * (t : ℝ) ^ 2 * (t : ℝ) ^ 2 =
    (t : ℝ) ^ 3 * t * (t : ℝ) ^ 3 by ring, max_self]
  ring

include hq in
/-- The exact real four-point probability at the pairwise-distinct tuple is `t^3`. -/
theorem law_four_zero_two_three_one_real :
    (law q (conn (0 : ℤ) 2 ∩ conn 0 3 ∩ conn 0 1)).toReal = (t : ℝ) ^ 3 := by
  rw [law_four_zero_two_three_one q t hq]
  have h := line_tau_real q t hq 0 3
  norm_num at h ⊢
  exact h

include hq in
/-- The printed two-alternative inequality fails as soon as `C*t < 1`. -/
theorem distinct_display_not_le_of_small (C : ℝ) (ht : 0 < (t : ℝ))
    (hCt : C * t < 1) :
    ¬ (law q (conn (0 : ℤ) 2 ∩ conn 0 3 ∩ conn 0 1)).toReal ^ 2 ≤
      C * max
        ((law q (conn (0 : ℤ) 2 ∩ conn 0 3)).toReal * (tau q 3 1).toReal *
          (law q (conn 0 2 ∩ conn 0 1)).toReal)
        ((law q (conn (0 : ℤ) 2 ∩ conn 0 3)).toReal * (tau q 2 1).toReal *
          (law q (conn 0 3 ∩ conn 0 1)).toReal) := by
  rw [distinct_majorant_real q t hq, law_four_zero_two_three_one_real q t hq]
  intro h
  have hpos : 0 < (t : ℝ) ^ 6 * (1 - C * t) :=
    mul_pos (pow_pos ht 6) (sub_pos.mpr hCt)
  nlinarith

/-- No real constant makes the literal two-alternative display valid at the source cutoff law. -/
theorem exists_cutoff_display_counterexample (α : ℝ) (hα : 0 < α) (C : ℝ) :
    ∃ β : ℝ≥0,
      C * max
        ((law (cutoffProfile α hα β) (conn (0 : ℤ) 2 ∩ conn 0 3)).toReal *
          (tau (cutoffProfile α hα β) 3 1).toReal *
          (law (cutoffProfile α hα β) (conn 0 2 ∩ conn 0 1)).toReal)
        ((law (cutoffProfile α hα β) (conn (0 : ℤ) 2 ∩ conn 0 3)).toReal *
          (tau (cutoffProfile α hα β) 2 1).toReal *
          (law (cutoffProfile α hα β) (conn 0 3 ∩ conn 0 1)).toReal) <
      (law (cutoffProfile α hα β)
        (conn (0 : ℤ) 2 ∩ conn 0 3 ∩ conn 0 1)).toReal ^ 2 := by
  let a : ℝ := |C| + 1
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have ha1 : 1 ≤ a := by
    dsimp [a]
    linarith [abs_nonneg C]
  let u : ℝ := 1 / (2 * a)
  have hu : 0 < u := by
    dsimp [u]
    positivity
  have hu1 : u < 1 := by
    dsimp [u]
    apply (div_lt_one (by positivity : 0 < 2 * a)).mpr
    dsimp [a]
    linarith [abs_nonneg C]
  have habs : |C| * u < 1 := by
    dsimp [u]
    rw [← mul_div_assoc, mul_one]
    apply (div_lt_one (by positivity : 0 < 2 * a)).mpr
    dsimp [a]
    linarith [abs_nonneg C]
  have hCu : C * u < 1 :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) hu.le).trans_lt habs
  let t : unitInterval := ⟨u, hu.le, hu1.le⟩
  obtain ⟨β, hβ⟩ := exists_cutoffProfile_eq α hα t hu1
  have hpos : 0 < (cutoffProfile α hα β s(0, 1) : ℝ) := by
    rw [hβ]
    exact hu
  have hCt : C * (cutoffProfile α hα β s(0, 1) : ℝ) < 1 := by
    rw [hβ]
    exact hCu
  refine ⟨β, lt_of_not_ge ?_⟩
  exact distinct_display_not_le_of_small (cutoffProfile α hα β)
    (cutoffProfile α hα β s(0, 1)) (cutoffProfile_apply α hα β) C hpos hCt

/-- The actual cutoff edge profile on the one-dimensional lattice vectors. -/
def latticeCutoffProfile (α : ℝ) (hα : 0 < α) (β : ℝ≥0) :
    Sym2 (Fin 1 → ℤ) → unitInterval :=
  bernoulliEdgeProb (cutoffKernel α hα) (cutoffKernel_nonneg α hα) β

/-- Pushing the coordinate-line law through the coordinate bijection gives the lattice law. -/
theorem map_law_cutoff (α : ℝ) (hα : 0 < α) (β : ℝ≥0) :
    (law (cutoffProfile α hα β)).map (fun ω => Sym2.map vertexEquiv '' ω) =
      law (latticeCutoffProfile α hα β) := by
  rw [show latticeCutoffProfile α hα β =
      cutoffProfile α hα β ∘ Sym2.map vertexEquiv.symm by
    funext e
    simp [latticeCutoffProfile, cutoffProfile, Sym2.map_map]]
  exact prodBernoulli_map_image_sym2 (cutoffProfile α hα β) vertexEquiv

/-- Two-point functions of the actual lattice cutoff profile agree with the coordinate line. -/
theorem lattice_tau_eq_line (α : ℝ) (hα : 0 < α) (β : ℝ≥0) (a b : ℤ) :
    tau (latticeCutoffProfile α hα β) (vertex a) (vertex b) =
      tau (cutoffProfile α hα β) a b :=
  tau_eq_of_map_law vertexEquiv (map_law_cutoff α hα β) a b

/-- Rooted three-terminal probabilities transport from the coordinate line to the lattice. -/
theorem lattice_three_eq_line (α : ℝ) (hα : 0 < α) (β : ℝ≥0) (a b c : ℤ) :
    law (latticeCutoffProfile α hα β)
      (conn (vertex a) (vertex b) ∩ conn (vertex a) (vertex c)) =
    law (cutoffProfile α hα β) (conn a b ∩ conn a c) := by
  rw [← map_law_cutoff α hα β, map_image_sym2Map_apply]
  change law (cutoffProfile α hα β)
    ((fun ω => Sym2.map vertexEquiv '' ω) ⁻¹'
      (conn (vertex a) (vertex b) ∩ conn (vertex a) (vertex c))) = _
  unfold vertex
  rw [Set.preimage_inter, preimage_conn_image, preimage_conn_image]

/-- The four-terminal probability transports from the coordinate line to the lattice. -/
theorem lattice_four_eq_line (α : ℝ) (hα : 0 < α) (β : ℝ≥0) (a b c d : ℤ) :
    law (latticeCutoffProfile α hα β)
      (conn (vertex a) (vertex b) ∩ conn (vertex a) (vertex c) ∩
        conn (vertex a) (vertex d)) =
    law (cutoffProfile α hα β) (conn a b ∩ conn a c ∩ conn a d) := by
  rw [← map_law_cutoff α hα β, map_image_sym2Map_apply]
  change law (cutoffProfile α hα β)
    ((fun ω => Sym2.map vertexEquiv '' ω) ⁻¹'
      (conn (vertex a) (vertex b) ∩ conn (vertex a) (vertex c) ∩
        conn (vertex a) (vertex d))) = _
  unfold vertex
  rw [Set.preimage_inter, Set.preimage_inter, preimage_conn_image,
    preimage_conn_image, preimage_conn_image]

/-- The literal I.5.10 display fails on the actual normalized source-model witness. -/
theorem exists_lattice_cutoff_display_counterexample (α : ℝ) (hα : 0 < α) (C : ℝ) :
    ∃ β : ℝ≥0,
      C * max
        ((law (latticeCutoffProfile α hα β)
          (conn (vertex 0) (vertex 2) ∩ conn (vertex 0) (vertex 3))).toReal *
          (tau (latticeCutoffProfile α hα β) (vertex 3) (vertex 1)).toReal *
          (law (latticeCutoffProfile α hα β)
            (conn (vertex 0) (vertex 2) ∩ conn (vertex 0) (vertex 1))).toReal)
        ((law (latticeCutoffProfile α hα β)
          (conn (vertex 0) (vertex 2) ∩ conn (vertex 0) (vertex 3))).toReal *
          (tau (latticeCutoffProfile α hα β) (vertex 2) (vertex 1)).toReal *
          (law (latticeCutoffProfile α hα β)
            (conn (vertex 0) (vertex 3) ∩ conn (vertex 0) (vertex 1))).toReal) <
      (law (latticeCutoffProfile α hα β)
        (conn (vertex 0) (vertex 2) ∩ conn (vertex 0) (vertex 3) ∩
          conn (vertex 0) (vertex 1))).toReal ^ 2 := by
  obtain ⟨β, hβ⟩ := exists_cutoff_display_counterexample α hα C
  refine ⟨β, ?_⟩
  rw [lattice_three_eq_line α hα β 0 2 3, lattice_three_eq_line α hα β 0 2 1,
    lattice_three_eq_line α hα β 0 3 1,
    lattice_four_eq_line α hα β 0 2 3 1, lattice_tau_eq_line α hα β 3 1,
    lattice_tau_eq_line α hα β 2 1]
  exact hβ

/-- The lattice profile law is literally the source witness law at arbitrary intensity. -/
theorem lattice_law_eq_source (α : ℝ) (hα : 0 < α) (β : ℝ≥0) :
    law (latticeCutoffProfile α hα β) =
      longRangeMeasure ((sourceModelWitness 1 le_rfl α hα).cutKernel 3)
        ((sourceModelWitness 1 le_rfl α hα).cutKernel_nonneg 3) β :=
  rfl

#print axioms cutoffProfile_apply
#print axioms cutKernel_unit_pos
#print axioms map_law_cutoff
#print axioms exists_cutoff_display_counterexample
#print axioms lattice_law_eq_source
#print axioms exists_lattice_cutoff_display_counterexample

end PercLib.CriticalLRP.I510Cutoff

end
