module

public import PercLib.CriticalLRP.Uniqueness.EncounterPartitions.Defs
public import PercLib.CriticalLRP.Uniqueness.EncounterTrifurcation.Basic

/-!
Migration source: `.ultramath/smx743hoa/m2/Graph.lean` (accepted source-model scope).
Integration base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480.
-/

open SimpleGraph Set
open scoped BigOperators ENNReal

set_option autoImplicit false

@[expose] public section

namespace BKCompatible

variable {V : Type*}

/-- The component of `a` after literal deletion of every edge incident to `x`. -/
def deletedCluster (G : SimpleGraph V) (x a : V) : Set V :=
  {b | (G.deleteIncidenceSet x).Reachable a b}

/-- Three infinite, pairwise separated components after deleting the centre,
with three genuine original-graph attachments.  Extra finite or infinite
components are deliberately allowed. -/
def GraphTrifurcation (G : SimpleGraph V) (x : V) : Prop :=
  ∃ f : Fin 3 → V,
    (∀ i, G.Adj x (f i)) ∧
    (∀ i, (deletedCluster G x (f i)).Infinite) ∧
    ∀ i j, i ≠ j → ¬ (G.deleteIncidenceSet x).Reachable (f i) (f j)

/-- Ordered original open edges leaving a finite vertex window. -/
def orderedOpenBoundary (G : SimpleGraph V) (Λ : Finset V) : Set (V × V) :=
  {z | z.1 ∈ Λ ∧ z.2 ∉ Λ ∧ G.Adj z.1 z.2}

/-- All graph trifurcation centres in a window, with classical decidability
encapsulated in the definition. -/
noncomputable def trifurcationCentres (G : SimpleGraph V) (Λ : Finset V) : Finset V := by
  classical
  exact Λ.filter (fun x => GraphTrifurcation G x)

/-- The graph formulation is exactly the production bond-deletion event. -/
theorem graphTrifurcation_openGraph_iff {ω : PercLib.Percolation.Bond.Config V}
    {x : V} :
    GraphTrifurcation (PercLib.Percolation.Bond.openGraph ω) x ↔
      PercLib.CriticalLRP.Uniqueness.HasInfiniteTrifurcation ω x := by
  simp only [GraphTrifurcation, deletedCluster,
    PercLib.CriticalLRP.Uniqueness.HasInfiniteTrifurcation,
    PercLib.CriticalLRP.Uniqueness.openGraph_sdiff_centreBonds,
    PercLib.Percolation.Bond.cluster, PercLib.Percolation.Bond.conn,
    PercLib.CriticalLRP.openGraph, Set.mem_ofPred_eq]

/-- A walk from a finite window to its complement contains an ordered exit
step whose target is reachable from the walk's initial vertex. -/
theorem exists_boundary_step_of_walk {H : SimpleGraph V} {Λ : Finset V}
    {a z : V} (p : H.Walk a z) (ha : a ∈ Λ) (hz : z ∉ Λ) :
    ∃ u v : V, u ∈ Λ ∧ v ∉ Λ ∧ H.Adj u v ∧ H.Reachable a v := by
  induction p with
  | nil => exact (hz ha).elim
  | @cons a b z hab p ih =>
      by_cases hb : b ∈ Λ
      · obtain ⟨u, v, hu, hv, huv, hreach⟩ := ih hb hz
        exact ⟨u, v, hu, hv, huv, hab.reachable.trans hreach⟩
      · exact ⟨a, b, ha, hb, hab, hab.reachable⟩

/-- Every infinite deleted arm attached to a centre in `Λ` contains the
outside endpoint of an ordered open crossing edge. -/
theorem exists_orderedOpenBoundary_of_arm {G : SimpleGraph V} {Λ : Finset V}
    {x a : V} (hx : x ∈ Λ) (hadj : G.Adj x a)
    (hinf : (deletedCluster G x a).Infinite) :
    ∃ b : V × V, b ∈ orderedOpenBoundary G Λ ∧
      (G.deleteIncidenceSet x).Reachable a b.2 := by
  classical
  by_cases ha : a ∈ Λ
  · obtain ⟨z, hz, hzΛ⟩ := hinf.exists_notMem_finset Λ
    obtain ⟨p⟩ := hz
    obtain ⟨u, v, hu, hv, huv, hreach⟩ := exists_boundary_step_of_walk p ha hzΛ
    exact ⟨(u, v), ⟨hu, hv, G.deleteIncidenceSet_le x huv⟩, hreach⟩
  · exact ⟨(x, a), ⟨hx, ha, hadj⟩, SimpleGraph.Reachable.refl _⟩

/-- Among three pairwise separated arms, at least one does not reach a second
prescribed vertex. -/
theorem exists_arm_avoiding {G : SimpleGraph V} {y : V}
    (hy : GraphTrifurcation G y) (x : V) :
    ∃ a : V, G.Adj y a ∧ (deletedCluster G y a).Infinite ∧
      ¬ (G.deleteIncidenceSet y).Reachable a x := by
  obtain ⟨f, hadj, hinf, hsep⟩ := hy
  have hex : ∃ i, ¬ (G.deleteIncidenceSet y).Reachable (f i) x := by
    by_contra h
    push Not at h
    exact hsep 0 1 (by decide) ((h 0).trans (h 1).symm)
  obtain ⟨i, hi⟩ := hex
  exact ⟨f i, hadj i, hinf i, hi⟩

/-- A deleted component path whose source avoids another centre can be reused
after deleting that other centre as well. -/
theorem reachable_delete_of_reachable_avoiding {G : SimpleGraph V}
    {x y a b : V} (hax : a ≠ x)
    (h : (G.deleteIncidenceSet y).Reachable a b)
    (havoid : ¬ (G.deleteIncidenceSet y).Reachable a x) :
    (G.deleteIncidenceSet x).Reachable a b := by
  classical
  obtain ⟨p⟩ := h
  apply (BKCount.reachable_deleteIncidenceSet_iff (G := G) hax).2
  refine ⟨p.mapLe (G.deleteIncidenceSet_le y), ?_⟩
  rw [Walk.support_mapLe_eq_support]
  intro hx
  exact havoid ⟨p.takeUntil x hx⟩

/-- For an arm avoiding `z`, its attachment and boundary representative both
survive deletion of `z`. -/
theorem reachable_special_boundary {G : SimpleGraph V}
    {y a z : V} (hzy : z ≠ y)
    (hadj : G.Adj y a)
    (havoid : ¬ (G.deleteIncidenceSet y).Reachable a z)
    {b : V × V} (hreach : (G.deleteIncidenceSet y).Reachable a b.2) :
    (G.deleteIncidenceSet z).Reachable y b.2 := by
  have haz : a ≠ z := by
    intro h
    subst a
    exact havoid (SimpleGraph.Reachable.refl _)
  have hya : (G.deleteIncidenceSet z).Adj y a := by
    exact SimpleGraph.deleteIncidenceSet_adj.mpr ⟨hadj, hzy.symm, haz⟩
  exact hya.reachable.trans (reachable_delete_of_reachable_avoiding haz hreach havoid)

/-- In one original connected component, if deleting `y` separates `b` from
`x`, then deleting `x` puts `b` in the component of `y`.  A simple path from
`x` to `b` must visit `y`; its suffix is the required `x`-avoiding path. -/
theorem reachable_delete_left_of_not_reachable_delete_right {G : SimpleGraph V}
    {x y b : V} (hxy : x ≠ y) (hxb : G.Reachable x b)
    (hnot : ¬ (G.deleteIncidenceSet y).Reachable x b) :
    (G.deleteIncidenceSet x).Reachable y b := by
  classical
  obtain ⟨p, hp⟩ := hxb.exists_isPath
  have hyp : y ∈ p.support := by
    by_contra hy
    apply hnot
    exact (BKCount.reachable_deleteIncidenceSet_iff (G := G) hxy).2 ⟨p, hy⟩
  let q := p.dropUntil y hyp
  have hxq : x ∉ q.support := by
    intro hx
    have hxtake : x ∈ (p.takeUntil y hyp).support := by
      simp
    have hxtail : x ∈ q.support.tail :=
      ((Walk.mem_support_iff q).mp hx).resolve_left hxy
    have hnodup : ((p.takeUntil y hyp).support ++ q.support.tail).Nodup := by
      rw [← Walk.support_append, Walk.take_spec]
      exact hp.support_nodup
    exact (List.nodup_append.mp hnodup).2.2 x hxtake x hxtail rfl
  exact (BKCount.reachable_deleteIncidenceSet_iff (G := G) hxy.symm).2 ⟨q, hxq⟩

end BKCompatible

namespace BKCompatible

variable {V : Type*}

/-- Coarsen all deleted components to three classes: the components of
representatives `1` and `2`, with every other component put in class `0`. -/
noncomputable def armColour {Y : Type*} (G : SimpleGraph V) (x : V)
    (r : Fin 3 → Y) (out : Y → V) (b : Y) : Fin 3 := by
  classical
  exact if (G.deleteIncidenceSet x).Reachable (out (r 1)) (out b) then 1
  else if (G.deleteIncidenceSet x).Reachable (out (r 2)) (out b) then 2
  else 0

/-- Three pairwise separated representatives give three nonempty colour
classes. -/
theorem armColour_surjective {Y : Type*} {G : SimpleGraph V} {x : V}
    {r : Fin 3 → Y} {out : Y → V}
    (hsep : ∀ i j, i ≠ j →
      ¬ (G.deleteIncidenceSet x).Reachable (out (r i)) (out (r j))) :
    Function.Surjective (armColour G x r out) := by
  intro k
  fin_cases k
  · change ∃ b, armColour G x r out b = 0
    exact ⟨r 0, by simp [armColour, hsep 1 0 (by decide), hsep 2 0 (by decide)]⟩
  · change ∃ b, armColour G x r out b = 1
    exact ⟨r 1, by simp [armColour]⟩
  · change ∃ b, armColour G x r out b = 2
    exact ⟨r 2, by simp [armColour, hsep 1 2 (by decide)]⟩

/-- The arm colouring is constant on each deleted component. -/
theorem armColour_eq_of_reachable {Y : Type*} {G : SimpleGraph V} {x : V}
    {r : Fin 3 → Y} {out : Y → V} {a b : Y}
    (h : (G.deleteIncidenceSet x).Reachable (out a) (out b)) :
    armColour G x r out a = armColour G x r out b := by
  have h1 : (G.deleteIncidenceSet x).Reachable (out (r 1)) (out a) ↔
      (G.deleteIncidenceSet x).Reachable (out (r 1)) (out b) := by
    exact ⟨fun ha => ha.trans h, fun hb => hb.trans h.symm⟩
  have h2 : (G.deleteIncidenceSet x).Reachable (out (r 2)) (out a) ↔
      (G.deleteIncidenceSet x).Reachable (out (r 2)) (out b) := by
    exact ⟨fun ha => ha.trans h, fun hb => hb.trans h.symm⟩
  unfold armColour
  rw [h1, h2]

/-- The graph-induced three-partition attached to three boundary
representatives. -/
noncomputable def armPartition {Y : Type*} (G : SimpleGraph V) (x : V)
    (r : Fin 3 → Y) (out : Y → V)
    (hsep : ∀ i j, i ≠ j →
      ¬ (G.deleteIncidenceSet x).Reachable (out (r i)) (out (r j))) :
    ThreePartition Y :=
  ⟨armColour G x r out, armColour_surjective hsep⟩

/-- Two centres in one original component induce compatible partitions.  The
distinguished classes are represented by `sx` and `sy`, which lie in the
post-deletion components containing the other centre. -/
theorem armPartition_compatible {Y : Type*} {G : SimpleGraph V}
    {r_x r_y : Fin 3 → Y} {out : Y → V} {x y : V}
    {hsep_x : ∀ i j, i ≠ j →
      ¬ (G.deleteIncidenceSet x).Reachable (out (r_x i)) (out (r_x j))}
    {hsep_y : ∀ i j, i ≠ j →
      ¬ (G.deleteIncidenceSet y).Reachable (out (r_y i)) (out (r_y j))}
    (hxy : x ≠ y) (horig : ∀ b, G.Reachable x (out b))
    (sx sy : Y)
    (hsx : (G.deleteIncidenceSet x).Reachable y (out sx))
    (hsy : (G.deleteIncidenceSet y).Reachable x (out sy)) :
    Compatible (armPartition G x r_x out hsep_x).1
      (armPartition G y r_y out hsep_y).1 := by
  refine ⟨armColour G x r_x out sx, armColour G y r_y out sy, ?_⟩
  intro b hb
  have hnot : ¬ (G.deleteIncidenceSet y).Reachable x (out b) := by
    intro h
    apply hb
    exact armColour_eq_of_reachable (h.symm.trans hsy)
  have hxb : (G.deleteIncidenceSet x).Reachable y (out b) :=
    reachable_delete_left_of_not_reachable_delete_right hxy (horig b) hnot
  exact armColour_eq_of_reachable (hxb.symm.trans hsx)

end BKCompatible

namespace BKCompatible

variable {V : Type*}

/-- Trifurcation centres in a prescribed original connected component. -/
noncomputable def componentCentres (G : SimpleGraph V) (Λ : Finset V)
    (c : G.ConnectedComponent) : Finset V := by
  classical
  exact Λ.filter (fun x => GraphTrifurcation G x ∧ G.connectedComponentMk x = c)

/-- Ordered crossing edges in a prescribed original connected component. -/
noncomputable def componentBoundary (G : SimpleGraph V) (B : Finset (V × V))
    (c : G.ConnectedComponent) : Finset (V × V) := by
  classical
  exact B.filter (fun b => G.connectedComponentMk b.2 = c)

@[simp] theorem mem_componentCentres {G : SimpleGraph V} {Λ : Finset V}
    {c : G.ConnectedComponent} {x : V} :
    x ∈ componentCentres G Λ c ↔
      x ∈ Λ ∧ GraphTrifurcation G x ∧ G.connectedComponentMk x = c := by
  classical
  simp [componentCentres]

@[simp] theorem mem_componentBoundary {G : SimpleGraph V} {B : Finset (V × V)}
    {c : G.ConnectedComponent} {b : V × V} :
    b ∈ componentBoundary G B c ↔ b ∈ B ∧ G.connectedComponentMk b.2 = c := by
  classical
  simp [componentBoundary]

/-- Three crossing representatives, one in each of three deleted arms, all in
the prescribed original component. -/
theorem exists_componentBoundary_reps {G : SimpleGraph V}
    {Λ : Finset V} {B : Finset (V × V)}
    {c : G.ConnectedComponent} {x : V}
    (hB : ∀ b, b ∈ B ↔ b ∈ orderedOpenBoundary G Λ)
    (hx : x ∈ Λ) (htri : GraphTrifurcation G x)
    (hxc : G.connectedComponentMk x = c) :
    ∃ r : Fin 3 → ↥(componentBoundary G B c),
      ∀ i j, i ≠ j → ¬ (G.deleteIncidenceSet x).Reachable
        (r i).1.2 (r j).1.2 := by
  classical
  obtain ⟨f, hadj, hinf, hsep⟩ := htri
  have hb (i : Fin 3) := exists_orderedOpenBoundary_of_arm hx (hadj i) (hinf i)
  choose b hb hreach using hb
  have horig (i : Fin 3) : G.Reachable x (b i).2 :=
    (hadj i).reachable.trans ((hreach i).mono (G.deleteIncidenceSet_le x))
  have hbc (i : Fin 3) : G.connectedComponentMk (b i).2 = c := by
    calc
      G.connectedComponentMk (b i).2 = G.connectedComponentMk x :=
        (ConnectedComponent.sound (horig i)).symm
      _ = c := hxc
  let r : Fin 3 → ↥(componentBoundary G B c) := fun i =>
    ⟨b i, mem_componentBoundary.mpr ⟨(hB (b i)).2 (hb i), hbc i⟩⟩
  refine ⟨r, ?_⟩
  intro i j hij h
  apply hsep i j hij
  exact (hreach i).trans (h.trans (hreach j).symm)

/-- One crossing representative in the `x`-deleted component containing the
other trifurcation centre `y`. -/
theorem exists_special_componentBoundary {G : SimpleGraph V}
    {Λ : Finset V} {B : Finset (V × V)} {c : G.ConnectedComponent} {x y : V}
    (hB : ∀ b, b ∈ B ↔ b ∈ orderedOpenBoundary G Λ)
    (hy : y ∈ Λ) (htriy : GraphTrifurcation G y)
    (hyc : G.connectedComponentMk y = c) (hxy : x ≠ y) :
    ∃ s : ↥(componentBoundary G B c),
      (G.deleteIncidenceSet x).Reachable y s.1.2 := by
  classical
  obtain ⟨a, hadj, hinf, havoid⟩ := exists_arm_avoiding htriy x
  obtain ⟨b, hb, hreach⟩ := exists_orderedOpenBoundary_of_arm hy hadj hinf
  have horig : G.Reachable y b.2 :=
    hadj.reachable.trans (hreach.mono (G.deleteIncidenceSet_le y))
  have hbc : G.connectedComponentMk b.2 = c := by
    calc
      G.connectedComponentMk b.2 = G.connectedComponentMk y :=
        (ConnectedComponent.sound horig).symm
      _ = c := hyc
  let s : ↥(componentBoundary G B c) :=
    ⟨b, mem_componentBoundary.mpr ⟨(hB b).2 hb, hbc⟩⟩
  refine ⟨s, ?_⟩
  exact reachable_special_boundary hxy hadj havoid hreach

/-- Every boundary edge of the component is originally reachable from any of
its centres. -/
theorem reachable_of_mem_componentBoundary {G : SimpleGraph V}
    {B : Finset (V × V)} {c : G.ConnectedComponent} {x : V}
    (hxc : G.connectedComponentMk x = c)
    (b : ↥(componentBoundary G B c)) : G.Reachable x b.1.2 := by
  have hbc := (mem_componentBoundary.mp b.2).2
  exact ConnectedComponent.exact (hxc.trans hbc.symm)

/-- **Simultaneous Burton--Keane bound within one original connected
component.**  The same finite ordered crossing edges support all centres;
there is no centre-by-centre forest construction. -/
theorem card_componentTrifurcation_le {G : SimpleGraph V}
    {Λ : Finset V} {B : Finset (V × V)} (c : G.ConnectedComponent)
    (hB : ∀ b, b ∈ B ↔ b ∈ orderedOpenBoundary G Λ) :
    (componentCentres G Λ c).card ≤ (componentBoundary G B c).card := by
  classical
  let X := componentCentres G Λ c
  let Yf := componentBoundary G B c
  have hreps (x : ↥X) :
      ∃ r : Fin 3 → ↥Yf, ∀ i j, i ≠ j →
        ¬ (G.deleteIncidenceSet x.1).Reachable (r i).1.2 (r j).1.2 := by
    have hx := mem_componentCentres.mp x.2
    exact exists_componentBoundary_reps hB hx.1 hx.2.1 hx.2.2
  choose r hr using hreps
  let R : ↥X → ThreePartition ↥Yf := fun x =>
    armPartition G x.1 (r x) (fun b => b.1.2) (hr x)
  have hcompat {x y : ↥X} (hxy : x.1 ≠ y.1) :
      Compatible (R x).1 (R y).1 := by
    have hx := mem_componentCentres.mp x.2
    have hy := mem_componentCentres.mp y.2
    obtain ⟨sx, hsx⟩ := exists_special_componentBoundary hB hy.1 hy.2.1 hy.2.2 hxy
    obtain ⟨sy, hsy⟩ := exists_special_componentBoundary hB hx.1 hx.2.1 hx.2.2 hxy.symm
    exact armPartition_compatible hxy
      (reachable_of_mem_componentBoundary hx.2.2) sx sy hsx hsy
  have hRinj : Function.Injective R := by
    intro x y heq
    by_contra hxy
    have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    have h := hcompat hxy'
    rw [heq] at h
    exact Compatible.not_self (R y) h
  let F : Finset (ThreePartition ↥Yf) := Finset.univ.image R
  have hF : PairwiseCompatible F := by
    intro a ha b hb hab
    simp only [F, Finset.mem_image] at ha hb
    obtain ⟨x, -, rfl⟩ := ha
    obtain ⟨y, -, rfl⟩ := hb
    apply hcompat
    intro hxy
    exact hab (congrArg R (Subtype.ext hxy))
  have hcard : F.card = X.card := by
    change (Finset.univ.image R).card = X.card
    rw [Finset.card_image_of_injective _ hRinj, Finset.card_univ, Fintype.card_coe]
  have hbound := card_compatible_partitions_le F hF
  rw [hcard, Fintype.card_coe] at hbound
  exact hbound

end BKCompatible

namespace BKCompatible

variable {V : Type*}

/-- **Finite simultaneous ordered-boundary bound, summed over original
components.**  Only components represented by a trifurcation centre enter the
sum; each one has a corresponding ordered boundary edge. -/
theorem card_trifurcationFilter_le_boundary_finset {G : SimpleGraph V}
    (Λ : Finset V) (B : Finset (V × V))
    (hB : ∀ b, b ∈ B ↔ b ∈ orderedOpenBoundary G Λ) :
    (trifurcationCentres G Λ).card ≤ B.card := by
  classical
  let X := trifurcationCentres G Λ
  let cf : V → G.ConnectedComponent := G.connectedComponentMk
  let C : Finset G.ConnectedComponent := X.image cf
  let D : Finset G.ConnectedComponent := B.image (fun b => cf b.2)
  have hCD : C ⊆ D := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    have hx' : x ∈ Λ ∧ GraphTrifurcation G x := by
      simpa only [X, trifurcationCentres, Finset.mem_filter] using hx
    obtain ⟨f, hadj, hinf, -⟩ := hx'.2
    obtain ⟨b, hb, hreach⟩ := exists_orderedOpenBoundary_of_arm hx'.1 (hadj 0) (hinf 0)
    have horig : G.Reachable x b.2 :=
      (hadj 0).reachable.trans (hreach.mono (G.deleteIncidenceSet_le x))
    exact Finset.mem_image.mpr ⟨b, (hB b).2 hb, (ConnectedComponent.sound horig).symm⟩
  have hXsum : X.card = ∑ c ∈ C, (componentCentres G Λ c).card := by
    calc
      X.card = ∑ c ∈ C, (X.filter (fun x => cf x = c)).card := by
        exact Finset.card_eq_sum_card_fiberwise
          (fun x hx => Finset.mem_image_of_mem cf hx)
      _ = ∑ c ∈ C, (componentCentres G Λ c).card := by
        apply Finset.sum_congr rfl
        intro c hc
        congr 1
        ext x
        simp only [componentCentres, X, trifurcationCentres, cf, Finset.mem_filter]
        tauto
  have hBsum : B.card = ∑ c ∈ D, (componentBoundary G B c).card := by
    exact Finset.card_eq_sum_card_fiberwise
      (fun b hb => Finset.mem_image_of_mem (fun z => cf z.2) hb)
  calc
    X.card = ∑ c ∈ C, (componentCentres G Λ c).card := hXsum
    _ ≤ ∑ c ∈ C, (componentBoundary G B c).card := by
      exact Finset.sum_le_sum (fun c hc => card_componentTrifurcation_le c hB)
    _ ≤ ∑ c ∈ D, (componentBoundary G B c).card := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hCD
        (fun c hc hnc => Nat.zero_le _)
    _ = B.card := hBsum.symm

/-- The simultaneous ordered-boundary comparison with `encard`.  If the
long-range ordered boundary is infinite, the conclusion is immediate;
otherwise the finite compatible-partition bound applies. -/
theorem card_trifurcationFilter_le_encard {G : SimpleGraph V} (Λ : Finset V) :
    ((trifurcationCentres G Λ).card : ℕ∞) ≤
      (orderedOpenBoundary G Λ).encard := by
  classical
  by_cases hfin : (orderedOpenBoundary G Λ).Finite
  · let B := hfin.toFinset
    have hbound : (trifurcationCentres G Λ).card ≤ B.card :=
      card_trifurcationFilter_le_boundary_finset Λ B (fun b => by simp [B])
    rw [hfin.encard_eq_coe_toFinset_card]
    exact_mod_cast hbound
  · have hinf : (orderedOpenBoundary G Λ).Infinite := hfin
    rw [hinf.encard_eq]
    exact le_top

/-- Literal production `trifurcationCount` is bounded by the encardinality of
its ordered open boundary pairs. -/
theorem trifurcationCount_le_encard_orderedOpenBoundary
    {ω : PercLib.Percolation.Bond.Config V} (Λ : Finset V) :
    (PercLib.CriticalLRP.Uniqueness.trifurcationCount Λ ω : ℕ∞) ≤
      (orderedOpenBoundary (PercLib.Percolation.Bond.openGraph ω) Λ).encard := by
  classical
  have hfilter : trifurcationCentres (PercLib.Percolation.Bond.openGraph ω) Λ =
      Λ.filter (fun x =>
        PercLib.CriticalLRP.Uniqueness.HasInfiniteTrifurcation ω x) := by
    ext x
    simp only [trifurcationCentres, Finset.mem_filter]
    exact and_congr_right (fun _ => graphTrifurcation_openGraph_iff)
  rw [PercLib.CriticalLRP.Uniqueness.trifurcationCount, ← hfilter]
  exact card_trifurcationFilter_le_encard
    (G := PercLib.Percolation.Bond.openGraph ω) Λ

/-- The same bound with the literal ordered-pair set used by boundary escape. -/
theorem trifurcationCount_le_encard_ordered_pairs
    {ω : PercLib.Percolation.Bond.Config V} (Λ : Finset V) :
    (PercLib.CriticalLRP.Uniqueness.trifurcationCount Λ ω : ℕ∞) ≤
      {z : V × V | z.1 ∈ Λ ∧ z.2 ∉ Λ ∧
        (PercLib.Percolation.Bond.openGraph ω).Adj z.1 z.2}.encard := by
  exact trifurcationCount_le_encard_orderedOpenBoundary Λ

end BKCompatible

namespace BKCompatible

variable {V : Type*}

/-- `ENNReal` form used by the first-moment and boundary-intensity APIs. -/
theorem trifurcationCount_le_ennreal_ordered_pairs
    {ω : PercLib.Percolation.Bond.Config V} (Λ : Finset V) :
    (PercLib.CriticalLRP.Uniqueness.trifurcationCount Λ ω : ℝ≥0∞) ≤
      ({z : V × V | z.1 ∈ Λ ∧ z.2 ∉ Λ ∧
        (PercLib.Percolation.Bond.openGraph ω).Adj z.1 z.2}.encard : ℝ≥0∞) := by
  exact_mod_cast trifurcationCount_le_encard_ordered_pairs (ω := ω) Λ

end BKCompatible
