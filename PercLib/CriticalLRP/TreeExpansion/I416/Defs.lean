module

public import PercLib.CriticalLRP.TreeExpansion.AtlasRealization.Canonical.Hub.Evaluation.Summation
public import PercLib.CriticalLRP.TreeExpansion.AtlasRealization.Canonical.Transversal
public import PercLib.CriticalLRP.TreeExpansion.AtlasRealization.Canonical.LeafSum
public import PercLib.CriticalLRP.TreeExpansion.AtlasRealization.Canonical.Ordinary
public import PercLib.CriticalLRP.PowerLawTreeMoments

/-!
# Global compressed common-cluster atlases

A `GMark t` decorates a rooted binary tree by two kinds of internal vertices.
At an ordinary (`node`) vertex, the physical centre and its incoming two-point
edge are retained.  At a `joint` vertex, the centre is eliminated: the incoming
edge and the two child edges become one genuine common-cluster event on the
three neighbours.  The children of a joint vertex are therefore `UMark`s,
whose roots retain a physical position supplied by that event.

The two alternating markings are global: no hub set is selected.  Their joint
counts sum to the number of internal vertices.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

open scoped ENNReal BigOperators

namespace CompressedAtlas

open PercLib.CriticalLRP (Config connSet edgeMeasure)
open PercLib.CriticalLRP.Percolation (DisjFam)
open PercLib.CriticalLRP.TreeExpansion (RTree)
open PercLib.CriticalLRP.TreeExpansion.Real (AEdge aedgeSumInv)
open PercLib.CriticalLRP.TreeExpansion.FivePoint (jointP)

variable {α : Type} {V : Type*}

/- Compressed diagrams whose incoming connection can be either two-point or
part of a common-cluster three-point factor. -/
mutual
  inductive GMark : RTree α → Type 1
    | leaf (a : α) : GMark (RTree.leaf a)
    | node {l r : RTree α} (ml : GMark l) (mr : GMark r) : GMark (RTree.node l r)
    | joint {l r : RTree α} (ml : UMark l) (mr : UMark r) : GMark (RTree.node l r)

  /-- Compressed diagrams whose root is a retained physical vertex, with no
  incoming factor (that factor belongs to the parent). -/
  inductive UMark : RTree α → Type 1
    | leaf (a : α) : UMark (RTree.leaf a)
    | node {l r : RTree α} (ml : GMark l) (mr : GMark r) : UMark (RTree.node l r)
end

/- Number of common-cluster factors. -/
mutual
  def gJoints : {t : RTree α} → GMark t → ℕ
    | _, .leaf _ => 0
    | _, .node ml mr => gJoints ml + gJoints mr
    | _, .joint ml mr => 1 + uJoints ml + uJoints mr

  def uJoints : {t : RTree α} → UMark t → ℕ
    | _, .leaf _ => 0
    | _, .node ml mr => gJoints ml + gJoints mr
end

/- Number of residual two-point factors. -/
mutual
  def gTau : {t : RTree α} → GMark t → ℕ
    | _, .leaf _ => 1
    | _, .node ml mr => 1 + gTau ml + gTau mr
    | _, .joint ml mr => uTau ml + uTau mr

  def uTau : {t : RTree α} → UMark t → ℕ
    | _, .leaf _ => 0
    | _, .node ml mr => gTau ml + gTau mr
end

section Weight

variable [DecidableEq V] [Countable V]

/- The BK weight of a compressed diagram.  At a joint node the eliminated
centre does not occur; `jointP u v p` is the probability that the three
neighbours `u,v,p` are in one open cluster. -/
mutual
  noncomputable def gWeight (π : Sym2 V → unitInterval) :
      {t : RTree α} → GMark t → (t.LeafPos → V) → V → ℝ≥0∞
    | _, .leaf _, y, p => edgeMeasure π (connSet p (y PUnit.unit))
    | _, .node ml mr, y, p =>
        ∑' w : V, edgeMeasure π (connSet p w) *
          gWeight π ml (fun q => y (Sum.inl q)) w *
          gWeight π mr (fun q => y (Sum.inr q)) w
    | _, .joint ml mr, y, p =>
        ∑' u : V, ∑' v : V, jointP π u v p *
          uWeight π ml (fun q => y (Sum.inl q)) u *
          uWeight π mr (fun q => y (Sum.inr q)) v

  noncomputable def uWeight (π : Sym2 V → unitInterval) :
      {t : RTree α} → UMark t → (t.LeafPos → V) → V → ℝ≥0∞
    | _, .leaf _, y, p => if p = y PUnit.unit then 1 else 0
    | _, .node ml mr, y, p =>
        gWeight π ml (fun q => y (Sum.inl q)) p *
        gWeight π mr (fun q => y (Sum.inr q)) p
end

end Weight

section Event

variable [DecidableEq V]

/- Canonical disjoint-occurrence events associated with compressed atlases.
Existential positions are inside the event, so eliminated centres are never
summed or assigned a spurious infinite multiplicity. -/
mutual
  noncomputable def gEvent : {t : RTree α} → GMark t → (t.LeafPos → V) → V →
      Set (Config V)
    | _, .leaf _, y, p => connSet p (y PUnit.unit)
    | _, .node ml mr, y, p =>
        ⋃ w : V, DisjFam (fun i : Fin 3 =>
          ![connSet p w,
            gEvent ml (fun q => y (Sum.inl q)) w,
            gEvent mr (fun q => y (Sum.inr q)) w] i)
    | _, .joint ml mr, y, p =>
        ⋃ u : V, ⋃ v : V, DisjFam (fun i : Fin 3 =>
          ![HubJointEval.hubPairJoint u v p,
            uEvent ml (fun q => y (Sum.inl q)) u,
            uEvent mr (fun q => y (Sum.inr q)) v] i)

  noncomputable def uEvent : {t : RTree α} → UMark t → (t.LeafPos → V) → V →
      Set (Config V)
    | _, .leaf _, y, p => if p = y PUnit.unit then Set.univ else ∅
    | _, .node ml mr, y, p =>
        DisjFam (fun i : Fin 2 =>
          ![gEvent ml (fun q => y (Sum.inl q)) p,
            gEvent mr (fun q => y (Sum.inr q)) p] i)
end

end Event

/-- Global-label wrapper used for realization transport. -/
noncomputable def gLabelEvent {t : RTree α} [DecidableEq V] (m : GMark t)
    (y : α → V) (p : V) : Set (Config V) :=
  gEvent m (fun q => y (RTree.leafOfPos t q)) p

/-- Root-fixed global-label wrapper. -/
noncomputable def uLabelEvent {t : RTree α} [DecidableEq V] (m : UMark t)
    (y : α → V) (p : V) : Set (Config V) :=
  uEvent m (fun q => y (RTree.leafOfPos t q)) p

/-- All edge witnesses in one canonical atlas. -/
def atlasSupport {t : RTree α} [DecidableEq V]
    (W : AEdge t → Finset (Sym2 V)) : Finset (Sym2 V) :=
  Finset.univ.sup W

/-- All non-root edge witnesses in one canonical atlas.  These are precisely
the witnesses left in a root-fixed body after its incoming edge is absorbed
into a joint parent. -/
def atlasBodySupport {t : RTree α} [DecidableEq V]
    (W : AEdge t → Finset (Sym2 V)) : Finset (Sym2 V) :=
  (Finset.univ.erase (Sum.inr PUnit.unit)).sup W

/-- The parent-edge witness of a binary canonical atlas. -/
def parentWit {l r : RTree α} [DecidableEq V]
    (W : AEdge (RTree.node l r) → Finset (Sym2 V)) : Finset (Sym2 V) :=
  W (aedgeSumInv (Sum.inr (Sum.inr PUnit.unit)))

/-- The left and right sub-atlas witness families. -/
def leftWit {l r : RTree α} [DecidableEq V]
    (W : AEdge (RTree.node l r) → Finset (Sym2 V)) :
    AEdge l → Finset (Sym2 V) :=
  fun a => W (aedgeSumInv (Sum.inl a))

def rightWit {l r : RTree α} [DecidableEq V]
    (W : AEdge (RTree.node l r) → Finset (Sym2 V)) :
    AEdge r → Finset (Sym2 V) :=
  fun a => W (aedgeSumInv (Sum.inr (Sum.inl a)))

/-- The root-edge witnesses of the two sub-atlases. -/
def leftRootWit {l r : RTree α} [DecidableEq V]
    (W : AEdge (RTree.node l r) → Finset (Sym2 V)) : Finset (Sym2 V) :=
  leftWit W (Sum.inr PUnit.unit)

def rightRootWit {l r : RTree α} [DecidableEq V]
    (W : AEdge (RTree.node l r) → Finset (Sym2 V)) : Finset (Sym2 V) :=
  rightWit W (Sum.inr PUnit.unit)

/-- The physical centre and positions of the two child atlases. -/
def nodeCentre {l r : RTree α} (φ : (RTree.node l r).IPos → V) : V :=
  φ (Sum.inr (Sum.inr PUnit.unit))

def leftPhi {l r : RTree α} (φ : (RTree.node l r).IPos → V) : l.IPos → V :=
  fun u => φ (Sum.inl u)

def rightPhi {l r : RTree α} (φ : (RTree.node l r).IPos → V) : r.IPos → V :=
  fun u => φ (Sum.inr (Sum.inl u))

/- The two alternating compressed atlases.  `select` is the parity whose
centres are eliminated and `current` is the parity of the root of `t`. -/
mutual
  def gParity (select current : Bool) : (t : RTree α) → GMark t
    | .leaf a => .leaf a
    | .node l r =>
        if current = select then
          .joint (uParity select (!current) l) (uParity select (!current) r)
        else
          .node (gParity select (!current) l) (gParity select (!current) r)

  def uParity (select current : Bool) : (t : RTree α) → UMark t
    | .leaf a => .leaf a
    | .node l r => .node (gParity select (!current) l) (gParity select (!current) r)
end

/-- Pick the alternating atlas with more joint factors (ties use `true`). -/
def bestParity (t : RTree α) : Bool :=
  if gJoints (gParity false false t) ≤ gJoints (gParity true false t) then true else false

/-- The globally selected maximal compressed atlas of a non-plane shape. -/
def bestMark (t : RTree α) : GMark t := gParity (bestParity t) false t

end CompressedAtlas
