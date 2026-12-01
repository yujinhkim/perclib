/-
Genuine Section 6.2 route-numerator assembly for the production finite DFS.
Accepted and independently rebuilt from Ultramath `smx52mqyn`, member `m1`.
Production review base `e2d8db9dc6fd4e35cfa4ab1ca013ca41ffd21944`;
reviewed scratch sources in
`.ultramath/smx52mqyn/m1/staging/PercLib/CriticalLRP/Correlation/Gladkov/FiniteDFS/RouteAssembly/`,
including `Basic.lean`.
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.RouteGeometry.Basic
public import PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.Continuation.Basic
public import PercLib.CriticalLRP.Correlation.Gladkov.DecisionTree.HK.Continuation.Main
public import PercLib.CriticalLRP.Correlation.Gladkov.SquareAssembly

/-!
# Probabilistic assembly of the Gladkov finite-DFS route bounds

The theorems below combine the actual continuation/HK lower bound with the
actual route/vdBK upper bound. The upper bound is applied only to the proved
superset of the joint event; no equality with that superset is asserted.

The remaining concrete DFS obligations are parameters of the route theorem:
`Continues`, `AllS`, and complete-run `Decides` for the preliminary first-hit
event. The continued tree decides its arbitrary refinement event genuinely,
because the native continuation reveals every coordinate. This module does
not prove the infinite-volume theorem or discharge the concrete adapter.
-/

set_option autoImplicit false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set
open scoped ENNReal

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On an actual finite host, the continuation/HK lower bound and the
RouteGeometry/vdBK upper bound combine to the squared estimate for one
literal first-target route intersected with the three-point event.

Only the three preliminary-tree obligations are assumed. In particular, the
conclusion itself is not an input. The event at the continuation/HK numerator
is the literal joint event on `nativeDfsContinuation`; the middle step maps it
into the strictly larger connection-only event estimated by `RouteGeometry`.
-/
theorem routeAt_joint_sq_le_two_prod_mul_of_dfs_adapter
    (G : SimpleGraph V) (root t z : V)
    (q : Sym2 V → unitInterval) (hq : ∀ e, e ∉ G.edgeSet → q e = 0)
    (htz : t ≠ z)
    (hcont : GladkovAmalgam.FiniteTree.GladkovCS.Continues
      (dfsTree G root {t, z}) (nativeDfsContinuation G root {t, z}))
    (hS : GladkovAmalgam.FiniteTree.GladkovCS.AllS (dfsTree G root {t, z}))
    (hdec : GladkovAmalgam.FiniteTree.GladkovCS.Decides (dfsTree G root {t, z})
      (routeAt G root {t, z} t)) :
    law q (routeAt G root {t, z} t ∩ (conn root t ∩ conn root z)) ^ 2 ≤
      2 * law q (conn root z) * law q (conn t z) *
        law q (routeAt G root {t, z} t) := by
  let A : Set (Config V) := routeAt G root {t, z} t
  let D : Set (Config V) := conn root t ∩ conn root z
  let B : Set (Config V) := A ∩ D
  let T := dfsTree G root {t, z}
  let T' := nativeDfsContinuation G root {t, z}
  let μ := prodBernoulli (GladkovAmalgam.twoProfile q)
  let U : Set (Set (Sym2 V × Bool)) :=
    {ν | GladkovAmalgam.copy false ν ∈ routeAt G root {t, z} t ∩ conn root z ∧
      GladkovAmalgam.FiniteTree.evalFirst (dfsTree G root {t, z}) ν ∈ conn root z}
  have hdecB : GladkovAmalgam.FiniteTree.GladkovCS.Decides T' B := by
    intro ν p hν η hη
    have heq : GladkovAmalgam.copy false ν = GladkovAmalgam.copy false η := by
      ext e
      exact GladkovAmalgam.FiniteTree.copy_false_mem_iff_of_follows
        hν.2 hν.1 hη.1 (by rw [evalRevealed_nativeDfsContinuation]; trivial)
    rw [heq]
  have hlower : law q B ^ 2 ≤ law q A * μ (GladkovAmalgam.FiniteTree.joint T' B B) := by
    exact GladkovAmalgam.FiniteTree.GladkovCS.continuation_hk_sq_of_isUpperSet
      q T T' hcont hS (dfsTree_wellFormed G root {t, z})
      (nativeDfsContinuation_wellFormed G root {t, z}) hdec hdecB rfl
      ((isUpperSet_conn root t).inter (isUpperSet_conn root z))
  have heval (ν : Set (Sym2 V × Bool)) :
      GladkovAmalgam.FiniteTree.evalFirst T' ν =
        GladkovAmalgam.FiniteTree.evalFirst (dfsTree G root {t, z}) ν := by
    rw [show T' = nativeDfsContinuation G root {t, z} from rfl,
      evalFirst_nativeDfsContinuation]
    simp only [GladkovAmalgam.FiniteTree.evalFirst, evalSet_dfsTree]
  have hsub : GladkovAmalgam.FiniteTree.joint T' B B ⊆ U := by
    intro ν hν
    change GladkovAmalgam.copy false ν ∈ B ∧
      GladkovAmalgam.FiniteTree.evalFirst T' ν ∈ B at hν
    refine ⟨⟨hν.1.1, hν.1.2.2⟩, ?_⟩
    rw [← heval]
    exact hν.2.2.2
  have hupper : μ (GladkovAmalgam.FiniteTree.joint T' B B) ≤
      2 * (law q (conn root z) * law q (conn t z)) := by
    calc
      μ (GladkovAmalgam.FiniteTree.joint T' B B) ≤ μ U := measure_mono hsub
      _ ≤ 2 * (law q (conn root z) * law q (conn t z)) := by
        exact routeAt_joint_le_two_prod G root {t, z} (by simp) htz.symm q hq
  change law q B ^ 2 ≤ 2 * law q (conn root z) * law q (conn t z) * law q A
  calc
    law q B ^ 2 ≤ law q A * μ (GladkovAmalgam.FiniteTree.joint T' B B) := hlower
    _ ≤ law q A * (2 * (law q (conn root z) * law q (conn t z))) := by
      gcongr
    _ = 2 * law q (conn root z) * law q (conn t z) * law q A := by ring

/-- Finite-host Gladkov three-point assembly at constant eight.  The route
partition and both route-mass comparisons are the production theorems for
`FiniteDFS.routeAt`; both squared route masses come from
`routeAt_joint_sq_le_two_prod_mul_of_dfs_adapter` rather than being inputs.

This is still conditional on the displayed concrete preliminary-DFS adapter
facts.  It is not an infinite-volume passage and is not claimed as I.2.7.
-/
theorem three_point_sq_le_of_native_dfs_adapter
    (G : SimpleGraph V) (root b c : V)
    (q : Sym2 V → unitInterval) (hq : ∀ e, e ∉ G.edgeSet → q e = 0)
    (hbc : b ≠ c)
    (hcont : GladkovAmalgam.FiniteTree.GladkovCS.Continues
      (dfsTree G root {b, c}) (nativeDfsContinuation G root {b, c}))
    (hS : GladkovAmalgam.FiniteTree.GladkovCS.AllS (dfsTree G root {b, c}))
    (hdecb : GladkovAmalgam.FiniteTree.GladkovCS.Decides (dfsTree G root {b, c})
      (routeAt G root {b, c} b))
    (hdecc : GladkovAmalgam.FiniteTree.GladkovCS.Decides (dfsTree G root {b, c})
      (routeAt G root {b, c} c)) :
    law q (conn root b ∩ conn root c) ^ 2 ≤
      8 * law q (conn root b) * law q (conn b c) * law q (conn c root) := by
  have hbcset : ({c, b} : Finset V) = {b, c} := Finset.pair_comm c b
  have hb := routeAt_joint_sq_le_two_prod_mul_of_dfs_adapter
    G root b c q hq hbc hcont hS hdecb
  have hc := routeAt_joint_sq_le_two_prod_mul_of_dfs_adapter
    G root c b q hq hbc.symm
    (by simpa only [hbcset] using hcont) (by simpa only [hbcset] using hS)
    (by simpa only [hbcset] using hdecc)
  apply Gladkov.three_point_sq_le_of_dfs_route_bounds q root b c
    (routeAt G root {b, c} b) (routeAt G root {b, c} c)
  · exact measure_threePoint_two_routeAt G root b c q hq hbc
  · simpa only [conn_symm c root] using hb
  · simpa only [hbcset, Set.inter_comm, conn_symm c b] using hc
  · exact measure_routeAt_le_conn G root {b, c} b q
  · simpa only [conn_symm c root] using measure_routeAt_le_conn G root {b, c} c q

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

set_option linter.hashCommand false

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

#print axioms routeAt_joint_sq_le_two_prod_mul_of_dfs_adapter
#print axioms three_point_sq_le_of_native_dfs_adapter

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS
