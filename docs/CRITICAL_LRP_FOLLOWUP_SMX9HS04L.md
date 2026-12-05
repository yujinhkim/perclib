# Follow-up PARTIAL integration report

## Status

The focused run `smx9hs04l` closed with **five accepted PARTIAL solutions**. It
also left the added-mass and positive-cutoff packages, which the coordinator read,
rebuilt, and protected with explicit standard-only axiom audits. These helpers
are now integrated in production, but **no new FULL numbered statement is
claimed**. The ledger stays **50 FULL / 20 PARTIAL / 5 NOT FORMALIZED**.

## Package and source mappings

| Production module(s) | Member source | Scope |
|---|---|---|
| `Analysis/GyrationMoments/I53/Basic` | `smx9hs04l/m1/PercLib/CriticalLRP/Analysis/GyrationMoments/I53/Basic.lean` | Spatial I.5.5 endpoint and radius bridge; mixed-window input remains. |
| `VolumeMoments/HigherMoments/I521/SignedDiagram/{Defs,Basic,Factor,Audit}` | `smx9hs04l/m8/I521/{Defs,Basic,Factor,Audit}.lean` | Signed non-plane diagrams, exact RootCut and joined Fubini factorization. |
| `LevyAnalysis/I534/Brownian/{Defs,Basic,Assembly,Audit}` | `smx9hs04l/m4/{Defs,Basic,Assembly,Audit}.lean` | Literal covariance-transported Green comparison, convolution and labelled factorial bounds; stable case and canonical `N` not supplied. |
| `LevyAnalysis/I536/CanonicalCoding/{Basic,LeafTests,TwoLeaf,Audit}` | `smx9hs04l/m6/PercLib/CriticalLRP/LevyAnalysis/I536/CanonicalCoding/{Basic,LeafTests,TwoLeaf,Audit}.lean` | Signed leaf tests and exact two-leaf canonical chart coding with factor four. |
| `Analysis/GyrationMoments/I54/Boundary{Basic,ODE,Lower,Main,Audit}.lean` | `smx9hs04l/m2/PercLib/CriticalLRP/Analysis/GyrationMoments/I54/Boundary{Basic,ODE,Lower,Main,Audit}.lean` | Hydro-boundary ODE, gyration, and uncut lower bound conditional on actual distinct windows. |
| `LevyAnalysis/I532/AddedMass/{Basic,Audit}` | `smx9hs04l/m5/PercLib/CriticalLRP/LevyAnalysis/I532/AddedMass/Basic.lean` plus coordinator audit | Actual independent shift coupling, no-avoidance block and capped/natural/real added-mass bounds. |
| `LevyAnalysis/I530/SourcePositive/{Basic,Main,Audit}` | `smx9hs04l/m3/{Basic,Main}.lean` plus coordinator audit | Literal source support/moment and exact stopped-law Laplace identities. |

The detailed source reports are in `CRITICAL_LRP_I53_SPATIAL_BRIDGE.md`,
`CRITICAL_LRP_I521_SIGNED_DIAGRAM.md`, `CRITICAL_LRP_I534_BROWNIAN.md`,
`CRITICAL_LRP_I536_CANONICAL_CODING.md`, `CRITICAL_LRP_I54_BOUNDARY.md`,
`CRITICAL_LRP_I532_ADDED_MASS.md`, and `CRITICAL_LRP_I530_STOPPED_LAPLACE.md`.

## Verification

Every migrated helper passed the project's strict focused Lean options, then
`lake build --wfail PercLib` and import closure over **2,184 modules**. The later
full production validation passed as well: **36,669 declarations** with **zero
nonstandard axioms and zero `sorryAx`**, all **71 Python tests**, and the complete
semantic/source-restitution guards. The parent source digest is recorded in the
current validation marker, not inferred from an earlier run.

No `sorry`, `admit`, `native_decide`, custom axiom, false I.5.10/two-alternative
shortcut, finite model substitution, or canonical-diagram-as-`N` premise was
used. Actual missing mathematical inputs are stated in the row-specific reports.
No commit, push, PR, independent mirror or release is claimed.
