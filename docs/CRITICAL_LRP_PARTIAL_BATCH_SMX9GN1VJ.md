# Accepted PARTIAL integration batch

## Status

The source ledger remains **50 FULL / 20 PARTIAL / 5 NOT FORMALIZED**. This batch
integrates reviewed helper results; it does not introduce another FULL theorem.
The separate exact-pair capstone for I.1.15 is documented in
`CRITICAL_LRP_I115_EXACT_PAIR.md`.

All 21 initial helper modules, followed by the three I.5.37 analytic-transfer
modules, passed focused strict checks with `warningAsError`, disabled
`autoImplicit`, and the project's standard linter set. The production
`lake build --wfail PercLib` and the import-closure script passed for **2,161
modules**. These module numbers describe the validation scope, not source
coverage. The full current-source validation is run separately.

## Source-to-production mapping

Shortened integration comments identify member packets. The complete mappings
are retained here for provenance.

| Member source | Production module(s) | Content and remaining boundary |
|---|---|---|
| `smx9fpg1a/m3/RegularizedMomentPackage.lean` | `Analysis/CriticalDimension/RegularizedMoments` | Ratio-one replacement of real and ENNReal I.1.16 moments and size-biased chi-square convergence; no tail construction. |
| `smx9fpg1a/m5/InverseAsymptotics.lean` | `Analysis/CriticalDimension/InverseAsymptotics` | Exact order-isomorphism inverse asymptotics and inverse-factor regular variation; no model-tail result. |
| `smx9fpg1a/m6/I513LogRate/{Main,Audit}.lean` | `Analysis/GyrationMoments/I513/LogRate/{Main,Audit}` | Conditional coefficient closure and scalar obstructions. Full error rates are still explicit inputs, not consequences of ordinary log integrability. |
| `smx9fpg1a/m7/{Defs,Basic,Position,Audit}.lean` | `LevyAnalysis/I534/LabelledDiagram/{Defs,Basic,Position,Audit}` | Exact labelled non-plane diagram and factorial/Riesz estimate. Canonical $N$, concrete Green-kernel instantiation and percolation limits remain open. This was an unsubmitted member packet independently checked by the coordinator. |
| `smx9gn1vj/m1/.../LaplaceAE/AsymptoticDriver/Main.lean` | `Analysis/GyrationMoments/LaplaceAE/AsymptoticDriver/Main` | Signed compact-AC/a.e. driven-ODE asymptotics for $h/H\to1$; no percolation driver or every-radius derivative. This was an unsubmitted member packet independently checked by the coordinator. |
| `smx9gn1vj/m1/.../LaplaceAE/StableMoment/FormalEGF/Basic.lean` | `Analysis/GyrationMoments/LaplaceAE/StableMoment/FormalEGF/Basic` | Formal stable-range EGF identity, including odd inverse series. Recurrence-to-series-ODE and analytic convergence remain open. |
| `smx9gn1vj/m2/.../I54/Basic.lean` | `Analysis/GyrationMoments/I54/Basic` | Case-1 genuine uncut lower concentration, conditional corrected comparison, and counterexample to literal $r^{-2}$ upper control. See `CRITICAL_LRP_I54_CORRECTION.md`. |
| `smx9gn1vj/m3/I521/{Defs,Basic,Audit}.lean` | `VolumeMoments/HigherMoments/I521/{Defs,Basic,Audit}` | Exact splitting algebra, multiplicities, lexicographic descent and signed recurrence uniqueness. Actual cluster-moment recurrences remain open. |
| `smx9gn1vj/m4/.../I536/LeafWeighted{,Check,Audit}.lean` | `LevyAnalysis/I536/LeafWeighted{,Check,Audit}` | Arbitrary signed leaf-weighted dominated diagram limits, finite sums and a genuine nonvacuity example. Percolation limits, concrete domination and canonical $N$ remain open. |
| `smx9gn1vj/m5/{Basic,Assembly,Audit}.lean` | `LevyAnalysis/I537/{Basic,Assembly,Audit}` | Factorial-moment weak convergence, iterated tests and sharp-level identity. Weighted percolation laws and canonical $N$ inputs remain open. |
| `smx9gn1vj/m6/{Basic,Audit}.lean` | `LevyAnalysis/I535/SourceTreeScaling/{Basic,Audit}` | Arbitrary-source cutoff/all-tree scaling and a.e. density identification. Positive-cutoff differentiation remains open. |
| `smx9gn1vj/m7/.../I518/MomentComparison.lean` | `Analysis/GyrationMoments/I518/MomentComparison` | Infinite weighted Hölder inequality at the actual cutoff law. Spatial Russo/mixed-window estimates and ratio-one ODE remain open. |
| `smx9gn1vj/m8/.../I532/EscapeMoment.lean` | `LevyAnalysis/I532/EscapeMoment` | Increasing escape/mass comparison and actual gyration Markov bound. Added-mass coupling and uniform tightness remain open. |

## Explicit non-claims

No error rate is inferred just from logarithmic integrability or ratio-one.
No conditional named upstream estimate is treated as the upstream theorem.
No diagram functional is identified with canonical excursion measure.
No finite cluster/window is substituted for the actual infinite cutoff law.
No every-radius attained-radius two-sided derivative is asserted.
No `sorry`, `admit`, `native_decide`, custom axiom or `sorryAx` occurs in the
integrated helper sources; corresponding focused axiom reports use only the
three permitted foundational axioms.

Further research is in `smx9hs04l`; it targets remaining actual boundary,
derivative, coupling, kernel, rate, signed-tree and canonical-coding gaps. Its
registered directions are not results. No commit, push, PR, mirror rebuild or
release is claimed here.
