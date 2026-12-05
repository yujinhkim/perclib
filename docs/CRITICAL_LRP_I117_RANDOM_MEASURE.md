# I.1.17 — mass-windowed moment convergence (PARTIAL)

## Recommendation

**PARTIAL, not FULL I.1.17.** This packet proves the missing noncompact
random-measure analytic step from tightness and mass-windowed test-moment
convergence to weak convergence of **normalized probability laws**. It also
constructs a cemetery normalization for finite threshold laws. It does not
construct the percolation empirical cluster measure, the canonical integrated
superprocess excursion measure, or the I.5.32/I.5.33/I.5.49 model inputs, and
it does not finish the final threshold/Portmanteau removal. In particular this
is not the already-integrated scale package or the old generic metric diagonal
lemma relabelled as the theorem.

## Source fidelity

Read directly from `attachments/i-want-you-to-ljpx/tom1.pdf`, pp.17–18 and
pp.91–94, and the corresponding production `paper-tex.txt` lines 323–337 and
2774–2840. I.1.17 assumes `d = 3α < 6` and `Hydro`, uses
`ζ = E|K|²/(4E|K|)` and `η = 4(E|K|)²/E|K|²`, and asserts the
`η(r)⁻¹`-normalized uncut law above `|K| ≥ λζ(r)` converges to canonical `N`
above total mass `λ`. The stable spatial density in the integrated
`I117/Defs.lean` remains the correct `α/(α+d)` times the actual normalized
source norm to power `-d-α`.

The source's I.5.4 proof uses (a) I.5.32 tightness, (b) I.5.33 iterated limits
for `g(mass μ) μ[φ]^n`, (c) the fixed-`s` added-mass estimate (I.5.49), then
(d) weak convergence for bounded compactly supported `g` away from zero,
tightening to bounded `g`, and the no-atom Portmanteau step at every `λ > 0`.
This packet addresses only the moment-measure sentence in (d), plus cemetery
normalization. No other clause is represented as proved.

## What is proved

`PercLib/CriticalLRP/I117/RandomMeasure/Defs.lean`:

* `testEval μ φ` is the real value of `μ.testAgainstNN φ`, for nonnegative
  bounded continuous `φ`.
* `massWindow g μ = g(μ.mass)` and
  `windowedMoment g φ μ = g(μ.mass) * ∏ i, μ[φ i]`.
* The source compact support of `g` is essential: an explicit radius bound
  proves every such moment is bounded despite unbounded total mass. All are
  continuous in the weak topology on `FiniteMeasure E`.
* `windowedMomentBCF` packages them as genuine bounded continuous functions.

`PercLib/CriticalLRP/I117/RandomMeasure/Basic.lean`:

* Multiplication multiplies the compact windows and concatenates test tuples.
  The algebra is restricted to `g 0 = 0`, exactly including the source's
  support-away-from-zero convention.
* Urysohn windows separate unequal positive masses while vanishing at zero;
  nonnegative bounded continuous tests separate equal-mass finite Borel
  measures. Hence this algebra separates all finite measures.
* `tendsto_integral_of_mem_momentAlgebra` propagates convergence through the
  complete generated algebra, not just its displayed generators.
* `tendsto_probabilityMeasure_of_windowedMoments` applies the genuine
  tightness/separating-algebra weak-convergence theorem. There is **no** input
  asserting weak convergence or moment determinacy of the desired limit.
* `cemeteryProbability` pads a finite law of mass `q ≤ C` by a Dirac at the
  zero finite measure and normalizes by `C > 0`. For bounded continuous `F`
  with `F 0 = 0`, its integral is exactly `C⁻¹ ∫ F dΛ`.

All declarations use the existing finite-measure topology and integration API;
no custom axiom, global `Input` structure, `sorry`, `admit`, or `native_decide`
occurs.

## Exact conditional interface and scope

The convergence theorem takes ordinary existing probability measures
`ν i`, `νlim` on `FiniteMeasure E`, together with:

1. tightness of the actual family of their underlying measures;
2. convergence of every mixed windowed moment with `g 0 = 0`, arbitrary finite
   test tuple, and the same limit functional on `νlim`; and
3. `[BorelSpace (FiniteMeasure E)]` and
   `[PolishSpace (FiniteMeasure E)]`, in addition to actual-carrier Borel and
   closed-approximation regularity used for test separation.

The mixed-tuple formulation is not a new theorem-shaped target: from the
source's single-test powers it follows by algebraic polarization,

```
n! x₁⋯x_n = Σ_{S ⊆ [n]} (-1)^(n-|S|) (Σ_{i ∈ S} x_i)^n,
```

then finite linearity of integration. That polarization reduction was not
needed for this abstract interface and is not separately exported here.

Items (1)–(3) are explicit and are **not claimed as discharged for
percolation**. In particular production's Giry measurable space on
`FiniteMeasure E` does not automatically supply the Polish/Borel coherence
instances required by the library theorem. This remains a real formal
obstacle, not an axiom silently introduced by the packet.

## Remaining obstacles to FULL I.1.17

1. Construct the normalized finite empirical cluster measure on the actual
   source carrier, including the infinite-cluster/default case,
   measurability, and exact total mass `|K|/ζ(r)` above the positive threshold.
2. Supply genuine `N` with its spatial stable-motion and canonical moment/total
   mass characterization; the earlier Dirac mass projection is insufficient.
3. Instantiate I.5.32 tightness and I.5.33 (and, if used, the I.5.37)
   nontruncated uncut moment limits; derive the fixed-`s` bounded-functional
   error from (I.5.49) without choosing `s_R` or assuming the desired limit.
4. Establish the required Polish/Borel compatibility and turn finite threshold
   laws into the normalized form used by the main theorem, or complete the
   cemetery/tightness argument without circularly assuming threshold-mass
   convergence.
5. Remove compact mass windows with I.5.32, apply the canonical no-atom
   property at each positive `λ`, and prove the literal threshold-law
   Portmanteau conclusion. The scale theorem alone proves none of these.

Accordingly no unconditional canonical-model statement or conditional FULL
row promotion is recommended.

## Validation

Run `./validate.sh` in this directory. It writes only inside this member
packet. The script creates a private hard-link overlay of production's
already-built `.olean` tree solely because Lean's module system needs one
coherent `PercLib` root for cross-file audit imports; production is never
written and no package-wide build is run. Both sources are checked from
current production Lake with the exact required options, private `-R`, and
import-matched outputs under `out/Audit/PercLib/CriticalLRP/I117/RandomMeasure`.

Final command: `./validate.sh` (exit status 0). The exact complete output is
`strict-check.log`. Every exported theorem has a `#print axioms` report there;
all contain only `propext`, `Classical.choice`, and `Quot.sound`.

Final source SHA-256:

```
8cc2b05eb341b7f3163eed9f8e5dcb7d42eee1ae597524ae6004eab108ff7920  Defs.lean
ded6c58ff0f18d42b55233b67f8b32509a11a38d0c84e853500c31a499d02962  Basic.lean
```
