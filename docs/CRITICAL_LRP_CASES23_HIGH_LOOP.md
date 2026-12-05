# I.5.29 Cases 2/3: high-loop weighted-path bounds

## Scope and source anchors

This is new mathematics for the **on-path, single-marked-edge diagram** in the proof of Lemma I.5.29, Cases 2 and 3. It is not a discharge of the whole `hE` hypothesis and not a conditional wrapper around `restoredSplitResidual`.

Source read directly: `paper-tex.txt` lines 2591--2623 (proof of Lemma I.5.29, Cases 2 and 3), especially the four displays beginning “In this case, we can take `ℓ₁,ℓ₂ ≥ 2` and use Cauchy–Schwarz”. The earlier path/off-path split is at lines 2593--2607. The polygon input is the existing production theorem `exists_uniform_source_polygon_bound_of_triangle_first_moment_all_radii` in `Analysis/Polygon/SmallRadius.lean`, line 432, implementing I.4.18 at `ell ≥ 4`.

Production at `../../../.scratch/critical-lrp-orchestration` was read but never modified. No commits, builds of the package, dependency changes, or writes to another member occurred.

## Actual objects

Let `T = M.cutTwoPoint r` and `P[ell] = polyK T ell`, the actual infinite matrix powers of the range-truncated law. In `Defs.lean`:

* `latticeEuclidean` embeds `Fin d → ℤ` into `EuclideanSpace ℝ (Fin d)`. It does **not** use the supremum norm on `Fin d → ℝ`, and does not replace the source norm by a Euclidean norm in any kernel computation.
* `euclideanWeight p x = ‖latticeEuclidean x‖₂^p`.
* `weightedCutEdge M r p a b = euclideanWeight p (a-b) * T a b`.
* `cutSpatialMoment M r p = ∑' x, euclideanWeight p x * T 0 x`, denoted `Q` below.
* `splitSquareFactor M r p ell x = ∑' (a,b), P[ell] x a ^2 * weightedCutEdge M r p a b`, denoted `F[ell,x]`.
* `splitPathDiagram M r p ell1 ell2 y = ∑' (a,b), P[ell1] 0 a * weightedCutEdge M r p a b * P[ell2] b y`, denoted `D(y)`.

These are exactly the real-valued `T_r` diagrams in the source, with repetitions and both endpoints retained. There is no finite-lattice or scalar-tensor substitute.

## Proved mathematical results

`Main.lean` first proves, directly for these cutoff powers: symmetry, arbitrary additive composition, translation invariance, real row summability from finite cutoff susceptibility, the entry bound `P[n] x y ≤ χ^(n-1)` for positive `n`, and square-row summability. It also proves exact translation of weighted edge rows and infinite nonnegative Cauchy–Schwarz with summability of the product.

The central proved identities and bounds are:

1. **Square factor identification** (`splitSquareFactor_eq`):
   `F[ell,x] = P[2*ell] x x * Q`.
   The proof factors each weighted edge row by translation and identifies `∑' a, P[ell] x a ^2` with `P[2*ell] x x` by composition and symmetry. No arbitrary envelope occurs.

2. **Actual infinite weighted-path Cauchy–Schwarz**
   (`splitPathDiagram_le_sqrt_splitSquareFactor`):
   `D(y) ≤ sqrt F[ell1,0] * sqrt F[ell2,y]`.
   The proof uses `u(a,b)=P[ell1]0a*sqrt(q(a,b))` and `v(a,b)=P[ell2]yb*sqrt(q(a,b))`. Symmetry and `prodComm` identify the second square sum. Summability of both square arrays and of `u*v` is proved, so no infinite-series Cauchy–Schwarz step is hidden.

3. **Diagonal normal form**
   (`splitPathDiagram_le_sqrt_diagonal_mul_spatialMoment`):
   `D(y) ≤ sqrt (P[2*ell1]00 * P[2*ell2]00) * Q`.
   Translation is proved for every matrix power and moves the second diagonal from `yy` to `00`.

4. **High-loop polygon envelope**
   (`exists_splitPathDiagram_polygon_envelope`): for `ell1,ell2 ≥ 2`, hence `ell=ell1+ell2+1 ≥ 5`, there are `c,C>0` with
   `D(y) ≤ C * E_c(r) * χ^(ell-4) * Q`, where
   `E_c(r) = (M.nablaTail (r^c)).toReal + r^(-c)` and `χ=(M.cutMassAt r 0).toReal`.
   The proof inserts the actual I.4.18 bound at orders `2*ell1` and `2*ell2` and checks the exact natural-number identity
   `(2*ell1-3)+(2*ell2-3)=2*(ell-4)`.
   The radicand of the two polygon upper bounds is exactly the square of the displayed envelope, without odd-power or natural-subtraction tricks.

`Expectation.lean` proves the naming/fidelity link (`ofReal_cutSpatialMoment`):
`ENNReal.ofReal Q = ∫⁻ ω, spatialMomentENN (euclideanWeight p) 0 ω ∂(M.cutLaw r)`.
Thus `Q` is the real connectivity-sum normal form of the genuine nonnegative cluster expectation. Real summability justifies the `ofReal`/`tsum` interchange.

## All hypotheses retained

For the first three results, the only inputs beyond `SourceModelData` are:

* `hχ : M.cutMassAt r 0 ≠ ⊤`, used for the real matrix-power calculus and square-row summability;
* `hW : Summable (fun x => euclideanWeight p x * M.cutTwoPoint r 0 x)`, the genuine finite weighted spatial moment, used for weighted double sums and product Cauchy–Schwarz.

For the polygon envelope only, additionally:

* `hr : 0 < r`;
* `hP : Tendsto (fun r => (M.cutMassAt r 0).toReal / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)`, the named first-moment input to the existing I.4.18 producer;
* `hTri : openTriangleSelf ... 0 < ⊤`, its finite open-triangle input;
* `hℓ₁ : 2 ≤ ℓ₁` and `hℓ₂ : 2 ≤ ℓ₂`.

No `hA`, `hE`, `restoredSplitResidual`, arbitrary `η`, arbitrary diagram envelope, global axiom, or `Input` structure is introduced.

## Exact remaining work (not claimed)

* The result is **per `y`**, not the normalized window `r^(-d) * ∑_{y∈B_r} D(y)`. To obtain the source little-o, one still needs the normalized source-ball count factor and a proof that the relevant polygon error `E_c(r)` tends to zero, followed by the limit in `r`.
* No independence of the diagram on the split `(ell1,ell2)` is asserted; the bound is proved for each split individually.
* The `ell=3,4` marked-edge regimes are not reproved here. No erroneous `ell=2` route is used.
* The off-path first sum in the source (weights on edges off the `0`-to-`y` path) is untouched, as is its I.4.18/Propositions I.4.20/I.5.14 asymptotic comparison.
* The I.4.17-like reduction from restored old/new/mixed diagrams to these two schematic diagram families remains unproved. No implication about `restoredSplitResidual`, `I529.SharedError`, or normalized `hE` is stated.

The first exactly unproved downstream source step after this deliverable is therefore the normalized source-ball sum and little-o comparison for the on-path high-loop term; after that, the off-path term and the restoration-to-diagram reduction remain.

## Verification

Run from `.ultramath/smxa3x7g7/m4` in the swarm workspace:

```bash
OWN=$PWD
P=../../../.scratch/critical-lrp-orchestration
cd "$P"
lake env lean -R "$OWN" -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true -o "$OWN/Defs.olean" \
  -i "$OWN/Defs.ilean" "$OWN/Defs.lean"
export LEAN_PATH="$OWN:$(lake env printenv LEAN_PATH)"
lean -R "$OWN" -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true -o "$OWN/Main.olean" \
  -i "$OWN/Main.ilean" "$OWN/Main.lean"
lean -R "$OWN" -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true -o "$OWN/Expectation.olean" \
  -i "$OWN/Expectation.ilean" "$OWN/Expectation.lean"
lean -R "$OWN" -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true -o "$OWN/Audit.olean" \
  -i "$OWN/Audit.ilean" "$OWN/Audit.lean"
```

All commands succeeded. `Audit.log` audits all 22 declarations: every one has exactly `[propext, Classical.choice, Quot.sound]`. A source scan found no `sorry`, `admit`, `native_decide`, or `axiom` declarations. No package-wide build was run.

Final source/log SHA-256:

```text
5af8ff903465f28f2cd3ea31c51ab914cf396db39696835d518d869b831e53cb  Defs.lean
3918476c983ebbae84444fdb0c7b94583b9d543f52e9083a69d57a8902462164  Main.lean
b83472800d40a77c229e8b9eaca6f9c077be9c5047c1d57b58d797cc91ae128d  Expectation.lean
b2eca21cc23821cf3efa6c0ba50e5deed184e43f6baaa56406a2621e5e5531f1  Audit.lean
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  Defs.log
7b010b35b621e5bc62118948ebddc92a982a4e4ec60766c55e1521c8eee3c7b1  Main.log
e68e4746c97b49706197302501f8fa210eda5ff12339651b3779f58ab17350a3  Expectation.log
16fb10bbf0fa78121d645ce250fb11e0ae3c825171e231c50f76bc6bc1d8c398  Audit.log
```
