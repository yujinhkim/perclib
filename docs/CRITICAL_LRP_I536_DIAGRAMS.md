# Direction F — Lemmas I.5.36 / I.5.37 (diagrammatic joint moments)

## Integration note

Production modules: `LevyAnalysis/I536/{Defs,Core,Assembly,Chart,Check,SourceForm,Axioms}.lean`. All 19 audited capstones use only propext/Classical.choice/Quot.sound. The percolation internal limits and canonical measure formula remain unproved; no FULL I.5.36 or I.5.37 is claimed.


Hutchcroft, *Critical long-range percolation I*, arXiv:2508.18807v1.
Source text: supplied PDF pp. 96–99 (statements I.5.36 p. 97, I.5.37 p. 98; proofs pp. 97–99).
Production base `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, Lean 4.35.0.

Everything below is strict-compiled with

```
lake env lean -o <M>.olean -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true <M>.lean
```

(`./build.sh` runs `Defs, Core, Assembly, Chart, Check, SourceForm, Axioms` sequentially in that
order).  `Axioms.lean` reports, for every exported capstone, only
`propext, Classical.choice, Quot.sound`.  No `sorry`, `admit`, `native_decide`, custom axiom,
`toReal ⊤ = 0`, finite-window substitute, `cutoffPiFamily` or `disjSet` shortcut occurs.

Files live in `.ultramath/smx6qbmks/m6/`; nothing in production was modified.

## What is proved

### 1. The tree-diagram limit (the analytic core of I.5.36)

`Core.tendsto_diagram_integral`.  Let `E = ℝ^d = Fin d → ℝ`,
`K : ℝ → E → ℝ`, `G : E → ℝ`, `Φ : (Fin k → E) → ℝ`, `M : ℝ`, `B : Fin k → Set E`.
Hypotheses: `Measurable (K t)`, `Measurable G`; `IntegrableOn (K t) (B i)`, `IntegrableOn G (B i)`;
`∀ i, Tendsto (fun t => ∫ x in B i, |K t x - G x|) l (𝓝 0)` (Lemma I.5.35's local `L¹`
convergence); `|Φ y| ≤ M` and `Φ y ≠ 0 → ∀ i, y i ∈ B i` (bounded test functional supported in a
product of boxes).  Conclusion:

```
Tendsto (fun t => ∫ y : Fin k → E, (∏ i, K t (y i)) * Φ y) l
  (𝓝 (∫ y : Fin k → E, (∏ i, G (y i)) * Φ y)).
```

Method.  Each kernel factor carries its own integration variable, so the box integral factorises by
Tonelli (`Defs.integral_indicator_prod_erase`), and the telescoped difference
`∏ K - ∏ G = Σ_j (K-G)(y_j) ∏_{i≠j}(|K|+|G|)(y_i)` (`Defs.abs_prod_sub_prod_le_sum`) gives

```
|∫ ((∏ K) - (∏ G)) Φ| ≤ Σ_j M · (∫_{B j} |K-G|) · ∏_{i≠j} D_i ,   D_i = 3 ∫_{B i} |G| + 1,
```

with `D_i` supplied by uniform local `L¹` boundedness, which is itself a consequence of local `L¹`
convergence (`Core.hK_ev`).  **No product-over-trees integrability or mixed-moment domination
hypothesis is needed for this step**: it is exactly the "apply Lemma I.5.35 and the dominated
convergence theorem" step of the source proof, made rigorous.  This is posted on the board as f15.

### 2. The source's spatial (vertex-coordinate) form

The source's diagram lives in vertex coordinates `∫ ∏_{i~j} κ(x_i - x_j) ∏_i φ_i(x_i) dx`, with the
root pinned at `0` and `2n-1` free variables.  `Chart.lean` proves the change of variables to the
tree's own edge differences is measure preserving:

* `Chart.TreeShape`: parent function `par : Fin k → Fin (k+1)` with `(par i).1 ≤ i.1` (increasing
  rooted labelling; the last vertex is always a leaf).  `edgeVar`, `chart`, `restrict`,
  `lastParent`, `lastVal`.
* `Chart.TreeShape.chart_snoc`: peeling the last leaf gives
  `chart (snoc x' t) = snoc (chart' x') (lastVal x' - t)`.
* `Chart.lintegral_snoc`: the measure-preserving decomposition at the last vertex.
* `Chart.lintegral_chart_eq`: for every `Measurable Ψ : (Fin k → E) → ℝ≥0∞`,
  `∫⁻ x, Ψ (chart x) = ∫⁻ y, Ψ y` (induction on `k`; the leaf peel is the single substitution
  `t ↦ lastVal x' - t`, which preserves Lebesgue measure).
* `Chart.map_chart_eq`: `Measure.map chart volume = volume`.
* `Chart.integral_chart_eq`: `∫ x, F (chart x) = ∫ y, F y` for `Integrable F`.

`SourceForm.lean` then identifies the chart as a linear equivalence and transports the test
functions: `chart_add`, `chart_smul`, `chartLM`, `chart_injective` (parent indices strictly
decrease), `chartEquiv : (Fin k → E) ≃ₗ[ℝ] (Fin k → E)`,
`measurable_chartEquiv_symm` (linear on a finite-dimensional space), the compact support box
`Bsupp φ = (· - ·) '' ((insert 0 (⋃ i, tsupport (φ i))) ×ˢ (⋃ i, tsupport (φ i)))`
(`measurableSet_Bsupp`), and the common bound `exists_bound_of_hasCompactSupport`
(`IsCompact.exists_bound_of_continuousOn` on the topological support).  The capstones are
`SourceForm.tendsto_diagram_source_form'` (literal hypotheses) and
`SourceForm.tendsto_diagram_source_form` (with the bound `M` supplied explicitly):

```
Tendsto (fun t => ∫ x : Fin k → E, (∏ i, K t ((T.chart x) i)) * ∏ i, φ i (x i)) l
  (𝓝 (∫ x : Fin k → E, (∏ i, G ((T.chart x) i)) * ∏ i, φ i (x i)))
```

for **every** rooted tree `T` with `k` non-root vertices and **every** tuple of continuous
test functions with compact support — **no nonnegativity and no bound are assumed** (the bound is
derived).  (The source's "it suffices to consider nonnegative `φ_i`" is a convenience there; here
the sign-changing statement is proved directly.)  `tendsto_diagram_finset_source_form'` sums this
over any finite family of tree shapes with coefficients, which is the source's `Σ_{T ∈ 𝒯_n}`: for
fixed `n` that family is finite, so no summability input is required at this step.

### 3. The iterated-limit shape and the internal `R → ∞` limits

`Assembly.i536_double_limit` states I.5.36 as an iterated limit: given that, for each fixed `s`,
the normalised cluster moment `M s R` has the internal limit `diagFun (K s) Φ` (the source's
Theorem I.5.21 asymptotics combined with the regular variation of `σ⁻¹`, `E|K|`, `Ê|K|`), it
produces (i) every internal `R → ∞` limit is well defined at fixed `s > 0`, and (ii) the `s → ∞`
limit of those limits equals `diagFun G Φ`.  Part (ii) is `tendsto_diagram_integral`; part (i) is
carried by the labelled input.

### 4. The `n = 0` sharp-level mechanism of I.5.37

`Assembly.exists_continuousOn_div_of_support_away`: a bounded continuous `f` on `[0,∞)` vanishing on
`[0,ε]` gives a bounded continuous `x ↦ f x / x` on `[0,∞)`.  This is exactly the step "considering
the function `F(x) = x⁻¹ f(x)`" in the source's `n = 0` case (and the `g(µ_R(ℝ^d))` weights of
I.5.33).

### 5. Non-vacuity

`Check.tendsto_diagram_integral_check` instantiates **all** hypotheses of the core theorem with
`B i = univ`, `Φ = 1`, `M = 1`, `G` measurable and globally integrable, and the rescaled family
`K t = (1 + (t+1)⁻¹) • G`, with the local `L¹` difference computed explicitly as
`|(t+1)⁻¹| ∫ |G| → 0`.  The resulting limit statement is genuine (not a constant sequence).
`SourceForm.tendsto_diagram_source_form` is likewise non-vacuous: its hypotheses are standard
measurability, local integrability on the compact support box, and the I.5.35 local `L¹` limit.

## What remains (honest gaps)

1. **Percolation-side moment expansion (Theorem I.5.21 / Corollary I.5.22).**  The joint moments
   `(1/η(R)) E_{β_c,σ⁻¹(sR)}[∏ µ_R[φ_i]]` and their internal `R → ∞` asymptotics are not
   formalised anywhere in production (I.5.21 PARTIAL, I.5.22 NOT FORMALIZED).  The internal limit
   is therefore a labelled input in `i536_double_limit`, not a conclusion.  Consequently **I.5.36
   is not promoted to FULL**: what is proved is its complete analytic content, i.e. the passage
   from I.5.35's local `L¹` limit through the (finite) tree sum to the joint-moment limit.
2. **The canonical measure `N` and the identification `Σ_T ∫∏ G = N[∏ µ[φ_i]]` (source (I.1.11)).**
   Not available in production; hence the limit is stated as the `G`-diagram functional rather
   than as `N[∏ µ[φ_i]]`.
3. **I.5.37's ratio/Carleman step.**  The deduction from joint moments to the weak convergence
   (I.5.54) and hence to `N[f(µ[ψ])(µ[φ])^n]` needs I.5.34's moment bound and Carleman's
   criterion, both unproved in production (I.5.34 PARTIAL).  Only the underlying `x⁻¹ f(x)`
   mechanism (item 4 above) is formalised here; I.5.37 is **not** claimed.

No errata were found in I.5.36/I.5.37: the printed statements are consistent, and the only source
defect relevant to this direction, the stray superscript in (I.5.53), belongs to the I.5.35 packet
and is already recorded in `docs/CRITICAL_LRP_I535.md`.  The printed proof of I.5.36 says "it
suffices to consider nonnegative `φ_i`"; the formal proof does not use that reduction.

## Source correspondence

| source | Lean |
|---|---|
| Lemma I.5.35 (local `L¹` limit) | hypothesis `hconv` of `tendsto_diagram_integral`; production capstone `LevyAnalysis.I535.Source.lemma_I_5_35_sourceDisplacementDensity` |
| I.5.36 display | `tendsto_diagram_source_form'` (per tree, compactly supported continuous `φ`), `tendsto_diagram_finset_source_form'` (finite tree sum) |
| I.5.36 "each internal `R → ∞` limit is well-defined" | `i536_double_limit` |
| I.5.36 proof, dominated convergence after I.5.35 | `tendsto_diagram_integral` |
| I.5.36 proof, "it suffices to consider nonnegative `φ_i`" | not needed (`tendsto_diagram_source_form` is sign-changing) |
| I.5.37 proof, `F(x) = x⁻¹ f(x)` | `exists_continuousOn_div_of_support_away` |
