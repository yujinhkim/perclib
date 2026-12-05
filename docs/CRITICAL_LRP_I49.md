# Source comparison: Hutchcroft Lemma I.4.9

## Verdict: FULL

The primary new capstone is
`PercLib.CriticalLRP.PowerLawI42.sourceModel_lemma_I_4_9` in `General.lean`, for an
**arbitrary** normalized `SourceModelData` with `3 * M.α < M.d`.
`sourceModelWitness_lemma_I_4_9` in `Main.lean` is only its canonical
exact-power-law specialization. The general declaration proves the complete I.4.9
statement and additionally returns cutoff finiteness and the normalized first-moment
limit. No `hac`, `hae`, `hemeas`, or `herr` premise remains in either capstone.

Production is `.scratch/critical-lrp-orchestration`, HEAD
`02feb43807cc159ad3ae2fb37bae8b8dfab7a480`, Lean 4.35.0. The supplied PDF
`attachments/i-want-you-to-ljpx/tom1.pdf` has the required SHA-256
`c6fa1e85ebe807d99d03417030eb6b6b8e153bd4b357b60c4e6538cc921e22a3`,
recomputed locally. The requested `.scratch/source/paper-tex.txt` is absent in
this mounted checkout. The same supplied source is preserved at
`.scratch/i52/source/Zd_renormalizationHD.tex`; I.4.9 is at lines 1691--1704
(supplied PDF pp. 37--38).

## Source clauses and retained hypotheses

The source domain is not restricted to the canonical witness: `M` may carry any
normalized source norm `M.S` and any profile `M.K` satisfying the standing
`SourceModelData` nonnegativity, antitonicity, differentiability, integral identity,
and profile-error fields. The general theorem uses precisely that structure, not a
special norm or exact power law.

The source assumes $d>3\alpha$ and asks for a finite threshold after which

- $\mathbb E_{\beta_c,r}|K|\le(2\alpha/\beta_c)r^\alpha$;
- $\mathcal E_{1,r}\le(16\alpha^3/\beta_c^3)r^{3\alpha-d}$; and
- $\overline{\mathcal E}_{1,r}$ is logarithmically integrable.

The capstone proves all three with exactly `16`, `3 * α - d`, and the composite
error `I420Case3.cutError M`. Its normalized limit is an additional strengthening,
not a replacement for any source clause. There are no unfinished source clauses.

Exactly two probabilistic phase-transition inputs remain, as required:

1. `hsub : M.SubcriticalFiniteMean`, finiteness of the uncut first mean at every
   strictly subcritical intensity.
2. `htop : M.uncutMean M.betaCrit = ⊤`, uncut critical-mean divergence.

The positivity of `betaCrit` is derived from `htop`. The normalized-error
constant and its threshold are constructed internally by
`exists_uniform_cutErrorAt_bound`, not retained as parameters. No finite critical
mean, AC, ODE, HD, hierarchical, process, or asymptotic premise is introduced.

## What was completed

### Elaboration repair in the preserved artifact

`Probe.lean` records the minimal reproduction of the original
`stdEdgeWeightAt_le_div_cutKernel` failure: `field_simp` under a local priority-2000
`Classical.decEq` instance generated the kernel mismatch `id (Eq.refl true)` versus
`decide (0 = 0)`. The failing example is kept commented; the same example compiles
in a section with that instance disabled. `Basic.lean` applies precisely this
scoped repair to the one lemma, without changing its statement.

### Arbitrary-intensity integrated Russo identity

At the actual law `M.cutLawAt β r`, the new proofs supply finite-edge Russo,
countable vertex interchange, mixed incident transport, and the exact off-corner
primitive. In particular:

- `cutEdgeDerivAt_mul_pivotalFlux_le` gives the actual per-edge standardization;
- `summable_sMomentInfFluxAt_of_cutMomentAt_two` gives absolute vertex summability
  from a finite second moment;
- `lintegral_paperSumAt_eq_exclMassAt` uses the arbitrary-intensity cutoff law's
  translation invariance for mass transport;
- `tsum_sMomentInfFluxAt_eq_rhsScalarAt` identifies the full infinite vertex sum;
- `intervalIntegral_rhsScalarAt_eq_sub_of_offCornerWindow_of_absDeriv` gives the
  integrated first-moment identity off attained radii.

Finite windows are used only as exhaustions and error-control sets. No finite
window replaces the infinite-volume cutoff measure.

### Finite corners, compact AC, and the a.e. ODE

`markBoxChangeI49`, `markEscapeI49`, and `boxNullI49` are defined only in
`Basic.lean`. They implement the genuine common-mark proof of left and right
continuity of the arbitrary-intensity cutoff mean. The cluster finite-box and
escape arguments are proved, not assumed.

For an arbitrary positive compact window, `integrableOn_abs_deriv_K_Ioi` gives a
real integrable majorant for `|K'|`. This is not inferred from the zero value of a
possibly nonintegrable Bochner integral: `M.K_pos` makes the integral in
`K_eq_integral` strictly positive, and `integral_undef` therefore rules out
nonintegrability. The pointwise scalar-degree estimate then integrates the Russo
flux without an invented early-tail bound.

`integral_rhsScalarAt_eq_sub_of_cornerRadii_of_absDeriv` glues the off-corner
primitive across the finite attained-radius set. Consequently
`ac_ae_cutMassRealAt_ode_one_of_subcritical` proves, at every `β < betaCrit`,

- absolute continuity of the actual cutoff mean on every `[1,R]`; and
- almost everywhere on `[1,∞)`, the exact derivative
  `(1-cutErrorAt) * β * r^(-α-1) * F_β(r)^2`.

No differentiability at an attained corner is asserted. Every `toReal` used in
these arguments is guarded by a finiteness proof; there is no `toReal ⊤ = 0`
shortcut.

### Normalized error and final assembly

`ErrorBound.lean` imports the arbitrary-intensity work and retains only the proved
accepted direction-B components: the literal card-function bridges, the native
tree-graph coefficient `3`, the subcritical finite-mean lemma, and
`exists_uniform_cutErrorAt_bound`. The latter gives one normalized absolute-error
bound uniformly on `betaCrit/2 ≤ β < betaCrit` with no factor-two or normalized
limit premise.

`General.lean` first discharges the real-strip `β.toNNReal` conversions and applies
the arbitrary-`M` corner-safe factor-2 bootstrap. Its finite critical first-moment
tail, together with radius monotonicity and the first-to-all-moments theorem, gives
`∀ r > 0, M.cutMomentAt M.betaCrit 2 r ≠ ⊤`. The arbitrary-`M`
AC/AE theorem therefore applies at `betaCrit` itself. The critical cubic defect
bound is supplied by `cutE1_nonneg_and_le_three_of_finite`, so it does not require
a finite uncut critical mean. The accepted abstract scalar assembly then yields the
exact-16 bound, composite log-integrability, and normalized limit. `Main.lean`
specializes this general declaration to the canonical witness. Older conditional
theorems in `Basic.lean` are intermediate material only; the primary FULL claim is
the new `sourceModel_lemma_I_4_9` in `General.lean`.

## Validation

`./build.sh` performs a sequential build, after removal of the local object
cache, of `Defs`, `Probe`, `Basic`, `ErrorBound`, `General`, and `Main`. Every module uses

```
lake env lean -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true
```

with this directory as the Lean root and the production `LEAN_PATH`. The final
run succeeds for every module. `Main.build.log` reports only
`propext`, `Classical.choice`, and `Quot.sound` for the arbitrary-intensity AC/AE
theorems, the uniform error theorem, and the final capstone. Earlier
`Basic.build.log` audits likewise contain only those axioms. A source scan finds
no `sorry`, `admit`, `native_decide`, or custom `axiom`. Production, git metadata,
workflows, dependencies, and other members' files were not modified, and no
package-wide or concurrent full build was run.


## Production integration

Only the new general normalization/error layer is placed under `Analysis/Cutoff/I49/{ErrorBound,General,Main}.lean`. It reuses the identical arbitrary-intensity prefix already integrated for I.4.10 at `Analysis/Cutoff/AllSubcritical/{Defs,Basic}.lean`, avoiding duplicate declarations. `sourceModel_lemma_I_4_9` is the primary FULL export; `sourceModelWitness_lemma_I_4_9` is only its canonical specialization.
