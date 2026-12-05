# I.5.8 source-faithful normalized brackets and attained-radius limits

## Valid normalized statement at a single radius

`Analysis/GyrationMoments/I58SourceFidelity/Basic.lean` proves scalar
cancellation and absolute-bracket transfer from an already known derivative:
if `deriv F r = cQ` with `c ≠ 0`, then `deriv F r / c = Q`. This is not a
license to claim a derivative wherever Lean's `deriv` has a conventional value.

For the actual second displacement moment on the real loop-safe cutoff,
`abs_normalized_deriv_secondDisplacementMoment_sub_i58_leading_le_sharp`
divides the bare four-term derivative by positive `β_c |J'` and gives the sharp
error `3 Gq + 6 G`. The leading sources remain the actual separated-moment
forms, with no change of carrier or replacement of finite-moment facts. Only
that radius's genuine `HasDerivAt` and denominator are required.

## A.e. normalized capstone

`exists_ae_normalized_secondDisplacementMoment_i58_of_subcritical_first`
combines this transfer with the accepted Normalized capstone. It preserves:

* canonical interval integrability and endpoint integrated FTC;
* every exhaustion and off-corner hypothesis;
* both accepted window bounds `R ≤ r` and `r ≤ R + 1`;
* a separately obtained threshold `N ≤ r` on which `deriv K r < 0`;
* the real four-term `HasDerivAt`;
* `deriv` normalized by positive `β_c |deriv M.K x|`, exactly equal to the genuine
  four-term bracket; and the source-shaped normalized error term.

The threshold `N` is a separate requirement, obtained independently from
`M.exists_error`. It is not assumed to align with the particular unit window
returned by the earlier capstone. This exposes the remaining overlap/global
extension problem rather than presenting a possibly vacuous interval as a
compact-AC proof.

## Three logically distinct layers

1. **Interval meaning.** On a valid tail interval, the real moment should be
   absolutely continuous and obey the FTC, yielding a genuine derivative almost
   everywhere. Corner countability alone proves neither AC nor the FTC. This
   packet does not establish the global version.
2. **Normalized differential display.** At almost every valid radius, the
   normalized derivative can be identified with the actual four-term bracket,
   whose deviation from the leading terms has sharp or source-shaped bounds.
   This is compatible with jumps at an exceptional attained radius.
3. **Algebraic estimates at all radii.** The accepted every-`r ≥ 1` bracket
   inequality and genuine `IsBigO (𝓟 (Ici 1))` control raw bracket minus
   leading. They do not provide every-radius differentiation, nor the AC/FTC
   needed for an unrestricted normalized differential rendering.

The amplitude comparison constant is separate: an explicitly proved arbitrary
`C` with `dot(v,u)^2 ≤ C ρ(v)^2` is not identified with `‖u‖²`. The sharp
`3 Gq + 6 G` statement is not silently coarsened during this audit.

## Counterexample scope

The audited `I.4.1` counterexample proves that, at attained radii in a
normalized power-law source witness, the strict-left and closed-right first-
moment derivatives differ by a positive activation-shell term. Therefore the
general two-sided every-radius derivative assertion already fails for the first
moment under positive β_c and constructive subcritical first-moment finiteness.
This is **not** a newly constructed explicit directional second-moment
counterexample, nor a counterexample for `u = 0`. A special cancellation of a
higher moment would require its own proof. It does prevent promoting the
printed derivative expression for an arbitrary cutoff moment to FULL on an
every-attained-radius reading.

Finite subdivision would require local derivative/FTC packages on each piece
and suitable continuity at all joins; a countable joining argument would need
an actual AC/summable-flux estimate. Neither the fixed-radius bracket bound
nor big-O alone supplies those missing inputs.

The ledger remains PARTIAL until global valid AC/FTC or another mathematically
faithful differentiability formulation replaces the missing clause. No FULL
promotion follows from this correction.

## Verification

The member source, emitted artifact and audit were independently rebuilt with
strict Lean 4.35.0 flags. The migrated production Audit also passes. The four
new principal reports, both attained-radius counterexamples, the every-radius
algebraic estimate and the normalization-tail theorem all use exactly
`propext`, `Classical.choice`, and `Quot.sound`.
