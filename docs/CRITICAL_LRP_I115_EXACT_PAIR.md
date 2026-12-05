# Theorem I.1.15: exact bounded pair and capstone

## Status and source scope

**I.1.15 is FULL at the project's explicit named-input scope.** The final export is

```lean
PercLib.CriticalLRP.I115Final.exists_exact_pair_moments_tail_caseTwo
```

in `PercLib/CriticalLRP/Analysis/CriticalDimension/Audit.lean`. For an arbitrary
normalized `SourceModelData M`, its inputs are `M.SubcriticalFiniteMean`,
`M.uncutMean M.betaCrit = ⊤`, genuine almost-sure finiteness of the uncut
critical cluster (`hfin`), `d = 3α`, and `Hydro M`. These named inputs are not
claimed to have been instantiated from the paper's canonical lattice model.

The output constructs `A,Astar : ℝ → ℝ` with global positivity, boundedness,
measurability and slow variation; exact `MutuallyInverse M.α A Astar`; every real
and `ENNReal` (I.1.16) cutoff-moment limit for natural `p ≥ 1`; and the actual
uncut critical tail. The tail is stated using
`I17const (M.α / M.betaCrit) (Astar n) / √(n : ℝ)`, which is the source
normalization `(α/βc)√(2/(π Astar n)) · n^(-1/2)` in the positive branch.

This is not a promotion of I.1.17's separate superprocess theorem, and it does
not repair I.5.7.

## Exact inverse construction

Let `ρ = 2α > 0` and let `f = scaleMap α A₀` be the scale of the actual bounded
positive slowly varying cutoff-moment factor `A₀` produced by the I.4.2/I.4.20
package.

1. `RVRegularization/Defs.lean` takes the running future infimum and proves it
   monotone and ratio-one with `f`. Clamping and a unit average give a globally
   monotone continuous nonnegative function, again ratio-one with `f`. Earlier
   candidate files with invalid continuity/average proofs were not integrated;
   every needed result was re-proved and independently checked.
2. `ExactScale/Defs.lean` adds `strictifier (ρ/2) r + 1`, where the strictifier
   is the identity at nonpositive arguments and `r^(ρ/2)` at positive ones. The
   added terms are negligible relative to every RV(`ρ`) scale, including
   `ρ ≤ 1`; the earlier linear-shift restriction is not present. The result is
   continuous, strictly increasing, divergent at both ends, and ratio-one with
   `f`.
3. Before radius one, the scale is patched to `G(1) r^ρ`; before zero, it is
   the identity. This creates a continuous strictly increasing surjection
   `G : ℝ → ℝ`, hence an order isomorphism, with `G(0) = 0`, positive values at
   positive arguments, and exact early power law.
4. `ExactBoundedPair` defines, on positive arguments,

   $$A(r) = G(r)/r^\rho,\qquad A^*(n) = n/(G^{-1}(n))^\rho,$$

   with value one on the nonpositive axes. Exact scale and inverse-scale
   identities, literal mutual inversion, positivity, boundedness, measurability
   and slow variation are proved. On `0 < n ≤ G(1)`, exact inversion gives
   `Astar n = G(1)` (not its reciprocal). The inverse factor also equals
   `A(G^{-1}(n))`, which supplies its global bound; its regular variation comes
   from comparison with the generalized inverse of the exact new scale.
5. Ratio-one replacement preserves all real and `ENNReal` moment asymptotics.
   The I.3.2 restoration and inverse-scale transport then produce the actual
   uncut tail, with critical extinction retained as a genuine input rather
   than inferred from uniqueness of an infinite cluster.

## Independent checks

The coordinator rebuilt the complete member dependency chain with
`-DwarningAsError=true`, `-DautoImplicit=false`, and
`-Dweak.linter.mathlibStandardSet=true`, using module-matched `.olean` paths.
The imported helpers, generic pair construction, final assembly and capstone
all passed. After migration to production, `lake build --wfail PercLib`, every
focused strict check of the exact chain, and the import-closure script passed.
The production `#print axioms` report of the final capstone contains exactly
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx`, `sorry`, `admit`,
`native_decide`, custom axiom, model replacement, or target-tail premise occurs.

The changes remain uncommitted integration work. No push, PR, CI completion or
public release is claimed by this document.
