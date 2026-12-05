# Trinomial algebra and the source interface for Lemma I.5.18

`Analysis/GyrationMoments/I518/{Trinomial,Defs,Factor,Audit}.lean` integrates
the independently reviewed `.ultramath/smx6qbmks/m2` algebraic packet.

## Proven content

- `evenTri_eq_signAvg`: the even part of the trinomial with exact coefficients
  `(2p)!/((2a)!(2b)!(2c)!)` is the average of eight signed versions of
  `(±A ±B ±C)^(2p)`. This explains why the leading source terms have even
  exponents without discarding odd terms.
- `abs_pow_sub_evenTri_le_pow` gives the explicit odd remainder bound in terms
  of `|A|^(2p)`, `|B|^(2p)` and `|C|^(2p)`.
- `sum_evenTri_factor` and its lattice/ball/weighted forms factorise the leading
  trinomial group over the two finite clusters, with the displacement
  decomposition `z-x = (z-y)+y+(-x)` exactly as in (I.5.21). At `p=1`, the
  source's three terms are recovered.
- The actual model has definitions for the spatial moment, the unit-source-ball
  even moment and the explicit right-hand side of I.5.18, including the two
  excluded indices. Nonnegativity, strict source-ball positivity for `u ≠ 0`,
  and strict positivity of the surviving `(0,0,p)` term are proved under their
  stated finite-moment and positivity assumptions.
- `Lemma_I_5_18_statement` is **a definition of a target, not a proof of
  Lemma I.5.18**. It deliberately excludes `u = 0` from the ratio formulation.

## Deliberately unfinished mathematical inputs

The ordinary total-moment asymptotics in `I420/CaseOne` control `$E|K|^p$`,
not finiteness of the spatial `displacementMoment`, and not the mixed-window
negligibility. At the original packet's integration the following were open;
item 3 has subsequently been completed by a companion module, while the other
items remain open:

1. spatial Russo/flux exchange and appropriate arbitrary-order
   differentiability for the actual infinite cutoff law;
2. the mixed spatial estimate
   `$E[|K∩B_r||K|\sum_{x∈K}⟨x,u⟩^{2p}]
   = o(|B_r|E|K|\max(E\sum_x⟨x,u⟩^{2p},r^{2p}E|K|))$`,
   including a corrected replacement at the critical dimension for the false
   literal I.5.10 two-alternative inequality;
3. weighted lattice-ball Riemann sums — **now supplied by**
   `Analysis/LatticeBallRiemannAsymptotic` on the actual arbitrary normalized
   source norm, including the degree-zero case and a ratio-one statement only
   for nonzero direction; see `docs/CRITICAL_LRP_LATTICE_RIEMANN_ASYMPTOTIC.md`;
4. the deferred Case-2/Case-3 analytic assembly and its valid source
   hypotheses.

The packet does not promote I.5.18, use a finite-window law, convert
`toReal ⊤ = 0`, or add a target conclusion as an axiom.

The four modules and the explicit 31-declaration axiom audit were rebuilt
independently with the required strict flags. All axiom reports contain only
`propext`, `Classical.choice` and `Quot.sound`.
