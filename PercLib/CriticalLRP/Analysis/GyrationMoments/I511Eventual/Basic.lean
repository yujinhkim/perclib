/-
New work in Ultramath `smx7u053k`, member `m4`, Direction D.
Read-only production base `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`.
Source: Hutchcroft, arXiv:2508.18807v1, Lemma I.5.11, PDF p. 64.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.Radius
public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.I512.FirstMomentHD

/-!
# Public dependencies for the source-facing Lemma I.5.11 assembly

`Radius` contains the actual near/far and calibrated-radius lower bounds.
`FirstMomentHD` derives their normalized first-moment input from literal HD(2)
or HD(3), constructive subcritical finite means, and critical uncut-mean
divergence.  No later gyration result is imported.
-/
