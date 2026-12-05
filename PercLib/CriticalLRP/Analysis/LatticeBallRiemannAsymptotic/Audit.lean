module

public import PercLib.CriticalLRP.Analysis.LatticeBallRiemannAsymptotic.Basic

/-!
# Axiom audit for normalized lattice-ball Riemann asymptotics
-/

set_option autoImplicit false
set_option linter.hashCommand false

namespace LongRangePercolation.LatticeBallRiemann.SourceNormData
#print axioms pow_shell_le_explicit
#print axioms latticeBall_wmono_sub_scaledIntegral_isBigO
#print axioms latticeBall_wmono_sub_scaledIntegral_isBigO_atTop
#print axioms tendsto_latticeBall_wmono_div_pow
#print axioms latticeBall_wmono_isEquivalent
end LongRangePercolation.LatticeBallRiemann.SourceNormData

namespace PercLib.CriticalLRP.I518.SourceModelData
#print axioms tendsto_sourceLatticeBallPow_div_pow
#print axioms tendsto_sourceLatticeBallPow_ratio_one
#print axioms sourceLatticeBallPow_isEquivalent
end PercLib.CriticalLRP.I518.SourceModelData
