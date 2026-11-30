module
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.ClusterDecides.HaltingLaw
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.ClusterDecides.Stages

/-! # Focused checks of canonical cluster-tail decision and finite witnesses
-/

set_option linter.hashCommand false
@[expose] public section

#check @LRP.ClusterReveal.model_lawTailAt_eq
#check @PercLib.CriticalLRP.lawTailEvent_eq_iUnion
#print axioms LRP.Reveal.Inf.exists_mem_iquer_of_incident
#print axioms LRP.Reveal.Inf.exists_cap_iff
#print axioms LRP.ClusterReplay.replayTree_halts_iff_clusterCard
#print axioms LRP.ClusterReplay.replayTree_step_some_of_not_tail
#print axioms LRP.ClusterReveal.reach_iff
#print axioms LRP.ClusterReveal.clusterVol_configOf
#print axioms LRP.ClusterReveal.canonical_haltingSet
#print axioms LRP.ClusterReveal.model_lawTailAt_eq
#print axioms PercLib.CriticalLRP.lawTailEvent_eq_iUnion
#print axioms PercLib.CriticalLRP.stageSet_mono
#print axioms PercLib.CriticalLRP.iUnion_stageSet_eq
#print axioms PercLib.CriticalLRP.lawTailAt_eq_iSup_stage
