import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_weakagreement_seaf_ue_KeyConf_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.ReplayModel
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_weakagreement_seaf_ue_KeyConf_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.NC_weakagreement_seaf_ue_KeyConf_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev_SymHssProofs

namespace «5G_aka».Replay
open DY Tamarin

theorem refute_secrecy_seaf_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev : ¬ secrecy_seaf_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev := by
  intro valid
  have holds := (semantics_iff secrecy_seaf_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1
    valid sKey2 rKey2 linearKey2 restrictionsKey2
  exact TamarinDyLean.ev_false (actionAt_iff sKey2) (by native_decide) holds

end «5G_aka».Replay
