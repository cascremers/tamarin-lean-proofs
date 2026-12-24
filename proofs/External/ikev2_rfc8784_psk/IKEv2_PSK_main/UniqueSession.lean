import External.ikev2_rfc8784_psk.IKEv2_PSK_main.SessionParameters
import TamarinDyLean.ProtocolProofs.IndexedBudget

namespace IKEv2PSK_main.UniqueSession
open Tamarin.Semantics PresharedKeys AuthPayload AuthOrigin

theorem init {ex : Execution FV PV E} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ}
    (first : Execution.Fired T ex i R[6] σ) (second : Execution.Fired T ex j R[6] τ)
    (nonce : cls (v σ "n_init") = cls (v τ "n_init")) : i = j := by
  have t := IndexedBudget.uniqueTime (T := T) [("StateInitI",4)] [("IKE_SA_WeakAgreementI",2)]
    (by decide +kernel) (by decide +kernel) ⟨ex,valid,rfl⟩ (cls (v τ "n_init"))
    (f := R[6].actions[2].inst E σ) (g := R[6].actions[2].inst E τ)
    (congrArg some nonce) rfl
    ((first.firingAt valid).action R[6].actions[2] (List.getElem_mem ..))
    ((second.firingAt valid).action R[6].actions[2] (List.getElem_mem ..))
  have eq : i+1 = j+1 := by exact_mod_cast t
  omega

theorem resp {ex : Execution FV PV E} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ}
    (first : Execution.Fired T ex i R[7] σ) (second : Execution.Fired T ex j R[7] τ)
    (nonce : cls (v σ "n_resp") = cls (v τ "n_resp")) : i = j := by
  have t := IndexedBudget.uniqueTime (T := T) [("StateInitR",5)] [("IKE_SA_CompletedTightR",3)]
    (by decide +kernel) (by decide +kernel) ⟨ex,valid,rfl⟩ (cls (v τ "n_resp"))
    (f := R[7].actions[3].inst E σ) (g := R[7].actions[3].inst E τ)
    (congrArg some nonce) rfl
    ((first.firingAt valid).action R[7].actions[3] (List.getElem_mem ..))
    ((second.firingAt valid).action R[7].actions[3] (List.getElem_mem ..))
  have eq : i+1 = j+1 := by exact_mod_cast t
  omega

end IKEv2PSK_main.UniqueSession
