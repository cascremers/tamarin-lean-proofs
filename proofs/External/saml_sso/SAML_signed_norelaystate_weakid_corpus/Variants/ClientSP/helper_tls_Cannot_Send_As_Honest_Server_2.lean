import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.helper_tls_Sends_as_Server_Only_if_Compromised
import TamarinDyLean.ProtocolProofs.FreshAction
import TamarinDyLean.ProtocolProofs.FreshDetermines

open SAML_signed_norelaystate_weakid

namespace SAML_signed_norelaystate_weakid_ClientSP.helper_tls_Cannot_Send_As_Honest_Server_2
open Tamarin.Semantics CausalPredecessor
private abbrev T := SAML_signed_norelaystate_weakid_ClientSP.deep
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) T.sig.equations
private abbrev row (s : String) (xs : List (MsgE FV PV T.sig.equations)) : GFact FV PV T.sig.equations := ⟨s,false,xs⟩

theorem proof : SAML_signed_norelaystate_weakid_ClientSP.helper_tls_Cannot_Send_As_Honest_Server_2 := by
  intro tr adm θ sorted A hA C _ S _ id hId m hm i j ⟨sent,start⟩
  obtain ⟨u,comp⟩ := helper_tls_Sends_as_Server_Only_if_Compromised.proof tr adm θ sorted A hA id hId m hm i sent
  change tr.actionOccursAt (row "Compromise_Agent" [cls A]) u at comp
  obtain ⟨v,xs,_,⟨made,fields⟩,_⟩ := priorArguments T
    ⟨"Client_Starts_TLS",false,some [1,2]⟩ ⟨"Adversary_Sends_as_Server",false,some [0,1]⟩
    [⟨"New_Server_TLS_Session",false,some [0,1]⟩] 3 (by decide +kernel) (by decide +kernel)
    (by intro h; contradiction) adm.1 sent (k := [cls A,cls id]) rfl
  change some [cls (xs 1),cls (xs 2)] = some [cls A,cls id] at fields
  simp only [Option.some.injEq,List.cons.injEq,and_true] at fields
  change tr.actionOccursAt (row "Client_Starts_TLS" [cls (xs 0),cls (xs 1),cls (xs 2)]) v at made
  rw [fields.1,fields.2] at made
  change tr.actionOccursAt (row "Client_Starts_TLS" [cls C,cls S,cls id]) j at start
  have times := Theory.fresh_action_time adm.1 (by decide +kernel) 2 2
    (by change (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument "Client_Starts_TLS" 2) = true; decide +kernel)
    (by change (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument "Client_Starts_TLS" 2) = true; decide +kernel) rfl rfl made start
  subst v
  have same := Theory.sameTimeAction adm.1 "Client_Starts_TLS" (by decide +kernel) rfl rfl made start
  have servers : cls A = cls S := Option.some.inj (congrArg (fun f => f.args[1]?) same)
  rw [servers] at comp
  exact ⟨u,comp⟩

#tamarin_check_axioms proof
end SAML_signed_norelaystate_weakid_ClientSP.helper_tls_Cannot_Send_As_Honest_Server_2
