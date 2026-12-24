import Distribution.examples.fm24_cardpayments.Shared.Terminal.CardTerminalCommitOrigin

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private abbrev hasChannel (ch : C) (args : List C) := args[9]? = some ch

/-- A terminal channel is allocated once and transferred linearly from the
cryptogram receive, through CVM processing, to the final terminal state. -/
theorem oneTerminal {ex : Exe} (valid : Valid ex) (ch : C) :
    LinearStages.Single ex R[32].premises[0].name (hasChannel ch) := by
  have ready : LinearStages.Single ex "Terminal_Ready_For_CVM_C8" (hasChannel ch) := by
    apply LinearStages.transfer valid (LinearStages.fresh valid cleanFresh ch)
    intro ep he i σ _ key
    change ep ∈ [(R[26],R[26].conclusions[0]),(R[27],R[27].conclusions[0])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · exact ⟨by decide +kernel,R[26].premises[2],by decide +kernel,rfl,rfl,congrArg (fun x => [x]) (Option.some.inj key)⟩
    · exact ⟨by decide +kernel,R[27].premises[2],by decide +kernel,rfl,rfl,congrArg (fun x => [x]) (Option.some.inj key)⟩
  have processed : LinearStages.Single ex "Terminal_Processed_CVM_C8" (hasChannel ch) := by
    apply LinearStages.transfer valid ready
    intro ep he i σ _ key
    change ep ∈ [(R[28],R[28].conclusions[0]),(R[29],R[29].conclusions[0]),(R[30],R[30].conclusions[0])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨by decide +kernel,R[28].premises[0],.head _,rfl,rfl,key⟩
    · exact ⟨by decide +kernel,R[29].premises[0],.head _,rfl,rfl,key⟩
    · exact ⟨by decide +kernel,R[30].premises[0],.head _,rfl,rfl,key⟩
  apply LinearStages.transfer valid processed
  intro ep he i σ _ key
  change ep ∈ [(R[31],R[31].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨by decide +kernel,R[31].premises[0],.head _,rfl,rfl,key⟩

theorem terminalTime {ex u v actor peer actor' peer' role t} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) (check : offlineNeedsPIN = true)
    (left : ex.trace.actionOccursAt (row "Commit" [cls actor,cls peer,cls (terminalBody role t)]) u)
    (right : ex.trace.actionOccursAt (row "Commit" [cls actor',cls peer',cls (terminalBody role t)]) v) : u = v := by
  obtain ⟨i,σ,f,rfl,a,_⟩ := terminalCommitOrigin valid check left
  obtain ⟨j,τ,g,rfl,b,_⟩ := terminalCommitOrigin valid check right
  obtain ⟨n,_,δ,issuer,_,_,channelN,txN⟩ := responseOrigin valid f
  obtain ⟨m,_,γ,issuer',_,_,channelM,txM⟩ := responseOrigin valid g
  have sameIndex := LinearStages.unique (oneIssuerCommit valid adm θ sorts (cls t)) issuer issuer'
    (p := R[39].premises[0]) (q := R[39].premises[0]) (.head _) (.head _) rfl rfl rfl rfl
    (congrArg some (a.trans txN).symm) (congrArg some (b.trans txM).symm)
  obtain rfl := sameIndex
  have sameIssuer := issuer.same.symm.trans issuer'.same
  have sameChannel : issuerChannel δ = issuerChannel γ := Option.some.inj
    (congrArg (fun r : GroundRuleInstance FV PV E => r.premises[0]? >>= (·.args[3]?)) sameIssuer)
  have ch := channelN.trans (sameChannel.trans channelM.symm)
  exact congrArg tick (LinearStages.unique (oneTerminal valid (cls (F τ "channelID"))) f g
    (p := R[32].premises[0]) (q := R[32].premises[0]) (.head _) (.head _) rfl rfl rfl rfl (congrArg some ch) rfl)

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
