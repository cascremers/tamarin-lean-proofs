import External.emverify_visa_dda.Visa_DDA_Low_Fix.BankPath

namespace Visa_DDA_Low_Fix.TerminalAgreement
open Tamarin.Semantics GroundExecution CorpusLarge.Visa SigningRegistration SignedRecords Certificates CardRecords TerminalFlow BankPath
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
noncomputable section

abbrev txLocal (σ : GSubst FV PV) := R[53].premises[0].args[5].inst σ
abbrev txCard (σ : GSubst FV PV) := rawTx (fr σ "PAN") (R[46].premises[0].args[1].inst σ)
  (v σ "CTQ") (R[46].premises[0].args[2].inst σ) (v σ "ATC") (v σ "AC") (v σ "IAD")
abbrev Disclosed (ex : m.Exe) (t : Rat) := ∃ a : Message, a.Built T.sig ∧ ∃ k,
  ex.trace.actionOccursAt (row "Honest" [cls a]) t ∧ ex.trace.actionOccursAt (row "Compromise" [cls a]) k

theorem cleanOfHonest {ex : m.Exe} {t : Rat} (no : ¬ Disclosed ex t) {a : Message} (built : a.Built T.sig)
    (honest : ex.trace.actionOccursAt (row "Honest" [cls a]) t) : Clean m ex (cls a) := by
  rintro ⟨k,leak⟩
  exact no ⟨a,built,k,honest,leak⟩

theorem localMode (σ : GSubst FV PV) : isDDA (cls (txLocal σ)) := by
  change isDDA (cls (rawTx _ (pair (lit "DDA") _) _ _ _ _ _))
  rw [liftTx]
  unfold isDDA
  rw [rightQ_pair,leftQ_pair,liftPair (lit "DDA") _,leftQ_pair]

theorem localPAN (σ : GSubst FV PV) : leftQ (cls (txLocal σ)) = cls (fr σ "PAN") := by
  exact TupleTags.left_pair tags.fstEq _ _

variable {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
theorem localSource {i r σ} (finish : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (name : p.name = "Terminal_Received_AC_Visa") {cid nonce : m.Q}
    (fields : (p.inst E σ).args = [cls (pub σ "Terminal"),cls (pub σ "Bank"),cls (pub σ "CA"),nonce,
      cid,cls (txLocal σ),cls (fr σ "channelID")]) :
    ∃ j τ, j < i ∧ Execution.Fired T ex j R[52] τ ∧ cls (pub τ "Bank") = cls (pub σ "Bank") ∧
      cls (pub τ "CA") = cls (pub σ "CA") ∧ cls (tx52 τ) = cls (txLocal σ) ∧ cls (fr τ "channelID") = cls (fr σ "channelID") := by
  obtain ⟨ep,he,τ,j,lt,sent,same⟩ := finish.origin valid p mem
  rw [name] at he
  change ep ∈ [(R[52],R[52].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have data := (congrArg Fact.args same).trans fields
  exact ⟨j,τ,lt,sent,Option.some.inj (col data 1),Option.some.inj (col data 2),Option.some.inj (col data 5),Option.some.inj (col data 6)⟩

include valid in
theorem cardRunning {i pan bank tx} (proof : Evidence ex i pan bank tx) :
    RunningBefore ex i pan (cls (lit "Terminal")) (roleData "Card" "Terminal" tx) ∧
    RunningBefore ex i pan bank (roleData "Card" "Bank" tx) := by
  obtain ⟨j,τ,lt,fire,rfl,rfl,rfl⟩ := proof
  have sentTx : cls (txCard τ) = sent τ := liftTx .. 
  constructor
  all_goals
    refine ⟨((j+1 : Nat) : Rat),?_,by exact_mod_cast (show j+1 < i+1 by omega)⟩
    rw [← sentTx,← liftRole]
  · exact (fire.firingAt valid).action R[46].actions[0] (List.getElem_mem ..)
  · exact (fire.firingAt valid).action R[46].actions[1] (List.getElem_mem ..)

include valid in
theorem localCard {i r σ} (adm : T.IsAdmissibleTrace ex.trace) (finish : Execution.Fired T ex i r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "Terminal_Received_AC_Visa") {cid nonce : m.Q}
    (fields : (p.inst E σ).args = [cls (pub σ "Terminal"),cls (pub σ "Bank"),cls (pub σ "CA"),nonce,
      cid,cls (txLocal σ),cls (fr σ "channelID")])
    (ca : Clean m ex (cls (pub σ "CA"))) (bank : Clean m ex (cls (pub σ "Bank"))) (pan : Clean m ex (cls (fr σ "PAN"))) :
    Evidence ex i (cls (fr σ "PAN")) (cls (pub σ "Bank")) (cls (txLocal σ)) := by
  obtain ⟨j,τ,lt,sent,b,c,tx,_⟩ := localSource valid finish p mem name fields
  have path := advance (terminalSend adm valid sent) lt
  rw [b,c,tx] at path
  have h := path (localMode σ) ca bank ((localPAN σ).symm ▸ pan)
  rwa [localPAN] at h

include valid in
theorem bankRunning {i σ} (done : Execution.Fired T ex i R[59] σ) :
    RunningBefore ex i (cls (pub σ "Bank")) (cls (pub σ "Terminal")) (roleData "Bank" "Terminal" (cls (txLocal σ))) := by
  obtain ⟨j,τ,lt,bank,b,t,ch⟩ := response valid done
  obtain ⟨⟨k,ρ,_,sent,_,_,channel,tx⟩,u,run,prior⟩ := bankCompletion valid bank
  obtain ⟨l,π,_,sent',_,_,tx',channel'⟩ := localSource valid done R[59].premises[0] (List.getElem_mem ..) rfl
    (cid := cls (lit "ARQC")) (nonce := cls (v σ "nc")) rfl
  have eq := sent.sameAllocation sent' valid (cleanFresh _) (channel.trans (ch.trans channel'.symm))
    (List.mem_map_of_mem (f := Fact.inst E ρ) (List.getElem_mem (n := 1) (by decide)))
    (List.mem_map_of_mem (f := Fact.inst E π) (List.getElem_mem (n := 1) (by decide)))
  have field := congrArg (fun ri : GroundRuleInstance FV PV E => ri.conclusions[0]?.bind fun f => f.args[5]?) eq
  have sameTx : cls (tx57 τ) = cls (txLocal σ) := tx.symm.trans ((Option.some.inj field).trans tx')
  rw [b,t,sameTx] at run
  exact ⟨u,run,Std.lt_trans prior (by exact_mod_cast (show j+1 < i+1 by omega))⟩

end
end Visa_DDA_Low_Fix.TerminalAgreement
