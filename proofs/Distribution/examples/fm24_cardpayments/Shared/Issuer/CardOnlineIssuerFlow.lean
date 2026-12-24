import TamarinDyLean.ProtocolProofs.ActionArguments
import Distribution.examples.fm24_cardpayments.Shared.Issuer.CardOnlineIssuerAuthorization
import TamarinDyLean.ProtocolProofs.NamedInvariant

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.IssuerSafety
open Tamarin.Semantics
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def names := ["Shk","Terminal_Ready_For_CVM_C8","Terminal_Processed_CVM_C8","Terminal_Requested_Online_Authz_C8","Terminal_Sent_Transaction_to_Issuer_C8",
  "Send","Recv","Issuer_Checked_AC","Issuer_Commits","TerminalAccepts","IssuerDeclines"]

def observe (ex : Exe) (f : GFact FV PV E) : Prop :=
  let v (i : Nat) := f.args[i]?.getD (cls (lit ""))
  match f.name with
  | "Shk" => Binding ex (v 0) (v 1)
  | "Terminal_Ready_For_CVM_C8" | "Terminal_Processed_CVM_C8" | "Terminal_Requested_Online_Authz_C8" | "Terminal_Sent_Transaction_to_Issuer_C8" =>
    Channel ex (v 9) (v 8)
  | "Send" | "Recv" => Packet ex (v 2) (v 3)
  | "Issuer_Checked_AC" => Channel ex (v 4) (v 2) ∧ Approved ex (v 2)
  | "Issuer_Commits" => Channel ex (v 3) (v 2) ∧ Approved ex (v 2)
  | "TerminalAccepts" => Approved ex (v 0)
  | "IssuerDeclines" => ¬ Approved ex (v 0)
  | _ => True

abbrev tracked (ex : Exe) (p : GFact FV PV E) := p.name ∈ names → observe ex p

theorem rawRequest {ex : Exe} {ch t pin : M}
    (h : Packet ex (cls (tuple ch (lit "1"))) (cls (tuple t pin))) : Channel ex (cls ch) (cls t) :=
  request (by simpa only [tuple,binClass] using h)

/-- The extra offline rule must preserve the observation on each of its outputs. -/
def offlineOutputs := (deep.namedOutputs names).filter (fun ep => ep.1.name == "Terminal_Commits_TC_C8")
def OfflineSafe (ex : Exe) := ∀ ep ∈ offlineOutputs, ∀ {i σ}, Fire ex i ep.1 σ → observe ex (ep.2.inst E σ)

theorem flowStep {ex : Exe} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) {i r σ} (fire : Fire ex i r σ)
    (offline : OfflineSafe ex) (mem : r ∈ allRules ++ [freshRule]) (pre : ∀ p ∈ r.premises, tracked ex (p.inst E σ))
    (p : Fact TheoryTerm) (hm : p ∈ r.conclusions ++ r.actions) : tracked ex (p.inst E σ) := by
  intro hn
  have found : (r,p) ∈ deep.namedOutputs names := List.mem_flatMap.mpr ⟨r,mem,List.mem_map.mpr
    ⟨p,List.mem_filter.mpr ⟨hm,List.contains_iff_mem.mpr hn⟩,rfl⟩⟩
  by_cases off : r.name = "Terminal_Commits_TC_C8"
  · exact offline (r,p) (List.mem_filter.mpr ⟨found,beq_iff_eq.mpr off⟩) fire
  have main : (r,p) ∈ (deep.namedOutputs names).filter (fun ep => ep.1.name != "Terminal_Commits_TC_C8") :=
    List.mem_filter.mpr ⟨found,bne_iff_ne.mpr off⟩
  change (r,p) ∈ [(R[0],R[0].conclusions[0]),(R[12],R[12].conclusions[2]),
    (R[26],R[26].conclusions[0]),(R[27],R[27].conclusions[0]),(R[28],R[28].conclusions[0]),
    (R[29],R[29].conclusions[0]),(R[30],R[30].conclusions[0]),(R[31],R[31].conclusions[0]),
    (R[31],R[31].conclusions[1]),(R[32],R[32].actions[0]),(R[33],R[33].conclusions[0]),
    (R[34],R[34].conclusions[0]),(R[35],R[35].actions[1]),(R[36],R[36].actions[1]),
    (R[37],R[37].conclusions[0]),(R[38],R[38].conclusions[0]),(R[39],R[39].conclusions[0])] at main
  simp only [List.mem_cons,List.not_mem_nil,or_false] at main
  rcases main with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  · exact pre R[0].premises[0] (.head _) (by change "Send" ∈ names; decide +kernel)
  · refine ⟨i,fire.within,?_,?_⟩
    · rw [fire.same]; exact .head _
    · rw [fire.same]; rfl
  · refine ⟨i,fire.within,?_,?_⟩
    · rw [fire.same]; exact .tail _ (.tail _ (.head _))
    · rw [fire.same]; rfl
  · refine ⟨i,fire.within,?_,?_⟩
    · rw [fire.same]; exact .tail _ (.tail _ (.head _))
    · rw [fire.same]; rfl
  · exact pre R[28].premises[0] (.head _) (by change "Terminal_Ready_For_CVM_C8" ∈ names; decide +kernel)
  · exact pre R[29].premises[0] (.head _) (by change "Terminal_Ready_For_CVM_C8" ∈ names; decide +kernel)
  · exact pre R[30].premises[0] (.head _) (by change "Terminal_Ready_For_CVM_C8" ∈ names; decide +kernel)
  · exact pre R[31].premises[0] (.head _) (by change "Terminal_Processed_CVM_C8" ∈ names; decide +kernel)
  · have ch := pre R[31].premises[0] (.head _) (by change "Terminal_Processed_CVM_C8" ∈ names; decide +kernel)
    exact Or.inl ⟨_,_,_,binClass _ _ _,binClass _ _ _,ch⟩
  · have ch := pre R[32].premises[0] (.head _) (by first | exact (by decide +kernel : "Terminal_Requested_Online_Authz_C8" ∈ names) | exact (by decide +kernel : "Terminal_Sent_Transaction_to_Issuer_C8" ∈ names))
    have ok := pre R[32].premises[1] (.tail _ (.head _)) (by change "Recv" ∈ names; decide +kernel)
    apply response valid ch
    change Packet ex (pair (cls (F σ "channelID")) two) _
    rw [show pair (cls (F σ "channelID")) two = cls (tuple (F σ "channelID") (lit "2")) from (binClass ..).symm]
    exact ok
  · let a := copyAip σ "AIP_Data1"
    let transaction := tx σ a (correct σ a (V σ "IAD_MAC")) (copyIad σ)
    have ok := pre R[33].premises[0] (.head _) (by change "Recv" ∈ names; decide +kernel)
    have binding := pre R[33].premises[1] (.tail _ (.head _)) (by change "Shk" ∈ names; decide +kernel)
    change Binding ex (cls (F σ "PAN")) (cls (F σ "MK")) at binding
    refine ⟨rawRequest (t := transaction) ok,?_⟩
    change Approved ex (cls transaction)
    unfold transaction tx correct a copyAip copyIad
    simp only [tuple,binClass]
    exact copyApproved binding _ _ _ _ _ _ _
  · let a := V σ "AIP"
    let transaction := tx σ a (correct σ a (lit "0000")) (V σ "IAD")
    have ok := pre R[34].premises[0] (.head _) (by change "Recv" ∈ names; decide +kernel)
    have binding := pre R[34].premises[1] (.tail _ (.head _)) (by change "Shk" ∈ names; decide +kernel)
    change Binding ex (cls (F σ "PAN")) (cls (F σ "MK")) at binding
    have eq := neqAt valid adm θ sorts fire (p := R[34].actions[1]) (.tail _ (.head _))
      (deep.built_term (by intro h; contradiction) fire.sorted R[34].actions[1].args[0] (by decide +kernel)) rfl
    refine ⟨rawRequest (t := transaction) ok,?_⟩
    change Approved ex (cls transaction)
    unfold transaction tx correct
    simp only [txnClass,codeClass]
    apply plainApproved binding
    exact (by simpa only [unoClass] using (show cls (.app "snd" [a]) ≠ copyTag from eq))
  · let a := copyAip σ "futherData"
    have binding := pre R[35].premises[1] (.tail _ (.head _)) (by change "Shk" ∈ names; decide +kernel)
    change Binding ex (cls (F σ "PAN")) (cls (F σ "MK")) at binding
    have bad : cls (correct σ a (V σ "IAD_MAC")) ≠ cls (V σ "AC") :=
      neqAt valid adm θ sorts fire (p := R[35].actions[0]) (.head _)
        (deep.built_term (by intro h; contradiction) fire.sorted R[35].actions[0].args[0] (by decide +kernel)) rfl
    change ¬Approved ex (cls (tx σ a (V σ "AC") (copyIad σ)))
    unfold tx a copyAip copyIad
    simp only [tuple,binClass]
    apply copyRejected valid binding
    simpa only [correct,codeClass,a,copyAip,tuple,binClass,mac,pair,copyTag] using bad
  · let a := V σ "AIP"
    have binding := pre R[36].premises[1] (.tail _ (.head _)) (by change "Shk" ∈ names; decide +kernel)
    change Binding ex (cls (F σ "PAN")) (cls (F σ "MK")) at binding
    have bad : cls (correct σ a (lit "0000")) ≠ cls (V σ "AC") :=
      neqAt valid adm θ sorts fire (p := R[36].actions[0]) (.head _)
        (deep.built_term (by intro h; contradiction) fire.sorted R[36].actions[0].args[0] (by decide +kernel)) rfl
    have eq : cls (.app "snd" [a]) ≠ copyTag := neqAt valid adm θ sorts fire (p := R[36].actions[2])
      (.tail _ (.tail _ (.head _))) (deep.built_term (by intro h; contradiction) fire.sorted R[36].actions[2].args[0] (by decide +kernel)) rfl
    change ¬Approved ex (cls (tx σ a (V σ "AC") (V σ "IAD")))
    unfold tx
    rw [txnClass]
    exact plainRejected valid binding _ _ _ _ _ _ _ (by simpa only [unoClass] using eq) (by simpa only [correct,codeClass,noIad] using bad)
  · exact pre R[37].premises[0] (.head _) (by change "Issuer_Checked_AC" ∈ names; decide +kernel)
  · exact pre R[38].premises[0] (.head _) (by change "Issuer_Checked_AC" ∈ names; decide +kernel)
  · have ok := pre R[39].premises[0] (.head _) (by change "Issuer_Commits" ∈ names; decide +kernel)
    exact Or.inr ⟨_,_,binClass _ _ _,ok⟩

theorem neverDeclines {ex : Exe} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) {tx : C} {i j : Rat}
    (accept : ex.trace.actionOccursAt ⟨"TerminalAccepts",false,[tx]⟩ i)
    (decline : ex.trace.actionOccursAt ⟨"IssuerDeclines",false,[tx]⟩ j)
    (offline : OfflineSafe ex := by intro ep h; exact (List.not_mem_nil h).elim) : False := by
  have inv := @Execution.valid_action_invariant _ _ _ deep ex valid (tracked ex) (fun fire => flowStep valid adm θ sorts fire offline)
  have yes : Approved ex tx := inv accept (by change "TerminalAccepts" ∈ names; decide +kernel)
  have no : ¬Approved ex tx := inv decline (by change "IssuerDeclines" ∈ names; decide +kernel)
  exact no yes

end
end C8_LocalAuth_CopyIAD_NoCVM_Low.IssuerSafety
