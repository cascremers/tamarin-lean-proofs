import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_BSN.DaaQuoteBsnRegistration
import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_BSN.ReplayModel

namespace TPM_DAA_JoinQuote_with_fix_BSN.QuoteFrame
open Tamarin.Semantics JoinAlgebra
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

abbrev rawArg (g : GFact FV PV E) (i : Nat) := g.args.getD i (Q (lit "missing"))
noncomputable abbrev seenArg (g : GFact FV PV E) (i : Nat) := view (rawArg g i)

private theorem linkEq (ctx : History) {i σ} (f : Fire ctx.ex i R[39] σ) (l r : TheoryTerm)
    (dl : l.declared deep.sig = true) (dr : r.declared deep.sig = true)
    (mem : ⟨"Eq",false,[l,r]⟩ ∈ R[39].actions) : norm (l.inst σ) = norm (r.inst σ) := by
  have natSyms : TamarinDyLean.NatSyms deep.sig := by intro h; contradiction
  exact model.sound respects (ctx.adm.2 deep.restrictions[0] (List.getElem_mem ..) ctx.θ ctx.ht
    (tick i) _ (deep.built_term natSyms f.sorted l dl) _ (deep.built_term natSyms f.sorted r dr)
    ((f.firingAt ctx.valid).action _ mem))

theorem second (H : History) {i τ} (g : Fire H.ex i R[39] τ) :
    ∃ j ν, Fire H.ex j R[38] ν ∧
      seenArg (R[39].actions[3].inst E τ) 2 = seenArg (R[38].actions[6].inst E ν) 1 ∧
      X τ "bsn_in1" = QuoteSecurity.basename ν ∧ X τ "K1" = QuoteSecurity.pseudonym ν := by
  obtain ⟨j,ν,fire,packet⟩ := premise H g R[39].premises[1] (.tail _ (.head _))
  have hb : X τ "bsn_in2" = QuoteSecurity.basename ν := congrArg (QuoteSecurity.item 1) packet
  have hk : X τ "K2" = QuoteSecurity.pseudonym ν := congrArg (QuoteSecurity.item 7) packet
  have b : X τ "bsn_in1" = X τ "bsn_in2" := linkEq H g R[39].actions[0].args[0]
    R[39].actions[0].args[1] (by decide +kernel) (by decide +kernel) (.head _)
  have k : X τ "K1" = X τ "K2" := linkEq H g R[39].actions[2].args[0]
    R[39].actions[2].args[1] (by decide +kernel) (by decide +kernel) (.tail _ (.tail _ (.head _)))
  exact ⟨j,ν,fire,packet,b.trans hb,k.trans hk⟩

theorem addBasename {ex : Exe} (valid : Valid ex) {p h k s t}
    (e : Act ex "Host_Sends_Quote" [p,h,k,s] t) :
    Act ex "Host_Sends_Quote_With_BSN" [p,h,k,QuoteSecurity.item 1 (view (Q s)),s] t := by
  obtain ⟨ep,he,σ,i,f,time,event⟩ := Execution.fired_of_action (T := deep) valid
    (f := ⟨"Host_Sends_Quote",false,[Q p,Q h,Q k,Q s]⟩) (time := t) e
  change ep ∈ [(R[37],R[37].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have sibling := (f.firingAt valid).action R[37].actions[2] (.tail _ (.tail _ (.head _)))
  let field := fun n => rawArg (R[37].actions[1].inst E σ) n
  have parts (n : Nat) := congrArg (fun a : GFact FV PV E => rawArg a n) event
  have packet : field 3 = Q s := parts 3
  have base : Q (QuoteSecurity.item 1 (view (field 3))) = Q (QuoteSecurity.item 1 (view (Q s))) :=
    congrArg (fun a => Q (QuoteSecurity.item 1 (view a))) packet
  have baseRaw : rawArg (R[37].actions[2].inst E σ) 3 = Q (QuoteSecurity.item 1 (view (field 3))) :=
    (classNorm _).symm
  have first : field 0 = Q p := parts 0
  have host : field 1 = Q h := parts 1
  have pke : field 2 = Q k := parts 2
  change ex.trace.actionOccursAt ⟨_,false,[field 0,field 1,field 2,rawArg (R[37].actions[2].inst E σ) 3,field 3]⟩ _ at sibling
  rw [first,host,pke,baseRaw,base,packet] at sibling
  exact time ▸ sibling

end TPM_DAA_JoinQuote_with_fix_BSN.QuoteFrame

namespace TPM_DAA_JoinQuote_with_fix_BSN
open Tamarin.Semantics JoinAlgebra QuoteFrame
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem oracle_SP4_NonFrameability_proof : oracle_SP4_NonFrameability := by
  intro tr adm θ ht bsn _ s1 _ s2 _ ps _ host _ pk _ t u conditions
  obtain ⟨sentFirst,linked,_,_,_,noPke⟩ := conditions
  obtain ⟨ex,valid,rfl⟩ := adm.1
  let H : History := ⟨ex,valid,adm,θ,ht⟩
  obtain ⟨ep,he,σ,i,fireHost,_,first⟩ := Execution.fired_of_action (T := deep) valid
    (f := ⟨"Host_Sends_Quote_With_BSN",false,[Q ps,Q host,Q pk,Q bsn,Q s1]⟩) (time := t) sentFirst
  change ep ∈ [(R[37],R[37].actions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,τ,j,fireLink,_,link⟩ := Execution.fired_of_action (T := deep) valid
    (f := ⟨"LinkedSignatures",false,[Q bsn,Q s1,Q s2]⟩) (time := u) linked
  change ep ∈ [(R[39],R[39].actions[3])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨n,ν,ver,packet,base2,key2⟩ := second H fireLink
  obtain ⟨l,ζ,derived,dPS,dAS,dPk,dF⟩ := quotedKey H fireHost
  have hostSig := congrArg (fun g : GFact FV PV E => seenArg g 4) first
  have linkSig := congrArg (fun g : GFact FV PV E => seenArg g 1) link
  have sameK : X σ "f" = X ν "f" :=
    congrArg (atArg 0) ((congrArg (QuoteSecurity.item 7) (hostSig.trans linkSig.symm)).trans key2)
  have key : X ν "f" = F ζ "f" := sameK.symm.trans dF
  have firstArg (n : Nat) := congrArg (fun g : GFact FV PV E => rawArg g n) first
  have linkArg (n : Nat) := congrArg (fun g : GFact FV PV E => rawArg g n) link
  have psEq : Q (P ζ "PS") = Q ps := (congrArg Q dPS.symm).trans ((classNorm _).trans (firstArg 0))
  have hostEq : Q (P ζ "AS") = Q host := (congrArg Q dAS.symm).trans ((classNorm _).trans (firstArg 1))
  have pkEq : Q (ek (F ζ "TPM_EK_Seed")) = Q pk := (congrArg Q dPk.symm).trans
    ((classNorm (ek (Fr σ "TPM_EK_Seed"))).trans (firstArg 2))
  have safe : ∀ v, ¬ Act ex "KeyReveal" [lit "TPM_DAAReveal_pke",ek (F ζ "TPM_EK_Seed")] v := by
    intro v h
    simp only [Act,List.map_cons,List.map_nil,pkEq] at h
    exact noPke ⟨lit "TPM_DAAReveal_pke",Msg.Built.pub _,v,h⟩
  let ctx : QuoteSecurity.Context := ⟨ex,valid,adm,θ,ht,l,ζ,derived,safe⟩
  obtain ⟨v,e⟩ := QuoteSecurity.source ctx ver key
  have tagged := addBasename valid e
  have sigEq : Q (seenArg (R[38].actions[6].inst E ν) 1) = Q s2 :=
    (congrArg Q packet.symm).trans ((reify _).trans (linkArg 2))
  have baseEq : Q (QuoteSecurity.basename ν) = Q bsn :=
    (congrArg Q base2.symm).trans ((classNorm _).trans (linkArg 0))
  let s := seenArg (R[38].actions[6].inst E ν) 1
  have basenameOf : QuoteSecurity.item 1 (view (Q s)) = QuoteSecurity.basename ν := by
    change QuoteSecurity.item 1 (view (Q (view _))) = _
    rw [reify]
    rfl
  change ex.trace.actionOccursAt ⟨"Host_Sends_Quote_With_BSN",false,
    [Q (P ζ "PS"),Q (P ζ "AS"),Q (ek (F ζ "TPM_EK_Seed")),Q (QuoteSecurity.item 1 (view (Q s))),Q s]⟩ v at tagged
  rw [psEq,hostEq,pkEq,basenameOf,baseEq,show Q s = Q s2 from sigEq] at tagged
  exact ⟨v,tagged⟩

end TPM_DAA_JoinQuote_with_fix_BSN
