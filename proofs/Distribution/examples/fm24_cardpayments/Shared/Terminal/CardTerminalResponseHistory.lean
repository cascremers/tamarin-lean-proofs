import Distribution.examples.fm24_cardpayments.Shared.Authentication.CardAgreementOrigins

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev acceptTx (σ : GS) := R[32].premises[0].args[8].inst σ
abbrev issuerChannel (σ : GS) := cls (V σ "channelID")

def Response (ex : Exe) (bound : Nat) (bank term ch : C) :=
  ∃ k < bound, ∃ σ, Fire ex k R[39] σ ∧ bank = cls (Pub σ "Issuer") ∧ term = cls (Pub σ "Terminal") ∧
    ch = issuerChannel σ ∧ Channel ex ch (cls (commitTx σ))

def traffic (ex : Exe) (bound : Nat) (sender receiver header payload : C) :=
  (∃ ch t pin, header = pair ch one ∧ payload = pair t pin ∧ Channel ex ch t) ∨
  (∃ ch, header = pair ch two ∧ Response ex bound sender receiver ch)

def responseNames := ["Terminal_Ready_For_CVM_C8","Terminal_Processed_CVM_C8","Terminal_Requested_Online_Authz_C8",
  "Terminal_Sent_Transaction_to_Issuer_C8","Send","Recv","Issuer_Checked_AC","Issuer_Commits"]

def channelHistory (ex : Exe) (bound : Nat) (f : GFact FV PV E) : Prop :=
  let v (i : Nat) := f.args[i]?.getD (cls (lit ""))
  match f.name with
  | "Terminal_Ready_For_CVM_C8" | "Terminal_Processed_CVM_C8" | "Terminal_Requested_Online_Authz_C8" |
    "Terminal_Sent_Transaction_to_Issuer_C8" => Channel ex (v 9) (v 8)
  | "Send" | "Recv" => traffic ex bound (v 0) (v 1) (v 2) (v 3)
  | "Issuer_Checked_AC" => Channel ex (v 4) (v 2)
  | "Issuer_Commits" => Channel ex (v 3) (v 2)
  | _ => True

abbrev routed (ex : Exe) (bound : Nat) (p : GFact FV PV E) := p.name ∈ responseNames → channelHistory ex bound p

private theorem requestBound {ex bound s r ch t pin} (ok : traffic ex bound s r (cls (tuple ch (lit "1"))) (cls (tuple t pin))) :
    Channel ex (cls ch) (cls t) := by
  rcases ok with ⟨id,m,_,header,payload,valid⟩ | ⟨_,header,_⟩
  · have eq := (pairEq ((binClass _ _ _).symm.trans header)).1
    have mt := (pairEq ((binClass _ _ _).symm.trans payload)).1
    exact eq ▸ mt ▸ valid
  · exact (oneNeTwo (pairEq ((binClass _ _ _).symm.trans header)).2).elim

theorem channelStep {ex : Exe} (bound : Nat) {i r σ} (fire : Fire ex i r σ) (lt : i < bound)
    (mem : r ∈ allRules ++ [freshRule]) (pre : ∀ p ∈ r.premises, routed ex bound (p.inst E σ))
    (p : Fact TheoryTerm) (hm : p ∈ r.conclusions) : routed ex bound (p.inst E σ) := by
  intro hn
  have main : (r,p) ∈ deep.namedOutputs responseNames := List.mem_flatMap.mpr ⟨r,mem,List.mem_map.mpr
    ⟨p,List.mem_filter.mpr ⟨List.mem_append_left _ hm,List.contains_iff_mem.mpr hn⟩,rfl⟩⟩
  change (r,p) ∈ [(R[0],R[0].conclusions[0]),(R[26],R[26].conclusions[0]),(R[27],R[27].conclusions[0]),
    (R[28],R[28].conclusions[0]),(R[29],R[29].conclusions[0]),(R[30],R[30].conclusions[0]),
    (R[31],R[31].conclusions[0]),(R[31],R[31].conclusions[1]),(R[33],R[33].conclusions[0]),(R[34],R[34].conclusions[0]),
    (R[37],R[37].conclusions[0]),(R[38],R[38].conclusions[0]),(R[39],R[39].conclusions[0])] at main
  simp only [List.mem_cons,List.not_mem_nil,or_false] at main
  rcases main with h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  · exact pre R[0].premises[0] (.head _) (by change "Send" ∈ responseNames; decide +kernel)
  · refine ⟨i,fire.within,?_,?_⟩
    · rw [fire.same]; exact .tail _ (.tail _ (.head _))
    · rw [fire.same]; rfl
  · refine ⟨i,fire.within,?_,?_⟩
    · rw [fire.same]; exact .tail _ (.tail _ (.head _))
    · rw [fire.same]; rfl
  · exact pre R[28].premises[0] (.head _) (by change "Terminal_Ready_For_CVM_C8" ∈ responseNames; decide +kernel)
  · exact pre R[29].premises[0] (.head _) (by change "Terminal_Ready_For_CVM_C8" ∈ responseNames; decide +kernel)
  · exact pre R[30].premises[0] (.head _) (by change "Terminal_Ready_For_CVM_C8" ∈ responseNames; decide +kernel)
  · exact pre R[31].premises[0] (.head _) (by change "Terminal_Processed_CVM_C8" ∈ responseNames; decide +kernel)
  · have ch := pre R[31].premises[0] (.head _) (by change "Terminal_Processed_CVM_C8" ∈ responseNames; decide +kernel)
    exact Or.inl ⟨_,_,_,binClass ..,binClass ..,ch⟩
  · have msg := pre R[33].premises[0] (.head _) (by change "Recv" ∈ responseNames; decide +kernel)
    exact requestBound (bound := bound) (s := cls (Pub σ "Terminal")) (r := cls (Pub σ "Issuer")) (pin := V σ "encPIN") msg
  · have msg := pre R[34].premises[0] (.head _) (by change "Recv" ∈ responseNames; decide +kernel)
    exact requestBound (bound := bound) (s := cls (Pub σ "Terminal")) (r := cls (Pub σ "Issuer")) (pin := V σ "encPIN") msg
  · exact pre R[37].premises[0] (.head _) (by change "Issuer_Checked_AC" ∈ responseNames; decide +kernel)
  · exact pre R[38].premises[0] (.head _) (by change "Issuer_Checked_AC" ∈ responseNames; decide +kernel)
  · have ch := pre R[39].premises[0] (.head _) (by change "Issuer_Commits" ∈ responseNames; decide +kernel)
    exact Or.inr ⟨_,binClass ..,i,lt,σ,fire,rfl,rfl,rfl,ch⟩

theorem responseOrigin {ex i σ} (valid : Valid ex) (terminal : Fire ex i R[32] σ) :
    ∃ k < i, ∃ τ, Fire ex k R[39] τ ∧ cls (Pub σ "Issuer") = cls (Pub τ "Issuer") ∧
      cls (Pub σ "Terminal") = cls (Pub τ "Terminal") ∧ cls (F σ "channelID") = issuerChannel τ ∧
      cls (acceptTx σ) = cls (commitTx τ) := by
  have pre := earlierInvariant valid i (routed ex i) (fun f => channelStep i f) terminal (Nat.le_refl i)
  have ch := pre R[32].premises[0] (.head _) (by first
    | exact (by decide +kernel : "Terminal_Requested_Online_Authz_C8" ∈ responseNames)
    | exact (by decide +kernel : "Terminal_Sent_Transaction_to_Issuer_C8" ∈ responseNames))
  have traffic := pre R[32].premises[1] (.tail _ (.head _)) (by change "Recv" ∈ responseNames; decide +kernel)
  rcases traffic with ⟨_,_,_,header,_⟩ | ⟨ch',header,k,hk,τ,fire,b,t,key,issued⟩
  · exact (oneNeTwo (pairEq ((binClass _ _ _).symm.trans header)).2.symm).elim
  · have id : cls (F σ "channelID") = ch' := (pairEq ((binClass _ _ _).symm.trans header)).1
    obtain rfl := id.symm
    exact ⟨k,hk,τ,fire,b,t,key,sameChannel valid ch issued⟩

noncomputable abbrev tags (role view : String) (t : C) := pair (cls (lit role)) (pair (cls (lit view)) t)
abbrev terminalBody (r t : M) := tuple r (tuple (lit "Terminal") t)
theorem rawTags (r v : String) (t : M) :
    cls (tuple (lit r) (tuple (lit v) t)) = tags r v (cls t) :=
  (binClass ..).trans (congrArg (pair _) (binClass ..))

/-- Every issuer commit consumes the result of a CVM check bearing an
issuer-facing processing event for that exact transaction and terminal. -/
theorem issuerProcessing {ex i σ} (valid : Valid ex) (fire : Fire ex i R[39] σ) :
    ∃ j, ex.trace.actionOccursAt (row "Running" [cls (Pub σ "Issuer"),cls (Pub σ "Terminal"),
      tags "Issuer" "Terminal" (cls (commitTx σ))]) j ∧ j < tick i := by
  obtain ⟨ep,he,τ,n,lt,proc,same⟩ := fire.origin valid R[39].premises[0] (.head _)
  change ep ∈ [(R[37],R[37].conclusions[0]),(R[38],R[38].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  all_goals
    have ⟨b,rest⟩ := List.cons.inj (congrArg Fact.args same)
    have ⟨p,rest'⟩ := List.cons.inj rest
    have t := (List.cons.inj rest').1
    refine ⟨tick n,?_,earlierTick lt⟩
    change cls (Pub τ "Issuer") = cls (Pub σ "Issuer") at b
    change cls (Pub τ "Terminal") = cls (Pub σ "Terminal") at p
    rw [← b,← p]
  · change cls (R[37].conclusions[0].args[2].inst τ) = cls (commitTx σ) at t
    rw [← t,← rawTags]
    exact (proc.firingAt valid).action R[37].actions[1] (by decide +kernel)
  · change cls (R[38].conclusions[0].args[2].inst τ) = cls (commitTx σ) at t
    rw [← t,← rawTags]
    exact (proc.firingAt valid).action R[38].actions[0] (by decide +kernel)

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
