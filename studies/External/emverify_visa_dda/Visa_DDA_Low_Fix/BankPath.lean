import External.emverify_visa_dda.Visa_DDA_Low_Fix.TerminalFlow

namespace Visa_DDA_Low_Fix.BankPath
open Tamarin.Semantics GroundExecution CorpusLarge.Visa SigningRegistration SignedRecords Certificates CardRecords TerminalFlow
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
noncomputable section

abbrev wire (id : Message) (leg : String) := pair id (pair (lit "Visa") (lit leg))
abbrev tx52 (σ : GSubst FV PV) := R[52].conclusions[0].args[5].inst σ
abbrev tx54 (σ : GSubst FV PV) := R[54].conclusions[0].args[2].inst σ
abbrev tx57 (σ : GSubst FV PV) := R[57].premises[0].args[2].inst σ

theorem litSame (a b : String) (eq : cls (lit a) = cls (lit b)) : a = b := by
  apply String.toByteArray_inj.mp
  apply Classical.byContradiction
  intro ne
  exact distinctFreeMessages (lit a) (lit b) rfl rfl (fun h => ne (Term.pub.inj h)) eq

abbrev tags : TagSignature FV PV E := ⟨by decide +kernel,by decide +kernel,litSame⟩
private def labels (leg : String) : List TupleTags.Tag := [⟨2,[.right,.left],"Visa"⟩,⟨2,[.right,.right],leg⟩]
private theorem labeled {s t payload : m.Q} (id : Message) (leg : String) :
    ∀ tag ∈ labels leg, tag.holds [s,t,cls (wire id leg),payload] := by
  intro tag h
  simp only [labels,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · change some (leftQ (rightQ (cls (wire id leg)))) = _
    exact congrArg some ((congrArg leftQ (TupleTags.right_pair tags.sndEq id (pair (lit "Visa") (lit leg)))).trans (TupleTags.left_pair tags.fstEq (lit "Visa") (lit leg)))
  · change some (rightQ (rightQ (cls (wire id leg)))) = _
    exact congrArg some ((congrArg rightQ (TupleTags.right_pair tags.sndEq id (pair (lit "Visa") (lit leg)))).trans (TupleTags.right_pair tags.sndEq (lit "Visa") (lit leg)))

theorem requestProducer {ep : Rule × Fact TheoryTerm} (he : ep ∈ T.producers "Send") {σ : GSubst FV PV}
    {s t body : m.Q} {id : Message} (fields : (ep.2.inst E σ).args = [s,t,cls (wire id "1"),body]) :
    ep = (R[52],R[52].conclusions[1]) := by
  have matchTag := tags.fits (labels "1") fields (labeled id "1")
  have mem : ep ∈ (T.producers "Send").filter (fun e => (labels "1").all (fun t => t.fits e.2)) := List.mem_filter.mpr ⟨he,matchTag⟩
  exact List.mem_singleton.mp (show ep ∈ [(R[52],R[52].conclusions[1])] from mem)

variable {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
private theorem delivery {i r σ} (use : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (label : p.name = "Recv") {s t payload} {id : Message} {leg : String}
    (fields : (p.inst E σ).args = [s,t,cls (wire id leg),payload]) :
    ∃ ep ∈ (T.producers "Send").filter (fun ep => (labels leg).all (fun t => t.fits ep.2)), ∃ τ j,
      j < i ∧ Execution.Fired T ex j ep.1 τ ∧ (ep.2.inst E τ).args = [s,t,cls (wire id leg),payload] := by
  obtain ⟨ep,he,ρ,k,l1,channel,same⟩ := use.origin valid p mem
  rw [label] at he
  change ep ∈ [(R[0],R[0].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  obtain ⟨ep,he,τ,j,l2,sent,eq⟩ := channel.origin valid R[0].premises[0] (List.getElem_mem ..)
  have f := (congrArg Fact.args eq).trans ((congrArg Fact.args same).trans fields)
  exact ⟨ep,List.mem_filter.mpr ⟨he,tags.fits _ f (labeled _ _)⟩,τ,j,by omega,sent,f⟩

def Request (ex : m.Exe) (i : Nat) (terminal bank channel tx : m.Q) :=
  ∃ j τ, j < i ∧ Execution.Fired T ex j R[52] τ ∧ cls (pub τ "Terminal") = terminal ∧
    cls (pub τ "Bank") = bank ∧ cls (fr τ "channelID") = channel ∧ cls (tx52 τ) = tx

include valid in
theorem request {i σ} (check : Execution.Fired T ex i R[54] σ) :
    Request ex i (cls (pub σ "Terminal")) (cls (pub σ "Bank")) (cls (v σ "channelID")) (cls (tx54 σ)) := by
  obtain ⟨ep,he,τ,j,lt,sent,fields⟩ := delivery valid check R[54].premises[0] (List.getElem_mem ..) rfl
    (id := v σ "channelID") (leg := "1") (payload := cls (pair (tx54 σ) (v σ "encPIN"))) rfl
  change ep ∈ [(R[52],R[52].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨j,τ,lt,sent,Option.some.inj (col fields 0),Option.some.inj (col fields 1),
    (splitPair (Option.some.inj (col fields 2))).1,(splitPair (Option.some.inj (col fields 3))).1⟩

include valid in
theorem response {i σ} (done : Execution.Fired T ex i R[59] σ) :
    ∃ j τ, j < i ∧ Execution.Fired T ex j R[57] τ ∧ cls (pub τ "Bank") = cls (pub σ "Bank") ∧
      cls (pub τ "Terminal") = cls (pub σ "Terminal") ∧ cls (v τ "channelID") = cls (fr σ "channelID") := by
  obtain ⟨ep,he,τ,j,lt,bank,fields⟩ := delivery valid done R[59].premises[2] (List.getElem_mem ..) rfl
    (id := fr σ "channelID") (leg := "2") (payload := cls (pair (lit "ARC") (v σ "ARPC"))) rfl
  change ep ∈ [(R[57],R[57].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨j,τ,lt,bank,Option.some.inj (col fields 0),Option.some.inj (col fields 1),(splitPair (Option.some.inj (col fields 2))).1⟩

theorem liftRole (a b : String) (t : Message) :
    cls (pair (lit a) (pair (lit b) t)) = roleData a b (cls t) := by
  rw [liftPair (lit a) _,liftPair (lit b) t]

abbrev RunningBefore (ex : m.Exe) (i : Nat) (fromAgent toAgent data : m.Q) :=
  ∃ t, ex.trace.actionOccursAt (row "Running" [fromAgent,toAgent,data]) t ∧ t < ((i+1 : Nat) : Rat)

private def bankState (ex : m.Exe) (i : Nat) (f : GFact FV PV E) :=
  Request ex i (atCol f 1) (atCol f 0) (atCol f 4) (atCol f 2)

include valid in
private theorem previouslyChecked {i r σ} (use : Execution.Fired T ex i r σ) (p : Fact TheoryTerm)
    (mem : p ∈ r.premises) (label : p.name = "Bank_Checked_AC_Visa") : bankState ex i (p.inst E σ) := by
  obtain ⟨ep,he,ρ,k,lt,check,same⟩ := use.origin valid p mem
  rw [label] at he
  change ep ∈ [(R[54],R[54].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  rw [← same]
  obtain ⟨j,τ,earlier,rest⟩ := request valid check
  exact ⟨j,τ,by omega,rest⟩

include valid in
theorem bankCompletion {i σ} (done : Execution.Fired T ex i R[57] σ) :
    Request ex i (cls (pub σ "Terminal")) (cls (pub σ "Bank")) (cls (v σ "channelID")) (cls (tx57 σ)) ∧
      RunningBefore ex i (cls (pub σ "Bank")) (cls (pub σ "Terminal")) (roleData "Bank" "Terminal" (cls (tx57 σ))) := by
  obtain ⟨ep,he,ρ,k,lt,process,same⟩ := done.origin valid R[57].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[56],R[56].conclusions[0]),(R[58],R[58].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  all_goals
    have bank := Option.some.inj (col (congrArg Fact.args same) 0)
    have term := Option.some.inj (col (congrArg Fact.args same) 1)
    have tx := Option.some.inj (col (congrArg Fact.args same) 2)
    have ch := Option.some.inj (col (congrArg Fact.args same) 3)
    first | have req := previouslyChecked valid process R[56].premises[0] (List.getElem_mem ..) rfl
          | have req := previouslyChecked valid process R[58].premises[0] (List.getElem_mem ..) rfl
    obtain ⟨j,τ,prior,sent,term',bank',ch',tx'⟩ := req
    refine ⟨⟨j,τ,by omega,sent,term'.trans term,bank'.trans bank,ch'.trans ch,tx'.trans tx⟩,((k+1 : Nat) : Rat),?_,by exact_mod_cast (show k+1 < i+1 by omega)⟩
    change cls (pub ρ "Bank") = cls (pub σ "Bank") at bank
    change cls (pub ρ "Terminal") = cls (pub σ "Terminal") at term
    change cls _ = cls (tx57 σ) at tx
    rw [← bank,← term,← tx,← liftRole]
    first | exact (process.firingAt valid).action R[56].actions[1] (List.getElem_mem ..)
          | exact (process.firingAt valid).action R[58].actions[0] (List.getElem_mem ..)

end
end Visa_DDA_Low_Fix.BankPath
