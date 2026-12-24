import External.emverify_visa_dda.Visa_DDA_Low_Fix.Correspondence

namespace Visa_DDA_Low_Fix.AcceptedCryptograms
open Tamarin.Semantics GroundExecution CorpusLarge.Visa SigningRegistration SignedRecords Certificates CardRecords TerminalFlow BankPath TerminalAgreement
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section

def Enrolled (ex : m.Exe) (pan key : m.Q) := ∃ i r σ, Execution.Fired T ex i r σ ∧
  freshSlot "PAN" ∈ r.premises ∧ r.actions[2]? = some ⟨"SecretMK",false,[freshTerm "MK"]⟩ ∧
  cls (fr σ "PAN") = pan ∧ cls (fr σ "MK") = key

variable {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
theorem registered {i r σ} (use : Execution.Fired T ex i r σ) (slot : shared ∈ r.premises) :
    Enrolled ex (cls (fr σ "PAN")) (cls (fr σ "MK")) := by
  obtain ⟨ep,he,τ,j,_,enroll,eq⟩ := use.origin valid shared slot
  change ep ∈ [(R[12],R[12].conclusions[2]),(R[39],R[39].conclusions[4])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  all_goals exact ⟨_,_,_,enroll,List.getElem_mem (n := 0) (by decide),rfl,
    Option.some.inj (col (congrArg Fact.args eq) 0),Option.some.inj (col (congrArg Fact.args eq) 1)⟩

include valid in
theorem uniqueKey {pan k l} (one : Enrolled ex pan k) (two : Enrolled ex pan l) : k = l := by
  obtain ⟨i,r,σ,f,hp,a,rfl,rfl⟩ := one
  obtain ⟨j,s,τ,g,hq,b,e,rfl⟩ := two
  have same := f.sameAllocation g valid (cleanFresh _) e.symm
    (List.mem_map_of_mem (f := Fact.inst E σ) hp) (List.mem_map_of_mem (f := Fact.inst E τ) hq)
  have field := congrArg (fun ri : GroundRuleInstance FV PV E => ri.actions[2]?.bind fun act => act.args[0]?) same
  change Msg.cls T.sig.equations ((freshTerm "MK").inst σ) = Msg.cls T.sig.equations ((freshTerm "MK").inst τ)
  simpa only [Rule.inst,List.getElem?_map,a,b,Option.map_some,Option.bind_some,Fact.inst,List.map_cons,List.map_nil,
    List.getElem?_cons_zero,Option.some.injEq] using field

abbrev macQ (k atc pdol aip iad : m.Q) := MsgE.applySym "MAC" [MsgE.applySym "f" [k,atc],qpair pdol (qpair aip (qpair atc iad))]
abbrev Good (ex : m.Exe) (pan aip pdol atc ac iad : m.Q) :=
  ∃ k, Enrolled ex pan k ∧ ac = macQ k atc pdol aip iad

theorem macLift (k t d a j : Message) :
    cls (call "MAC" (ks k t) (pair d (pair a (pair t j)))) = macQ (cls k) (cls t) (cls d) (cls a) (cls j) := by
  have outer : cls (call "MAC" (ks k t) (pair d (pair a (pair t j)))) = MsgE.applySym "MAC" [cls (ks k t),cls (pair d (pair a (pair t j)))] := Msg.cls_app ..
  rw [outer]
  rw [liftPair d _,liftPair a _,liftPair t j]
  exact congrArg (fun z => MsgE.applySym "MAC" [z,_]) (Msg.cls_app ..)

abbrev goodRecord (ex : m.Exe) (f : GFact FV PV E) := Good ex (atCol f 0) (atCol f 1) (atCol f 2) (atCol f 3) (atCol f 4) (atCol f 7)

include valid in
theorem record {i σ} (read : Execution.Fired T ex i R[46] σ) : goodRecord ex (R[46].premises[0].inst E σ) := by
  obtain ⟨ep,he,τ,j,_,response,same⟩ := read.origin valid R[46].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[42],R[42].conclusions[1]),(R[43],R[43].conclusions[1])] at he
  rw [← same]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  all_goals exact ⟨cls (fr τ "MK"),registered valid response (List.getElem_mem (n := 1) (by decide)),macLift ..⟩

def goodTx (ex : m.Exe) (q : m.Q) := Good ex (leftQ q) (leftQ (rightQ q)) (leftQ (rightQ (rightQ (rightQ q))))
  (leftQ (rightQ (rightQ (rightQ (rightQ q))))) (leftQ (rightQ (rightQ (rightQ (rightQ (rightQ q))))))
  (rightQ (rightQ (rightQ (rightQ (rightQ (rightQ q))))))

theorem components (p a c d t x j : m.Q) : goodTx ex (transaction p a c d t x j) ↔ Good ex p a d t x j := by
  unfold goodTx transaction
  rw [leftQ_pair p _,rightQ_pair p _,leftQ_pair a _,rightQ_pair a _,rightQ_pair c _,leftQ_pair d _,rightQ_pair d _,leftQ_pair t _,rightQ_pair t _,leftQ_pair x j,rightQ_pair x j]

include valid in
theorem ofEvidence {i p b tx} (proof : Evidence ex i p b tx) : goodTx ex tx := by
  obtain ⟨_,σ,_,read,_,_,rfl⟩ := proof
  exact (components ..).2 (record valid read)

end
end Visa_DDA_Low_Fix.AcceptedCryptograms
