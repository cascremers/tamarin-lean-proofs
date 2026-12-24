import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.ResponderSecrets
import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.StoredDigest

namespace composition_spdm_fix.CredentialDigests
open Tamarin.Semantics GroundExecution CausalPredecessor Options DHKeys ExchangeSecret
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
abbrev cert (id key ca : Message) : Message := .app "sign" [.app "pair" [id,key],ca]
abbrev hash (m : Message) : Message := .app "h" [m]
def Bound (pk digest : Q) : Prop :=
  ∀ id key ca, digest = cls (hash (cert id key ca)) → pk = cls key

private theorem signSound (g : ConstructorOccurrence.Guard E) : (ConstructorOccurrence.model "sign" g).Respects E := by
  intro e he σ
  apply Prod.ext
  · rw [ConstructorOccurrence.payload,ConstructorOccurrence.payload]
    exact Msg.cls_eq_iff.mpr (.inst he σ)
  · change e ∈ [E[0],E[1],E[2],E[3],E[4],E[5],E[6],E[7],E[8],E[9],E[10],E[11],E[12]] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | funext p; change Bool.xor (Bool.xor _ _) _ = _; exact Exposure.bitCancelRight ..
      | funext p; change Bool.xor _ (Bool.xor _ _) = _; exact Exposure.bitCancelLeft ..
      | funext p; change Bool.xor (Bool.xor _ _) (Bool.xor _ _) = Bool.xor _ _; exact Exposure.bitCancelMiddle ..
      | funext p; exact (Bool.xor_assoc ..).symm
      | funext p; exact Bool.xor_comm ..
      | funext p; exact Bool.xor_false ..
      | funext p; exact Bool.xor_self ..
      | funext p; exact (Bool.or_assoc ..).symm
      | funext p; exact Bool.or_comm ..

theorem signed (id key ca : Message) : Bound (cls key) (cls (hash (cert id key ca))) := by
  intro id' pk ca' h
  have eq := SignatureOccurrence.hash_injective (by decide +kernel) h
  have fields := ConstructorOccurrence.application_fields "sign" _ _ (signSound _) eq
  exact (parts (List.cons.inj fields).1).2

abbrev credField (p : GFact FV PV E) (i : Nat) : Q := p.args[i]?.getD (cls (.pub "NULL".toUTF8))

theorem certMatches {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "Cert")
    {pk dg c} (bound : Bound pk dg) (digest : dg = cls (hash c)) (input : credField (p.inst E σ) 2 = cls c) :
    pk = credField (p.inst E σ) 1 := by
  obtain ⟨ep,he,τ,j,_,_,eq⟩ := fire.origin valid p mem
  rw [name] at he
  change ep ∈ [(R[4],R[4].conclusions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  have certEq : cls (cert (fresh τ "oid") (.app "pk" [fresh τ "ltk"]) (fresh τ "rootkey")) = cls c :=
    (congrArg (fun f => credField f 2) eq).trans input
  have digestEq := Msg.cls_eq_iff.mpr (EqE.cong "h" [] [] (Msg.cls_eq_iff.mp certEq.symm))
  exact (bound _ _ _ (digest.trans digestEq)).trans (congrArg (fun f => credField f 1) eq)


theorem installed {ex : Exe} (adm : T.IsAdmissibleTrace ex.trace) {i peer pk digest}
    (stored : Stored.Installed ex.trace i peer pk digest) : Bound pk digest := by
  obtain ⟨σ,t,_,⟨fire,rfl,rfl,rfl⟩ | ⟨fire,rfl,rfl,rfl⟩⟩ := stored
  · have eq := Signatures.eqEvent adm fire R[20].actions[9] (List.getElem_mem ..)
      R[20].actions[9].args[0] R[20].actions[9].args[1] (by decide +kernel) (by decide +kernel) rfl
    change cls (hash (cert (fresh σ "oidR") (.app "pk" [fresh σ "ltk"]) (fresh σ "rootkey"))) = cls (v σ "digest") at eq
    rw [← eq]
    exact signed _ _ _
  · have eq := Signatures.eqEvent adm fire R[37].actions[6] (List.getElem_mem ..)
      R[37].actions[6].args[0] R[37].actions[6].args[1] (by decide +kernel) (by decide +kernel) rfl
    change cls (hash (cert (fresh σ "oidI") (.app "pk" [fresh σ "ltkI"]) (fresh σ "rootKey"))) = cls (v σ "digest_init") at eq
    rw [← eq]
    exact signed _ _ _

theorem certHashNePk {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "Cert")
    {c x : Message} (input : credField (p.inst E σ) 2 = cls c) : cls (hash c) ≠ cls (hash (.app "pk" [x])) := by
  intro eq
  have same := SignatureOccurrence.hash_injective (by decide +kernel) eq
  obtain ⟨ep,he,τ,j,_,_,found⟩ := fire.origin valid p mem
  rw [name] at he
  change ep ∈ [(R[4],R[4].conclusions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  have certEq : cls (cert (fresh τ "oid") (.app "pk" [fresh τ "ltk"]) (fresh τ "rootkey")) = cls c :=
    (congrArg (fun f => credField f 2) found).trans input
  let guard : ConstructorOccurrence.Guard E := fun _ => true
  have bits := congrFun (congrArg (fun k => ((ConstructorOccurrence.model "sign" guard).onClass (signSound guard) k).2)
    (certEq.trans same)) []
  exact Bool.noConfusion (show true = false from bits)

theorem premiseInstalled {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r θ}
    (fire : Execution.Fired T ex i r θ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) {peer pk digest : Q}
    (held : StateProvenance.key (KeyExpr.classAlgebra FV PV E) Stored.views (p.inst E θ) = some [peer,pk,digest])
    (nonNull : pk ≠ cls (lit "NULL")) : Stored.Installed ex.trace ((i + 1 : Nat) : Rat) peer pk digest := by
  obtain ⟨ep,he,σ,t,lt,made,data⟩ := StateProvenance.origin Stored.views Stored.sources Stored.checked (fire.firingAt valid) p mem held
  refine ⟨σ,t,Rat.le_of_lt lt,?_⟩
  simp only [Stored.sources,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rw [StateProvenance.key_inst] at data
  all_goals first
    | exact (nonNull (Option.some.inj (congrArg (fun xs => xs[1]?) (Option.some.inj data))).symm).elim
    | skip
  · change some [cls (σ ⟨"oidR",.fresh⟩),cls (.app "pk" [σ ⟨"ltk",.fresh⟩]),
      cls (σ ⟨"digest",.msg⟩)] = some [peer,pk,digest] at data
    simp only [Option.some.injEq,List.cons.injEq,and_true] at data
    exact Or.inl ⟨made,data.1.symm,data.2.1.symm,data.2.2.symm⟩
  all_goals
    change some [cls (σ ⟨"oidI",.fresh⟩),cls (.app "pk" [σ ⟨"ltkI",.fresh⟩]),
      cls (σ ⟨"digest_init",.msg⟩)] = some [peer,pk,digest] at data
    simp only [Option.some.injEq,List.cons.injEq,and_true] at data
    exact Or.inr ⟨made,data.1.symm,data.2.1.symm,data.2.2.symm⟩

end composition_spdm_fix.CredentialDigests
