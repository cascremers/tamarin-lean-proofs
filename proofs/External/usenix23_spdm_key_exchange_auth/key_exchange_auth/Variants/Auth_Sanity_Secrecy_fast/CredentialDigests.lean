import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.FinishedKeys

namespace spdm_kex.CredentialDigests
set_option maxHeartbeats 1500000
open Tamarin.Semantics GroundExecution Certificates SignedRecord StatePhases
open RootProtection (T E cls)
open Transcripts (laws)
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

theorem empty (pk : Q) : Bound pk (cls (.pub "NULL".toUTF8)) := by
  intro id key ca h
  exact False.elim (TamarinDyLean.public_ne_free_app laws.ok (by decide) _ (f := "h") (by decide +kernel)
    [cert id key ca] (by decide : T.sig.hasSym "h" 1 = true) h)

abbrev field (p : GFact FV PV E) (i : Nat) : Q := p.args[i]?.getD (cls (.pub "NULL".toUTF8))

theorem certMatches {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "Cert")
    {pk dg c} (bound : Bound pk dg) (digest : dg = cls (hash c)) (input : field (p.inst E σ) 2 = cls c) :
    pk = field (p.inst E σ) 1 := by
  obtain ⟨ep,he,τ,j,_,_,eq⟩ := fire.origin valid p mem
  rw [name] at he
  change ep ∈ [(R[4],R[4].conclusions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  have certEq : cls (cert (fresh τ "oid") (.app "pk" [fresh τ "ltk"]) (fresh τ "rootkey")) = cls c :=
    (congrArg (fun f => field f 2) eq).trans input
  have digestEq := Msg.cls_eq_iff.mpr (EqE.cong "h" [] [] (Msg.cls_eq_iff.mp certEq.symm))
  exact (bound _ _ _ (digest.trans digestEq)).trans (congrArg (fun f => field f 1) eq)

theorem init {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "KeyExchangeInit") :
    Bound (field (p.inst E σ) 4) (field (p.inst E σ) 5) := by
  induction i using Nat.strongRecOn generalizing r σ p with
  | ind i ih =>
    obtain ⟨ep,he,τ,j,lt,made,eq⟩ := fire.origin valid p mem
    rw [name] at he
    change ep ∈ [(R[13],R[13].conclusions[1]),(R[15],R[15].conclusions[0]),(R[17],R[17].conclusions[0]),(R[18],R[18].conclusions[0]),(R[21],R[21].conclusions[0]),(R[23],R[23].conclusions[0]),(R[25],R[25].conclusions[0]),(R[27],R[27].conclusions[0])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rw [← eq]
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact signed (fresh τ "oidR") (v τ "in_pkR") (fresh τ "rootkey")
    · exact ih j lt made R[15].premises[0] (List.getElem_mem ..) rfl
    · exact ih j lt made R[17].premises[0] (List.getElem_mem ..) rfl
    · exact ih j lt made R[18].premises[0] (List.getElem_mem ..) rfl
    · exact ih j lt made R[21].premises[0] (List.getElem_mem ..) rfl
    · exact ih j lt made R[23].premises[0] (List.getElem_mem ..) rfl
    · exact ih j lt made R[25].premises[0] (List.getElem_mem ..) rfl
    · exact ih j lt made R[27].premises[0] (List.getElem_mem ..) rfl

private theorem stored {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (adm : T.IsAdmissibleTrace ex.trace) {i r σ} (fire : Execution.Fired T ex i r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "StateResp") :
    Bound (field (p.inst E σ) 8) (field (p.inst E σ) 9) := by
  induction i using Nat.strongRecOn generalizing r σ p with
  | ind i ih =>
    obtain ⟨ep,he,τ,j,lt,made,eq⟩ := fire.origin valid p mem
    rw [name] at he
    change ep ∈ [(R[7],R[7].conclusions[0]),(R[9],R[9].conclusions[0]),(R[11],R[11].conclusions[0]),(R[14],R[14].conclusions[0]),(R[24],R[24].conclusions[1])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rw [← eq]
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact empty _
    · exact empty _
    · exact empty _
    · exact ih j lt made R[14].premises[0] (List.getElem_mem ..) rfl
    · have h := ResponseSignatures.checked adm (made.firingAt valid) R[24].actions[6] (List.getElem_mem ..)
        R[24].actions[6].args[0] R[24].actions[6].args[1] (by decide +kernel) (by decide +kernel) rfl
      change Bound (cls (.app "pk" [fresh τ "ltkI"])) (cls (v τ "digest_init"))
      change _ = cls (v τ "digest_init") at h
      rw [← h]
      exact signed (fresh τ "oidI") (.app "pk" [fresh τ "ltkI"]) (fresh τ "rootKey")

theorem responder {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (adm : T.IsAdmissibleTrace ex.trace) {i σ} (fire : Execution.Fired T ex i R[28] σ) :
    Bound (cls (v σ "somepkI")) (cls (v σ "digest_init")) := by
  obtain ⟨ep,he,τ,j,_,made,eq⟩ := origin valid fire R[28].premises[0] (List.getElem_mem ..) 14 "ACK_CERTIFICATE" rfl
  change ep ∈ [(R[24],R[24].conclusions[0]),(R[26],R[26].conclusions[0])] at he
  have convert : Bound (field (ep.2.inst E τ) 4) (field (ep.2.inst E τ) 5) → Bound (cls (v σ "somepkI")) (cls (v σ "digest_init")) := by
    rw [eq]; exact id
  apply convert
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · have h := ResponseSignatures.checked adm (made.firingAt valid) R[24].actions[6] (List.getElem_mem ..)
      R[24].actions[6].args[0] R[24].actions[6].args[1] (by decide +kernel) (by decide +kernel) rfl
    change Bound (cls (.app "pk" [fresh τ "ltkI"])) (cls (v τ "digest_init"))
    change _ = cls (v τ "digest_init") at h
    rw [← h]
    exact signed (fresh τ "oidI") (.app "pk" [fresh τ "ltkI"]) (fresh τ "rootKey")
  · obtain ⟨ep,he,ρ,l,_,ke,keEq⟩ := origin valid made R[26].premises[0] (List.getElem_mem ..) 14 "AFTER_KE" rfl
    change ep ∈ [(R[16],R[16].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    obtain ⟨ep,he,ψ,m,_,spawn,spawnEq⟩ := origin valid ke R[16].premises[0] (List.getElem_mem ..) 14 "START_KE" rfl
    change ep ∈ [(R[14],R[14].conclusions[1])] at he
    obtain rfl := List.mem_singleton.mp he
    have old := stored valid adm spawn R[14].premises[0] (List.getElem_mem ..) rfl
    have p : cls (v ψ "pubKI") = cls (v τ "somepkI") :=
      (Option.some.inj (col spawnEq 4)).trans (Option.some.inj (col keEq 4))
    have d : cls (v ψ "digestI") = cls (v τ "digest_init") :=
      (Option.some.inj (col spawnEq 5)).trans (Option.some.inj (col keEq 5))
    change Bound (cls (v ψ "pubKI")) (cls (v ψ "digestI")) at old
    rw [p,d] at old
    exact old

end spdm_kex.CredentialDigests
