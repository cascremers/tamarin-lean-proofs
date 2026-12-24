import TamarinDyLean.ProtocolProofs.ActionArguments
import External.usenix23_spdm_device_attestation.device_attestation_corpus.Variants.Sanity_fast.PeerCredentials
import TamarinDyLean.ProtocolProofs.VerifiedSignature
import TamarinDyLean.ProtocolProofs.FreeMessages

namespace initphase_device_attestation.Responses
open Tamarin.Semantics GroundExecution Certificates SignatureOccurrence
open RootProtection (T E cls)
open PeerCredentials (row)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {tr : Trace FV PV E}
private abbrev sites := obligations rules
abbrev pair (a b : Message) : Message := .app "pair" [a,b]
abbrev lit (s : String) : Message := .pub s.toUTF8
abbrev payload (v : Message) (purpose : String) (rest : Message) :=
  pair v (pair (lit purpose) rest)
abbrev signed (a k : Message) : Message := .app "sign" [.app "h" [a],k]

private theorem purposeEq {a b c d : Message} {s t : String}
    (eq : cls (.app "h" [payload a s b]) = cls (.app "h" [payload c t d])) : s = t := by
  have inside := hash_injective (by decide +kernel) eq
  have rest := (pairClassParts (by decide +kernel) (by decide +kernel) inside).2
  have tag := (pairClassParts (by decide +kernel) (by decide +kernel) rest).1
  have ok := TamarinDyLean.SigOK.of_fragment Replay.bytes_disjoint Replay.confluent
    (TamarinDyLean.parts_of_report Replay.fragment).1
  exact String.toByteArray_inj.mp (Term.pub.inj (TamarinDyLean.freeMessage_injective ok (by decide) rfl rfl tag))

def Origin (tr : Trace FV PV E) (i : Rat) (purpose : String) (owner key sig : Q E) :=
  ∃ tid : Message, tid.Built T.sig ∧ ∃ t, t < i ∧
    ((purpose = "Responder_Signing" ∧ tr.actionOccursAt (row "RunningChallenge" [cls tid,owner,key]) t) ∨
     (purpose = "Measurement_Signing" ∧ tr.actionOccursAt (row "SendMeasurement" [cls tid,owner,key,sig]) t))

private theorem signatureEq {m m' k k' : Message} (body : cls m = cls m') (signer : cls k = cls k') :
    cls (.app "sign" [m,k]) = cls (.app "sign" [m',k']) := by
  apply Msg.cls_eq_iff.mpr
  exact .trans (EqE.cong "sign" [] [k] (Msg.cls_eq_iff.mp body))
    (EqE.cong "sign" [m'] [] (Msg.cls_eq_iff.mp signer))

private theorem site {owner pk i j n t ep τ} {v rest : Message} {purpose : String}
    (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (honest : tr.actionOccursAt (row "Honest" [owner,cls (.fresh n),pk]) j)
    (member : ep ∈ sites) (lt : t < i) (fire : FiringAt T tr t ep.1 τ)
    (hit : value (exactPair (cls (.app "h" [payload v purpose rest])) (cls (.fresh n))) τ ep.2 ≠ Exposure.clear) :
    Origin tr i purpose owner (cls (.fresh n)) (cls (signed (payload v purpose rest) (.fresh n))) := by
  change ep ∈ [sites[0],sites[0],sites[2],sites[3],sites[4],sites[5]] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (hash_ne_pair (by decide +kernel) _ _ _ (exact_hit hit).1.symm).elim
  · exact (hash_ne_pair (by decide +kernel) _ _ _ (exact_hit hit).1.symm).elim
  · have ⟨msg,key⟩ := exact_hit hit
    have purposeMatch : "Responder_Signing" = purpose := purposeEq msg
    change cls (τ ⟨"ltkR",.fresh⟩) = cls (.fresh n) at key
    have who := PeerCredentials.certificateOwner valid honest fire R[22].premises[1]
      (List.getElem_mem ..) rfl (device := cls (τ ⟨"oid",.fresh⟩)) (cert := cls (τ ⟨"cert",.msg⟩)) (by
        have publicKey : cls (.app "pk" [τ ⟨"ltkR",.fresh⟩]) = cls (.app "pk" [.fresh n]) :=
          Msg.cls_eq_iff.mpr (EqE.cong "pk" [] [] (Msg.cls_eq_iff.mp key))
        rw [← publicKey]
        rfl)
    obtain ⟨m,tid⟩ := fire.sorted ⟨"tid",.fresh⟩
    refine ⟨τ ⟨"tid",.fresh⟩,tid ▸ (Value.fresh m).built,t,lt,.inl ⟨purposeMatch.symm,?_⟩⟩
    rw [← who,← key]
    exact fire.action R[22].actions[4] (List.getElem_mem ..)
  · have ⟨msg,key⟩ := exact_hit hit
    have purposeMatch : "Measurement_Signing" = purpose := purposeEq msg
    change cls (τ ⟨"ltkR",.fresh⟩) = cls (.fresh n) at key
    have who := PeerCredentials.ltkOwner valid honest fire R[25].premises[2]
      (List.getElem_mem ..) rfl (device := cls (τ ⟨"oid",.fresh⟩)) (by rw [← key]; rfl)
    obtain ⟨m,tid⟩ := fire.sorted ⟨"tid",.fresh⟩
    refine ⟨τ ⟨"tid",.fresh⟩,tid ▸ (Value.fresh m).built,t,lt,.inr ⟨purposeMatch.symm,?_⟩⟩
    have sent := fire.action R[25].actions[3] (List.getElem_mem ..)
    have eq : cls (R[25].actions[3].args[3].inst τ) = cls (signed (payload v purpose rest) (.fresh n)) := by
      exact signatureEq msg key
    change tr.actionOccursAt (row "SendMeasurement" [_,cls (τ ⟨"oid",.fresh⟩),cls (τ ⟨"ltkR",.fresh⟩),
      cls (R[25].actions[3].args[3].inst τ)]) t at sent
    rw [who,key,eq] at sent
    exact sent
  · exact (PeerCredentials.excluded honest fire (exact_hit hit).2).elim

theorem checked (adm : T.IsAdmissibleTrace tr) {t r σ} (fire : FiringAt T tr t r σ)
    (a : Fact TheoryTerm) (mem : a ∈ r.actions) (x y : TheoryTerm)
    (hx : x.declared T.sig = true) (hy : y.declared T.sig = true)
    (shape : a = ⟨"Eq",false,[x,y]⟩) : cls (x.inst σ) = cls (y.inst σ) := by
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have eq := adm.2 equality.deep (List.getElem_mem (l := T.restrictions) (n := 4) (by decide)) θ b.sorted
  have seen := fire.action a mem
  rw [shape] at seen
  exact Msg.cls_eq_iff.mpr (eq _ (T.built_term (by intro h; contradiction) fire.sorted x hx)
    _ (T.built_term (by intro h; contradiction) fire.sorted y hy) t seen)

/-- A verified response under an honest key must originate from the
responder rule for that signing purpose, with exactly that signature. -/
theorem validated {i j r σ owner ltk pk} (adm : T.IsAdmissibleTrace tr)
    (honest : tr.actionOccursAt (row "Honest" [owner,ltk,pk]) j)
    (fire : FiringAt T tr i r σ) (net : Fact TheoryTerm) (mem : net ∈ r.premises)
    (arg m k : TheoryTerm) (input : arg ∈ net.args)
    (visible : .signature (.app "h" [m]) k ∈ (SignatureOccurrence.encode arg).fields)
    (publicKey : Message) (used : cls publicKey = pk)
    (crypto : cls (.app "verify" [signed (m.inst σ) (k.inst σ),.app "h" [m.inst σ],publicKey]) = cls (.app "true" []))
    (purpose : String) (shape : ∃ v rest, cls (m.inst σ) = cls (payload v purpose rest)) :
    Origin tr i purpose owner ltk (cls (signed (m.inst σ) (k.inst σ))) := by
  obtain ⟨n,key,publicEq⟩ := PeerCredentials.honestKey adm.1 honest
  rw [key] at honest ⊢
  have checkedKey := (signed_fields (E := E) (by decide +kernel) (.app "h" [m.inst σ])
    (k.inst σ) (.app "h" [m.inst σ]) publicKey crypto).2
  have signer := publicKey_injective (by decide +kernel) (checkedKey.trans (used.trans publicEq))
  change cls (k.inst σ) = cls (.fresh n) at signer
  obtain ⟨v,rest,body⟩ := shape
  have hashed : cls (.app "h" [m.inst σ]) = cls (.app "h" [payload v purpose rest]) :=
    Msg.cls_eq_iff.mpr (EqE.cong "h" [] [] (Msg.cls_eq_iff.mp body))
  let mark := exactPair (cls (.app "h" [payload v purpose rest])) (cls (.fresh n))
  have ok := SignatureOccurrence.respects mark (by decide +kernel)
  have matched : mark (cls (.app "h" [m.inst σ])) (cls (k.inst σ)) = true := by
    classical
    rw [hashed,signer]
    simp [mark,exactPair]
  obtain ⟨ep,hm,τ,t,lt,hf,hit⟩ := earlier mark ok fire net mem
    (dirty_signature ok σ (t := arg) (m := .app "h" [m]) (k := k) input visible matched)
  have sigEq : cls (signed (m.inst σ) (k.inst σ)) = cls (signed (payload v purpose rest) (.fresh n)) := by
    exact signatureEq hashed signer
  rw [sigEq]
  exact site adm.1 honest hm lt hf hit

end initphase_device_attestation.Responses
