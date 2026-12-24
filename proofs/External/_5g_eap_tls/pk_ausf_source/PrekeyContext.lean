import External._5g_eap_tls.pk_ausf_source.PrekeyView
import External._5g_eap_tls.pk_ausf_source.HandshakeCertificate
import External._5g_eap_tls.pk_ausf_source.HandsetSigningKey

namespace «5G_EAP_TLS».Prekey
open Tamarin.Semantics SealedMessages TupleTags «5G_EAP_TLS».Channel «5G_EAP_TLS».SessionKeyBudget «5G_EAP_TLS».SessionKeyOrigin «5G_EAP_TLS».SubscriberRequest
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

structure Context (ex : Exe) where
  valid : ex.Valid T.sig T.protocolAndDeductionRules
  issuedAt : Nat
  origin : GSubst FV PV
  issued : Execution.Fired T ex issuedAt R[22] origin

namespace Context
variable {ex : Exe} (C : Context ex)

abbrev nonce := fresh C.origin "Rprekey"
abbrev peer := v C.origin "idAUSF"
abbrev recipientKey := v C.origin "pk_AUSF"
noncomputable def recipient (x : Q) : Bool := by classical exact decide (x = cls C.recipientKey)
noncomputable def classify (n : FV) : View := by classical exact if cls (.fresh n) = cls C.nonce then .secret else .ordinary
noncomputable abbrev view (x : Q) := ((algebra C.recipient C.classify).onClass (laws C.recipient C.classify) x).2
noncomputable abbrev term (x : M) := C.view (cls x)

theorem nonceSecret : C.term C.nonce = .secret := by
  obtain ⟨n,h⟩ := C.issued.sorted ⟨"Rprekey",.fresh⟩
  change C.nonce = .fresh n at h
  change ((algebra C.recipient C.classify).eval C.nonce).2 = _
  rw [h]
  change C.classify n = _
  simp [classify,h]

theorem publicVar {i r σ} (fire : Execution.Fired T ex i r σ) (x : Var) (pub : x.sort = .pub) : (C.term (σ x)).Public := by
  have dom := fire.sorted x
  rw [pub] at dom
  obtain ⟨n,h⟩ := dom
  rw [h]
  trivial

private theorem targetSlot : row "Fr" [cls C.nonce] ∈ (R[22].inst E C.origin).premises :=
  List.mem_map_of_mem (f := Fact.inst E C.origin) (List.getElem_mem (l := R[22].premises) (n := 1) (by decide))

theorem freshPublic {i r σ} (fire : Execution.Fired T ex i r σ) (x : Var) (sort : x.sort = .fresh)
    (slot : row "Fr" [cls (σ x)] ∈ (r.inst E σ).premises)
    (other : r.actions.map Fact.name ≠ R[22].actions.map Fact.name) : (C.term (σ x)).Public := by
  have distinct : cls (σ x) ≠ cls C.nonce := by
    intro same
    have facts := fire.sameAllocation C.issued C.valid (by decide +kernel) same slot C.targetSlot
    apply other
    simpa only [Rule.inst,List.map_map,Function.comp_def,Fact.inst] using congrArg (fun g : GroundRuleInstance FV PV E => g.actions.map Fact.name) facts
  have dom := fire.sorted x
  rw [sort] at dom
  obtain ⟨n,h⟩ := dom
  rw [h] at distinct ⊢
  change (C.classify n).Public
  simp [classify,distinct,View.Public]

theorem encryptedFresh {i σ} (fire : Execution.Fired T ex i R[22] σ) :
    (C.term (.app "aenc" [fresh σ "Rprekey",v σ "pk_AUSF"])).Public := by
  classical
  let k := v σ "pk_AUSF"
  change (closeCipher (C.recipient ((algebra C.recipient C.classify).eval k).1) (C.term (fresh σ "Rprekey"))).Public
  rw [message]
  obtain ⟨n,h⟩ := fire.sorted ⟨"Rprekey",.fresh⟩
  change fresh σ "Rprekey" = .fresh n at h
  by_cases same : cls (fresh σ "Rprekey") = cls C.nonce
  · have eq := fire.sameAllocation C.issued C.valid (by decide +kernel) same
      (List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := R[22].premises) (n := 1) (by decide))) C.targetSlot
    have args := congrArg (fun g : GroundRuleInstance FV PV E => g.conclusions[0]?.bind (fun f => f.args[13]?)) eq
    have pk : cls k = cls C.recipientKey := Option.some.inj args
    have locked : C.recipient (cls k) = true := by simp [recipient,pk]
    rw [locked]
    trivial
  · apply sealPublic
    rw [h] at same ⊢
    change (C.classify n).Public
    simp [classify,same,View.Public]

abbrev HiddenUntil (bound : Nat) :=
  ∀ k, k < bound → ¬ ex.trace.actionOccursAt (row "Reveal" [cls (pair (lit "UE") C.peer)]) ((k+1 : Nat) : Rat)

theorem keyUnavailable (adm : T.IsAdmissibleTrace ex.trace) {bound} (hidden : C.HiddenUntil bound)
    {i r σ} (fire : Execution.Fired T ex i r σ) (within : i ≤ bound)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "K") {k : M}
    (arg : (p.inst E σ).args[0]? = some (cls k)) : C.recipient (lock (cls k)) = false := by
  classical
  apply decide_eq_false
  intro keyEq
  have pk : cls (CertificateIssuer.pk k) = cls C.recipientKey := (Msg.cls_app "pk" [k]).trans keyEq
  have inj {x y : M} (h : cls (CertificateIssuer.pk x) = cls (CertificateIssuer.pk y)) : cls x = cls y :=
    SignatureOccurrence.publicKey_injective (by decide +kernel : ∀ e ∈ E, e ∈ Exposure.equations) h
  rcases HandshakeCertificate.peerKey C.valid adm C.issued with ⟨u,τ,owner,id,cert⟩ | ⟨u,τ,owner,_,cert⟩
  · have sk := inj (pk.trans cert.symm)
    obtain ⟨j,lt,_,reveal⟩ := HandsetSigningKey.revealBothBefore C.valid owner fire p mem name (arg.trans (congrArg some sk))
    have label : cls (pair (lit "UE") (τ ⟨"idUE",.pub⟩)) = cls (pair (lit "UE") C.peer) := pairClassCong rfl id
    rw [label] at reveal
    exact hidden j (by omega) reveal
  · exact InfrastructureKeys.privateAt C.valid .ausf owner fire p mem name arg (inj (pk.trans cert.symm))

end Context
end «5G_EAP_TLS».Prekey
