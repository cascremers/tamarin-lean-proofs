import External._5g_eap_tls.pk_ausf_source.ServerCertificate
import External._5g_eap_tls.pk_ausf_source.HandshakeEnrollment

namespace «5G_EAP_TLS».ClientHandshakeSignature
open Tamarin.Semantics GroundExecution TupleTags SignatureOccurrence «5G_EAP_TLS».Channel «5G_EAP_TLS».SessionKeyBudget «5G_EAP_TLS».SessionKeyOrigin «5G_EAP_TLS».SubscriberRequest «5G_EAP_TLS».CertificateIssuer

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev digest (m : M) : M := .app "hash" [m]
abbrev clientTranscript := R[22].conclusions[0].args[15]
def serverTranscript : TheoryTerm :=
  match R[24].actions[0].args[0] with
  | .app _ [_,.app _ [x],_] => x
  | _ => .pub ""

abbrev rules := T.protocolAndDeductionRules ++ [freshRule]
private abbrev sites := obligations rules
private abbrev allowed : ∀ e ∈ E, e ∈ Exposure.equations := by decide +kernel

structure Match (σ τ : GSubst FV PV) : Prop where
  transcript : cls (clientTranscript.inst τ) = cls (serverTranscript.inst σ)
  key : cls (pk (v τ "sk_UE")) = cls (v σ "pk_UE")

theorem Match.client {σ τ} (h : Match σ τ) : cls (v τ "idUE") = cls (v σ "idUE") :=
  (parts (parts (parts (parts h.transcript).2).2).1).1

theorem Match.server {σ τ} (h : Match σ τ) : cls (v τ "idAUSF") = cls (v σ "idAUSF") :=
  (parts (parts (parts (parts (parts h.transcript).2).2).2).1).1

theorem Match.prekey {σ τ} (h : Match σ τ) : cls (fresh τ "Rprekey") = cls (v σ "Rprekey") :=
  (parts (parts (parts (parts h.transcript).2).2).2).2

private theorem hashInj {x y : M} (h : cls (digest x) = cls (digest y)) (bx : x.Built T.sig) (by' : y.Built T.sig) :
    cls x = cls y := TamarinDyLean.free_application_argument sessionSig (f := "hash") (xs := [x]) (ys := [y])
      (by decide) (by decide : T.sig.hasSym "hash" 1 = true) (by decide : T.sig.hasSym "hash" 1 = true) h 0 rfl rfl bx by'

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
/-- A validated client handshake signature was made by the handset that assembled
the transcript, or by a public signing step using the corresponding secret key. -/
theorem signedBy (adm : T.IsAdmissibleTrace ex.trace) {i σ} (recv : Execution.Fired T ex i R[24] σ) :
    (∃ k τ, k < i ∧ Execution.Fired T ex k R[22] τ ∧ Match σ τ) ∨
    (∃ k τ, k < i ∧ Execution.Fired T ex k rules[49] τ ∧
      cls (pk (rules[49].premises[1].args[0].inst τ)) = cls (v σ "pk_UE")) := by
  classical
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have law := adm.2 «5G_EAP_TLS».Equality.deep (List.getElem_mem (l := T.restrictions) (n := 0) (by decide)) θ b.sorted
  have eq := (recv.firingAt valid).action R[24].actions[0] (List.getElem_mem ..)
  have crypto := Msg.cls_eq_iff.mpr (law _ (T.built_term (by intro h; contradiction) recv.sorted R[24].actions[0].args[0] (by decide +kernel))
    _ (T.built_term (by intro h; contradiction) recv.sorted R[24].actions[0].args[1] (by decide +kernel)) _ eq)
  let transcript := serverTranscript.inst σ
  change cls (.app "verify" [v σ "sign_Handshake_UE",digest transcript,v σ "pk_UE"]) = cls (.app "true" []) at crypto
  let g := exactPair (cls (digest transcript)) (cls (v σ "pk_UE"))
  have bit := marked_of_verified g allowed _ _ _ crypto (by simp [g,exactPair])
  have dirty : ¬ Clean (byPublicKey g) (respects (byPublicKey g) allowed) (R[24].premises[1].inst E σ) := by
    intro clean
    have clear := visible_clear (respects (byPublicKey g) allowed) σ
      (p := R[24].premises[1]) (t := R[24].premises[1].args[3]) (s := .variable ⟨"sign_Handshake_UE",.msg⟩)
      (List.getElem_mem ..) (by decide +kernel) clean
    exact Bool.noConfusion (bit.symm.trans (congrFun clear []))
  obtain ⟨ep,he,τ,k,lt,send,hit⟩ := earlierIn _ (respects (byPublicKey g) allowed) valid recv R[24].premises[1] (List.getElem_mem ..) dirty
  have targetBuilt : transcript.Built T.sig := T.built_term (by intro h; contradiction) recv.sorted serverTranscript (by decide +kernel)
  change ep ∈ [sites[0],sites[1],sites[2],sites[3],sites[4]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact (unaryNePair "hash" (by decide) (by decide) (by decide) (signedFields hit).1.symm).elim
  · exact (unaryNePair "hash" (by decide) (by decide) (by decide) (signedFields hit).1.symm).elim
  · exact Or.inl ⟨k,τ,lt,send,hashInj (signedFields hit).1
      (T.built_term (by intro h; contradiction) send.sorted clientTranscript (by decide +kernel)) targetBuilt,(signedFields hit).2⟩
  · have hs : cls (v τ "Handshake_UE") = cls transcript := hashInj (signedFields hit).1
      (send.sorted ⟨"Handshake_UE",.msg⟩) targetBuilt
    obtain ⟨ep,he,ρ,j,prior,origin,fact⟩ := send.origin valid R[26].premises[0] (List.getElem_mem ..)
    change ep ∈ [(R[22],R[22].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    have args := congrArg (fun f : GFact FV PV E => f.args) fact
    have same : cls (v ρ "sk_UE") = cls (v τ "sk_UE") := Option.some.inj (col args 7)
    have pkEq := TamarinDyLean.cls_app_congr "pk" [] [v ρ "sk_UE"] [v τ "sk_UE"] (congrArg (fun x : Q => [x]) same)
    exact Or.inl ⟨j,ρ,by omega,origin,(Option.some.inj (col args 15)).trans hs,pkEq.trans (signedFields hit).2⟩
  · exact Or.inr ⟨k,τ,lt,send,(signedFields hit).2⟩

end «5G_EAP_TLS».ClientHandshakeSignature
