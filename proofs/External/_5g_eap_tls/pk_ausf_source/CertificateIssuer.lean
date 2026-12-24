import External._5g_eap_tls.pk_ausf_source.InfrastructureKeys
import TamarinDyLean.ProtocolProofs.SignatureExecution
import TamarinDyLean.ProtocolProofs.VerifiedSignature
import TamarinDyLean.ProtocolProofs.PublicKeyFields

namespace «5G_EAP_TLS».CertificateIssuer
open Tamarin.Semantics SignatureOccurrence «5G_EAP_TLS».Channel «5G_EAP_TLS».SessionKeyBudget
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private abbrev allowed : ∀ e ∈ E, e ∈ Exposure.equations := by decide +kernel
private abbrev rules := T.protocolAndDeductionRules ++ [freshRule]
private abbrev sites := obligations rules
abbrev pk (m : M) : M := .app "pk" [m]
abbrev body (agent pub ca : M) := pair agent (pair pub ca)
abbrev pub (σ : GSubst FV PV) (s : String) := σ ⟨s,.pub⟩

theorem signedFields {m k : Channel.Q} {τ : GSubst FV PV} {v w : TheoryTerm}
    (hit : value (byPublicKey (exactPair m k)) τ (.signature v w) ≠ Exposure.clear) :
    cls (v.inst τ) = m ∧ cls (pk (w.inst τ)) = k := by
  classical
  apply Classical.byContradiction
  intro no
  apply hit
  funext path
  apply decide_eq_false
  exact fun ⟨msg,key⟩ => no ⟨msg,(Msg.cls_app "pk" [w.inst τ]).trans key⟩

theorem unaryNePair (sym : String) (free : TamarinDyLean.freeSym T.sig sym = true)
    (decl : T.sig.hasSym sym 1 = true) (different : sym ≠ "pair") {a b c : M} :
    cls (.app sym [a]) ≠ cls (pair b c) := by
  intro eq
  exact different (TamarinDyLean.free_application_fields sessionSig (xs := [a]) (ys := [b,c]) free (by decide : TamarinDyLean.freeSym T.sig "pair" = true)
    decl (by decide : T.sig.hasSym "pair" 2 = true) eq).1

/-- A verified certificate naming an agent and its public key comes from the
certificate-issuance rule, even when the handshake received it on public input. -/
theorem issued {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i j r σ ρ} (recv : Execution.Fired T ex i r σ) (root : Execution.Fired T ex j R[3] ρ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (t : TheoryTerm) (arg : t ∈ p.args) (x : Var)
    (visible : .variable x ∈ (encode t).fields) (agent cert ca : M)
    (success : cls (.app "verify" [σ x,body agent cert ca,pk (InfrastructureKeys.key .ca ρ)]) = cls (.app "true" [])) :
    ∃ k τ, k < i ∧ Execution.Fired T ex k R[6] τ ∧ cls (pub τ "A") = cls agent ∧
      cls (v τ "pk_A") = cls cert ∧ cls (pub τ "idCA") = cls ca := by
  classical
  let g := exactPair (cls (body agent cert ca)) (cls (pk (InfrastructureKeys.key .ca ρ)))
  have bit := marked_of_verified g allowed _ _ _ success (by simp [g,exactPair])
  have dirty : ¬ Clean (byPublicKey g) (respects (byPublicKey g) allowed) (p.inst E σ) := by
    intro clean
    have clear := visible_clear (respects (byPublicKey g) allowed) σ arg visible clean
    exact Bool.noConfusion (bit.symm.trans (congrFun clear []))
  obtain ⟨ep,he,τ,k,lt,send,hit⟩ := earlierIn _ (respects (byPublicKey g) allowed) valid recv p mem dirty
  change ep ∈ [sites[0],sites[1],sites[2],sites[3],sites[4]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · have eq := (parts (signedFields hit).1).2
    exact (unaryNePair "pk" (by decide) (by decide) (by decide) eq).elim
  · have eq := parts (signedFields hit).1
    exact ⟨k,τ,lt,send,eq.1,(parts eq.2).1,(parts eq.2).2⟩
  · exact (unaryNePair "hash" (by decide) (by decide) (by decide) (signedFields hit).1).elim
  · exact (unaryNePair "hash" (by decide) (by decide) (by decide) (signedFields hit).1).elim
  · have signer := publicKey_injective allowed (signedFields hit).2
    exact (InfrastructureKeys.privateAt valid .ca root send rules[49].premises[1] (List.getElem_mem ..) rfl rfl signer).elim

end «5G_EAP_TLS».CertificateIssuer
