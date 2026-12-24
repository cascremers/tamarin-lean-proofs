import Distribution.examples.sapic.export.SSH.ssh_with_forwarding_bounded.SshBoundedClientEvents

namespace SSH.Bounded.Channel
open Tamarin.Semantics
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem senderChecked {ex i τ} (remote : Bool) (valid : Valid ex)
    (fire : Fire ex i (ruleAt (if remote then 118 else 31)) τ)
    (adm : deep.IsAdmissibleTrace ex.trace) (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) :
    (peerSession remote τ).auth := by
  cases remote
  · apply (authGround ..).2
    exact ⟨_,_,rfl,rfl,rfl⟩
  · obtain ⟨j,σ,_,made,same⟩ := sessionBefore true 115 118 (.inl ⟨rfl,rfl,rfl⟩) valid fire
    change (checkedSession true τ).auth
    rw [← same]
    exact sessionChecked true valid made adm θ sorts

theorem answerFrom {ex i j τ σ} (remote : Bool) (valid : Valid ex)
    (fire : Fire ex j (ruleAt (if remote then 118 else 31)) τ) (lt : j < i)
    (adm : deep.IsAdmissibleTrace ex.trace) (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig)
    (verified : (serverSession σ).auth)
    (key : Q (clientKey "kdfPtoS" remote τ) = Q (serverKey σ))
    (level : (peerSession remote τ).level = (serverSession σ).level)
    (signature : (peerSession remote τ).signature = (serverSession σ).signature) : WasAccepted ex i (serverSession σ) := by
  have fields := pKeyFields key
  have checked := senderChecked remote valid fire adm θ sorts
  unfold Session.auth at checked verified
  rw [signature] at checked
  have client := (verifies.unique checked verified).2
  have same := Session.ext (x := peerSession remote τ) (y := serverSession σ) fields.2.1 fields.2.2 fields.1 client level signature
  obtain ⟨u,before,ev⟩ := sendAccepted remote valid fire
  exact ⟨u,by omega,same ▸ ev⟩

theorem decodedAnswer {ex i σ} (valid : Valid ex) (fire : Fire ex i (ruleAt 80) σ)
    (adm : deep.IsAdmissibleTrace ex.trace) (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig)
    (checked : (serverSession σ).auth) : WasAccepted ex i (serverSession σ) := by
  have verified := (authGround ..).1 checked
  have live := signedShare valid fire adm θ sorts verified
  have own := liveSlot valid fire (scalar "b.1") 64 (.inr (.inl ⟨rfl,rfl⟩)) (arg0 80) (.head _) rfl
  have marked : markedKey ex (Q (serverKey σ)) = true := shared live own
  have signatureNotTag : Q (lit "sign_ans") ≠ Q (V σ "sig2.2") := by
    obtain ⟨x,y,same,_,_⟩ := verified
    rw [same]
    exact separateLabel "sign_ans" rfl rfl
  obtain ⟨n,member,j,τ,lt,made,fields⟩ := decoded .answer valid fire
  change n ∈ [26,31,40,44,48,52,56,76,106,110,118,125,131,152] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have body := (List.cons.inj fields).1
  all_goals have key := (List.cons.inj (List.cons.inj fields).2).1
  all_goals try exact (kdfSeparate _ _ _ _ key.symm).elim
  all_goals try exact (signatureNotTag (pairParts (pairParts body).2).2).elim
  all_goals try exact (separateLabel (x := lit "user_auth") (y := lit "user_answer") "user_auth" rfl rfl (pairParts body).1).elim
  · exact answerFrom false valid made lt adm θ sorts checked key (pairParts (pairParts body).2).1 (pairParts (pairParts body).2).2
  · exact answerFrom true valid made lt adm θ sorts checked key (pairParts (pairParts body).2).1 (pairParts (pairParts body).2).2
  · exact (noPublicCipher valid made key marked).elim

theorem clientAccepted {ex i σ} (valid : Valid ex) (fire : Fire ex i (ruleAt 84) σ)
    (adm : deep.IsAdmissibleTrace ex.trace) (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) :
    WasAccepted ex i (serverSession σ) := by
  obtain ⟨u,τ,_,verifier,agree⟩ := sessionBefore false 82 84 (.inr ⟨rfl,.inr ⟨rfl,rfl⟩⟩) valid fire
  obtain ⟨j,χ,before,reader,same⟩ := sessionBefore false 80 84 (.inr ⟨rfl,.inl ⟨rfl,rfl⟩⟩) valid fire
  have good := sessionChecked false valid verifier adm θ sorts
  rw [agree,← same] at good
  obtain ⟨h,lt,ev⟩ := decodedAnswer valid reader adm θ sorts good
  change serverSession χ = serverSession σ at same
  exact ⟨h,by omega,same ▸ ev⟩

end
end SSH.Bounded.Channel
