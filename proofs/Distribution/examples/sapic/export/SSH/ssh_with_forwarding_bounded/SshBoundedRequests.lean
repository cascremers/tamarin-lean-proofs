import Distribution.examples.sapic.export.SSH.Shared.SshBoundedPackets

namespace SSH.Bounded.Channel
open Tamarin.Semantics
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem noPublicCipher {ex i τ q} (valid : Valid ex) (fire : Fire ex i (ruleAt 152) τ)
    (key : Q (V τ "x2") = q) (marked : markedKey ex q = true) : False := by
  have known := premise valid fire ((ruleAt 152).premises.getD 1 noFact) (.tail _ (.head _))
  have clear : markedKey ex (Q (V τ "x2")) = false := (known.1 []).2
  rw [key,marked] at clear
  contradiction

abbrev requestLevel (remote : Bool) := if remote then "lvl.2" else "lvl.1"
abbrev requestDigest (remote : Bool) := if remote then "ms.2" else "ms.1"
abbrev requestBody (remote : Bool) (σ : GS) := pair (V σ (requestLevel remote)) (pair (V σ (requestDigest remote)) (lit "sign_req"))

/-- A request received on an authenticated session either originates at the
remote client or repeats the digest of an earlier authenticated request. -/
theorem requestShare {ex i σ} (remote : Bool) (valid : Valid ex) (fire : Fire ex i (ruleAt (receiveKeyNo remote)) σ)
    (adm : deep.IsAdmissibleTrace ex.trace) (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig)
    (k a b : M) (digest : Q (V σ (requestDigest remote)) = Q (transcript k a b)) : Live ex (Q a) := by
  induction i using Nat.strongRecOn generalizing remote σ with
  | ind i ih =>
    have sent : Sent ex i (Q (requestBody remote σ)) (Q (clientKey "kdfStoP" remote σ)) := by
      cases remote
      · exact decoded .sourceRequest valid fire
      · exact decoded .remoteRequest valid fire
    obtain ⟨n,member,j,τ,lt,made,fields⟩ := sent
    have live := liveReceiver remote valid fire adm θ sorts
    have marked : markedKey ex (Q (clientKey "kdfStoP" remote σ)) = true := shared live.1 live.2
    change n ∈ [26,31,40,44,48,52,56,76,106,110,118,125,131,152] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals have body := (List.cons.inj fields).1
    all_goals have key := (List.cons.inj (List.cons.inj fields).2).1
    all_goals try exact (kdfSeparate _ _ _ _ key).elim
    · exact (separateLabel (x := lit "userauth_pk_ok") (y := requestBody remote σ) "userauth_pk_ok" rfl rfl body).elim
    · have eq : Q (digestP true τ) = Q (V σ (requestDigest remote)) := (pairParts (pairParts body).2).1
      have peerEq := (transcriptFields (eq.trans digest)).2.1
      exact peerEq ▸ liveSlot valid made (scalar "aR.1") 95 (.inr (.inr ⟨rfl,rfl⟩)) (arg0 110) (.head _) rfl
    · have eq : Q (V τ "ms.2") = Q (V σ (requestDigest remote)) := (pairParts (pairParts body).2).1
      obtain ⟨ep,found,χ,u,before,previous,same⟩ := made.origin valid (arg0 125) (.head _)
      change ep ∈ [(ruleAt 124,conc0 124)] at found
      obtain rfl := List.mem_singleton.mp found
      have carried : Q (V χ "ms.2") = Q (V τ "ms.2") := congrArg (field 9) same
      exact ih u (by omega) true previous ((carried.trans eq).trans digest)
    · exact (noPublicCipher valid made key marked).elim

end
end SSH.Bounded.Channel
