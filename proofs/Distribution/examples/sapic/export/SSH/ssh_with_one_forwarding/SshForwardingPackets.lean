import Distribution.examples.sapic.export.SSH.ssh_with_one_forwarding.SshForwardingShares

namespace SSH.Forwarding.Channel
open Tamarin.Semantics ConstructorOccurrence
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

def cipherArgs (n : Nat) : List TheoryTerm :=
  ((obligations cipher signatureCols [ruleAt n]).filterMap (fun (_,s) => match s with
    | .application xs => some xs | _ => none)).getD 0 []
abbrev cipherNos := [26,32,40,55,84,88,96,115]
abbrev Sent (ex : Exe) (i : Nat) (body key : C) := ∃ n ∈ cipherNos, ∃ j τ, j < i ∧ Fire ex j (ruleAt n) τ ∧
  (cipherArgs n).map (fun x => Q (x.inst τ)) = [body,key]

inductive Receipt | signingRequest | answer
open Receipt
abbrev readNo : Receipt → Nat | signingRequest => 36 | answer => 57
abbrev packetKey : Receipt → GS → M | signingRequest => clientKey "kdfStoP" false | answer => serverKey
abbrev packetBody : Receipt → GS → M
  | signingRequest,σ => pair (lit "nested") (pair (V σ "ms.1") (lit "sign_req"))
  | answer,σ => pair (lit "user_answer") (pair (V σ "nestlvl.1") (V σ "sig2.2"))

theorem decoded {ex i σ} (mode : Receipt) (valid : Valid ex) (fire : Fire ex i (ruleAt (readNo mode + 2)) σ) :
    Sent ex i (Q (packetBody mode σ)) (Q (packetKey mode σ)) := by
  classical
  let base := readNo mode
  obtain ⟨ep,found,τ,u,lt,splitter,same⟩ := fire.origin valid (arg0 (base+2)) (by cases mode <;> exact .head _)
  have unique : deep.producers (arg0 (base+2)).name = [(ruleAt (base+1),conc0 (base+1))] := by cases mode <;> rfl
  rw [unique] at found
  obtain rfl := List.mem_singleton.mp found
  obtain ⟨ep,found,χ,v,_,openPacket,old⟩ := splitter.origin valid (arg0 (base+1)) (by cases mode <;> exact .head _)
  have unique : deep.producers (arg0 (base+1)).name = [(ruleAt base,conc0 base)] := by cases mode <;> rfl
  rw [unique] at found
  obtain rfl := List.mem_singleton.mp found
  have body : Q (V τ "x.4") = Q (packetBody mode σ) := by cases mode <;> exact congrArg (field 0) same
  have key : Q (packetKey mode χ) = Q (V τ "x.5") := by
    cases mode <;> exact (pairParts (congrArg (field 0) old)).2
  have keep : Q (packetKey mode χ) = Q (packetKey mode σ) := by
    cases mode with
    | signingRequest =>
      have h0 : Q (F χ "a.1") = Q (F σ "a.1") :=
        (congrArg (field 1) old).trans (congrArg (field 1) same)
      have h1 : Q (V χ "B.1") = Q (V σ "B.1") :=
        (congrArg (field 5) old).trans (congrArg (field 5) same)
      have h2 : Q (F χ "skS.1") = Q (F σ "skS.1") :=
        (congrArg (field 4) old).trans (congrArg (field 4) same)
      simp only [packetKey,clientKey,digestP,ephemeral,peer,ite_false,Bool.false_eq_true,derive,transcript,powerOf,pk,share,pair,hash,Msg.cls_app,List.map_cons,List.map_nil,h0,h1,h2]
    | answer =>
      have h0 : Q (F χ "b.1") = Q (F σ "b.1") :=
        (congrArg (field 1) old).trans (congrArg (field 1) same)
      have h1 : Q (V χ "A.2") = Q (V σ "A.2") :=
        (congrArg (field 7) old).trans (congrArg (field 7) same)
      have h2 : Q (F χ "skS.1") = Q (F σ "skS.1") :=
        (congrArg (field 4) old).trans (congrArg (field 4) same)
      simp only [packetKey,serverKey,pKey,digestS,derive,transcript,powerOf,pk,share,pair,hash,Msg.cls_app,List.map_cons,List.map_nil,h0,h1,h2]
  let wanted := [Q (V τ "x.4"),Q (V τ "x.5")]
  have dirty := dirtyAt (symbol := cipher) (guard := exactArgs wanted) (σ := τ) (p := arg0 (base+1))
    (t := (arg0 (base+1)).args.getD 0 (.pub "")) (args := [.var (msg "x.4"),.var (msg "x.5")])
    (cipherOK _) signatureCols (by cases mode <;> decide +kernel) (by cases mode <;> decide +kernel)
    (decide_eq_true rfl)
  obtain ⟨ep,found,ρ,j,before,made,hit⟩ := earlier cipher _ _ signatureCols valid splitter (arg0 (base+1))
    (by cases mode <;> exact .head _) dirty
  let entry (n : Nat) := (ruleAt n,Site.application (cipherArgs n))
  change ep ∈ cipherNos.map entry at found
  obtain ⟨n,member,rfl⟩ := List.mem_map.mp found
  have fields := arguments_of_hit hit
  change _ = [Q (V τ "x.4"),Q (V τ "x.5")] at fields
  rw [body,← key,keep] at fields
  exact ⟨n,member,j,ρ,by omega,made,fields⟩

theorem noPublicCipher {ex i τ q} (valid : Valid ex) (fire : Fire ex i (ruleAt 115) τ)
    (key : Q (V τ "x2") = q) (marked : markedKey ex q = true) : False := by
  have known := premise valid fire ((ruleAt 115).premises.getD 1 noFact) (.tail _ (.head _))
  have clear : markedKey ex (Q (V τ "x2")) = false := (known.1 []).2
  rw [key,marked] at clear
  contradiction

theorem requestShare {ex i σ} (valid : Valid ex) (fire : Fire ex i (ruleAt 38) σ)
    (adm : deep.IsAdmissibleTrace ex.trace) (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig)
    (k a b : M) (digest : Q (V σ "ms.1") = Q (transcript k a b)) : Live ex (Q a) := by
  obtain ⟨n,member,j,τ,lt,made,fields⟩ := decoded .signingRequest valid fire
  have marked := protectedRequest valid fire adm θ sorts
  change n ∈ [26,32,40,55,84,88,96,115] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have body := (List.cons.inj fields).1
  all_goals have key := (List.cons.inj (List.cons.inj fields).2).1
  all_goals try exact (kdfSeparate _ _ _ _ key).elim
  · exact (separateLabel (x := lit "userauth_pk_ok") (y := packetBody .signingRequest σ) "userauth_pk_ok" rfl rfl body).elim
  · have eq : Q (digestP true τ) = Q (V σ "ms.1") := (pairParts (pairParts body).2).1
    have same := (transcriptFields (eq.trans digest)).2.1
    exact same ▸ liveSlot valid made (scalar "aR.1") 75 (.inr (.inr ⟨rfl,rfl⟩)) (arg0 88) (.head _) rfl
  · exact (noPublicCipher valid made key marked).elim

end
end SSH.Forwarding.Channel
