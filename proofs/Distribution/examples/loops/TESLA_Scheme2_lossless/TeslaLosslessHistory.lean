import ProofReuse.Tesla.LosslessHistory
import Distribution.examples.loops.TESLA_Scheme2_lossless.TeslaLosslessEvidence

run_cmd do
  let [source,_] := (ProofReuse.Tesla.LosslessHistory.source).splitOn "def history" | throwError "expected history invariant"
  SharedProofCommands.check "TESLA prefix induction" (source.replace "TESLA_Scheme2.Auth" "TESLA_Scheme2_lossless.Auth" ++ "end TESLA_Scheme2_lossless.Auth")

namespace TESLA_Scheme2_lossless.Auth
open Tamarin.Semantics
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def history (ctx : Context) (i : Nat) (f : GFact FV PV E) : Prop :=
  match f.name,f.args.map view with
  | "Fr",[x] => ∃ n, x = .nonce n
  | "Gen",[k] => Seed ctx.ex (root k)
  | "NextKey",[k,ref] => k = .link ref
  | "Sender0",[s,k] | "Sender1",[s,k] => Initial ctx.ex i s k
  | "SenderN",[s,k] => Active ctx.ex i s k
  | "Receiver1",[s,k] => s = ctx.owner → Top ctx.ex ctx.owner k
  | "ReceiverN",[s,k,c,p,m,tag] => Buffered ctx i s k c p m tag
  | "Ltk",[s,k] => Signing ctx.ex s k
  | "Pk",[s,pk] => ∃ k, pk = .pubKey k ∧ Signing ctx.ex s k
  | "In",[m] | "Out",[m] | "K",[m] => Trust ctx m
  | _,_ => True

theorem leakedKey {ctx : Context} {s k : V} (actual : Signing ctx.ex s k) (other : s ≠ ctx.owner) : Trust ctx k := by
  obtain ⟨i,σ,f,rfl,rfl⟩ := actual
  obtain ⟨n,eq⟩ := freshIsAtom f "ltk"
  rw [eq]
  intro target
  exact other (signingOwner ctx.valid ⟨i,σ,f,rfl,eq.symm⟩ target)

theorem signatureTrust {ctx k m} (h : Trust ctx k) : Trust ctx (.signed m k) :=
  fun _ _ orig _ => (trustKey h orig).elim

theorem publicTrust (ctx : Context) {ex i r σ} (f : Fired ex i r σ) (x : String) : Trust ctx (P σ x) := by
  obtain ⟨n,h⟩ := f.sorted ⟨x,.pub⟩
  unfold P pub
  rw [h]
  exact True.intro

theorem verifyTrust (ctx : Context) (s m k : V) : Trust ctx (check s m k) := by
  classical
  unfold check
  split <;> exact True.intro

theorem trustProjections {ctx m} (h : Trust ctx m) : Trust ctx (observe "fst" [m]) ∧ Trust ctx (observe "snd" [m]) := by
  cases m <;> first | exact h | exact ⟨True.intro,True.intro⟩

theorem historyStep (ctx : Context) {i j r σ} (f : Fired ctx.ex i r σ)
    (early : i < ctx.finish) (hr : r ∈ R ++ [freshRule]) (pre : ∀ p ∈ r.premises, history ctx i (p.inst E σ))
    (c : Fact TheoryTerm) (hc : c ∈ r.conclusions) (ij : i < j) : history ctx j (c.inst E σ) := by
  change r ∈ [R[0], R[1], R[2], R[3], R[4], R[5], R[6], R[7], R[8], R[9], R[10], R[11], R[12], R[13], R[14], R[15], R[16], R[17], R[18], R[19], R[20], R[21], R[22], R[23], R[24],freshRule] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil hc).elim
    | obtain rfl | hc := List.mem_cons.mp hc
    | exact True.intro
  · -- Generate_Keypair
    exact ⟨i,σ,f,rfl,rfl⟩
  · -- Generate_Keypair
    exact ⟨_,rfl,i,σ,f,rfl,rfl⟩
  · -- Reveal_Ltk
    apply leakedKey (pre _ (.head _))
    change X σ "A" ≠ ctx.owner
    intro e
    apply ctx.noLeak
    refine ⟨i,early,?_⟩
    rw [← e]
    change ctx.ex.trace.actionOccursAt ⟨"RevealLtk",false,[Q (message (X σ "A"))]⟩ _
    rw [messageClass]
    exact (f.firingAt ctx.valid).action R[1].actions[0] (.head _)
  · -- Gen_Start
    refine ⟨i,σ,f,?_⟩
    obtain ⟨n,h⟩ := freshIsAtom f "seed"
    change root (F σ "seed") = F σ "seed"
    rw [h]
    rfl
  · -- Gen_Step
    exact (pre _ (.head _))
  · -- Gen_Step
    rfl
  · -- Gen_Stop
    let e : Epoch ctx.ex := ⟨i,σ,f,(pre _ (.head _))⟩
    exact ⟨e,ij,rfl,rfl⟩
  · -- Gen_Stop
    let e : Epoch ctx.ex := ⟨i,σ,f,(pre _ (.head _))⟩
    exact ⟨e,ij,rfl,rfl⟩
  · -- Sender0
    obtain ⟨e,_,owner,top⟩ := (pre _ (.head _))
    change X σ "kZero" = e.top at top
    have ok : Trust ctx e.top := chainTrusted e.allocated rfl
    rw [← top] at ok
    refine ⟨⟨(pre _ (.tail _ (.tail _ (.head _)))),ok⟩,?_⟩
    intro n k sign body
    cases body
    exact ⟨e,(signingOwner ctx.valid sign (pre _ (.tail _ (.head _)))).trans owner,top⟩
  · -- Receiver0a
    exact ⟨publicTrust ctx f "S",freshAtomTrusted f (fresh σ "nR") (.head _) (freshIsAtom f _) (by change some "Receiver0b" ≠ some "Ltk"; decide +kernel)⟩
  · -- Receiver0b
    exact verifiedTop f (pre _ (.tail _ (.tail _ (.head _)))) (pre _ (.tail _ (.head _)))
  · -- Sender1
    obtain ⟨e,lt,_,same⟩ := (pre _ (.head _))
    apply advance (pre _ (.tail _ (.head _))) ij (Or.inl (pre _ (.head _)))
    change X σ "kZero" = e.top at same
    change Before ctx.ex "Expired" [X σ "kZero"] j
    rw [same]
    exact ⟨e.index,Nat.lt_trans lt ij,e.expired ctx.valid⟩
  · -- Sender1
    exact ⟨freshAtomTrusted f (msg σ "mOne") (.tail _ (.tail _ (.head _))) (pre _ (.tail _ (.tail _ (.head _)))) (by change some "SenderN" ≠ some "Ltk"; decide +kernel),True.intro⟩
  · -- SenderN
    apply advance (pre _ (.tail _ (.head _))) ij (Or.inr (pre _ (.head _)))
    refine ⟨i,ij,?_⟩
    change ctx.ex.trace.actionOccursAt ⟨"Expired",false,[Q (message (X σ "kNp"))]⟩ _
    rw [messageClass]
    exact (f.firingAt ctx.valid).action R[9].actions[0] (.head _)
  · -- SenderN
    obtain ⟨e,_,_,r,_,_⟩ := (pre _ (.head _))
    exact ⟨chainTrusted e.allocated r,freshAtomTrusted f (msg σ "mN") (.tail _ (.tail _ (.head _))) (pre _ (.tail _ (.tail _ (.head _)))) (by change some "SenderN" ≠ some "Ltk"; decide +kernel),True.intro⟩
  · -- Receiver1
    intro owner
    obtain ⟨e,s,k⟩ := (pre _ (.head _)) owner
    change X σ "kZero" = e.top at k
    refine ⟨e,owner.trans s,congrArg root k,Or.inl ⟨k,rfl⟩,i,ij,?_,?_⟩
    · change ctx.ex.trace.actionOccursAt ⟨"NotExpiredHere",false,[Q (message (X σ "expiryCheckOne"))]⟩ _
      rw [messageClass]
      exact (f.firingAt ctx.valid).action R[10].actions[0] (.head _)
    · refine ⟨R[10],σ,R[10].premises[1],f,(.tail _ (.head _)),?_⟩
      change R[10].premises[1].inst E σ = ⟨"In",false,[Q (message (v (R[10].premises[1].args[0].inst σ)))]⟩
      rw [messageClass]
      rfl
  · -- ReceiverN
    intro owner
    obtain ⟨e,s,rooted,kind,_⟩ := (pre _ (.head _)) owner
    change root (X σ "kNpp") = root e.top at rooted
    have relation := (checkedPacket f).1
    have height : level (X σ "kNpp") ≤ level e.top := by
      rcases kind with ⟨k,_⟩ | ⟨lt,_⟩
      · exact Nat.le_of_eq (congrArg level k)
      · exact Nat.le_of_lt lt
    rw [relation] at rooted height
    refine ⟨e,s,rooted,Or.inr ⟨?_,rfl⟩,i,ij,?_,?_⟩
    · change level (X σ "kNp") + 1 ≤ level e.top at height
      exact height
    · change ctx.ex.trace.actionOccursAt ⟨"NotExpiredHere",false,[Q (message (X σ "expiryCheckN"))]⟩ _
      rw [messageClass]
      exact (f.firingAt ctx.valid).action R[11].actions[3] (.tail _ (.tail _ (.tail _ (.head _))))
    · refine ⟨R[11],σ,R[11].premises[1],f,(.tail _ (.head _)),?_⟩
      change R[11].premises[1].inst E σ = ⟨"In",false,[Q (message (v (R[11].premises[1].args[0].inst σ)))]⟩
      rw [messageClass]
      rfl
  · -- Out
    exact (pre _ (.head _))
  · -- In
    exact (pre _ (.head _))
  · -- FreshK
    exact freshAtomTrusted f (fresh σ "x") (.head _) (freshIsAtom f _) (by change some "K" ≠ some "Ltk"; decide +kernel)
  · -- PubK
    exact publicTrust ctx f "x"
  · -- App_pair
    exact ⟨(pre _ (.head _)),(pre _ (.tail _ (.head _)))⟩
  · -- App_fst
    exact (trustProjections (m := X σ "x1") (pre _ (.head _))).1
  · -- App_snd
    exact (trustProjections (m := X σ "x1") (pre _ (.head _))).2
  · -- App_sign
    exact signatureTrust (pre _ (.tail _ (.head _)))
  · -- App_verify
    exact verifyTrust ctx _ _ _
  · -- Fresh
    exact freshIsAtom f "x"

theorem historyPremise (ctx : Context) {i r σ} (f : Fired ctx.ex i r σ) (upto : i ≤ ctx.finish)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) : history ctx i (p.inst E σ) :=
  prefixPremise ctx ctx.finish (history ctx) (historyStep ctx) f upto p hp

end TESLA_Scheme2_lossless.Auth
