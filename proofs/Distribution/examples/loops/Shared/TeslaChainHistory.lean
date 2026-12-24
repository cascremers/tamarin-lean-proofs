import Distribution.examples.loops.Shared.TeslaChainEvidence

namespace TESLA_Scheme2.Auth
open Tamarin.Semantics
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- Carry an invariant from earlier conclusions to premises up to a specified
execution index. The index may appear in the fact invariant itself. -/
theorem prefixPremise (ctx : Context) (bound : Nat) (prop : Nat → GFact FV PV E → Prop)
    (step : ∀ {i j r σ}, Fired ctx.ex i r σ → i < bound → r ∈ R ++ [freshRule] →
      (∀ p ∈ r.premises, prop i (p.inst E σ)) → ∀ c ∈ r.conclusions, i < j → prop j (c.inst E σ))
    {i r σ} (f : Fired ctx.ex i r σ) (upto : i ≤ bound) (p : Fact TheoryTerm) (hp : p ∈ r.premises) :
    prop i (p.inst E σ) := by
  have earlier {k : Nat} (within : k < ctx.ex.seq.length) (ok : k < bound) :
      ∀ c ∈ ctx.ex.seq[k].1.conclusions, ∀ j > k, prop j c := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      obtain ⟨rr,hr,τ,sorted,eq⟩ := followsSteps_instance ctx.valid.2.1 within
      have pre (q : Fact TheoryTerm) (mem : q ∈ rr.premises) : prop k (q.inst E τ) := by
        have prem : q.inst E τ ∈ ctx.ex.seq[k].1.premises := eq ▸ List.mem_map_of_mem mem
        rcases Execution.earlier_conclusion ctx.valid.2.1 _ within prem with empty | ⟨l,lt,made⟩
        · rw [ctx.valid.1] at empty
          exact (Multiset.not_toSet_empty _ empty).elim
        · exact ih l lt (by omega) (by omega) _ made k lt
      intro c mem j lt
      rw [eq] at mem
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
      exact step ⟨sorted,within,eq⟩ ok hr pre q hq lt
  have prem : p.inst E σ ∈ (ctx.ex.seq[i]'f.within).1.premises := f.same ▸ List.mem_map_of_mem hp
  rcases Execution.earlier_conclusion ctx.valid.2.1 _ f.within prem with empty | ⟨k,lt,made⟩
  · rw [ctx.valid.1] at empty
    exact (Multiset.not_toSet_empty _ empty).elim
  · exact earlier (Nat.lt_trans lt f.within) (by omega) _ made _ lt

def history (ctx : Context) (i : Nat) (f : GFact FV PV E) : Prop :=
  match f.name,f.args.map view with
  | "Fr",[x] => ∃ n, x = .nonce n
  | "Gen",[seed,top] => Seed ctx.ex seed ∧ root top = seed
  | "Sender",[k] => Sender ctx.ex i k
  | "NextKey",[k,ref] => k = .link ref
  | "Sender0",[s,k] => ∃ e : Epoch ctx.ex, e.index < i ∧ s = e.owner ∧ k = e.top
  | "Receiver",[s,k] => Top ctx.ex s k
  | "CheckAuth",[c,s,k,m] => Receipt ctx.ex i s k c m
  | "CheckAuthLoop",[_,k,args] => Loop ctx.ex i k args
  | "Ltk",[s,k] => Signing ctx.ex s k
  | "Pk",[s,pk] => ∃ k, pk = .pubKey k ∧ Signing ctx.ex s k
  | "In",[m] | "Out",[m] | "K",[m] => Trust ctx.ex m
  | _,_ => True

theorem signatureTrust {ex m k} (h : Trust ex k) : Trust ex (.signed m k) :=
  fun _ _ _ orig _ => (trustKey h orig).elim

theorem publicTrust {ex i r σ} (f : Fired ex i r σ) (x : String) : Trust ex (P σ x) := by
  obtain ⟨n,h⟩ := f.sorted ⟨x,.pub⟩
  unfold P pub
  rw [h]
  exact True.intro

theorem verifyTrust (ex : Exe) (s m k : V) : Trust ex (check s m k) := by
  classical
  unfold check
  split <;> exact True.intro

theorem trustProjections {ex m} (h : Trust ex m) : Trust ex (observe "fst" [m]) ∧ Trust ex (observe "snd" [m]) := by
  cases m <;> first | exact h | exact ⟨True.intro,True.intro⟩


theorem historyStep (ctx : Context) {i j r σ} (f : Fired ctx.ex i r σ)
    (hr : r ∈ R ++ [freshRule]) (pre : ∀ p ∈ r.premises, history ctx i (p.inst E σ))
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
  · -- Gen_Start
    refine ⟨⟨i,σ,f,rfl⟩,?_⟩
    obtain ⟨n,h⟩ := f.sorted ⟨"seed",.fresh⟩
    change root (F σ "seed") = F σ "seed"
    unfold F fresh
    rw [h]
    rfl
  · -- Gen_Step
    exact ⟨(pre _ (.head _)).1,(pre _ (.head _)).2⟩
  · -- Gen_Step
    rfl
  · -- Gen_Stop
    let e : Epoch ctx.ex := ⟨i,σ,f,(pre _ (.head _)).1,(pre _ (.head _)).2⟩
    exact startSender e ij
  · -- Gen_Stop
    let e : Epoch ctx.ex := ⟨i,σ,f,(pre _ (.head _)).1,(pre _ (.head _)).2⟩
    exact ⟨e,ij,rfl,rfl⟩
  · -- Sender0
    obtain ⟨e,_,owner,top⟩ := (pre _ (.head _))
    change X σ "kZero" = e.top at top
    have topTrust : Trust ctx.ex e.top := chainTrusted ctx.valid e.allocated e.rooted
    rw [← top] at topTrust
    refine ⟨⟨(pre _ (.tail _ (.tail _ (.head _)))),topTrust⟩,?_⟩
    intro s n k sign body
    cases body
    exact ⟨e,(signingOwner ctx.valid sign (pre _ (.tail _ (.head _)))).trans owner,top⟩
  · -- Receiver0a
    exact ⟨publicTrust f "S",freshTrusted ctx.valid f "nR" (.head _) (by change some "Receiver0b" ≠ some "Ltk"; decide +kernel)⟩
  · -- Receiver0b
    exact verifiedTop f (pre _ (.tail _ (.tail _ (.head _)))) (pre _ (.tail _ (.head _)))
  · -- Sender
    apply advance (pre _ (.head _)) (pre _ (.tail _ (.head _))) _ ij
    change event ctx.ex "Expired" [X σ "kNp"] _
    simp only [event,List.map_cons,List.map_nil,messageClass]
    exact (f.firingAt ctx.valid).action R[7].actions[0] (.head _)
  · -- Sender
    obtain ⟨e,_,r,_,_⟩ := (pre _ (.head _))
    exact chainTrusted ctx.valid e.allocated (r.trans e.rooted)
  · -- Sender
    exact ⟨freshAtomTrusted ctx.valid f (msg σ "mN") (.tail _ (.tail _ (.head _))) (pre _ (.tail _ (.tail _ (.head _)))) (by change some "Sender" ≠ some "Ltk"; decide +kernel),True.intro⟩
  · -- Receiver
    exact ⟨(pre _ (.head _)),i,σ,f,ij,rfl,rfl⟩
  · -- CheckAuth0
    exact ⟨_,_,_,_,_,rfl,((pre _ (.head _))).later (by omega),rfl,Nat.le_refl _⟩
  · -- CheckAuth
    exact loopStep (pre _ (.head _)) (by omega)
  · -- Out
    exact (pre _ (.head _))
  · -- In
    exact (pre _ (.head _))
  · -- FreshK
    exact freshTrusted ctx.valid f "x" (.head _) (by change some "K" ≠ some "Ltk"; decide +kernel)
  · -- PubK
    exact publicTrust f "x"
  · -- App_pair
    exact ⟨(pre _ (.head _)),(pre _ (.tail _ (.head _)))⟩
  · -- App_fst
    exact (trustProjections (m := X σ "x1") (pre _ (.head _))).1
  · -- App_snd
    exact (trustProjections (m := X σ "x1") (pre _ (.head _))).2
  · -- App_sign
    exact signatureTrust (pre _ (.tail _ (.head _)))
  · -- App_verify
    exact verifyTrust ctx.ex _ _ _
  · -- Fresh
    exact freshIsAtom f "x"

theorem historyPremise (ctx : Context) {i r σ} (f : Fired ctx.ex i r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises) :
    history ctx i (p.inst E σ) :=
  prefixPremise ctx i (history ctx) (fun fire _ => historyStep ctx fire) f (Nat.le_refl _) p hp

end TESLA_Scheme2.Auth
