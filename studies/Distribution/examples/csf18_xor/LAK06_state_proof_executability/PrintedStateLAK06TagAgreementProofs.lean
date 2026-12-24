import Distribution.examples.csf18_xor.LAK06_state_proof_executability.Theory
import Distribution.Shared.StateLAK06Commands
import Distribution.Shared.PrintedStateLAK06Commands
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.XorNormal
import TamarinDyLean.ProtocolProofs.TraceInvP

open DY Tamarin
open Tamarin.Notation

namespace LAK06_state_proof_executability.TagAgreement

run_cmd StateLAK06Copies.algebra
run_cmd PrintedStateLAK06Commands.reuse "run_cmd StateLAK06Commands.reuse .invariant" "theorem tag_ok"

/-- Reordering an XOR triple preserves the parity of every atom. -/
private theorem swapLast {a b c : Bytes} (ga : XGood a) (gb : XGood b) (gc : XGood c) :
    sum (sum a b) c = sum (sum a c) b := by
  apply (xorGood (xorGood ga gb) gc).eq_of_parity (xorGood (xorGood ga gc) gb)
  intro x
  change bit x _ = bit x _
  rw [xorBit (xorGood ga gb) gc,xorBit (xorGood ga gc) gb,xorBit ga gb,xorBit ga gc]
  omega

private theorem reverseTriple {a b c : Bytes} (ga : XGood a) (gb : XGood b) (gc : XGood c) :
    sum (sum a b) c = sum (sum c b) a :=
  (swapLast ga gb gc).trans (xor3_perm ga gc gb)

abbrev tagHash (k r v : Bytes) := h(xor(xor(v,k),r))
abbrev readerHash (k r v : Bytes) := h(xor(xor(r,k),v))
abbrev readerReply (k r v : Bytes) := h(xor(xor(r,k),readerHash k r v))
abbrev tagInput (k r m : Bytes) := h(xor(xor(k,m),r))

private theorem tagMessage {k r v : Bytes} (kg : XGood k) (rg : XGood r) (vg : XGood v) :
    tagHash k r v = digest k r v := by
  simp only [tagHash,digest,hashNode,xorNode]
  rw [show sum (sum v k) r = sum (sum r v) k from (xor3_perm rg vg kg).symm]

private theorem readerMessage {k r v : Bytes} (kg : XGood k) (rg : XGood r) (vg : XGood v) :
    readerHash k r v = digest k r v := by
  simp only [readerHash,digest,hashNode,xorNode,swapLast rg kg vg]

private theorem replyMessage {k r v : Bytes} (kg : XGood k) (rg : XGood r) (vg : XGood v) :
    readerReply k r v = node "h" [replyBody k r v] := by
  simp only [readerReply,readerMessage kg rg vg,hashNode,xorNode,replyBody,
    reverseTriple rg kg (digestGood kg rg vg)]

private theorem tagReceived {k r v : Bytes} (kg : XGood k) (rg : XGood r) (vg : XGood v) :
    tagInput k r (digest k r v) = node "h" [replyBody k r v] := by
  let dg := digestGood kg rg vg
  simp only [tagInput,hashNode,xorNode,replyBody]
  rw [show sum (sum k (digest k r v)) r = sum (sum (digest k r v) k) r from
    (xor3_perm kg dg rg).trans (swapLast dg rg kg)]

theorem tag_ok : RuleInvP tag1 (fun _ _ => (fun _ => Label.pub,fun _ => Usage.nothing)) := ⟨by
  intro σ hs fr tr normal hinv hfr pos len pre stored
  have len3 : hs.length = 3 := len
  match hs,len3 with
  | [_,u,v],_ =>
    have keyHit := stored (_,u) (.tail _ (.head _))
    have inHit := stored (_,v) (.tail _ (.tail _ (.head _)))
    have oldK : Chain σ.k (tr.prefix u) := stored_inv hinv keyHit
    have oldR : σ.r0.Publishable (tr.prefix v) := stored_inv hinv inHit
    have key := chainLater (Trace.prefix_le tr u) oldK
    have input := Bytes.Publishable.mono_fast _ _ _ (Trace.prefix_le tr v) oldR
    let n := tr.length - 1
    have fresh : tag1.r1 fr = freshAt n := (pos 0 (by decide)).2
    have rg : XGood σ.r0 := good (by first | exact normal.1 | exact normal.2.1 | exact normal.2.2)
    have session : Session σ.k σ.r0 n := ⟨key.2.1,key.2.2,rg,before (position keyHit) oldK.1.1,
      before (position inHit) oldR.1⟩
    refine ⟨?_,fun tr' le _ _ => ?_⟩
    · rw [eventInv_mkInstance]
      intro a ha
      simp only [tag1,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl
      · intro k r v eq
        exact (rolesDistinct eq).elim
      all_goals trivial
    · have kr := chainLater le key
      have inp := Bytes.Publishable.mono_fast _ _ _ le input
      have random := lift3 le (hfr 0 (by decide))
      have hidden : σ.k ∉ xorArgs σ.r0 := fun mem => noSecret kr.1 (xorArgs_publishable inp _ mem)
      have dh : (digest σ.k σ.r0 (tag1.r1 fr)).Publishable tr' := by
        apply releaseHash (b := sum (sum σ.r0 (tag1.r1 fr)) σ.k) (sumInv (sumInv inp.1 random.1) kr.1.1)
        · rw [fresh]; exact tagBodySum session hidden
        · exact .inl ⟨σ.k,σ.r0,n,session,by rw [←fresh]⟩
      have eq := tagMessage (v := tag1.r1 fr) key.2.2 rg (freshGood (pos 0 (by decide)).1)
      have wire : (tagHash σ.k σ.r0 (tag1.r1 fr)).Publishable tr' := eq.symm ▸ dh
      constructor
      · intro c hc
        simp only [tag1,List.mem_cons,List.not_mem_nil,or_false] at hc
        rcases hc with rfl | rfl
        · exact ⟨kr,inp,wire,n,fresh,eq,session⟩
        · exact kr
      · intro o ho
        obtain rfl := List.mem_singleton.mp ho
        apply tuple_pub (by simp)
        simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
        exact ⟨pubLabel random.1 random.2.1,wire⟩⟩


run_cmd PrintedStateLAK06Commands.reuse "private theorem loggedReader" "theorem acceptreaderNew_ok"
theorem acceptreaderNew_ok : RuleInvF acceptreaderNew (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr normal _ _ _ _ pre
  have reader : σ.r0.Publishable tr ∧ Born σ.r0 := pre _ (.head _)
  have input : (⟪σ.r1,readerHash σ.k σ.r0 σ.r1⟫).Publishable tr := pre _ (.tail _ (.head _))
  have keys : Chain σ.k0 tr ∧ Chain σ.k tr := pre _ (.tail _ (.tail _ (.head _)))
  have hp := tuple_args_publishable sig_known rfl input (by simp) (readerHash σ.k σ.r0 σ.r1) (by simp)
  have gv : XGood σ.r1 := good (by first | exact normal.1 | exact normal.2.1 | exact normal.2.2.1 | exact normal.2.2.2.1 | exact normal.2.2.2.2)
  have kg := keys.2.2.2
  have rg := freshGood reader.2
  have hashPub := (readerMessage kg rg gv) ▸ hp
  refine ⟨?_,fun tr' le _ log => ⟨?_,?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [acceptreaderNew,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro t eq
      exact (rolesDistinct eq).elim
    · exact loggedReader keys.2
    all_goals trivial
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    have updated := chainLater le keys.2
    change Chain σ.k tr' ∧ Chain (h(σ.k)) tr'
    rw [hashNode]
    exact ⟨updated,next updated.1 (hashAtom updated.2.1) updated.2.2⟩
  · intro o ho
    obtain rfl := List.mem_singleton.mp ho
    have sent := readerOutput (chainLater le keys.2) (Bytes.Publishable.mono_fast _ _ _ le reader.1)
      reader.2 gv (Bytes.Publishable.mono_fast _ _ _ le hashPub)
      ⟨_,actionAt_of_loggedAt log (by simp [acceptreaderNew,readerRun,accepted,thread,tuple])⟩
    change (readerReply σ.k σ.r0 σ.r1).Publishable tr'
    exact (replyMessage kg rg gv).symm ▸ sent⟩

theorem acceptreaderOld_ok : RuleInvF acceptreaderOld (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr normal _ _ _ _ pre
  have reader : σ.r0.Publishable tr ∧ Born σ.r0 := pre _ (.head _)
  have input : (⟪σ.r1,readerHash σ.k0 σ.r0 σ.r1⟫).Publishable tr := pre _ (.tail _ (.head _))
  have keys : Chain σ.k0 tr ∧ Chain σ.k tr := pre _ (.tail _ (.tail _ (.head _)))
  have hp := tuple_args_publishable sig_known rfl input (by simp) (readerHash σ.k0 σ.r0 σ.r1) (by simp)
  have gv : XGood σ.r1 := good (by first | exact normal.1 | exact normal.2.1 | exact normal.2.2.1 | exact normal.2.2.2.1 | exact normal.2.2.2.2)
  have kg := keys.1.2.2
  have rg := freshGood reader.2
  have hashPub := (readerMessage kg rg gv) ▸ hp
  refine ⟨?_,fun tr' le _ log => ⟨?_,?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [acceptreaderOld,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · intro t eq
      exact (rolesDistinct eq).elim
    · exact loggedReader keys.1
    all_goals trivial
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    exact ⟨chainLater le keys.1,chainLater le keys.2⟩
  · intro o ho
    obtain rfl := List.mem_singleton.mp ho
    have sent := readerOutput (chainLater le keys.1) (Bytes.Publishable.mono_fast _ _ _ le reader.1)
      reader.2 gv (Bytes.Publishable.mono_fast _ _ _ le hashPub)
      ⟨_,actionAt_of_loggedAt log (by simp [acceptreaderOld,readerRun,accepted,thread,tuple])⟩
    change (readerReply σ.k0 σ.r0 σ.r1).Publishable tr'
    exact (replyMessage kg rg gv).symm ▸ sent⟩

run_cmd PrintedStateLAK06Commands.reuse "private theorem authenticated" "theorem accepttag_ok"
theorem accepttag_ok : RuleInvF accepttag (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr _ inv _ _ _ pre
  have state := pre _ (.head _)
  obtain ⟨key,challenge,hashPub,n,nonce,eq,session⟩ := state
  have msg : (tagInput σ.k σ.r0 σ.m).Publishable tr := pre _ (.tail _ (.head _))
  change σ.m = digest σ.k σ.r0 σ.r1 at eq
  change σ.r1 = freshAt n at nonce
  change σ.m.Publishable tr at hashPub
  rw [eq,nonce] at hashPub
  rw [eq,nonce,tagReceived session.keyGood session.challenge (freshGood (nonceFresh n))] at msg
  obtain ⟨j,run⟩ := authenticated inv key challenge session hashPub msg
  refine ⟨?_,fun tr' le _ _ => ⟨?_,by simp [accepttag]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [accepttag,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · intro t e
      have same := (tripleEq e).2.2
      rw [←same,nonce]
      exact ⟨j,run⟩
    all_goals trivial
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    change Chain (h(σ.k)) tr'
    have current := chainLater le key
    rw [hashNode]
    exact next current.1 (hashAtom current.2.1) current.2.2⟩

run_cmd PrintedStateLAK06Commands.reuse "theorem rules_ok" "end LAK06_state.TagAgreement"

theorem noninjectiveagreementTAG_proof : noninjectiveagreementTAG := by
  intro tr hr _ _ t i committed
  obtain ⟨trP,rfl,inv⟩ := reachable_invariantP rules rules_ok tr hr
  obtain ⟨_,_,_,witness⟩ := act_inv inv committed
  obtain ⟨j,run⟩ := witness t rfl
  rw [Trace.erase_prefix] at run
  exact ⟨j,(actionAt_prefix run).2⟩

end LAK06_state_proof_executability.TagAgreement
