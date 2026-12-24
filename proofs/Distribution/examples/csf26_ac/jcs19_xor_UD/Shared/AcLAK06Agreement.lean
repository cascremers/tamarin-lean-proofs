import Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06.Theory
import Distribution.examples.csf26_ac.jcs19_xor_UD.Shared.AcLAK06Commands
import TamarinDyLean.ProtocolProofs.ACProofSetup
import TamarinDyLean.ProtocolProofs.ACXorNormal
import TamarinDyLean.ProtocolProofs.TraceInvP

open DY Tamarin
open Tamarin.Notation

namespace LAK06.NamedAgreement
#tamarin_proof_traces
#tamarin_disjointness
run_cmd AcLAK06Commands.reuse .algebra "abbrev sum " "end LAK06"
run_cmd AcLAK06Commands.reuse .invariant "abbrev thread " "theorem hashNode"

theorem hashNode (x : Bytes) : h(x) = node "h" [x] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem sumNode (a b : Bytes) : xorr(a,b) = sum a b :=
  app_xorU sig_multiset sig_dh sig_xor sig_ac (by decide) _

run_cmd AcLAK06Commands.reuse .invariant "theorem pubLabel" "theorem sumInv" [("\"zero\"", "\"zeroo\""),("isNormal_xgood bytes_disjoint sig_multiset sig_dh sig_xor",
    "isNormal_xgoodU bytes_disjoint sig_multiset sig_dh sig_xor sig_ac (by decide)")]

theorem sumInv {a b : Bytes} {tr : ProofTrace} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (sum a b).Invariant tr := by
  change (mkXorU [a,b]).Invariant tr
  rw [←mkAC_xorr]
  apply mkAC_Invariant (by decide) rfl rfl (by intro e h; cases h; exact ⟨by decide,rfl,rfl⟩)
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl | rfl) <;> assumption

private theorem componentInv {tr : ProofTrace} {b : Bytes} (h : b.Invariant tr) :
    ∀ a ∈ xorArgsU b, a.Invariant tr := by
  rw [←acArgs_xorr]
  exact acArgs_Invariant h

private theorem componentPub {tr : ProofTrace} {b : Bytes} (h : b.Publishable tr) :
    ∀ a ∈ xorArgsU b, a.Publishable tr := by
  rw [←acArgs_xorr]
  exact acArgs_publishable (s := xorrSym) (by decide) rfl rfl h

private theorem publicBit {tr : ProofTrace} {a b : Bytes} (h : b.Publishable tr)
    (one : bit a b = 1) : a.Publishable tr := componentPub h a (member one)

private theorem tripleEq {a b c d e f : Bytes} (eq : ⟪a,b,c⟫ = ⟪d,e,f⟫) :
    a = d ∧ b = e ∧ c = f := by
  rw [tuple_noAC sig_knownAC,tuple_noAC sig_knownAC] at eq
  simpa using tuple_inj sig_knownAC.base rfl (by simp) eq

run_cmd AcLAK06Commands.reuse .invariant "private theorem rolesDistinct" "theorem tag_ok"

abbrev tagHash (k r v : Bytes) := h(xorr(xorr(k,v),r))
abbrev readerHash (k r v : Bytes) := h(xorr(xorr(k,r),v))
abbrev lastHash (k r d : Bytes) := h(xorr(xorr(k,r),d))

private theorem reverse3 {k r v : Bytes} (kg : XGoodU k) (rg : XGoodU r) (vg : XGoodU v) :
    sum (sum k v) r = sum (sum r v) k := by
  apply (xorGood (xorGood kg vg) rg).eq_of_parity (xorGood (xorGood rg vg) kg)
  intro x
  change bit x _ = bit x _
  rw [xorBit (xorGood kg vg) rg, xorBit (xorGood rg vg) kg, xorBit kg vg, xorBit rg vg]
  omega

theorem tagMessage {k r v : Bytes} (kg : XGoodU k) (rg : XGoodU r) (vg : XGoodU v) :
    tagHash k r v = digest k r v := by
  simp only [tagHash,hashNode,sumNode,reverse3 kg rg vg,digest]

theorem readerMessage {k r v : Bytes} (kg : XGoodU k) (rg : XGoodU r) (vg : XGoodU v) :
    readerHash k r v = digest k r v := by
  simp only [readerHash,hashNode,sumNode,digest]
  rw [show sum (sum k r) v = sum (sum r v) k from xor3_permU kg rg vg]

theorem lastMessage {k r v : Bytes} (kg : XGoodU k) (rg : XGoodU r) (vg : XGoodU v) :
    lastHash k r (digest k r v) = node "h" [replyBody k r v] := by
  let dg := digestGood kg rg vg
  simp only [lastHash,hashNode,sumNode,replyBody]
  rw [show sum (sum k r) (digest k r v) = sum (sum (digest k r v) k) r from
    (xor3_permU kg rg dg).trans (xor3_permU rg dg kg)]

theorem tag_ok : RuleInvP tag1 (fun _ _ => (fun _ => Label.pub,fun _ => Usage.nothing)) := ⟨by
  intro σ hs fr tr normal hinv hfr pos len pre stored
  have len2 : hs.length = 2 := len
  match hs,len2 with
  | [u,v],_ =>
    have keyHit := stored (_,u) (.head _)
    have inHit := stored (_,v) (.tail _ (.head _))
    have oldK : Secret σ.k (tr.prefix u) := stored_inv hinv keyHit
    have oldR : σ.r0.Publishable (tr.prefix v) := stored_inv hinv inHit
    have key : Secret σ.k tr := secretLater (Trace.prefix_le _ _) oldK
    have input := Bytes.Publishable.mono_fast _ _ _ (Trace.prefix_le tr v) oldR
    let n := tr.length - 1
    have fresh : tag1.r1 fr = freshAt n := (pos 0 (by decide)).2
    have session : Session σ.k σ.r0 n :=
      ⟨key.2.2,good (by first | exact normal.1 | exact normal.2 | exact normal),before (position keyHit) oldK.1,
        before (position inHit) oldR.1⟩
    refine ⟨?_,fun tr' le _ _ => ⟨?_,?_⟩⟩
    · rw [eventInv_mkInstance]
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      intro k r v eq
      exact (rolesDistinct eq).elim
    · intro c hc
      obtain rfl := List.mem_singleton.mp hc
      exact ⟨secretLater le key,Bytes.Publishable.mono_fast _ _ _ le input,n,fresh,session⟩
    · intro o ho
      obtain rfl := List.mem_singleton.mp ho
      have kr := secretLater le key
      have inp := Bytes.Publishable.mono_fast _ _ _ le input
      have random := lift3 le (hfr 0 (by decide))
      apply tuple_pub (by simp)
      simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
      refine ⟨pubLabel random.1 random.2.1,?_⟩
      change (tagHash σ.k σ.r0 (tag1.r1 fr)).Publishable tr'
      rw [tagMessage (v := tag1.r1 fr) (freshGood session.key) session.challenge (freshGood (pos 0 (by decide)).1)]
      apply hash_publishable (sumInv (sumInv inp.1 random.1) kr.1) trivial
      exact .inl ⟨σ.k,σ.r0,n,session,by rw [←fresh]; rfl⟩⟩
theorem acceptreader_ok : RuleInvF acceptreader (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr normal _ _ _ _ pre
  have state : Secret σ.k tr ∧ σ.r0.Publishable tr ∧ Born σ.r0 :=
    pre (.linear (.user (.ReaderState1 σ.k σ.r0))) (by simp [acceptreader])
  have msg : (⟪σ.r1,readerHash σ.k σ.r0 σ.r1⟫).Publishable tr :=
    pre (.linear (.In _)) (by simp [acceptreader])
  refine ⟨?_,fun tr' le _ log => ⟨by simp [acceptreader],?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [acceptreader,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · intro t eq
      exact (rolesDistinct eq).elim
    · intro k r v eq
      have args := tripleEq (tripleEq eq).2.2
      exact args.2.1 ▸ state.2.1
  · intro o ho
    obtain rfl := List.mem_singleton.mp ho
    have hashPub := tuple_args_publishableAC sig_knownAC rfl msg (by simp)
      (readerHash σ.k σ.r0 σ.r1) (by simp)
    have vg : XGoodU σ.r1 := good (by first | exact normal.1 | exact normal.2.1 | exact normal.2.2 | exact normal)
    have kg := freshGood state.1.2.2
    have rg := freshGood state.2.2
    rw [readerMessage kg rg vg] at hashPub
    have di : (digest σ.k σ.r0 σ.r1).Invariant tr' := Bytes.Invariant.mono_fast _ _ _ le hashPub.1
    have key := secretLater le state.1
    have challenge := Bytes.Publishable.mono_fast _ _ _ le state.2.1
    change (lastHash σ.k σ.r0 (readerHash σ.k σ.r0 σ.r1)).Publishable tr'
    rw [readerMessage kg rg vg,lastMessage kg rg vg]
    apply hash_publishable (sumInv (sumInv di key.1) challenge.1) trivial
    exact .inr ⟨σ.k,σ.r0,σ.r1,key.2.2,state.2.2,vg,rfl,_,actionAt_of_loggedAt log (by simp [acceptreader,readerRun,accepted,thread,tuple])⟩⟩

run_cmd AcLAK06Commands.reuse .invariant "private theorem authenticated" "theorem accepttag_ok"

theorem accepttag_ok : RuleInvF accepttag (fun _ _ => (fun _ => Label.pub,Usage.nothing)) := ⟨by
  intro σ hs fr tr _ inv _ _ _ pre
  have state : Secret σ.k tr ∧ σ.r0.Publishable tr ∧ ∃ n, σ.r1 = freshAt n ∧ Session σ.k σ.r0 n :=
    pre (.linear (.user (.TagState1 σ.k σ.r1 σ.r0))) (by simp [accepttag])
  have msg : (lastHash σ.k σ.r0 (tagHash σ.k σ.r0 σ.r1)).Publishable tr :=
    pre (.linear (.In _)) (by simp [accepttag])
  obtain ⟨key,pub,n,nonce,session⟩ := state
  have kg := freshGood session.key
  have vg := freshGood (nonceFresh n)
  rw [nonce,tagMessage kg session.challenge vg,lastMessage kg session.challenge vg] at msg
  obtain ⟨j,run⟩ := authenticated inv key pub session msg
  refine ⟨?_,fun _ _ _ _ => ⟨by simp [accepttag],by simp [accepttag]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [accepttag,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · intro t eq
    have same := (tripleEq eq).2.2
    rw [←same,nonce]
    exact ⟨j,run⟩
  · trivial⟩

run_cmd AcLAK06Commands.reuse .invariant "theorem rules_ok" "end LAK06"

end LAK06.NamedAgreement
