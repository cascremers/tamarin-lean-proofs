import External._5g_eap_tls.pk_ausf_source.SubscriberContext

namespace «5G_EAP_TLS».Subscriber
open Tamarin.Semantics SealedMessages «5G_EAP_TLS».Channel

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- These four secure-channel packet types can be forwarded onto the public
network or used to build a certificate that appears there. -/
def Packet (v : View) : Prop :=
  match v with
  | .pair (.literal s) _ => if s ∈ ["authReq_cert".toUTF8, "authReq_confirm".toUTF8, "certReq".toUTF8, "certResp".toUTF8] then v.Public else True
  | _ => True

/-- Only fields needed for network knowledge, UDM encryption, or subscriber
reveal are tracked. An opaque secure-channel payload can still carry a SUPI. -/
noncomputable def safe {ex : Exe} (C : Context ex) (f : GFact FV PV E) : Prop :=
  match f.name, f.args with
  | "AUSF", [_, _, x2, _, _, _] => (C.view x2).Public
  | "In_S", [_, _, _, x3] => Packet (C.view x3)
  | "Init_AUSF", [_, _, x2, _, _] => (C.view x2).Public
  | "Init_SEAF", [_, x1] => (C.view x1).Public
  | "K", [x0] => (C.view x0).Public
  | "Ltk_UDM", [_, x1] => C.view x1 = .key
  | "Ltk_UE", [_, x1, x2, _, _] => (C.view x2).Public ∧ ((C.view x1).Public ∨ x1 = cls C.target)
  | "Out", [x0] => (C.view x0).Public
  | "Out_S", [_, _, _, x3] => Packet (C.view x3)
  | "SEAF", [_, x1, _] => (C.view x1).Public
  | "Sec", [_, _, _, x3] => Packet (C.view x3)
  | "St_1_AUSF", [_, _, _, _, x4, _, _, _] => (C.view x4).Public
  | "St_1_SEAF", [_, _, x2, _, _, _] => (C.view x2).Public
  | "St_1_UE", [_, _, _, _, x4, _, _, _, _] => (C.view x4).Public
  | "St_2_AUSF", [_, _, _, _, x4, _, _, _, _] => (C.view x4).Public
  | "St_2_SEAF", [_, _, x2, _, _, _] => (C.view x2).Public
  | "St_2_UE", [_, _, _, _, x4, _, _, _, _, _] => (C.view x4).Public
  | "St_3_SEAF", [_, _, x2, _, _, _, _] => (C.view x2).Public
  | "St_4_SEAF", [_, _, x2, _, _, _, _, _] => (C.view x2).Public
  | "St_5_SEAF", [_, _, x2, _, _, _, _, _, _] => (C.view x2).Public
  | "St_6_SEAF", [_, _, x2, _, _, _, _, _, _, _] => (C.view x2).Public
  | "St_7_SEAF", [_, _, x2, _, _, _, _, _, _, _] => (C.view x2).Public
  | "UE", [_, _, _, _, x4, x5, x6] => (C.view x4).Public ∧ (C.view x5).Public ∧ C.view x6 = .lock
  | _, _ => True

variable {ex : Exe} (C : Context ex)

private theorem step0 {i σ} (fire : Execution.Fired T ex i rules[0] σ)
    (pre : ∀ p ∈ rules[0].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[0].conclusions ++ rules[0].actions) : safe C (p.inst E σ) := by
  have h0 := pre rules[0].premises[0] (List.getElem_mem ..)
  change Packet (C.term (σ ⟨"m",.msg⟩)) at h0
  have p0packet3 : Packet (C.term (σ ⟨"m",.msg⟩)) := h0
  change p ∈ [rules[0].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact p0packet3

private theorem step1 {i σ} (fire : Execution.Fired T ex i rules[1] σ)
    (pre : ∀ p ∈ rules[1].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[1].conclusions ++ rules[1].actions) : safe C (p.inst E σ) := by
  have h0 := pre rules[1].premises[0] (List.getElem_mem ..)
  change Packet (C.term (σ ⟨"m",.msg⟩)) at h0
  have p0packet3 : Packet (C.term (σ ⟨"m",.msg⟩)) := h0
  change p ∈ [rules[1].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact p0packet3

private theorem step2 {i σ} (fire : Execution.Fired T ex i rules[2] σ)
    (pre : ∀ p ∈ rules[2].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[2].conclusions ++ rules[2].actions) : safe C (p.inst E σ) := by
  have h0 := pre rules[2].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"ltk",.msg⟩)).Public ∧ ((C.term (σ ⟨"supi",.msg⟩)).Public ∨ cls (σ ⟨"supi",.msg⟩) = cls C.target) at h0
  have p0public2 : (C.term (σ ⟨"ltk",.msg⟩)).Public := h0.1
  have p0registered1 : ((C.term (σ ⟨"supi",.msg⟩)).Public ∨ cls (σ ⟨"supi",.msg⟩) = cls C.target) := h0.2
  change p ∈ [rules[2].conclusions[0], rules[2].actions[0], rules[2].actions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨(C.revealedField fire p0registered1), p0public2⟩
  · exact True.intro
  · exact True.intro

private theorem step3 {i σ} (fire : Execution.Fired T ex i rules[3] σ)
    (pre : ∀ p ∈ rules[3].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[3].conclusions ++ rules[3].actions) : safe C (p.inst E σ) := by
  change p ∈ [rules[3].conclusions[0], rules[3].conclusions[1], rules[3].conclusions[2], rules[3].actions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact True.intro
  · exact True.intro
  · exact ⟨(C.publicVar fire ⟨"idCA",.pub⟩ rfl), (public_pk _)⟩
  · exact True.intro

private theorem step4 {i σ} (fire : Execution.Fired T ex i rules[4] σ)
    (pre : ∀ p ∈ rules[4].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[4].conclusions ++ rules[4].actions) : safe C (p.inst E σ) := by
  change p ∈ [rules[4].conclusions[0], rules[4].conclusions[1], rules[4].conclusions[2], rules[4].actions[0], rules[4].actions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(C.handsetKey fire), C.registeredField fire⟩
  · exact ⟨(C.publicVar fire ⟨"idUE",.pub⟩ rfl), (public_pk _)⟩
  · exact ⟨True.intro, ⟨(C.publicVar fire ⟨"idUE",.pub⟩ rfl), (public_pk _)⟩⟩
  · exact True.intro
  · exact True.intro

private theorem step5 {i σ} (fire : Execution.Fired T ex i rules[5] σ)
    (pre : ∀ p ∈ rules[5].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[5].conclusions ++ rules[5].actions) : safe C (p.inst E σ) := by
  change p ∈ [rules[5].conclusions[0], rules[5].conclusions[1], rules[5].conclusions[2], rules[5].actions[0], rules[5].actions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact True.intro
  · exact ⟨(C.publicVar fire ⟨"idAUSF",.pub⟩ rfl), (public_pk _)⟩
  · exact ⟨True.intro, ⟨(C.publicVar fire ⟨"idAUSF",.pub⟩ rfl), (public_pk _)⟩⟩
  · exact True.intro
  · exact True.intro

private theorem step6 {i σ} (fire : Execution.Fired T ex i rules[6] σ)
    (pre : ∀ p ∈ rules[6].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[6].conclusions ++ rules[6].actions) : safe C (p.inst E σ) := by
  have h0 := pre rules[6].premises[0] (List.getElem_mem ..)
  change Packet (C.term (.app "pair" [(lit "certReq"), (.app "pair" [(σ ⟨"A",.pub⟩), (σ ⟨"pk_A",.msg⟩)])])) at h0
  have p0packet3Open : (C.term (.app "pair" [(lit "certReq"), (.app "pair" [(σ ⟨"A",.pub⟩), (σ ⟨"pk_A",.msg⟩)])])).Public := h0
  change p ∈ [rules[6].conclusions[0], rules[6].actions[0], rules[6].actions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨True.intro, ⟨(C.publicVar fire ⟨"A",.pub⟩ rfl), ⟨p0packet3Open.2.2, ⟨(C.publicVar fire ⟨"idCA",.pub⟩ rfl), True.intro⟩⟩⟩⟩
  · exact True.intro
  · exact True.intro

private theorem step7 {i σ} (fire : Execution.Fired T ex i rules[7] σ)
    (pre : ∀ p ∈ rules[7].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[7].conclusions ++ rules[7].actions) : safe C (p.inst E σ) := by
  change p ∈ [rules[7].conclusions[0], rules[7].conclusions[1], rules[7].actions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨True.intro, ⟨True.intro, (C.publicVar fire ⟨"idSN",.pub⟩ rfl)⟩⟩
  · exact ⟨True.intro, ⟨True.intro, (C.publicVar fire ⟨"idSN",.pub⟩ rfl)⟩⟩
  · exact True.intro

private theorem step8 {i σ} (fire : Execution.Fired T ex i rules[8] σ)
    (pre : ∀ p ∈ rules[8].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[8].conclusions ++ rules[8].actions) : safe C (p.inst E σ) := by
  change p ∈ [rules[8].conclusions[0], rules[8].conclusions[1], rules[8].actions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact C.udmKey fire
  · exact ⟨(C.publicVar fire ⟨"idUDM",.pub⟩ rfl), (public_pk _)⟩
  · exact True.intro

private theorem step9 {i σ} (fire : Execution.Fired T ex i rules[9] σ)
    (pre : ∀ p ∈ rules[9].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[9].conclusions ++ rules[9].actions) : safe C (p.inst E σ) := by
  have h2 := pre rules[9].premises[2] (List.getElem_mem ..)
  change Packet (C.term (.app "pair" [(lit "certResp"), (.app "pair" [(σ ⟨"idAUSF",.pub⟩), (.app "pair" [(.app "pk" [(σ ⟨"sk_AUSF",.fresh⟩)]), (.app "pair" [(σ ⟨"idCA",.pub⟩), (σ ⟨"sign_AUSF",.msg⟩)])])])])) at h2
  have p2packet3Open : (C.term (.app "pair" [(lit "certResp"), (.app "pair" [(σ ⟨"idAUSF",.pub⟩), (.app "pair" [(.app "pk" [(σ ⟨"sk_AUSF",.fresh⟩)]), (.app "pair" [(σ ⟨"idCA",.pub⟩), (σ ⟨"sign_AUSF",.msg⟩)])])])])).Public := h2
  change p ∈ [rules[9].conclusions[0], rules[9].actions[0], rules[9].actions[1], rules[9].actions[2], rules[9].actions[3]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact p2packet3Open.2
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro

private theorem step10 {i σ} (fire : Execution.Fired T ex i rules[10] σ)
    (pre : ∀ p ∈ rules[10].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[10].conclusions ++ rules[10].actions) : safe C (p.inst E σ) := by
  have h0 := pre rules[10].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"cert_AUSF",.msg⟩)).Public at h0
  have h1 := pre rules[10].premises[1] (List.getElem_mem ..)
  change (C.term (σ ⟨"SNName",.msg⟩)).Public at h1
  have p0public2 : (C.term (σ ⟨"cert_AUSF",.msg⟩)).Public := h0
  have p1public1 : (C.term (σ ⟨"SNName",.msg⟩)).Public := h1
  change p ∈ [rules[10].conclusions[0], rules[10].conclusions[1], rules[10].conclusions[2], rules[10].actions[0], rules[10].actions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact p0public2
  · exact p1public1
  · exact True.intro
  · exact True.intro
  · exact True.intro

private theorem step11 {i σ} (fire : Execution.Fired T ex i rules[11] σ)
    (pre : ∀ p ∈ rules[11].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[11].conclusions ++ rules[11].actions) : safe C (p.inst E σ) := by
  have h1 := pre rules[11].premises[1] (List.getElem_mem ..)
  change C.term (σ ⟨"sk_UDM",.fresh⟩) = .key at h1
  have h2 := pre rules[11].premises[2] (List.getElem_mem ..)
  change Packet (C.term (.app "pair" [(lit "certResp"), (.app "pair" [(σ ⟨"idUE",.pub⟩), (.app "pair" [(.app "pk" [(σ ⟨"sk_UE",.fresh⟩)]), (.app "pair" [(σ ⟨"idCA",.pub⟩), (σ ⟨"sign_UE",.msg⟩)])])])])) at h2
  have p1key1 : C.term (σ ⟨"sk_UDM",.fresh⟩) = .key := h1
  have p2packet3Open : (C.term (.app "pair" [(lit "certResp"), (.app "pair" [(σ ⟨"idUE",.pub⟩), (.app "pair" [(.app "pk" [(σ ⟨"sk_UE",.fresh⟩)]), (.app "pair" [(σ ⟨"idCA",.pub⟩), (σ ⟨"sign_UE",.msg⟩)])])])])).Public := h2
  change p ∈ [rules[11].conclusions[0], rules[11].conclusions[1], rules[11].actions[0], rules[11].actions[1], rules[11].actions[2]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact True.intro
  · exact ⟨p2packet3Open.2, (C.publicVar fire ⟨"idUDM",.pub⟩ rfl), (by change pk (C.term (σ ⟨"sk_UDM",.fresh⟩)) = .lock; rw [p1key1]; rfl)⟩
  · exact True.intro
  · exact True.intro
  · exact True.intro

private theorem step12 {i σ} (fire : Execution.Fired T ex i rules[12] σ)
    (pre : ∀ p ∈ rules[12].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[12].conclusions ++ rules[12].actions) : safe C (p.inst E σ) := by
  have h0 := pre rules[12].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"cert_UE",.msg⟩)).Public ∧ (C.term (σ ⟨"idUDM",.msg⟩)).Public ∧ C.term (σ ⟨"pk_UDM",.msg⟩) = .lock at h0
  have p0lock6 : C.term (σ ⟨"pk_UDM",.msg⟩) = .lock := h0.2.2
  have p0public4 : (C.term (σ ⟨"cert_UE",.msg⟩)).Public := h0.1
  have p0public5 : (C.term (σ ⟨"idUDM",.msg⟩)).Public := h0.2.1
  change p ∈ [rules[12].conclusions[0], rules[12].conclusions[1], rules[12].actions[0], rules[12].actions[1], rules[12].actions[2], rules[12].actions[3], rules[12].actions[4]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p0public4
  · exact ⟨(by change (encrypt _ (C.term (σ ⟨"pk_UDM",.msg⟩))).Public; rw [p0lock6]; trivial), p0public5⟩
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro

private theorem step13 {i σ} (fire : Execution.Fired T ex i rules[13] σ)
    (pre : ∀ p ∈ rules[13].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[13].conclusions ++ rules[13].actions) : safe C (p.inst E σ) := by
  have h0 := pre rules[13].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"SNName",.msg⟩)).Public at h0
  have p0public1 : (C.term (σ ⟨"SNName",.msg⟩)).Public := h0
  change p ∈ [rules[13].conclusions[0], rules[13].conclusions[1], rules[13].actions[0], rules[13].actions[1], rules[13].actions[2]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact p0public1
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro

private theorem step14 {i σ} (fire : Execution.Fired T ex i rules[14] σ)
    (pre : ∀ p ∈ rules[14].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[14].conclusions ++ rules[14].actions) : safe C (p.inst E σ) := by
  have h0 := pre rules[14].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"cert_AUSF",.msg⟩)).Public at h0
  have p0public2 : (C.term (σ ⟨"cert_AUSF",.msg⟩)).Public := h0
  change p ∈ [rules[14].conclusions[0], rules[14].conclusions[1], rules[14].actions[0], rules[14].actions[1], rules[14].actions[2], rules[14].actions[3], rules[14].actions[4], rules[14].actions[5]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p0public2
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro

private theorem step15 {i σ} (fire : Execution.Fired T ex i rules[15] σ)
    (pre : ∀ p ∈ rules[15].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[15].conclusions ++ rules[15].actions) : safe C (p.inst E σ) := by
  change p ∈ [rules[15].conclusions[0], rules[15].conclusions[1], rules[15].actions[0], rules[15].actions[1], rules[15].actions[2], rules[15].actions[3], rules[15].actions[4], rules[15].actions[5], rules[15].actions[6], rules[15].actions[7], rules[15].actions[8], rules[15].actions[9], rules[15].actions[10], rules[15].actions[11], rules[15].actions[12], rules[15].actions[13], rules[15].actions[14], rules[15].actions[15], rules[15].actions[16]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro

private theorem step16 {i σ} (fire : Execution.Fired T ex i rules[16] σ)
    (pre : ∀ p ∈ rules[16].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[16].conclusions ++ rules[16].actions) : safe C (p.inst E σ) := by
  have h0 := pre rules[16].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"cert_AUSF",.msg⟩)).Public at h0
  have p0public4 : (C.term (σ ⟨"cert_AUSF",.msg⟩)).Public := h0
  change p ∈ [rules[16].conclusions[0], rules[16].conclusions[1], rules[16].actions[0], rules[16].actions[1], rules[16].actions[2], rules[16].actions[3], rules[16].actions[4], rules[16].actions[5], rules[16].actions[6], rules[16].actions[7]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p0public4
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro

private theorem step17 {i σ} (fire : Execution.Fired T ex i rules[17] σ)
    (pre : ∀ p ∈ rules[17].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[17].conclusions ++ rules[17].actions) : safe C (p.inst E σ) := by
  have h0 := pre rules[17].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"SNName",.msg⟩)).Public at h0
  have p0public2 : (C.term (σ ⟨"SNName",.msg⟩)).Public := h0
  change p ∈ [rules[17].conclusions[0], rules[17].conclusions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact p0public2
  · exact True.intro

private theorem step18 {i σ} (fire : Execution.Fired T ex i rules[18] σ)
    (pre : ∀ p ∈ rules[18].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[18].conclusions ++ rules[18].actions) : safe C (p.inst E σ) := by
  have h0 := pre rules[18].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"cert_UE",.msg⟩)).Public at h0
  have p0public4 : (C.term (σ ⟨"cert_UE",.msg⟩)).Public := h0
  change p ∈ [rules[18].conclusions[0], rules[18].conclusions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact p0public4
  · exact ⟨(C.freshPublic fire ⟨"Rue1",.fresh⟩ rfl (List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := rules[18].premises) (n := 1) (by decide +kernel))) (by decide +kernel) (by decide +kernel)), True.intro⟩

private theorem step19 {i σ} (fire : Execution.Fired T ex i rules[19] σ)
    (pre : ∀ p ∈ rules[19].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[19].conclusions ++ rules[19].actions) : safe C (p.inst E σ) := by
  have h0 := pre rules[19].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"SNName",.msg⟩)).Public at h0
  have p0public2 : (C.term (σ ⟨"SNName",.msg⟩)).Public := h0
  change p ∈ [rules[19].conclusions[0], rules[19].conclusions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact p0public2
  · exact True.intro

private theorem step20 {i σ} (fire : Execution.Fired T ex i rules[20] σ)
    (pre : ∀ p ∈ rules[20].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[20].conclusions ++ rules[20].actions) : safe C (p.inst E σ) := by
  have h0 := pre rules[20].premises[0] (List.getElem_mem ..)
  change (C.term (.app "pair" [(σ ⟨"idAUSF",.msg⟩), (.app "pair" [(.app "pk" [(σ ⟨"sk_AUSF",.msg⟩)]), (.app "pair" [(σ ⟨"idCA",.msg⟩), (σ ⟨"sign_AUSF",.msg⟩)])])])).Public at h0
  have p0public4 : (C.term (.app "pair" [(σ ⟨"idAUSF",.msg⟩), (.app "pair" [(.app "pk" [(σ ⟨"sk_AUSF",.msg⟩)]), (.app "pair" [(σ ⟨"idCA",.msg⟩), (σ ⟨"sign_AUSF",.msg⟩)])])])).Public := h0
  change p ∈ [rules[20].conclusions[0], rules[20].conclusions[1], rules[20].actions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact True.intro
  · exact ⟨True.intro, ⟨(C.freshPublic fire ⟨"Rausf",.fresh⟩ rfl (List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := rules[20].premises) (n := 1) (by decide +kernel))) (by decide +kernel) (by decide +kernel)), ⟨p0public4, True.intro⟩⟩⟩
  · exact True.intro

private theorem step21 {i σ} (fire : Execution.Fired T ex i rules[21] σ)
    (pre : ∀ p ∈ rules[21].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[21].conclusions ++ rules[21].actions) : safe C (p.inst E σ) := by
  have h0 := pre rules[21].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"SNName",.msg⟩)).Public at h0
  have h1 := pre rules[21].premises[1] (List.getElem_mem ..)
  change Packet (C.term (.app "pair" [(lit "authReq_cert"), (.app "pair" [(σ ⟨"Rausf",.msg⟩), (.app "pair" [(.app "pair" [(σ ⟨"idAUSF",.msg⟩), (.app "pair" [(σ ⟨"pk_AUSF",.msg⟩), (.app "pair" [(σ ⟨"idCA",.msg⟩), (σ ⟨"sign_AUSF",.msg⟩)])])]), (lit "Method_AUSF")])])])) at h1
  have p0public2 : (C.term (σ ⟨"SNName",.msg⟩)).Public := h0
  have p1packet3Open : (C.term (.app "pair" [(lit "authReq_cert"), (.app "pair" [(σ ⟨"Rausf",.msg⟩), (.app "pair" [(.app "pair" [(σ ⟨"idAUSF",.msg⟩), (.app "pair" [(σ ⟨"pk_AUSF",.msg⟩), (.app "pair" [(σ ⟨"idCA",.msg⟩), (σ ⟨"sign_AUSF",.msg⟩)])])]), (lit "Method_AUSF")])])])).Public := h1
  change p ∈ [rules[21].conclusions[0], rules[21].conclusions[1], rules[21].actions[0], rules[21].actions[1], rules[21].actions[2]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact p0public2
  · exact p1packet3Open.2
  · exact True.intro
  · exact True.intro
  · exact True.intro

private theorem step22 {i σ} (fire : Execution.Fired T ex i rules[22] σ)
    (pre : ∀ p ∈ rules[22].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[22].conclusions ++ rules[22].actions) : safe C (p.inst E σ) := by
  have h0 := pre rules[22].premises[0] (List.getElem_mem ..)
  change (C.term (.app "pair" [(σ ⟨"idUE",.msg⟩), (.app "pair" [(.app "pk" [(σ ⟨"sk_UE",.msg⟩)]), (.app "pair" [(σ ⟨"idCA",.msg⟩), (σ ⟨"sign_UE",.msg⟩)])])])).Public at h0
  have p0public4 : (C.term (.app "pair" [(σ ⟨"idUE",.msg⟩), (.app "pair" [(.app "pk" [(σ ⟨"sk_UE",.msg⟩)]), (.app "pair" [(σ ⟨"idCA",.msg⟩), (σ ⟨"sign_UE",.msg⟩)])])])).Public := h0
  change p ∈ [rules[22].conclusions[0], rules[22].conclusions[1], rules[22].actions[0], rules[22].actions[1], rules[22].actions[2], rules[22].actions[3]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact True.intro
  · exact ⟨True.intro, ⟨(public_encrypt _ (C.freshPublic fire ⟨"Rprekey",.fresh⟩ rfl (List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := rules[22].premises) (n := 1) (by decide +kernel))) (by decide +kernel) (by decide +kernel))), ⟨p0public4, ⟨True.intro, True.intro⟩⟩⟩⟩
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro

private theorem step23 {i σ} (fire : Execution.Fired T ex i rules[23] σ)
    (pre : ∀ p ∈ rules[23].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[23].conclusions ++ rules[23].actions) : safe C (p.inst E σ) := by
  have h0 := pre rules[23].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"SNName",.msg⟩)).Public at h0
  have p0public2 : (C.term (σ ⟨"SNName",.msg⟩)).Public := h0
  change p ∈ [rules[23].conclusions[0], rules[23].conclusions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact p0public2
  · exact True.intro

private theorem step24 {i σ} (fire : Execution.Fired T ex i rules[24] σ)
    (pre : ∀ p ∈ rules[24].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[24].conclusions ++ rules[24].actions) : safe C (p.inst E σ) := by
  change p ∈ [rules[24].conclusions[0], rules[24].conclusions[1], rules[24].actions[0], rules[24].actions[1], rules[24].actions[2], rules[24].actions[3], rules[24].actions[4], rules[24].actions[5], rules[24].actions[6], rules[24].actions[7]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact True.intro
  · exact ⟨True.intro, True.intro⟩
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro

private theorem step25 {i σ} (fire : Execution.Fired T ex i rules[25] σ)
    (pre : ∀ p ∈ rules[25].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[25].conclusions ++ rules[25].actions) : safe C (p.inst E σ) := by
  have h0 := pre rules[25].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"SNName",.msg⟩)).Public at h0
  have h1 := pre rules[25].premises[1] (List.getElem_mem ..)
  change Packet (C.term (.app "pair" [(lit "authReq_confirm"), (σ ⟨"encry_Handshake_AUSF",.msg⟩)])) at h1
  have p0public2 : (C.term (σ ⟨"SNName",.msg⟩)).Public := h0
  have p1packet3Open : (C.term (.app "pair" [(lit "authReq_confirm"), (σ ⟨"encry_Handshake_AUSF",.msg⟩)])).Public := h1
  change p ∈ [rules[25].conclusions[0], rules[25].conclusions[1], rules[25].actions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact p0public2
  · exact p1packet3Open.2
  · exact True.intro

private theorem step26 {i σ} (fire : Execution.Fired T ex i rules[26] σ)
    (pre : ∀ p ∈ rules[26].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[26].conclusions ++ rules[26].actions) : safe C (p.inst E σ) := by
  change p ∈ [rules[26].conclusions[0], rules[26].conclusions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact True.intro
  · exact True.intro

private theorem step27 {i σ} (fire : Execution.Fired T ex i rules[27] σ)
    (pre : ∀ p ∈ rules[27].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[27].conclusions ++ rules[27].actions) : safe C (p.inst E σ) := by
  have h0 := pre rules[27].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"SNName",.msg⟩)).Public at h0
  have p0public2 : (C.term (σ ⟨"SNName",.msg⟩)).Public := h0
  change p ∈ [rules[27].conclusions[0], rules[27].conclusions[1]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact p0public2
  · exact True.intro

private theorem step28 {i σ} (fire : Execution.Fired T ex i rules[28] σ)
    (pre : ∀ p ∈ rules[28].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[28].conclusions ++ rules[28].actions) : safe C (p.inst E σ) := by
  change p ∈ [rules[28].conclusions[0], rules[28].conclusions[1], rules[28].actions[0], rules[28].actions[1], rules[28].actions[2], rules[28].actions[3], rules[28].actions[4], rules[28].actions[5], rules[28].actions[6], rules[28].actions[7], rules[28].actions[8], rules[28].actions[9]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro

private theorem step29 {i σ} (fire : Execution.Fired T ex i rules[29] σ)
    (pre : ∀ p ∈ rules[29].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[29].conclusions ++ rules[29].actions) : safe C (p.inst E σ) := by
  have h0 := pre rules[29].premises[0] (List.getElem_mem ..)
  change (C.term (.app "pair" [(lit "5G"), (.app "pair" [(lit "PLMNID"), (σ ⟨"idSN",.msg⟩)])])).Public at h0
  have p0public2 : (C.term (.app "pair" [(lit "5G"), (.app "pair" [(lit "PLMNID"), (σ ⟨"idSN",.msg⟩)])])).Public := h0
  change p ∈ [rules[29].conclusions[0], rules[29].conclusions[1], rules[29].actions[0], rules[29].actions[1], rules[29].actions[2], rules[29].actions[3], rules[29].actions[4], rules[29].actions[5], rules[29].actions[6], rules[29].actions[7], rules[29].actions[8], rules[29].actions[9], rules[29].actions[10], rules[29].actions[11], rules[29].actions[12], rules[29].actions[13], rules[29].actions[14], rules[29].actions[15]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact True.intro
  · exact ⟨True.intro, p0public2⟩
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro

private theorem step30 {i σ} (fire : Execution.Fired T ex i rules[30] σ)
    (pre : ∀ p ∈ rules[30].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[30].conclusions ++ rules[30].actions) : safe C (p.inst E σ) := by
  change p ∈ [rules[30].conclusions[0], rules[30].conclusions[1], rules[30].actions[0], rules[30].actions[1], rules[30].actions[2], rules[30].actions[3], rules[30].actions[4], rules[30].actions[5], rules[30].actions[6], rules[30].actions[7], rules[30].actions[8], rules[30].actions[9], rules[30].actions[10], rules[30].actions[11], rules[30].actions[12], rules[30].actions[13], rules[30].actions[14], rules[30].actions[15]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro

private theorem step31 {i σ} (fire : Execution.Fired T ex i rules[31] σ)
    (pre : ∀ p ∈ rules[31].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[31].conclusions ++ rules[31].actions) : safe C (p.inst E σ) := by
  change p ∈ [rules[31].conclusions[0], rules[31].conclusions[1], rules[31].actions[0], rules[31].actions[1], rules[31].actions[2], rules[31].actions[3], rules[31].actions[4], rules[31].actions[5], rules[31].actions[6]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro

private theorem step32 {i σ} (fire : Execution.Fired T ex i rules[32] σ)
    (pre : ∀ p ∈ rules[32].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[32].conclusions ++ rules[32].actions) : safe C (p.inst E σ) := by
  change p ∈ [rules[32].conclusions[0], rules[32].conclusions[1], rules[32].actions[0], rules[32].actions[1], rules[32].actions[2], rules[32].actions[3], rules[32].actions[4], rules[32].actions[5], rules[32].actions[6], rules[32].actions[7], rules[32].actions[8], rules[32].actions[9], rules[32].actions[10], rules[32].actions[11], rules[32].actions[12]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro

private theorem step33 {i σ} (fire : Execution.Fired T ex i rules[33] σ)
    (pre : ∀ p ∈ rules[33].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[33].conclusions ++ rules[33].actions) : safe C (p.inst E σ) := by
  change p ∈ [rules[33].actions[0], rules[33].actions[1], rules[33].actions[2], rules[33].actions[3], rules[33].actions[4], rules[33].actions[5], rules[33].actions[6], rules[33].actions[7], rules[33].actions[8]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro

private theorem step34 {i σ} (fire : Execution.Fired T ex i rules[34] σ)
    (pre : ∀ p ∈ rules[34].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[34].conclusions ++ rules[34].actions) : safe C (p.inst E σ) := by
  change p ∈ [rules[34].conclusions[0], rules[34].actions[0], rules[34].actions[1], rules[34].actions[2], rules[34].actions[3], rules[34].actions[4], rules[34].actions[5], rules[34].actions[6], rules[34].actions[7]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro

private theorem step35 {i σ} (fire : Execution.Fired T ex i rules[35] σ)
    (pre : ∀ p ∈ rules[35].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[35].conclusions ++ rules[35].actions) : safe C (p.inst E σ) := by
  change p ∈ [rules[35].actions[0], rules[35].actions[1], rules[35].actions[2], rules[35].actions[3], rules[35].actions[4], rules[35].actions[5], rules[35].actions[6], rules[35].actions[7], rules[35].actions[8], rules[35].actions[9], rules[35].actions[10], rules[35].actions[11], rules[35].actions[12], rules[35].actions[13], rules[35].actions[14]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro
  · exact True.intro

private theorem step36 {i σ} (fire : Execution.Fired T ex i rules[36] σ)
    (pre : ∀ p ∈ rules[36].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[36].conclusions ++ rules[36].actions) : safe C (p.inst E σ) := by
  have h0 := pre rules[36].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"x",.msg⟩)).Public at h0
  have p0public0 : (C.term (σ ⟨"x",.msg⟩)).Public := h0
  change p ∈ [rules[36].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact p0public0

private theorem step37 {i σ} (fire : Execution.Fired T ex i rules[37] σ)
    (pre : ∀ p ∈ rules[37].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[37].conclusions ++ rules[37].actions) : safe C (p.inst E σ) := by
  have h0 := pre rules[37].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"x",.msg⟩)).Public at h0
  have p0public0 : (C.term (σ ⟨"x",.msg⟩)).Public := h0
  change p ∈ [rules[37].conclusions[0], rules[37].actions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · exact True.intro
  · exact p0public0

private theorem step38 {i σ} (fire : Execution.Fired T ex i rules[38] σ)
    (pre : ∀ p ∈ rules[38].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[38].conclusions ++ rules[38].actions) : safe C (p.inst E σ) := by
  change p ∈ [rules[38].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact (C.freshPublic fire ⟨"x",.fresh⟩ rfl (List.mem_map_of_mem (f := Fact.inst E σ) (List.getElem_mem (l := rules[38].premises) (n := 0) (by decide +kernel))) (by decide +kernel) (by decide +kernel))

private theorem step39 {i σ} (fire : Execution.Fired T ex i rules[39] σ)
    (pre : ∀ p ∈ rules[39].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[39].conclusions ++ rules[39].actions) : safe C (p.inst E σ) := by
  change p ∈ [rules[39].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact (C.publicVar fire ⟨"x",.pub⟩ rfl)

private theorem step40 {i σ} (fire : Execution.Fired T ex i rules[40] σ)
    (pre : ∀ p ∈ rules[40].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[40].conclusions ++ rules[40].actions) : safe C (p.inst E σ) := by
  have h0 := pre rules[40].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"x1",.msg⟩)).Public at h0
  have h1 := pre rules[40].premises[1] (List.getElem_mem ..)
  change (C.term (σ ⟨"x2",.msg⟩)).Public at h1
  have p0public0 : (C.term (σ ⟨"x1",.msg⟩)).Public := h0
  have p1public0 : (C.term (σ ⟨"x2",.msg⟩)).Public := h1
  change p ∈ [rules[40].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact ⟨p0public0, p1public0⟩

private theorem step41 {i σ} (fire : Execution.Fired T ex i rules[41] σ)
    (pre : ∀ p ∈ rules[41].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[41].conclusions ++ rules[41].actions) : safe C (p.inst E σ) := by
  have h0 := pre rules[41].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"x1",.msg⟩)).Public at h0
  have p0public0 : (C.term (σ ⟨"x1",.msg⟩)).Public := h0
  change p ∈ [rules[41].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact (public_left p0public0)

private theorem step42 {i σ} (fire : Execution.Fired T ex i rules[42] σ)
    (pre : ∀ p ∈ rules[42].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[42].conclusions ++ rules[42].actions) : safe C (p.inst E σ) := by
  have h0 := pre rules[42].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"x1",.msg⟩)).Public at h0
  have p0public0 : (C.term (σ ⟨"x1",.msg⟩)).Public := h0
  change p ∈ [rules[42].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact (public_right p0public0)

private theorem step43 {i σ} (fire : Execution.Fired T ex i rules[43] σ)
    (pre : ∀ p ∈ rules[43].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[43].conclusions ++ rules[43].actions) : safe C (p.inst E σ) := by
  change p ∈ [rules[43].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact True.intro

private theorem step44 {i σ} (fire : Execution.Fired T ex i rules[44] σ)
    (pre : ∀ p ∈ rules[44].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[44].conclusions ++ rules[44].actions) : safe C (p.inst E σ) := by
  change p ∈ [rules[44].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact True.intro

private theorem step45 {i σ} (fire : Execution.Fired T ex i rules[45] σ)
    (pre : ∀ p ∈ rules[45].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[45].conclusions ++ rules[45].actions) : safe C (p.inst E σ) := by
  have h0 := pre rules[45].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"x1",.msg⟩)).Public at h0
  have h1 := pre rules[45].premises[1] (List.getElem_mem ..)
  change (C.term (σ ⟨"x2",.msg⟩)).Public at h1
  have p0public0 : (C.term (σ ⟨"x1",.msg⟩)).Public := h0
  have p1public0 : (C.term (σ ⟨"x2",.msg⟩)).Public := h1
  change p ∈ [rules[45].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact (public_decrypt p0public0 p1public0)

private theorem step46 {i σ} (fire : Execution.Fired T ex i rules[46] σ)
    (pre : ∀ p ∈ rules[46].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[46].conclusions ++ rules[46].actions) : safe C (p.inst E σ) := by
  have h0 := pre rules[46].premises[0] (List.getElem_mem ..)
  change (C.term (σ ⟨"x1",.msg⟩)).Public at h0
  have p0public0 : (C.term (σ ⟨"x1",.msg⟩)).Public := h0
  change p ∈ [rules[46].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact (public_encrypt _ p0public0)

private theorem step47 {i σ} (fire : Execution.Fired T ex i rules[47] σ)
    (pre : ∀ p ∈ rules[47].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[47].conclusions ++ rules[47].actions) : safe C (p.inst E σ) := by
  change p ∈ [rules[47].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact True.intro

private theorem step48 {i σ} (fire : Execution.Fired T ex i rules[48] σ)
    (pre : ∀ p ∈ rules[48].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[48].conclusions ++ rules[48].actions) : safe C (p.inst E σ) := by
  change p ∈ [rules[48].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact (public_pk _)

private theorem step49 {i σ} (fire : Execution.Fired T ex i rules[49] σ)
    (pre : ∀ p ∈ rules[49].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[49].conclusions ++ rules[49].actions) : safe C (p.inst E σ) := by
  change p ∈ [rules[49].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact True.intro

private theorem step50 {i σ} (fire : Execution.Fired T ex i rules[50] σ)
    (pre : ∀ p ∈ rules[50].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[50].conclusions ++ rules[50].actions) : safe C (p.inst E σ) := by
  change p ∈ [rules[50].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact True.intro

private theorem step51 {i σ} (fire : Execution.Fired T ex i rules[51] σ)
    (pre : ∀ p ∈ rules[51].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[51].conclusions ++ rules[51].actions) : safe C (p.inst E σ) := by
  change p ∈ [rules[51].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact True.intro

private theorem step52 {i σ} (fire : Execution.Fired T ex i rules[52] σ)
    (pre : ∀ p ∈ rules[52].premises, safe C (p.inst E σ))
    (p : Fact TheoryTerm) (hp : p ∈ rules[52].conclusions ++ rules[52].actions) : safe C (p.inst E σ) := by
  change p ∈ [rules[52].conclusions[0]] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  exact True.intro

theorem knowledgePublic {t : Rat} {x : M} (h : ex.trace.actionOccursAt (row "K" [cls x]) t) :
    (C.view (cls x)).Public := by
  apply Execution.valid_action_invariant C.valid (safe C) _ h
  intro i r σ fire member pre p hp
  change r ∈ [rules[0], rules[1], rules[2], rules[3], rules[4], rules[5], rules[6], rules[7], rules[8], rules[9], rules[10], rules[11], rules[12], rules[13], rules[14], rules[15], rules[16], rules[17], rules[18], rules[19], rules[20], rules[21], rules[22], rules[23], rules[24], rules[25], rules[26], rules[27], rules[28], rules[29], rules[30], rules[31], rules[32], rules[33], rules[34], rules[35], rules[36], rules[37], rules[38], rules[39], rules[40], rules[41], rules[42], rules[43], rules[44], rules[45], rules[46], rules[47], rules[48], rules[49], rules[50], rules[51], rules[52]] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact step0 C fire pre p hp
  · exact step1 C fire pre p hp
  · exact step2 C fire pre p hp
  · exact step3 C fire pre p hp
  · exact step4 C fire pre p hp
  · exact step5 C fire pre p hp
  · exact step6 C fire pre p hp
  · exact step7 C fire pre p hp
  · exact step8 C fire pre p hp
  · exact step9 C fire pre p hp
  · exact step10 C fire pre p hp
  · exact step11 C fire pre p hp
  · exact step12 C fire pre p hp
  · exact step13 C fire pre p hp
  · exact step14 C fire pre p hp
  · exact step15 C fire pre p hp
  · exact step16 C fire pre p hp
  · exact step17 C fire pre p hp
  · exact step18 C fire pre p hp
  · exact step19 C fire pre p hp
  · exact step20 C fire pre p hp
  · exact step21 C fire pre p hp
  · exact step22 C fire pre p hp
  · exact step23 C fire pre p hp
  · exact step24 C fire pre p hp
  · exact step25 C fire pre p hp
  · exact step26 C fire pre p hp
  · exact step27 C fire pre p hp
  · exact step28 C fire pre p hp
  · exact step29 C fire pre p hp
  · exact step30 C fire pre p hp
  · exact step31 C fire pre p hp
  · exact step32 C fire pre p hp
  · exact step33 C fire pre p hp
  · exact step34 C fire pre p hp
  · exact step35 C fire pre p hp
  · exact step36 C fire pre p hp
  · exact step37 C fire pre p hp
  · exact step38 C fire pre p hp
  · exact step39 C fire pre p hp
  · exact step40 C fire pre p hp
  · exact step41 C fire pre p hp
  · exact step42 C fire pre p hp
  · exact step43 C fire pre p hp
  · exact step44 C fire pre p hp
  · exact step45 C fire pre p hp
  · exact step46 C fire pre p hp
  · exact step47 C fire pre p hp
  · exact step48 C fire pre p hp
  · exact step49 C fire pre p hp
  · exact step50 C fire pre p hp
  · exact step51 C fire pre p hp
  · exact step52 C fire pre p hp

end «5G_EAP_TLS».Subscriber
