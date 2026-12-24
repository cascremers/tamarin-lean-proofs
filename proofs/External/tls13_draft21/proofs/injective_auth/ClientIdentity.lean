import External.tls13_draft21.proofs.injective_auth.Issuance

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.ClientIdentity
open Tamarin.Semantics Marks Credentials
open Transcript (enc arg join)
open Derivation (hs Has)
open Issuance (Issued Shared)

def Seen (ex : Exe) (t : Rat) (id a b : Q) :=
  ∃ status, ex.trace.actionOccursAt (row "CIdentity" [id,a,lit "client",join b status]) t

def Linked (T : Theory) (ex : Exe) (t : Rat) (id a b : Q) :=
  ∃ key xy, Has ex.trace id a (lit "client") (hs key xy) ∧
    (Shared T ex a b key ∨ ∃ status, Tickets.Prior ex.trace t ⟨a,b,lit "client",key,status⟩)

theorem opposite : lit "client" ≠ lit "server" :=
  different (a := "client") (b := "server") (by decide)

variable {T : Theory} {ex : Exe} (layout : Issuance.Layout T) (valid : Valid T ex)

private theorem freshNotZero (n : FV) : cls (.fresh n) ≠ lit "0" := by
  intro eq
  have bad := TamarinDyLean.freeMessage_injective ok rfl rfl rfl eq
  contradiction

include layout valid

theorem server {id a k xy}
    (rhs : Has ex.trace id a (lit "server") (hs k xy)) :
    k = lit "0" ∨ ∃ b t, Issued T ex t a b (lit "server") k := by
  obtain ⟨t,seen⟩ := rhs
  obtain ⟨ep,mem,σ,i,fire,rfl,eq⟩ := Execution.fired_of_action (T := theory T) valid seen
  have h := List.all_eq_true.mp layout.server _ mem
  simp only [Issuance.fromServer,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  have args : ep.2.args.map (enc σ) = [id,a,lit "server",hs k xy] := congrArg Fact.args eq
  rcases h with bad | ⟨p,hp,name,shape⟩
  · have role : enc σ (arg ep.2 2) = lit "server" := by
      unfold arg
      have at2 := congrArg (fun l : List Q => l[2]?) args
      simp only [List.getElem?_map] at at2
      cases h2 : ep.2.args[2]? <;> simp [h2] at at2 ⊢
      exact at2
    rw [bad] at role
    exact False.elim (opposite role)
  rw [shape] at args
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at args
  obtain ⟨rfl,rfl,_,key⟩ := args
  let ctx := layout.agreement.messages.conditions.traffic.secrets.cert.complete
  have first := (Execution.Fired.premise_invariant (T := theory T) valid (Derivation.Good ex.trace) (by
    intro j q τ fired member pre f hf
    exact Derivation.step pre (fun b hb => ⟨_,(fired.firingAt valid).action b hb⟩)
      (List.all_eq_true.mp (List.all_eq_true.mp ctx.handshake.kdf q member) f hf)) fire p hp).1
      (show Derivation.prior p.name = true by rw [name]; rfl)
  simp only [Transcript.atField] at first
  rw [Derivation.encExt,first] at key
  have same := Derivation.sameHs key
  subst k
  have src := Issuance.origin layout valid fire p hp (by rw [name]; rfl)
  rw [Tickets.read_inst] at src
  rcases src with z | source
  · left
    simp only [Tickets.inst,Tickets.Entry.map,Tickets.entry,name] at z
    exact z
  · right
    refine ⟨enc σ (arg p 2),tick i,?_⟩
    simp only [Tickets.inst,Tickets.Entry.map,Tickets.entry,name] at source
    exact source

private theorem notZero {t c a k} (issued : Enrollment.Source T ex t c a k) : k ≠ lit "0" := by
  let ctx := layout.agreement.messages.conditions.traffic.secrets.cert.complete
  rcases Completed.split ctx valid issued with ⟨i,σ,made,_,rfl⟩ | ⟨_,_,_,_,_,_,_,form,_⟩
  · obtain ⟨n,h⟩ := made.sorted ⟨"res_psk",.fresh⟩
    exact fun eq => freshNotZero n ((congrArg cls h).symm.trans eq)
  · exact fun eq => Fields.pub_ne (f := "Expand") rfl "0" (form.symm.trans eq)

theorem classify (neq : Identity.NoEqual ex.trace) {t id a b}
    (event : Seen ex t id a b) :
    Peer.Event ex.trace t id a (lit "client") b ∨ Linked T ex t id a b := by
  obtain ⟨status,seen⟩ := event
  obtain ⟨ep,mem,σ,i,fire,rfl,eq⟩ := Execution.fired_of_action (T := theory T) valid seen
  have h := List.all_eq_true.mp layout.identity _ mem
  simp only [Issuance.client,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,
    beq_iff_eq,List.contains_iff_mem] at h
  have args : ep.2.args.map (enc σ) = [id,a,lit "client",join b status] := congrArg Fact.args eq
  rcases h with bad | ⟨p,hp,⟨name,shape⟩,why⟩
  · have role : enc σ (arg ep.2 2) = lit "client" := by
      unfold arg
      have at2 := congrArg (fun l : List Q => l[2]?) args
      simp only [List.getElem?_map] at at2
      cases h2 : ep.2.args[2]? <;> simp [h2] at at2 ⊢
      exact at2
    rw [bad] at role
    exact False.elim (opposite role.symm)
  rw [shape] at args
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at args
  obtain ⟨rfl,rfl,_,pack⟩ := args
  rw [show Signed.ttPair _ _ = .app "pair" [_,_] from rfl,Transcript.encPair] at pack
  obtain ⟨rfl,rfl⟩ := Transcript.parts pack
  rcases why with fixed | guard
  · rw [fixed] at seen
    refine .inl ⟨"CIdentity",.inl rfl,lit "0",?_⟩
    unfold Identity.fixed at seen
    rw [Transcript.encPair] at seen
    exact seen
  have mode : enc σ (arg p 15) ≠ lit "na" := by
    intro same
    have act := (fire.firingAt valid).action _ guard
    change ex.trace.actionOccursAt (row "Neq" [enc σ (arg p 15),lit "na"]) _ at act
    rw [same] at act
    exact neq _ act
  let ctx := layout.agreement.messages.conditions.traffic.secrets.cert.complete
  obtain ⟨⟨d,k⟩,_,rhs⟩ := Derivation.chain valid ctx.handshake.kdf fire p hp (by rw [name]; rfl)
  rw [name,k] at rhs
  right
  refine ⟨_,_,rhs,?_⟩
  obtain ⟨key,_,_,form,_,_,source,_⟩ :=
    Flight.held.mp (Flight.atState ctx.handshake valid fire p hp) (by rw [name]; rfl)
  have same := Derivation.sameHs (form.symm.trans k)
  have src := Issuance.origin layout valid fire p hp (by rw [name]; rfl)
  rw [Tickets.read_inst] at src
  simp only [Issuance.Provenance,Issuance.Issued,Tickets.inst,Tickets.Entry.map,Tickets.entry,name] at src
  rcases src with z | ⟨_,oob⟩ | ⟨bad,_⟩ | prior
  · exact False.elim (notZero layout valid (source mode) (same.trans z))
  · exact .inl oob
  · exact False.elim (opposite bad)
  · exact .inr prior

#tamarin_check_axioms server
#tamarin_check_axioms classify
end TLS13Draft21.ClientIdentity
