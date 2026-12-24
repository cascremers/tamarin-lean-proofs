import External.tls13_draft21.Shared.KeySchedule.Lineage

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Peer
open Tamarin.Semantics Marks Credentials
open Transcript (arg enc Tr join Recorded Chain)
open Signed (ttPair)
open Lineage (Session)

def isRole (s : Q) := s = lit "client" ∨ s = lit "server"
def realRole (a : Fact TheoryTerm) :=
  a.args[2]? == some (.pub "client") || a.args[2]? == some (.pub "server")

def sigVar : Var := ⟨"signature",.msg⟩
def verify (m k : TheoryTerm) : TheoryTerm :=
  .app "verify" [.var sigVar,m,.app "pk" [k]]
def accessible (r : Rule) :=
  r.premises.any fun f => f.args.any fun t =>
    (SignatureOccurrence.encode t).fields.contains (.variable sigVar)
def validate (r : Rule) (which : String) (m actor tail k : TheoryTerm) :=
  let check := verify (Signed.cert which m tail) k
  r.premises.contains ⟨"Pk",true,[actor,.app "pk" [k]]⟩ &&
    check.declared sig && r.actions.contains ⟨"Eq",false,[check,.app "true" []]⟩ &&
    accessible r
def certificate (r : Rule) (c : Bool) (p : Fact TheoryTerm) :=
  r.actions.any fun a =>
    let check := arg a 0
    let tail := component (component (component (component check 1) 1) 0) 1
    let k := component (component check 2) 0
    a.name == "Eq" && validate r (side (!c)) (arg p 4) (arg p 2) tail k

def validInput (s : String) :=
  ["F_State_C2d","F_State_S3"].contains s

def source (r : Rule) (a : Fact TheoryTerm) (c : Bool) (p : Fact TheoryTerm) :=
  let status := component (arg a 3) 1
  Transcript.stages p.name && Transcript.role p.name == side c &&
    a.args == [arg p 0,arg p 1,.pub (side c),ttPair (arg p 2) status] &&
    (certificate r c p || (validInput p.name && status == arg p 25))

def check (ep : Rule × Fact TheoryTerm) :=
  ep.1.premises.any fun p => source ep.1 ep.2 true p || source ep.1 ep.2 false p

structure Layout (T : Theory) : Prop extends toLineage : Lineage.Layout T where
  identity : ((theory T).emitters "CIdentity").all check = true
  postAuth : ((theory T).emitters "CIdentityPost").all check = true
  roleTags : ((theory T).emitters "RRMS").all (fun ep => realRole ep.2) = true

variable {T : Theory} {ex : Exe} (layout : Layout T) (valid : Valid T ex)

def Event (tr : Tr) (i : Rat) (tid actor role peer : Q) : Prop :=
  ∃ (label : String), (label = "CIdentity" ∨ label = "CIdentityPost") ∧
  ∃ a, tr.actionOccursAt (row label [tid,actor,role,join peer (join a (lit "auth"))]) i

def BySignature (tr : Tr) (tid actor role peer : Q) : Prop :=
  ∃ c nc ns, role = lit (side c) ∧ Recorded tr tid actor role nc ns ∧
    ∃ sid, Recorded tr sid peer (lit (side (!c))) nc ns

def ByTicket (tr : Tr) (t : Rat) (tid actor role peer : Q) : Prop :=
  ∃ key xy a, Derivation.Has tr tid actor role (Derivation.hs key xy) ∧
    Tickets.Prior tr t ⟨actor,peer,role,key,join a (lit "auth")⟩

include layout valid

theorem actualRole {tid a who k} (h : Session ex.trace tid a who k) : isRole who := by
  obtain ⟨peer,m,t,seen⟩ := h
  obtain ⟨ep,he,σ,i,_,_,eq⟩ := Execution.fired_of_action (T := theory T) valid seen
  have yes := List.all_eq_true.mp layout.roleTags ep he
  have whoEq : (ep.2.inst E σ).args[2]? = some who := col eq 2
  simp only [Fact.inst,List.getElem?_map] at whoEq
  simp only [realRole,Bool.or_eq_true,beq_iff_eq] at yes
  rcases yes with h | h <;> rw [h] at whoEq
  · exact .inl (Option.some.inj whoEq.symm)
  · exact .inr (Option.some.inj whoEq.symm)

theorem signedBy {i r σ} (fire : Fired T ex i r σ) (accept : Finished.Accepts ex.trace)
    {c : Bool} {p : Fact TheoryTerm} (hp : p ∈ r.premises) (stage : Transcript.stages p.name = true)
    (role : Transcript.role p.name = side c) (cert : certificate r c p = true)
    (clean : ¬ Revealed ex (enc σ (arg p 2)) (tick i)) :
    BySignature ex.trace (enc σ (arg p 0)) (enc σ (arg p 1)) (lit (side c)) (enc σ (arg p 2)) := by
  simp only [certificate,List.any_eq_true,Bool.and_eq_true] at cert
  obtain ⟨act,_,_,test⟩ := cert
  let check := arg act 0
  let tail := component (component (component (component check 1) 1) 0) 1
  let k := component (component check 2) 0
  let data := Signed.cert (side (!c)) (arg p 4) tail
  simp only [validate,Bool.and_eq_true,List.contains_iff_mem,accessible,List.any_eq_true] at test
  obtain ⟨⟨⟨pkMem,decl⟩,emits⟩,f,hf,x,hx,visible⟩ := test
  obtain ⟨τ,j,gen,who,bound⟩ := publicKey layout.toLayout valid fire _ pkMem rfl
    (owner := enc σ (arg p 2)) (key := k.inst σ) rfl rfl
  have eq := accept _ (.app "true" []) (Term.inst_built ok.natsyms fire.sorted _ decl)
    (.app _ _ rfl (by simp)) _ ((fire.firingAt valid).action _ emits)
  have sideOk : side (!c) = "client" ∨ side (!c) = "server" := by cases c <;> simp [side]
  have origin := Signed.origin layout.toSigned valid fire gen who bound clean sideOk
    (data := data.inst σ) (Signed.ground _ (arg p 4) tail σ) sigVar f hf x hx visible eq
  obtain ⟨id,n1,n2,other,signed⟩ := origin
  obtain ⟨chain,localRow⟩ := Signed.state layout.toSigned valid fire p hp stage
  rw [role] at localRow
  obtain ⟨e1,e2⟩ := Transcript.same other chain rfl
  rw [e1,e2] at signed
  exact ⟨c,_,_,rfl,localRow,id,signed⟩

theorem resumed {i r σ} (fire : Fired T ex i r σ) {p : Fact TheoryTerm}
    (hp : p ∈ r.premises) (stage : validInput p.name = true) {a : Q}
    (auth : enc σ (arg p 25) = join a (lit "auth")) :
    ByTicket ex.trace (tick i) (enc σ (arg p 0)) (enc σ (arg p 1)) (lit (Transcript.role p.name))
      (enc σ (arg p 2)) := by
  have types : ∀ s ∈ ["F_State_C2d","F_State_S3"], Tickets.keyed s = true ∧
      Tickets.track s = true ∧ Tickets.keyStore s = false ∧ Tickets.side s = Transcript.role s ∧
      s ≠ "F_State_C3" := by decide +kernel
  obtain ⟨keyed,active,store,role,notC3⟩ := types p.name (List.contains_iff_mem.mp stage)
  have earlier := Tickets.prior valid layout.input fire p hp active
  rw [Tickets.read_inst] at earlier
  have h := earlier.2 notC3
  simp only [Tickets.entry,Tickets.inst,Tickets.Entry.map,store,Bool.false_eq_true,↓reduceIte,role] at h
  have ticket := h a auth
  change Tickets.Prior ex.trace (tick i) ⟨enc σ (arg p 1),enc σ (arg p 2),lit (Transcript.role p.name),
    enc σ (arg p 3),enc σ (arg p 25)⟩ at ticket
  rw [auth] at ticket
  obtain ⟨⟨xy,shape⟩,_,rhs⟩ := Derivation.chain valid layout.kdf fire p hp keyed
  rw [role,shape] at rhs
  exact ⟨_,_,a,rhs,ticket⟩

theorem classify {i tid actor role peer} (seen : Event ex.trace i tid actor role peer)
    (accept : Finished.Accepts ex.trace) (clean : ¬ Revealed ex peer i) :
    BySignature ex.trace tid actor role peer ∨ ByTicket ex.trace i tid actor role peer := by
  obtain ⟨label,name,a,seen⟩ := seen
  obtain ⟨ep,he,σ,j,fire,time,eq⟩ := Execution.fired_of_action (T := theory T) valid seen
  have validEp : check ep = true := by
    rcases name with rfl | rfl
    · exact List.all_eq_true.mp layout.identity _ he
    · exact List.all_eq_true.mp layout.postAuth _ he
  obtain ⟨p,hp,cases⟩ := List.any_eq_true.mp validEp
  have someCase : ∃ c, source ep.1 ep.2 c p = true := by
    rcases Bool.or_eq_true_iff.mp cases with h | h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  obtain ⟨c,form⟩ := someCase
  simp only [source,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at form
  obtain ⟨⟨⟨stage,sideEq⟩,args⟩,why⟩ := form
  have columns : ep.2.args.map (enc σ) = [tid,actor,role,join peer (join a (lit "auth"))] :=
    congrArg Fact.args eq
  rw [args] at columns
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at columns
  obtain ⟨et,ea,er,pack⟩ := columns
  change lit (side c) = role at er
  rw [show ttPair _ _ = .app "pair" [_,_] from rfl,Transcript.encPair] at pack
  obtain ⟨epc,status⟩ := Transcript.parts pack
  rw [← et,← ea,← er,← epc,time]
  rw [← epc,time] at clean
  rcases why with cert | ⟨inside,same⟩
  · exact .inl (signedBy layout valid fire accept hp stage sideEq cert clean)
  · rw [same] at status
    rw [← sideEq]
    exact .inr (resumed layout valid fire hp inside status)

#tamarin_check_axioms classify
end TLS13Draft21.Peer
