import External.tls13_draft21.Shared.Authentication.Signed

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Tickets
open Tamarin.Semantics Marks Credentials
open Transcript (arg enc Tr join)
open Signed (ttPair)

def keyStore (s : String) := s == "ClientPSK" || s == "ServerPSK"
def initial (s : String) := ["F_State_C1","F_State_S0","F_State_S1"].contains s
def keyed (s : String) := ["F_State_C2b","F_State_C2c","F_State_C2d","F_State_C3",
    "F_State_S2b","F_State_S2c","F_State_S2d","F_State_S3"].contains s
def middle (s : String) := s == "F_State_C2a" || s == "F_State_S2a"
def track (s : String) := keyStore s || initial s || middle s || keyed s
def side (s : String) :=
  if s == "ClientPSK" || s == "F_State_C1" then "client" else Transcript.role s

structure Entry (α : Type) where
  actor : α
  peer : α
  role : α
  key : α
  status : α

def Entry.map (f : α → β) (e : Entry α) : Entry β :=
  ⟨f e.actor,f e.peer,f e.role,f e.key,f e.status⟩
def entry (p : Fact TheoryTerm) : Entry TheoryTerm :=
  let n := if keyStore p.name then 0 else 1
  ⟨arg p n,arg p (n+1),.pub (side p.name),arg p (n+2),arg p (if n == 0 then 3 else 25)⟩

noncomputable def read (p : G) : Entry Q :=
  let n := if keyStore p.name then 0 else 1
  ⟨Transcript.field p n,Transcript.field p (n+1),lit (side p.name),
    Transcript.field p (n+2),Transcript.field p (if n == 0 then 3 else 25)⟩
noncomputable abbrev inst (σ : Sub) := Entry.map (enc σ)

theorem read_inst (p : Fact TheoryTerm) (σ : Sub) : read (p.inst E σ) = inst σ (entry p) := by
  simp only [read,show (p.inst E σ).name = p.name from rfl,Transcript.atField]
  rfl

def clear (p : Fact TheoryTerm) :=
  let s := (entry p).status
  p.name == "F_State_C3" ||
    (s == ttPair (component s 0) (component s 1) &&
      (component s 1 == .pub "0" || component s 1 == .pub "oob_auth"))
def copied (p f : Fact TheoryTerm) :=
  track p.name && (entry p).actor == (entry f).actor && (entry p).peer == (entry f).peer &&
    (entry p).role == (entry f).role && (entry p).key == (entry f).key &&
    ((p.name != "F_State_C3" && (entry p).status == (entry f).status) || clear f)
def ticket (e : Entry TheoryTerm) (a : Fact TheoryTerm) :=
  let w := arg a 3
  a == ⟨"RPostHS",false,[arg a 0,e.actor,e.role,packed (component w 0) e.key e.peer e.status
    (component (component (component (component w 1) 1) 1) 1)]⟩
def plain (f : Fact TheoryTerm) :=
  let k := (entry f).key
  (k == .pub "0" || k == .var ⟨"res_psk",.fresh⟩) && clear f
def check (r : Rule) (f : Fact TheoryTerm) :=
  !track f.name || plain f || r.premises.any (fun p => copied p f) || r.actions.any (ticket (entry f))

/-- The ticket was issued or accepted after a previous handshake of this same actor. -/
noncomputable def record (e : Entry Q) (tid hs m : Q) :=
  row "RPostHS" [tid,e.actor,e.role,join hs (join e.key (join e.peer (join e.status m)))]
def Prior (tr : Tr) (t : Rat) (e : Entry Q) : Prop :=
  ∃ tid hs m u, tr.actionOccursAt (record e tid hs m) u ∧ u < t
def Early (tr : Tr) (t : Rat) (e : Entry Q) :=
  e.key = lit "0" ∨ (∃ n, e.key = cls (.fresh n)) ∨ ∃ st, Prior tr t {e with status := st}
def ValidTicket (tr : Tr) (t : Rat) (s : String) (e : Entry Q) :=
  Early tr t e ∧ (s ≠ "F_State_C3" → ∀ a, e.status = join a (lit "auth") → Prior tr t e)
def Held (tr : Tr) (i : Nat) (f : G) :=
  track f.name = true → ValidTicket tr (tick i) f.name (read f)

variable {tr : Tr} {i j : Nat} {e : Entry Q}
theorem earlier (lt : i < j) : tick i < tick j := Rat.natCast_lt_natCast.mpr (Nat.succ_lt_succ lt)

theorem shift (lt : i < j) (h : Prior tr (tick i) e) : Prior tr (tick j) e := by
  obtain ⟨t,a,m,u,seen,before⟩ := h
  exact ⟨t,a,m,u,seen,Std.lt_trans before (earlier lt)⟩

private theorem skipped {σ : Sub} {f : Fact TheoryTerm} (reset : clear f = true)
    (ne : f.name ≠ "F_State_C3") (a : Q)
    (same : enc σ (entry f).status = join a (lit "auth")) : False := by
  simp only [clear,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at reset
  obtain ⟨form,tag⟩ := reset.resolve_left ne
  conv at same => lhs; rw [form]
  rw [show ttPair _ _ = .app "pair" [_,_] from rfl, Transcript.encPair] at same
  have eq := (Transcript.parts same).2
  rcases tag with h | h <;> rw [h] at eq
  · exact different (a := "0") (b := "auth") (by decide +kernel) eq
  · exact different (a := "oob_auth") (b := "auth") (by decide +kernel) eq

private theorem copy {σ : Sub} {p f : Fact TheoryTerm}
    (lt : i < j) (valid : Held tr i (p.inst E σ)) (copy : copied p f = true) :
    ValidTicket tr (tick j) f.name (inst σ (entry f)) := by
  simp only [copied,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at copy
  obtain ⟨⟨⟨⟨⟨trackP,a⟩,b⟩,c⟩,d⟩,status⟩ := copy
  have h := valid trackP
  rw [read_inst] at h
  simp only [ValidTicket,Early,inst,Entry.map,a,b,c,d] at h ⊢
  constructor
  · rcases h.1 with z | fresh | ⟨st,hst⟩
    · exact .inl z
    · exact .inr (.inl fresh)
    · exact .inr (.inr ⟨st,shift lt hst⟩)
  · intro non x eq
    rcases status with ⟨prior,same⟩ | reset
    · rw [same] at h
      exact shift lt (h.2 prior x eq)
    · exact (skipped reset non x eq).elim

private theorem initialKey {σ : Sub} {f : Fact TheoryTerm} (sorted : σ.RespectsSorts sig)
    (h : plain f = true) : ValidTicket tr (tick j) f.name (inst σ (entry f)) := by
  simp only [plain,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  refine ⟨?_,fun ne x eq => (skipped h.2 ne x eq).elim⟩
  simp only [Early,inst,Entry.map]
  rcases h.1 with z | raw
  · rw [z]
    exact .inl rfl
  · obtain ⟨n,hn⟩ := sorted ⟨"res_psk",.fresh⟩
    rw [raw]
    exact .inr (.inl ⟨n,congrArg cls hn⟩)

private theorem issued {σ : Sub} {f a : Fact TheoryTerm}
    (lt : i < j) (seen : tr.actionOccursAt (a.inst E σ) (tick i))
    (h : ticket (entry f) a = true) : ValidTicket tr (tick j) f.name (inst σ (entry f)) := by
  have prior : Prior tr (tick j) (inst σ (entry f)) := by
    let w := arg a 3
    let m := component (component (component (component w 1) 1) 1) 1
    refine ⟨enc σ (arg a 0),enc σ (component w 0),enc σ m,tick i,?_,earlier lt⟩
    unfold ticket at h
    rw [beq_iff_eq.mp h] at seen
    simp only [Fact.inst,List.map_cons,List.map_nil,packed,Term.inst_app,Transcript.make] at seen
    exact seen
  exact ⟨.inr (.inr ⟨_,prior⟩),fun _ _ _ => prior⟩

variable {T : Theory} {ex : Exe}

theorem prior (valid : Valid T ex) (layout : (allRules T).all (fun r => r.conclusions.all (check r)) = true)
    {r σ} (fire : Fired T ex j r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises) :
    Held ex.trace j (p.inst E σ) := by
  induction j using Nat.strongRecOn generalizing r σ p with
  | ind j ih =>
    obtain ⟨ep,he,τ,i,lt,made,same⟩ := fire.origin valid p hp
    obtain ⟨q,hq,mem⟩ := List.mem_flatMap.mp he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
    rw [← same]
    intro active
    rw [read_inst]
    have chk := List.all_eq_true.mp (List.all_eq_true.mp layout q hq) f (List.mem_filter.mp hf).1
    change track f.name = true at active
    simp only [check,active,Bool.not_true,Bool.false_or,Bool.or_eq_true,List.any_eq_true] at chk
    rcases chk with (first | ⟨x,hx,cop⟩) | ⟨a,ha,post⟩
    · exact initialKey made.sorted first
    · exact copy lt (ih i lt made x hx) cop
    · exact issued lt ((made.firingAt valid).action a ha) post

#tamarin_check_axioms prior
end TLS13Draft21.Tickets
