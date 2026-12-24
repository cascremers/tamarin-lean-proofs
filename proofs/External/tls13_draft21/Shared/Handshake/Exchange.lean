import External.tls13_draft21.Shared.Handshake.Hellos

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Exchange
open Tamarin.Semantics Marks Credentials Hellos
open Transcript (enc arg field join start left right)
open Signed (ttPair)
open Weights (pow)

def client (name : String) := name == "F_State_C1" || Transcript.role name == "client"
def slot (c : Bool) := if c then 10 else 11
noncomputable def sent (c : Bool) (a b : Q) := if c then clientShare a else serverShare b
noncomputable def received (c : Bool) (a b : Q) := sent (!c) a b

def PublicShare (y x : Q) := ∃ g : PV, y = pow (cls (.pub g)) x
def Connects (c : Bool) (a b x xy : Q) :=
  mode b ≠ lit "0" → PublicShare (sent c a b) x ∧ xy = pow (received c a b) x
def Opened (c : Bool) (m key x xy : Q) :=
  ∃ a b, Prefix a b m ∧ mode b = key ∧ Connects c a b x xy
def Good (f : G) :=
  (start f.name = true → clientShare (field f 4) = field f 12 ∧
    (client f.name = true → PublicShare (field f 12) (field f 10))) ∧
  (Tickets.middle f.name = true → Opened (client f.name) (field f 4) (field f 15)
    (field f (slot (client f.name))) (field f 14))

def power (a x : TheoryTerm) : TheoryTerm := .app "exp" [a,x]
def publicPower (y x : TheoryTerm) := match y with
  | .app f [.var g,z] => f.text == "exp" && g.sort == MSort.pub && z == x
  | _ => false
def first (f : Fact TheoryTerm) :=
  clientCheck (arg f 4) (arg f 12) && (!client f.name || publicPower (arg f 12) (arg f 10))
def uses (p f : Fact TheoryTerm) :=
  start p.name && client p.name == client f.name && arg p 4 == left (arg f 4) &&
    arg p 12 == arg f 12 && (arg f 15 == .pub "0" ||
      (if client f.name then arg p 10 == arg f 10 && arg f 14 == power (arg f 13) (arg f 10)
       else publicPower (arg f 13) (arg f 11) && arg f 14 == power (arg f 12) (arg f 11)))
def next (r : Rule) (f : Fact TheoryTerm) :=
  let m := arg f 4
  let s := Transcript.right (Transcript.right m)
  m == ttPair (left m) (ttPair (.pub "2") s) && serverCheck s (arg f 13) (arg f 15) &&
  r.premises.any (fun p => uses p f)
def check (r : Rule) (f : Fact TheoryTerm) :=
  (!start f.name || first f) && (!Tickets.middle f.name || next r f)
def checked (r : Rule) := (r.conclusions ++ r.actions).all (check r)

theorem encPow (σ : Sub) (g x : TheoryTerm) :
    enc σ (power g x) = pow (enc σ g) (enc σ x) := Fields.applied "exp" [g.inst σ,x.inst σ]

private theorem isShare {σ : Sub} (sorted : σ.RespectsSorts sig) {y x}
    (ok : publicPower y x = true) : PublicShare (enc σ y) (enc σ x) := by
  unfold publicPower at ok
  split at ok
  · rename_i f g z
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨name,sort⟩,rfl⟩ := ok
    have d := sorted g
    rw [sort] at d
    obtain ⟨b,hb⟩ := d
    refine ⟨b,?_⟩
    have eq : f = "exp" := by cases f; simp_all [FunctionSymbolName.text]
    rw [eq]
    exact (encPow σ (.var g) _).trans (congrArg (fun q => pow q _) (congrArg cls hb))
  · contradiction

theorem step {r : Rule} {σ : Sub} (sorted : σ.RespectsSorts sig)
    (pre : ∀ p ∈ r.premises, Good (p.inst E σ))
    {f} (ok : check r f = true) : Good (f.inst E σ) := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at ok
  simp only [Good,Transcript.atField,show (f.inst E σ).name = f.name from rfl]
  constructor
  · intro active
    have h := ok.1.resolve_left (by simp [active])
    simp only [first,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
    exact ⟨clientRead σ h.1,fun c => isShare sorted (h.2.resolve_left (by simp [c]))⟩
  intro active
  have h := ok.2.resolve_left (by simp [active])
  simp only [next,uses,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at h
  obtain ⟨⟨shape,server⟩,p,mem,⟨⟨⟨init,same⟩,msg⟩,gx⟩,key⟩ := h
  have clientData := (pre p mem).1 init
  simp only [Transcript.atField,show (p.inst E σ).name = p.name from rfl,same,gx] at clientData
  obtain ⟨k,read⟩ := serverRead σ server
  refine ⟨enc σ (arg p 4),_,?_,k,?_⟩
  · conv => arg 3; rw [shape]
    rw [msg]
    simp only [ttPair,Transcript.encPair]
    exact Prefix.start
  intro nonzero
  have activeKey := key.resolve_left (fun eq => nonzero (k.trans (congrArg (enc σ) eq)))
  have readY := read (fun h => nonzero (k.trans h))
  cases hClient : client f.name
  · simp only [hClient,Bool.false_eq_true,ite_false,Bool.and_eq_true,beq_iff_eq] at activeKey
    change PublicShare (serverShare _) _ ∧ _ = pow (clientShare _) _
    rw [readY,clientData.1,activeKey.2,encPow]
    exact ⟨isShare sorted activeKey.1,rfl⟩
  · simp only [hClient,ite_true,Bool.and_eq_true,beq_iff_eq] at activeKey
    change PublicShare (clientShare _) _ ∧ _ = pow (serverShare _) _
    rw [clientData.1,readY,activeKey.2,encPow]
    have right := clientData.2 hClient
    rw [activeKey.1] at right
    exact ⟨right,rfl⟩

theorem opened {T : Theory} {ex : Exe} (valid : Valid T ex) (layout : (allRules T).all checked = true)
    {i r σ} (fire : Fired T ex i r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises)
    (middle : Tickets.middle p.name = true) :
    Opened (client p.name) (enc σ (arg p 4)) (enc σ (arg p 15))
      (enc σ (arg p (slot (client p.name)))) (enc σ (arg p 14)) := by
  have good := Execution.Fired.premise_invariant (T := theory T) valid Good (by
    intro j q τ here mem pre f hf
    exact step here.sorted pre (List.all_eq_true.mp (List.all_eq_true.mp layout q mem) f hf)) fire p hp
  have h := good.2 middle
  simp only [Transcript.atField] at h
  exact h

#tamarin_check_axioms opened
end TLS13Draft21.Exchange
