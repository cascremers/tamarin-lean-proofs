import Distribution.Shared.POIDC.PrivateLogin.Sessions
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace POIDC.Login
open Tamarin.Semantics
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev Registration (ctx : Context) (rp d client red : V) := ∃ i σ, Fired ctx.ex i R[16] σ ∧
  rp = P σ "RP" ∧ d = P σ "IdP" ∧ client = P σ "client_id" ∧ red = P σ "redirect_uri_RP"
abbrev TargetClient (ctx : Context) (client : V) := ∃ red, Registration ctx ctx.rp ctx.idp client red

theorem registeredOwner {ctx rp d cl red} (reg : Registration ctx rp d cl red) : HasURI ctx red rp := by
  obtain ⟨i,σ,f,rfl,rfl,rfl,rfl⟩ := reg
  refine ⟨⟨tick i,?_⟩,by rw [rawP f]⟩
  simp only [event,List.map_cons,List.map_nil,rawP f]
  exact (f.firingAt ctx.valid).action R[16].actions[3] (.tail _ (.tail _ (.tail _ (.head _))))

theorem sameClient {ctx a b d cl r s} (x : Registration ctx a d cl r) (y : Registration ctx b d cl s) : a = b := by
  obtain ⟨i,σ,f,rfl,rfl,rfl,rfl⟩ := x
  obtain ⟨j,τ,g,rfl,dEq,cEq,rfl⟩ := y
  have d := congrArg raw dEq
  have c := congrArg raw cEq
  rw [rawP f,rawP g] at d c
  let value := R[16].actions[5].args[0].inst σ
  have ok := deep.built_term (by intro h; contradiction) f.sorted R[16].actions[5].args[0] (by decide +kernel)
  have first := (f.firingAt ctx.valid).action R[16].actions[5] (by decide +kernel)
  have second := (g.firingAt ctx.valid).action R[16].actions[5] (by decide +kernel)
  change ctx.ex.trace.actionOccursAt ⟨"Unique",false,[Q (.app "pair" [pub τ "client_id",pub τ "IdP"])]⟩ (tick j) at second
  rw [← c,← d] at second
  have equal : tick i = tick j := ctx.adm.2 deep.restrictions[0] (List.getElem_mem ..) ctx.θ ctx.ht
    value ok (tick i) (tick j) ⟨first,second⟩
  unfold tick at equal
  have pos : i+1 = j+1 := by exact_mod_cast equal
  have eq := congrArg (fun r : GroundRuleInstance FV PV E =>
    (r.actions[1]?.map Fact.args).getD [] |>.getD 0 (Q (.pub "0".toUTF8))) (sameStep f g (by omega))
  exact congrArg view eq

abbrev KeyOrigin (ctx : Context) (d k : V) := ∃ i σ, Fired ctx.ex i R[15] σ ∧ d = P σ "IdP" ∧ k = F σ "ltk"
abbrev KeyOf (ctx : Context) (d : V) (pk : C) := ∃ i σ, Fired ctx.ex i R[15] σ ∧
  d = P σ "IdP" ∧ pk = Q (.app "pk" [fresh σ "ltk"])

theorem keyDomain {ctx a b k} (left : KeyOrigin ctx a k) (right : KeyOrigin ctx b k) : a = b := by
  obtain ⟨i,σ,f,rfl,x⟩ := left
  obtain ⟨j,τ,g,rfl,y⟩ := right
  have same := congrArg raw (x.symm.trans y)
  rw [rawF f,rawF g] at same
  have equal := sameFr ctx.valid f g (Q (fresh σ "ltk")) (.head _) (by rw [same]; exact .head _)
  have eq := congrArg (fun r : GroundRuleInstance FV PV E =>
    (r.actions.head?.map Fact.args).getD [] |>.getD 0 (Q (.pub "0".toUTF8))) (sameStep f g equal)
  exact congrArg view eq

abbrev binding (rp cl red : V) := V.pair (lit "client_id_binding") (.pair rp (.pair cl red))
abbrev mask (cl rpNonce userNonce : V) := V.digest (.pair cl (.pair rpNonce userNonce))
abbrev tail (aud : V) := V.pair (lit "private_aud") aud

def TailOf (fields aud : V) := fields = tail aud

theorem sameAudience {fields a b : V} (x : TailOf fields a) (y : TailOf fields b) : a = b :=
  (V.pair.inj (x.symm.trans y)).2

theorem maskOwner {cl n u c m v : V} (eq : mask cl n u = mask c m v) : cl = c :=
  (V.pair.inj (V.digest.inj eq)).1

abbrev token (idp uid fields : V) := V.pair (lit "private_id_token")
  (.pair (.pair (lit "iss") idp) (.pair (.pair (lit "sub") uid) fields))

def TargetMask (ctx : Context) (aud : V) := ∃ cl n u, aud = mask cl n u ∧ TargetClient ctx cl
def TargetToken (ctx : Context) (m : V) := ∃ fields aud, m = token ctx.idp ctx.uid fields ∧ TailOf fields aud ∧ TargetMask ctx aud

/-- Publishing an honest signature may authenticate a registered binding. A signature
on the selected user's token for this RP remains inside their authenticated channels. -/
def Safe (ctx : Context) : V → Prop
  | .name _ | .other | .publicKey _ => True
  | .nonce n => AtomOK ctx (.nonce n)
  | .pair a b => Safe ctx a ∧ Safe ctx b
  | .digest x => Safe ctx x
  | .signed m r k => Safe ctx m ∧ Safe ctx r ∧ (KeyOrigin ctx ctx.idp k →
    (∀ rp cl red, m = binding rp cl red → Registration ctx rp ctx.idp cl red) ∧ ¬ TargetToken ctx m)

theorem publicSafe (ctx : Context) {ex i r σ} (f : Fired ex i r σ) (x : String) : Safe ctx (P σ x) := by
  obtain ⟨a,h⟩ := f.sorted ⟨x,.pub⟩
  unfold P pub
  rw [h]
  exact True.intro

theorem freshSafe (ctx : Context) {ex i r σ} (f : Fired ex i r σ) (x : String) :
    Safe ctx (F σ x) ↔ AtomOK ctx (F σ x) := by
  obtain ⟨a,h⟩ := f.sorted ⟨x,.fresh⟩
  unfold F fresh
  rw [h]
  rfl

theorem secondaryPublic {ctx : Context} {i r σ} (f : Fired ctx.ex i r σ) (a b : String)
    (inputs : (r.inst E σ).premises = [⟨"Fr",false,[Q (fresh σ a)]⟩,⟨"Fr",false,[Q (fresh σ b)]⟩])
    (key : marked ctx (Q (fresh σ b)) (r.inst E σ) → Q (fresh σ b) = Q (fresh σ a)) : Safe ctx (F σ b) := by
  apply (freshSafe ctx f b).mpr
  apply (allocation ctx f b (by rw [inputs]; exact .tail _ (.head _))).mpr
  intro h
  exact (f.firingAt ctx.valid).distinctFreshPremises clean (by rw [inputs]; exact .refl _) (key h).symm

theorem noPublicKey {ctx k} (safe : Safe ctx k) (origin : KeyOrigin ctx ctx.idp k) : False := by
  obtain ⟨i,σ,f,whereKey,rfl⟩ := origin
  exact (firstAllocation ctx f "ltk" (.head _) rfl Iff.rfl).mp ((freshSafe ctx f "ltk").mp safe) whereKey.symm

theorem signSafe {ctx m r k} (mOk : Safe ctx m) (rOk : Safe ctx r) (kOk : Safe ctx k) :
    Safe ctx (.signed m r k) := ⟨mOk,rOk,fun key => (noPublicKey kOk key).elim⟩

theorem projections {ctx a} (h : Safe ctx a) : Safe ctx (observe "fst" [a]) ∧ Safe ctx (observe "snd" [a]) := by
  cases a <;> first | exact h | exact ⟨True.intro,True.intro⟩

theorem mangle {ctx a b} (ha : Safe ctx a) (hb : Safe ctx b) : Safe ctx (observe "mangle" [a,b]) := by
  cases a <;> try exact True.intro
  exact ⟨ha.1,hb,ha.2.2⟩

end POIDC.Login
