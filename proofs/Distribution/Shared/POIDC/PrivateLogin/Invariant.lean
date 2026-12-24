import Distribution.Shared.POIDC.PrivateLogin.Evidence

namespace POIDC.Login
open Tamarin.Semantics
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def state (ctx : Context) (i : Nat) (f : GFact FV PV E) : Prop :=
  match f.name,f.args with
  | "Pk",[d,k] => KeyOf ctx (view d) k ∧ Safe ctx (view k)
  | _,_ => match f.name,f.args.map view with
    | "K",[x] | "In",[x] | "Out",[x] => Safe ctx x
    | "Ltk",[d,k] => KeyOrigin ctx d k ∧ (Safe ctx k ↔ d ≠ ctx.idp)
    | "User_registration_at_IdP",[u,d,c,uid] => Credential ctx u d c uid
    | "St_Browser_Init",[b,u] => Browser ctx b u
    | "St_Browser_Session",[b,d,s] => Session ctx b d s
    | "Adversary_Session_TLS",[_,_,s] => AdversarySession ctx s
    | "St_RP_Registered",[rp,d,cl,red,m,sig] =>
      Registration ctx rp d cl red ∧ Safe ctx m ∧ Safe ctx sig
    | "St_RP_1",[rp,d,cl,red,_,_] => Registration ctx rp d cl red
    | "Uri_belongs_to",[a,d] => HasURI ctx a d
    | "St_User_1",[u,_,d,rp] => Start ctx u rp d i
    | "Client_to_Server_TLS",[s,d,m] => Client ctx s d m
    | "Server_to_Client_TLS",[d,s,m] => Server ctx d s m
    | "User_InputTo_Browser",[u,_,m] => Input ctx u m
    | "St_Browser_1",[_,n,m,d] => Safe ctx n ∧ CheckedBinding ctx d m
    | "St_Browser_2",[_,m,d,n,a] => Safe ctx n ∧ BoundMask ctx d m a
    | _,_ => True

theorem later {i j : Nat} (h : i < j) : tick i < tick j := by
  unfold tick
  exact_mod_cast Nat.succ_lt_succ h


theorem step (ctx : Context) {i j : Nat} {r : Rule} {σ : GS} (f : Fired ctx.ex i r σ)
    (hi : i < ctx.finish) (hr : r ∈ R ++ [freshRule])
    (pre : ∀ p ∈ r.premises, state ctx i (p.inst E σ))
    (c : Fact TheoryTerm) (hc : c ∈ r.conclusions) (ij : i < j) : state ctx j (c.inst E σ) := by
  change r ∈ [R[0], R[1], R[2], R[3], R[4], R[5], R[6], R[7], R[8], R[9], R[10], R[11], R[12], R[13], R[14], R[15], R[16], R[17], R[18], R[19], R[20], R[21], R[22], R[23], R[24], R[25], R[26], R[27], R[28], R[29], R[30], R[31], R[32], R[33], R[34], R[35], R[36], R[37], freshRule] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil hc).elim
    | obtain rfl | hc := List.mem_cons.mp hc
    | exact True.intro
  · -- reSign
    have a : Safe ctx (.pair (v (msg σ "sk1")) (v (msg σ "r1"))) := (pre _ (.head _))
    have b : Safe ctx (.signed (v (msg σ "m")) (v (msg σ "r2")) (v (msg σ "sk2"))) := (pre _ (.tail _ (.head _)))
    exact signSafe b.1 a.2 a.1
  · -- Get_pk
    exact (pre _ (.head _)).2
  · -- Init_Browser
    change Browser ctx (F σ "browserID") (P σ "User")
    refine ⟨tick i,?_⟩
    simp only [event,List.map_cons,List.map_nil,rawP f,rawF f]
    exact (f.firingAt ctx.valid).action R[2].actions[1] (.tail _ (.head _))
  · -- Browser_Performs_User_Action
    exact perform (pre _ (.head _))
  · -- Browser_Redirects_To_URI
    exact redirect (s := F σ "browser_ID_TLS1") (d := P σ "Server1") (uri := P σ "uri") (pre _ (.head _))
  · -- Init_TLS_Session
    exact ⟨i,σ,f,rfl,rfl,rfl⟩
  · -- Init_Adversary_TLS_Session
    exact ⟨i,σ,f,rfl⟩
  · -- Send_Adversary_TLS
    exact Client.safe (pre _ (.tail _ (.head _)))
  · -- Receive_Adversary_TLS
    exact adversaryReceives (d := P σ "Server") (s := v (msg σ "browser_ID_TLS")) (pre _ (.tail _ (.head _))) (pre _ (.head _))
  · -- Compromised_IdP_leaks_Signing_Key
    apply (pre _ (.tail _ (.head _))).2.mpr
    change P σ "IdP" ≠ ctx.idp
    intro e
    apply ctx.idpOK
    refine ⟨tick i,?_⟩
    rw [← e]
    simp only [event,List.map_cons,List.map_nil,rawP f]
    exact (f.firingAt ctx.valid).action R[10].actions[0] (.head _)
  · -- Compromised_Server_receives
    apply leak (s := F σ "browser_ID_TLS") (d := P σ "Server") (pre _ (.head _))
    refine ⟨tick i,?_⟩
    simp only [event,List.map_cons,List.map_nil,rawP f]
    exact (f.firingAt ctx.valid).action R[11].actions[2] (.tail _ (.tail _ (.head _)))
  · -- Compromised_Server_sends
    exact Server.safe (pre _ (.tail _ (.head _)))
  · -- User_registers_at_IdP
    refine ⟨(freshSafe ctx f "userSecret").trans (firstAllocation ctx f "userSecret" (.head _) rfl Iff.rfl),tick i,?_⟩
    change event ctx.ex "UserID_belongs_To" [P σ "userID",P σ "User",P σ "IdP"] _
    simp only [event,List.map_cons,List.map_nil,rawP f]
    exact (f.firingAt ctx.valid).action R[13].actions[1] (.tail _ (.head _))
  · -- Adversary_registers_at_IdP
    refine ⟨(freshSafe ctx f "userSecretAdv").trans (firstAllocation ctx f "userSecretAdv" (.head _) rfl Iff.rfl),tick i,?_⟩
    change event ctx.ex "UserID_belongs_To" [P σ "userID",P σ "Adversary",P σ "IdP"] _
    simp only [event,List.map_cons,List.map_nil,rawP f]
    exact (f.firingAt ctx.valid).action R[14].actions[0] (.head _)
  · -- Adversary_registers_at_IdP
    apply (freshSafe ctx f "userSecretAdv").mpr
    apply (firstAllocation ctx f "userSecretAdv" (.head _) rfl Iff.rfl).mpr
    intro h
    have u : P σ "userID" = ctx.uid := h.2
    apply ctx.noAdv
    refine ⟨tick i,?_⟩
    rw [← u]
    simp only [event,List.map_cons,List.map_nil,rawP f]
    exact (f.firingAt ctx.valid).action R[14].actions[1] (.tail _ (.head _))
  · -- Initialization_IdP
    exact ⟨⟨i,σ,f,rfl,rfl⟩,(freshSafe ctx f "ltk").trans (firstAllocation ctx f "ltk" (.head _) rfl Iff.rfl)⟩
  · -- Initialization_IdP
    exact ⟨⟨i,σ,f,rfl,rfl⟩,True.intro⟩
  · -- Registration_RP
    have reg : Registration ctx (P σ "RP") (P σ "IdP") (P σ "client_id") (P σ "redirect_uri_RP") :=
      ⟨i,σ,f,rfl,rfl,rfl,rfl⟩
    have ok : Safe ctx (binding (P σ "RP") (P σ "client_id") (P σ "redirect_uri_RP")) :=
      ⟨True.intro,publicSafe ctx f "RP",publicSafe ctx f "client_id",publicSafe ctx f "redirect_uri_RP"⟩
    have sig := registerSignature reg (k := F σ "ltk") (pre _ (.tail _ (.head _))).1 ok
    exact ⟨ok,sig⟩
  · -- Registration_RP
    have reg : Registration ctx (P σ "RP") (P σ "IdP") (P σ "client_id") (P σ "redirect_uri_RP") :=
      ⟨i,σ,f,rfl,rfl,rfl,rfl⟩
    have ok : Safe ctx (binding (P σ "RP") (P σ "client_id") (P σ "redirect_uri_RP")) :=
      ⟨True.intro,publicSafe ctx f "RP",publicSafe ctx f "client_id",publicSafe ctx f "redirect_uri_RP"⟩
    have sig := registerSignature reg (k := F σ "ltk") (pre _ (.tail _ (.head _))).1 ok
    exact ⟨reg,ok,sig⟩
  · -- Registration_RP
    have reg : Registration ctx (P σ "RP") (P σ "IdP") (P σ "client_id") (P σ "redirect_uri_RP") :=
      ⟨i,σ,f,rfl,rfl,rfl,rfl⟩
    exact registeredOwner reg
  · -- User_starts_Session
    change Start ctx (P σ "User") (P σ "RP") (P σ "IdP") j
    refine ⟨tick i,?_,later ij⟩
    simp only [event,List.map_cons,List.map_nil,rawP f]
    exact (f.firingAt ctx.valid).action R[17].actions[1] (.tail _ (.head _))
  · -- User_starts_Session
    exact Input.action ⟨True.intro,publicSafe ctx f "IdP"⟩
  · -- AuthRequest_RP
    have reg := (pre _ (.tail _ (.tail _ (.head _))))
    exact Server.safe ⟨True.intro,⟨True.intro,reg.2.1⟩,⟨True.intro,reg.2.2⟩,
      ⟨True.intro,(freshSafe ctx f "rp_nonce").mpr ((allocation ctx f "rp_nonce" (.tail _ (.tail _ (.tail _ (.head _))))).mpr (fun h => h))⟩,True.intro,publicSafe ctx f "IdP"⟩
  · -- AuthRequest_RP
    exact (pre _ (.tail _ (.tail _ (.head _)))).1
  · -- Browser_POIDC_Show_Consent_Dialogue
    let bind := binding (P σ "RPFromBinding") (v (msg σ "clientID")) (v (msg σ "redirect_uri_RP"))
    have sent : Server ctx (P σ "RP") (F σ "browser_ID_TLS_RP")
        (offer bind (v (msg σ "binding_sig")) (v (msg σ "rp_nonce")) (P σ "IdP")) := (pre _ (.head _))
    obtain ⟨r,k,eq,origin⟩ := verified (deep.built_term (by intro h; contradiction) f.sorted R[19].actions[1].args[0] (by decide +kernel)) (deep.built_term (by intro h; contradiction) f.sorted R[19].actions[1].args[3] (by decide +kernel)) (deep.built_term (by intro h; contradiction) f.sorted R[19].actions[1].args[4] (by decide +kernel)) (pre _ (.tail _ (.tail _ (.tail _ (.head _))))).1 ((f.firingAt ctx.valid).action R[19].actions[1] (.tail _ (.head _))) (a := lit "client_id_binding") (by rfl)
    exact ⟨(allowedOffer sent).2.2,checked sent eq origin⟩
  · -- User_Gives_Consent
    apply Input.consent
    refine ⟨tick i,?_,later hi,(pre _ (.tail _ (.head _)))⟩
    change event ctx.ex "UserGivesConsent" [P σ "User",P σ "RP",P σ "IdP"] _
    simp only [event,List.map_cons,List.map_nil,rawP f]
    exact (f.firingAt ctx.valid).action R[20].actions[0] (.head _)
  · -- Browser_POIDC_Auth_at_IdP_and_Send_AuthRequest
    apply authenticate (rp := P σ "RPFromBinding") (red := P σ "redirect_uri_RP") (pre _ (.head _)) (pre _ (.tail _ (.head _))) (pre _ (.tail _ (.tail _ (.head _)))) (pre _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (pre _ (.tail _ (.tail _ (.tail _ (.head _))))).2 (publicSafe ctx f "userID")
    exact ⟨publicSafe ctx f "client_id",(pre _ (.tail _ (.tail _ (.tail _ (.head _))))).1,(freshSafe ctx f "user_nonce").mpr ((allocation ctx f "user_nonce" (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).mpr (fun h => h))⟩
  · -- Browser_POIDC_Auth_at_IdP_and_Send_AuthRequest
    exact ⟨(freshSafe ctx f "user_nonce").mpr ((allocation ctx f "user_nonce" (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).mpr (fun h => h)),bound (pre _ (.tail _ (.tail _ (.tail _ (.head _))))).2⟩
  · -- Browser_POIDC_Auth_at_IdP_and_Send_AuthRequest
    exact (freshSafe ctx f "user_nonce").mpr ((allocation ctx f "user_nonce" (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).mpr (fun h => h))
  · -- Authentication_Response_IdP
    exact issue (u := P σ "User") (cred := F σ "userSecret") (pre _ (.head _)) (pre _ (.tail _ (.head _))) rfl (fun a => ⟨True.intro,a⟩) (publicSafe ctx f "IdP") (publicSafe ctx f "userID")
  · -- Browser_POIDC_Send_IdToken_to_URI_from_Binding
    exact forward (d := P σ "IdP") (s := F σ "browser_ID_TLS_IdP") (red := P σ "redirect_uri_RP")
      (owner := P σ "RPFromBinding") (cl := P σ "client_id") (pre _ (.head _)) (pre _ (.tail _ (.head _))) (pre _ (.tail _ (.tail _ (.tail _ (.head _))))) (pre _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) rfl (pre _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))).2 (pre _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))).1
  · -- Out
    exact (pre _ (.head _))
  · -- In
    exact (pre _ (.head _))
  · -- FreshK
    exact (freshSafe ctx f "x").mpr ((allocation ctx f "x" (.head _)).mpr (fun h => h))
  · -- PubK
    exact publicSafe ctx f "x"
  · -- App_pair
    exact ⟨(pre _ (.head _)),(pre _ (.tail _ (.head _)))⟩
  · -- App_fst
    exact (projections (a := v (msg σ "x1")) (pre _ (.head _))).1
  · -- App_snd
    exact (projections (a := v (msg σ "x1")) (pre _ (.head _))).2
  · -- App_h
    exact (pre _ (.head _))
  · -- App_sign_u
    exact signSafe (pre _ (.head _)) (pre _ (.tail _ (.head _))) (pre _ (.tail _ (.tail _ (.head _))))
  · -- App_mangle
    exact mangle (a := v (msg σ "x1")) (b := v (msg σ "x2")) (pre _ (.head _)) (pre _ (.tail _ (.head _)))

open Execution in
theorem prior (ctx : Context) {i : Nat} (hi : i < ctx.ex.seq.length) (upto : i < ctx.finish) :
    ∀ p ∈ ctx.ex.seq[i].1.conclusions, ∀ j > i, state ctx j p := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    obtain ⟨r,hr,σ,sorted,eq⟩ := followsSteps_instance ctx.valid.2.1 hi
    have pre (p : Fact TheoryTerm) (hp : p ∈ r.premises) : state ctx i (p.inst E σ) := by
      have prem : p.inst E σ ∈ ctx.ex.seq[i].1.premises := eq ▸ List.mem_map_of_mem hp
      rcases earlier_conclusion ctx.valid.2.1 _ hi prem with empty | ⟨k,hk,mem⟩
      · rw [ctx.valid.1] at empty
        exact (Multiset.not_toSet_empty _ empty).elim
      · exact ih k hk (by omega) (by omega) _ mem i hk
    intro p hp j ij
    rw [eq] at hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact step ctx ⟨sorted,hi,eq⟩ upto hr pre q hq ij

theorem finalPremise (ctx : Context) {σ : GS} (f : Fired ctx.ex ctx.finish R[24] σ)
    (p : Fact TheoryTerm) (hp : p ∈ R[24].premises) :
    state ctx ctx.finish (p.inst E σ) := by
  have prem : p.inst E σ ∈ (ctx.ex.seq[ctx.finish]'(f.within)).1.premises :=
    f.same ▸ List.mem_map_of_mem hp
  rcases Execution.earlier_conclusion ctx.valid.2.1 _ f.within prem with empty | ⟨i,hi,mem⟩
  · rw [ctx.valid.1] at empty
    exact (Multiset.not_toSet_empty _ empty).elim
  · exact prior ctx (Nat.lt_trans hi f.within) hi _ mem _ hi

end POIDC.Login
