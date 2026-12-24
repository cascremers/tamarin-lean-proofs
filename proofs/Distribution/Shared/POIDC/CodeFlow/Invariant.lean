import Distribution.Shared.POIDC.CodeFlow.Messages

namespace OIDC_CodeFlow_no_ClientSecret.Login
open Tamarin.Semantics
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def Registered (ctx : Context) (u d sec uid : V) :=
  (Safe ctx sec ↔ ¬ (d = ctx.idp ∧ uid = v ctx.uid)) ∧
  (d = ctx.idp → uid = v ctx.uid → Account ctx u)

def Challenged (ctx : Context) (rp d u uid red n : V) :=
  HasURI ctx red rp ∧ (Safe ctx n ↔ ¬ wanted ctx rp d uid) ∧
  (wanted ctx rp d uid → Account ctx u)

def Issued (ctx : Context) (rp d uid red code : V) :=
  HasURI ctx red rp ∧ (Safe ctx code ↔ ¬ wanted ctx rp d uid)

def state (ctx : Context) (i : Nat) (f : GFact FV PV E) : Prop :=
  match f.name, f.args.map view with
  | "K", [x] | "In", [x] | "Out", [x] | "Pk", [_,x] | "Ltk", [_,x] => Safe ctx x
  | "AdversaryAction", _ => False
  | "User_registration_at_IdP", [u,d,x,uid] => Registered ctx u d x uid
  | "St_Browser_Init", [b,u] => Browser ctx b u
  | "St_Browser_Session", [b,d,s] => Front ctx b d s
  | "Adversary_Session_TLS", [b,d,s] => AdversarySession ctx b d s
  | "St_Client_Session", [a,d,s] => Back ctx a d s
  | "Uri_belongs_to", [red,rp] | "St_RP_Registered", [rp,_,_,red,_,_] |
    "St_RP_1", [rp,_,_,red,_,_] | "St_IdP_1", [_,rp,_,_,red,_,_] |
    "St_IdP_1", [_,rp,_,_,_,red,_,_] => HasURI ctx red rp
  | "St_RP_Registered", [rp,_,_,sec,red,_,_] | "St_RP_1", [rp,_,_,_,sec,red,_,_] =>
    HasURI ctx red rp ∧ Safe ctx sec
  | "St_User_1", [u,_,d,rp] | "St_User_2", [u,_,d,rp,_] => Start ctx u rp d (tick i)
  | "Client_to_Server_TLS", [s,d,m] => Client ctx (tick i) s d m
  | "Server_to_Client_TLS", [d,s,m] => Server ctx (tick i) d s m
  | "User_InputTo_Browser", [u,_,m] => Input ctx (tick i) u m
  | "Browser_Shows_User", [_,_,d,m] => Shown ctx d m
  | "St_IdP_2", [d,rp,_,_,red,_,_,u,_,uid,n] |
    "St_IdP_2", [d,rp,_,_,_,red,_,_,u,_,uid,n] => Challenged ctx rp d u uid red n
  | "St_IdP_3", [d,rp,_,_,red,_,_,_,uid,_,c] |
    "St_IdP_3", [d,rp,_,_,_,red,_,_,_,uid,_,c] => Issued ctx rp d uid red c
  | "St_RP_2", [rp,d,_,_,_,_,_,_,s] |
    "St_RP_2", [rp,d,_,_,_,_,_,_,_,s] => Back ctx rp d s
  | _, _ => True

theorem later {i j : Nat} (h : i < j) : tick i < tick j := by
  unfold tick
  exact_mod_cast Nat.succ_lt_succ h

private theorem fromRegistration {ctx : Context} {i r σ} (f : Fired ctx.ex i r σ)
    (user : String) (reg : ⟨"UserID_belongs_To",false,[Q (pub σ "userID"),Q (pub σ user),Q (pub σ "IdP")]⟩ ∈
      (r.inst E σ).actions) (d : P σ "IdP" = ctx.idp) (u : P σ "userID" = v ctx.uid) : Account ctx (P σ user) := by
  refine ⟨tick i,?_⟩
  have uid : Q (pub σ "userID") = Q ctx.uid :=
    (messageClass _).symm.trans ((congrArg (fun x => Q (message x)) u).trans (messageClass _))
  rw [← uid,← d,rawP f,rawP f]
  exact ⟨i+1,rfl,⟨by omega,by simp only [Execution.trace,traceOf_length]; have := f.within; omega⟩,
    (traceOf_at ctx.ex.seq (by omega) (by have := f.within; omega) _).mpr (f.same ▸ reg)⟩

set_option hygiene false in
local macro "outputs" : tactic => `(tactic| repeat' first
  | exact (List.not_mem_nil hc).elim
  | obtain rfl | hc := List.mem_cons.mp hc)

theorem step (ctx : Context) {i j : Nat} {r : Rule} {σ : GS} (f : Fired ctx.ex i r σ)
    (hi : i < ctx.finish) (hr : r ∈ R ++ [freshRule]) (pre : ∀ p ∈ r.premises, state ctx i (p.inst E σ))
    (c : Fact TheoryTerm) (hc : c ∈ r.conclusions) (ij : i < j) : state ctx j (c.inst E σ) := by
  change r ∈ [R[0], R[1], R[2], R[3], R[4], R[5], R[6], R[7], R[8], R[9], R[10], R[11], R[12], R[13], R[14], R[15], R[16], R[17], R[18], R[19], R[20], R[21], R[22], R[23], R[24], R[25], R[26], R[27], R[28], R[29], R[30], R[31], R[32], R[33], R[34], R[35], R[36], R[37], R[38], R[39], R[40], R[41], R[42], R[43], freshRule] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- reSign
    outputs
    have a : Safe ctx (.pair (v (msg σ "sk1")) (v (msg σ "r1"))) := pre _ (.head _)
    have b : Safe ctx (.signed (v (msg σ "m")) (v (msg σ "r2")) (v (msg σ "sk2"))) := pre _ (.tail _ (.head _))
    exact ⟨b.1,a.2,a.1⟩
  · -- Get_pk
    outputs
    exact pre _ (.head _)
  · -- Hello_Browser_TLS
    outputs
    exact .inl ⟨i,σ,f,rfl,rfl,rfl⟩
  · -- Hello_Client_TLS
    outputs
    exact ⟨i,σ,f,rfl,rfl,rfl⟩
  · -- Hello_Server_TLS_with_Server
    outputs
    trivial
  · -- Hello_Server_TLS_with_Browser
    outputs
    trivial
  · -- Init_Adversary_TLS_Session
    outputs
    · exact .inr ⟨i,σ,f,rfl,rfl,rfl⟩
    · exact ⟨i,σ,f,rfl,rfl,rfl⟩
  · -- Send_Adversary_TLS
    outputs
    exact Client.external (separateFront (.inr (pre _ (.head _)))) (pre _ (.tail _ (.head _)))
  · -- Receive_Adversary_TLS
    outputs
    exact False.elim (pre _ (.tail _ (.tail _ (.head _))))
  · -- Browser_Redirects_to_name
    outputs
    exact perform (pre _ (.head _)) (pre _ (.tail _ (.head _))) (pre _ (.tail _ (.tail _ (.head _)))) (Std.le_of_lt (later ij))
  · -- Browser_Redirects_to_uri
    outputs
    exact follow (pre _ (.head _)) (pre _ (.tail _ (.head _))) (pre _ (.tail _ (.tail _ (.head _)))) (pre _ (.tail _ (.tail _ (.tail _ (.head _))))) (Std.le_of_lt (later ij))
  · -- Browser_Shows
    outputs
    exact present (pre _ (.head _))
  · -- Compromised_IdP_leaks_Signing_Key
    outputs
    exact pre _ (.tail _ (.head _))
  · -- Compromised_Server_receives
    outputs
    refine clientLeak (s := F σ "browser_ID_TLS") (d := P σ "Server") (pre _ (.head _)) ⟨tick i,?_⟩
    simp only [event,List.map_cons,List.map_nil,rawP f]
    exact (f.firingAt ctx.valid).action R[13].actions[2] (.tail _ (.tail _ (.head _)))
  · -- Compromised_Server_sends
    outputs
    refine Server.compromised ⟨tick i,?_⟩ (pre _ (.tail _ (.head _)))
    change event ctx.ex "Is_Compromised" [P σ "Server"] (tick i)
    simp only [event,List.map_cons,List.map_nil,rawP f]
    exact (f.firingAt ctx.valid).action R[14].actions[1] (.tail _ (.head _))
  · -- Compromised_Client_sends
    outputs
    refine Client.external (fun targetBack => ?_) (pre _ (.head _))
    have client := (sameBack (pre _ (.tail _ (.head _))) targetBack).1
    apply ctx.rpOK
    refine ⟨tick i,?_⟩
    rw [← client]
    change event ctx.ex "Is_Compromised" [P σ "Client"] (tick i)
    simp only [event,List.map_cons,List.map_nil,rawP f]
    exact (f.firingAt ctx.valid).action R[15].actions[1] (.tail _ (.head _))
  · -- Compromised_Client_receives
    outputs
    exact serverLeak (pre _ (.head _)) (pre _ (.tail _ (.head _)))
  · -- Init_Browser
    outputs
    exact ⟨i,σ,f,rfl,rfl⟩
  · -- User_registers_at_IdP
    outputs
    exact ⟨(allocation ctx f "userSecret" (.head _)),fromRegistration f "User" (.head _)⟩
  · -- Adversary_registers_at_IdP
    outputs
    · exact ⟨(allocation ctx f "userSecretAdv" (.head _)),fromRegistration f "Adversary" (.head _)⟩
    · apply (allocation ctx f "userSecretAdv" (.head _)).mpr
      intro hit
      have uid : P σ "userID" = v ctx.uid := hit.2
      have eq := (messageClass _).symm.trans ((congrArg (fun x => Q (message x)) uid).trans (messageClass _))
      apply ctx.noAdv (tick i)
      rw [← eq]
      exact (f.firingAt ctx.valid).action R[19].actions[1] (.tail _ (.head _))
  · -- Initialization_IdP
    have owns (uri : String) (eventAt : ⟨"UriBelongsTo", false, [Q (pub σ uri),Q (pub σ "IdP")]⟩ ∈ (R[20].inst E σ).actions) :
        HasURI ctx (P σ uri) (P σ "IdP") := by
      refine ⟨⟨tick i,?_⟩,by rw [rawP f]⟩
      simp only [event,List.map_cons,List.map_nil,rawP f]
      exact ⟨i+1,rfl,⟨by omega,by simp only [Execution.trace,traceOf_length]; have := f.within; omega⟩,
        (traceOf_at ctx.ex.seq (by omega) (by have := f.within; omega) _).mpr (f.same ▸ eventAt)⟩
    outputs
    all_goals first
      | exact True.intro
      | exact ⟨publicSafe ctx f "authEP_uri_IdP", publicSafe ctx f "tokenEP_uri_IdP"⟩
      | exact owns "authEP_uri_IdP" (.tail _ (.head _))
      | exact owns "tokenEP_uri_IdP" (.tail _ (.tail _ (.head _)))
      | exact (allocation ctx f "ltk" (.head _)).mpr (fun h => h)
  · -- Registration_RP
    have owns : HasURI ctx (P σ "redirect_uri_RP") (P σ "RP") := by
      refine ⟨⟨tick i,?_⟩,by rw [rawP f]⟩
      simp only [event,List.map_cons,List.map_nil,rawP f]
      exact (f.firingAt ctx.valid).action R[21].actions[3] (.tail _ (.tail _ (.tail _ (.head _))))
    outputs
    all_goals first
      | exact owns
      | exact ⟨publicSafe ctx f "client_id", publicSafe ctx f "redirect_uri_RP"⟩
      | exact ⟨owns,(allocation ctx f "client_Secret" (.tail _ (.head _))).mpr (fun h => h)⟩
  · -- User_starts_Session
    outputs
    · change Start ctx (P σ "User") (P σ "RP") (P σ "IdP") (tick j)
      refine ⟨tick i,?_,later ij⟩
      simp only [event,List.map_cons,List.map_nil,rawP f]
      exact (f.firingAt ctx.valid).action R[22].actions[1] (.tail _ (.head _))
    · exact Input.safe ⟨True.intro,publicSafe ctx f "IdP"⟩
  · -- AuthRequest_RP
    outputs
    · exact Server.send ⟨True.intro,publicSafe ctx f "authEP_uri_IdP",True.intro,publicSafe ctx f "client_id",publicSafe ctx f "redirect_uri_RP",publicSafe ctx f "authEP_uri_IdP"⟩
    · exact pre _ (.tail _ (.tail _ (.head _)))
  · -- AuthRequest_IdP
    outputs
    · first | exact pre _ (.tail _ (.tail _ (.head _))) | exact (pre _ (.tail _ (.tail _ (.head _)))).1
    · exact Server.showMsg ⟨True.intro,True.intro,publicSafe ctx f "IdP"⟩
  · -- User_Authenticates
    outputs
    · have reg : Registered ctx (P σ "User") (P σ "IdP") (F σ "userSecret") (P σ "userID") := pre _ (.tail _ (.tail _ (.head _)))
      by_cases who : P σ "IdP" = ctx.idp ∧ P σ "userID" = v ctx.uid
      · change Input ctx (tick j) (P σ "User") (redirect (P σ "IdP") (auth (P σ "User") (F σ "userSecret")))
        rw [who.1]
        exact .authenticate
      · exact Input.safe ⟨True.intro,publicSafe ctx f "User",reg.1.mpr who⟩
    · obtain ⟨t,start,time⟩ := pre _ (.tail _ (.head _))
      exact ⟨t,start,Std.lt_trans time (later ij)⟩
  · -- IdP_asks_for_Consent
    outputs
    · have reg : Registered ctx (P σ "User") (P σ "IdP") (F σ "userSecret") (P σ "userID") := pre _ (.tail _ (.tail _ (.head _)))
      by_cases who : wanted ctx (P σ "RP") (P σ "IdP") (P σ "userID")
      · have h : Client ctx (tick i) (F σ "client_ID_TLS_Browser") ctx.idp (auth (P σ "User") (F σ "userSecret")) := by
          rw [← who.1.2]
          exact pre _ (.head _)
        obtain ⟨b,session⟩ := authOrigin h (fun ok => reg.1.mp ok ⟨who.1.2,who.2⟩)
        change Server ctx (tick j) (P σ "IdP") (F σ "client_ID_TLS_Browser")
          (display (ask (P σ "IdP") (P σ "RP") (P σ "User") (F σ "consent_nonce")))
        rw [who.1.1,who.1.2]
        exact .challenge rfl session
      · exact Server.showMsg ⟨True.intro,True.intro,publicSafe ctx f "IdP",publicSafe ctx f "RP",
          publicSafe ctx f "User",(allocation ctx f "consent_nonce" (.tail _ (.tail _ (.tail _ (.head _))))).mpr who⟩
    · have reg : Registered ctx (P σ "User") (P σ "IdP") (F σ "userSecret") (P σ "userID") := pre _ (.tail _ (.tail _ (.head _)))
      exact ⟨pre _ (.tail _ (.head _)),(allocation ctx f "consent_nonce" (.tail _ (.tail _ (.tail _ (.head _))))),fun who => reg.2 who.1.2 who.2⟩
  · -- User_Gives_Consent
    outputs
    have shown : Shown ctx (P σ "IdP") (ask (P σ "IdP") (P σ "RP") (P σ "User") (v (msg σ "consent_nonce"))) := pre _ (.head _)
    rcases prompted shown with safe | ⟨rp,idp⟩
    · exact Input.safe ⟨True.intro,publicSafe ctx f "IdP",publicSafe ctx f "RP",publicSafe ctx f "User",safe⟩
    · change Input ctx (tick j) (P σ "User") (redirect (P σ "IdP") (permission (P σ "IdP") (P σ "RP") (P σ "User") (v (msg σ "consent_nonce"))))
      rw [rp,idp]
      refine .consent ⟨tick i,?_,later ij,?_⟩
      · rw [← rp,← idp]
        simp only [event,List.map_cons,List.map_nil,rawP f]
        exact (f.firingAt ctx.valid).action R[27].actions[0] (.head _)
      · rw [← rp,← idp]
        exact pre _ (.tail _ (.head _))
  · -- Authentication_Response_IdP
    outputs
    · have prev : Challenged ctx (P σ "RP") (P σ "IdP") (P σ "User") (P σ "userID") (P σ "redirect_uri_RP") (F σ "consent_nonce") := pre _ (.tail _ (.head _))
      by_cases who : wanted ctx (P σ "RP") (P σ "IdP") (P σ "userID")
      · have response : Client ctx (tick i) (F σ "client_ID_TLS_Browser") ctx.idp
            (permission ctx.idp ctx.rp (P σ "User") (F σ "consent_nonce")) := by
          rw [← who.1.1,← who.1.2]
          exact pre _ (.head _)
        obtain ⟨b,ses,done⟩ := permitted response (fun ok => prev.2.1.mp ok who) (prev.2.2 who)
        change Server ctx (tick j) (P σ "IdP") (F σ "client_ID_TLS_Browser") (redirect (P σ "redirect_uri_RP") (codeReply (P σ "IdP") (F σ "code")))
        rw [who.1.2]
        exact .code rfl ses (who.1.1 ▸ prev.1) (doneLater done (Std.le_of_lt (later ij)))
      · exact Server.send ⟨True.intro,publicSafe ctx f "redirect_uri_RP",
          safeCodeReply (publicSafe ctx f "IdP") ((allocation ctx f "code" (.tail _ (.tail _ (.head _)))).mpr who)⟩
    · have prev : Challenged ctx (P σ "RP") (P σ "IdP") (P σ "User") (P σ "userID") (P σ "redirect_uri_RP") (F σ "consent_nonce") := pre _ (.tail _ (.head _))
      exact ⟨prev.1,(allocation ctx f "code" (.tail _ (.tail _ (.head _))))⟩
  · -- Token_Request_RP
    outputs
    · have input : Client ctx (tick i) (F σ "client_ID_TLS_Browser") (P σ "RP") (codeReply (P σ "IdP") (v (msg σ "code"))) := pre _ (.head _)
      have registered := pre _ (.tail _ (.head _))
      have uri : HasURI ctx (P σ "redirect_uri_RP") (P σ "RP") := by first | exact registered | exact registered.1
      have field : Safe ctx (requestField (P σ "redirect_uri_RP") (F σ "client_Secret")) := by
        first | exact publicSafe ctx f "redirect_uri_RP" | exact ⟨publicSafe ctx f "redirect_uri_RP",registered.2⟩
      refine Client.redeem (pre _ (.tail _ (.tail _ (.tail _ (.head _))))) uri (publicSafe ctx f "client_id") field ?_
      rcases codeOrigin input with safe | ⟨pairing,b,session,done⟩
      · exact .inl safe
      · refine .inr ⟨pairing,b,F σ "client_ID_TLS_Browser",tick i,done,session,?_,later hi⟩
        rw [← pairing.1,← pairing.2]
        simp only [event,List.map_cons,List.map_nil,rawP f,rawF f]
        exact (f.firingAt ctx.valid).action R[29].actions[0] (.head _)
    · exact pre _ (.tail _ (.tail _ (.tail _ (.head _))))
  · -- Token_Response_IdP
    outputs
    let idtoken := token (P σ "IdP") (P σ "userID") (P σ "client_id")
    have safeToken : Safe ctx idtoken := ⟨True.intro,⟨True.intro,publicSafe ctx f "IdP"⟩,
      ⟨True.intro,publicSafe ctx f "userID"⟩,True.intro,publicSafe ctx f "client_id"⟩
    refine Server.answered ⟨True.intro,safeToken,safeToken,True.intro,pre _ (.tail _ (.tail _ (.head _)))⟩ ?_
    intro idp uid back
    have prev : Issued ctx (P σ "RP") (P σ "IdP") (P σ "userID") (P σ "redirect_uri_RP") (F σ "code") := pre _ (.tail _ (.head _))
    have req : Client ctx (tick i) (F σ "client_ID_TLS_RP") ctx.idp
        (request (F σ "code") (P σ "client_id") (requestField (P σ "redirect_uri_RP") (F σ "client_Secret"))) := by
      rw [← idp]
      exact pre _ (.head _)
    apply redeemed req back prev.1
    intro matchRP safe
    exact prev.2.mp safe ⟨⟨matchRP.1,idp⟩,uid⟩
  · -- RP_gets_idToken
    outputs
  · -- Out
    outputs
    exact pre _ (.head _)
  · -- In
    outputs
    exact pre _ (.head _)
  · -- FreshK
    outputs
    exact (allocation ctx f "x" (.head _)).mpr (fun h => h)
  · -- PubK
    outputs
    exact publicSafe ctx f "x"
  · -- App_pair
    outputs
    exact ⟨pre _ (.head _),pre _ (.tail _ (.head _))⟩
  · -- App_fst
    outputs
    exact (projections (a := v (msg σ "x1")) (pre _ (.head _))).1
  · -- App_snd
    outputs
    exact (projections (a := v (msg σ "x1")) (pre _ (.head _))).2
  · -- App_sign_u
    outputs
    exact ⟨pre _ (.head _),pre _ (.tail _ (.head _)),pre _ (.tail _ (.tail _ (.head _)))⟩
  · -- App_pk
    outputs
    trivial
  · -- App_true
    outputs
    trivial
  · -- App_false
    outputs
    trivial
  · -- App_mangle
    outputs
    exact mangle (a := v (msg σ "x1")) (b := v (msg σ "x2")) (pre _ (.head _)) (pre _ (.tail _ (.head _)))
  · -- Fresh
    outputs
    trivial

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

theorem finalPremise (ctx : Context) {σ : GS} (f : Fired ctx.ex ctx.finish R[31] σ)
    (p : Fact TheoryTerm) (hp : p ∈ R[31].premises) :
    state ctx ctx.finish (p.inst E σ) := by
  have prem : p.inst E σ ∈ (ctx.ex.seq[ctx.finish]'(f.within)).1.premises :=
    f.same ▸ List.mem_map_of_mem hp
  rcases Execution.earlier_conclusion ctx.valid.2.1 _ f.within prem with empty | ⟨i,hi,mem⟩
  · rw [ctx.valid.1] at empty
    exact (Multiset.not_toSet_empty _ empty).elim
  · exact prior ctx (Nat.lt_trans hi f.within) hi _ mem _ hi

end OIDC_CodeFlow_no_ClientSecret.Login
