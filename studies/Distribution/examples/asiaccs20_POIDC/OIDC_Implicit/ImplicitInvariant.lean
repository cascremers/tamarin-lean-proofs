import Distribution.examples.asiaccs20_POIDC.OIDC_Implicit.ImplicitDelivery

namespace OIDC_Implicit.Login
open Tamarin.Semantics
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def state (ctx : Context) (i : Nat) (f : GFact FV PV E) : Prop :=
  match f.name, f.args.map view with
  | "K", [x] | "In", [x] | "Out", [x] | "Pk", [_,x] | "Ltk", [_,x] => Safe ctx x
  | "AdversaryAction", _ => False
  | "User_registration_at_IdP", [u,d,x,uid] => Safe ctx x ∧ Account ctx uid u d
  | "St_Browser_Init", [b,u] => Browser ctx b u
  | "St_Browser_Session", [b,d,s] => Session ctx b d s
  | "St_IdP_Init", [d,a] => HasURI ctx a d
  | "St_RP_Registered", [rp,d,_,red,a] => HasURI ctx red rp ∧ HasURI ctx a d
  | "Uri_belongs_to", [a,d] => HasURI ctx a d
  | "St_User_1", [u,_,d,rp] | "St_User_2", [u,_,d,rp,_] => Start ctx u rp d i
  | "Client_to_Server_TLS", [s,d,m] => Client ctx s d m
  | "Server_to_Client_TLS", [d,s,m] => Server ctx d s m
  | "User_InputTo_Browser", [u,_,m] => Input ctx u m
  | "Browser_Shows_User", [_,_,d,m] => Shown ctx d m
  | "St_RP_1", [rp,d,_,_,_,n] => Safe ctx n ↔ ¬ target ctx rp d
  | "St_IdP_1", [d,rp,_,_,red,_,n] => (Safe ctx n ∨ target ctx rp d) ∧ HasURI ctx red rp
  | "St_IdP_2", [d,rp,_,_,red,_,n,u,_,uid,c] =>
    (Safe ctx n ∨ target ctx rp d) ∧ HasURI ctx red rp ∧
    (Safe ctx c ↔ ¬ target ctx rp d) ∧ Account ctx uid u d
  | _, _ => True

theorem later {i j : Nat} (h : i < j) : tick i < tick j := by
  unfold tick
  exact_mod_cast Nat.succ_lt_succ h

theorem step (ctx : Context) {i j : Nat} {r : Rule} {σ : GS} (f : Fired ctx.ex i r σ)
    (hi : i < ctx.finish) (hr : r ∈ R ++ [freshRule])
    (pre : ∀ p ∈ r.premises, state ctx i (p.inst E σ))
    (c : Fact TheoryTerm) (hc : c ∈ r.conclusions) (ij : i < j) : state ctx j (c.inst E σ) := by
  change r ∈ [R[0],
    R[1],
    R[2],
    R[3],
    R[4],
    R[5],
    R[6],
    R[7],
    R[8],
    R[9],
    R[10],
    R[11],
    R[12],
    R[13],
    R[14],
    R[15],
    R[16],
    R[17],
    R[18],
    R[19],
    R[20],
    R[21],
    R[22],
    R[23],
    R[24],
    R[25],
    R[26],
    R[27],
    R[28],
    R[29],
    R[30],
    R[31],
    R[32],
    R[33],
    R[34],
    R[35],
    R[36],
    freshRule] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil hc).elim
    | obtain rfl | hc := List.mem_cons.mp hc
    | exact True.intro
  · have a : Safe ctx (.pair (v (msg σ "sk1")) (v (msg σ "r1"))) := pre _ (.head _)
    have b : Safe ctx (.signed (v (msg σ "m")) (v (msg σ "r2")) (v (msg σ "sk2"))) := pre _ (.tail _ (.head _))
    exact ⟨b.1,a.2,a.1⟩
  · exact pre _ (.head _)
  · exact ⟨i,σ,f,rfl,rfl,rfl⟩
  · exact Client.safe (pre _ (.tail _ (.head _)))
  · exact False.elim (pre _ (.tail _ (.tail _ (.head _))))
  · exact perform (pre _ (.head _)) (pre _ (.tail _ (.head _))) (pre _ (.tail _ (.tail _ (.head _))))
  · exact follow (pre _ (.head _)) (pre _ (.tail _ (.head _))) (pre _ (.tail _ (.tail _ (.head _)))) (pre _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · exact present (pre _ (.head _))
  · exact pre _ (.tail _ (.head _))
  · refine leak (s := F σ "browser_ID_TLS") (d := P σ "Server") (pre _ (.head _)) ⟨tick i,?_⟩
    simp only [event,List.map_cons,List.map_nil,rawP f]
    exact (f.firingAt ctx.valid).action R[10].actions[2] (.tail _ (.tail _ (.head _)))
  · exact Server.safe (pre _ (.tail _ (.head _)))
  · change Browser ctx (F σ "browserID") (P σ "User")
    refine ⟨tick i,?_⟩
    simp only [event,List.map_cons,List.map_nil,rawP f,rawF f]
    exact (f.firingAt ctx.valid).action R[12].actions[1] (.tail _ (.head _))
  · refine ⟨(allocation ctx f "userSecret" (.head _)).mpr (fun h => h),tick i,?_⟩
    change event ctx.ex "UserID_belongs_To" [P σ "userID",P σ "User",P σ "IdP"] _
    simp only [event,List.map_cons,List.map_nil,rawP f]
    exact (f.firingAt ctx.valid).action R[13].actions[1] (.tail _ (.head _))
  · refine ⟨(allocation ctx f "userSecretAdv" (.head _)).mpr (fun h => h),tick i,?_⟩
    change event ctx.ex "UserID_belongs_To" [P σ "userID",P σ "Adversary",P σ "IdP"] _
    simp only [event,List.map_cons,List.map_nil,rawP f]
    exact (f.firingAt ctx.valid).action R[14].actions[0] (.head _)
  · exact (allocation ctx f "userSecretAdv" (.head _)).mpr (fun h => h)
  · change HasURI ctx (P σ "authEP_uri_IdP") (P σ "IdP")
    refine ⟨⟨tick i,?_⟩,by rw [rawP f]⟩
    simp only [event,List.map_cons,List.map_nil,rawP f]
    exact (f.firingAt ctx.valid).action R[15].actions[1] (.tail _ (.head _))
  · change HasURI ctx (P σ "authEP_uri_IdP") (P σ "IdP")
    refine ⟨⟨tick i,?_⟩,by rw [rawP f]⟩
    simp only [event,List.map_cons,List.map_nil,rawP f]
    exact (f.firingAt ctx.valid).action R[15].actions[1] (.tail _ (.head _))
  · exact (allocation ctx f "ltk" (.head _)).mpr (fun h => h)
  · refine ⟨?_,pre _ (.head _)⟩
    change HasURI ctx (P σ "redirect_uri_RP") (P σ "RP")
    refine ⟨⟨tick i,?_⟩,by rw [rawP f]⟩
    simp only [event,List.map_cons,List.map_nil,rawP f]
    exact (f.firingAt ctx.valid).action R[16].actions[3] (.tail _ (.tail _ (.tail _ (.head _))))
  · change HasURI ctx (P σ "redirect_uri_RP") (P σ "RP")
    refine ⟨⟨tick i,?_⟩,by rw [rawP f]⟩
    simp only [event,List.map_cons,List.map_nil,rawP f]
    exact (f.firingAt ctx.valid).action R[16].actions[3] (.tail _ (.tail _ (.tail _ (.head _))))
  · change Start ctx (P σ "User") (P σ "RP") (P σ "IdP") j
    refine ⟨tick i,?_,later ij⟩
    simp only [event,List.map_cons,List.map_nil,rawP f]
    exact (f.firingAt ctx.valid).action R[17].actions[1] (.tail _ (.head _))
  · exact Input.safe ⟨True.intro,publicSafe ctx f "IdP"⟩
  · have owns : HasURI ctx (P σ "redirect_uri_RP") (P σ "RP") ∧
        HasURI ctx (P σ "authEP_uri_IdP") (P σ "IdP") := pre _ (.tail _ (.tail _ (.head _)))
    by_cases h : target ctx (P σ "RP") (P σ "IdP")
    · exact Server.request (h.2 ▸ owns.2) (h.1 ▸ owns.1)
    · exact Server.safe ⟨True.intro,publicSafe ctx f "authEP_uri_IdP",True.intro,
        publicSafe ctx f "client_id",publicSafe ctx f "redirect_uri_RP",publicSafe ctx f "authEP_uri_IdP",
        (allocation ctx f "nonce" (.tail _ (.tail _ (.tail _ (.head _))))).mpr h⟩
  · exact allocation ctx f "nonce" (.tail _ (.tail _ (.tail _ (.head _))))
  · have owns := pre _ (.tail _ (.tail _ (.head _)))
    exact ⟨requested (s := F σ "browser_ID_TLS") (pre _ (.head _)) owns.1,owns.1⟩
  · exact Server.safe ⟨True.intro,True.intro,publicSafe ctx f "IdP"⟩
  · have acc := pre _ (.tail _ (.tail _ (.head _)))
    exact Input.safe ⟨True.intro,publicSafe ctx f "User",acc.1⟩
  · obtain ⟨t,started,lt⟩ := pre _ (.tail _ (.head _))
    exact ⟨t,started,Std.lt_trans lt (later ij)⟩
  · by_cases h : target ctx (P σ "RP") (P σ "IdP")
    · have h' : Server ctx (P σ "IdP") (F σ "browser_ID_TLS")
          (display (ask (P σ "IdP") (P σ "RP") (P σ "User") (F σ "consent_nonce"))) := by
        rw [h.1,h.2]
        exact .challenge rfl
      exact h'
    · exact Server.safe ⟨True.intro,True.intro,publicSafe ctx f "IdP",publicSafe ctx f "RP",
        publicSafe ctx f "User",(allocation ctx f "consent_nonce" (.tail _ (.tail _ (.tail _ (.head _))))).mpr h⟩
  · have prev := pre _ (.tail _ (.head _))
    have user := pre _ (.tail _ (.tail _ (.head _)))
    exact ⟨prev.1,prev.2,allocation ctx f "consent_nonce" (.tail _ (.tail _ (.tail _ (.head _)))),user.2⟩
  · have question : Shown ctx (P σ "IdP")
        (ask (P σ "IdP") (P σ "RP") (P σ "User") (v (msg σ "consent_nonce"))) := pre _ (.head _)
    rcases prompted question with unprotected | ⟨rp,idp⟩
    · exact Input.safe ⟨True.intro,publicSafe ctx f "IdP",publicSafe ctx f "RP",
        publicSafe ctx f "User",unprotected⟩
    · change Input ctx (P σ "User") (enter (P σ "IdP") (permission (P σ "IdP") (P σ "RP")
        (P σ "User") (v (msg σ "consent_nonce"))))
      rw [rp,idp]
      refine .consent ⟨tick i,?_,later hi,?_⟩
      · rw [← rp,← idp]
        simp only [event,List.map_cons,List.map_nil,rawP f]
        exact (f.firingAt ctx.valid).action R[22].actions[0] (.head _)
      · rw [← rp,← idp]
        exact pre _ (.tail _ (.head _))
  · have prev : (Safe ctx (v (msg σ "nonce")) ∨ target ctx (P σ "RP") (P σ "IdP")) ∧
        HasURI ctx (P σ "redirect_uri_RP") (P σ "RP") ∧
        (Safe ctx (F σ "consent_nonce") ↔ ¬ target ctx (P σ "RP") (P σ "IdP")) ∧
        Account ctx (P σ "userID") (P σ "User") (P σ "IdP") := pre _ (.tail _ (.head _))
    rcases prev.1 with unprotected | h
    · have tok : Safe ctx (token (P σ "IdP") (P σ "userID") (P σ "client_id") (v (msg σ "nonce"))) :=
        ⟨True.intro,⟨True.intro,publicSafe ctx f "IdP"⟩,⟨True.intro,publicSafe ctx f "userID"⟩,
          ⟨True.intro,publicSafe ctx f "client_id"⟩,True.intro,unprotected⟩
      exact Server.safe ⟨True.intro,publicSafe ctx f "redirect_uri_RP",True.intro,tok,tok,True.intro,pre _ (.tail _ (.tail _ (.head _)))⟩
    · have delivered : Client ctx (F σ "browser_ID_TLS") ctx.idp
          (permission ctx.idp ctx.rp (P σ "User") (F σ "consent_nonce")) := by
        rw [← h.1,← h.2]
        exact pre _ (.head _)
      obtain ⟨b,ses,done⟩ := permitted delivered (fun ok => prev.2.2.1.mp ok h)
        (uid := P σ "userID") (h.2 ▸ prev.2.2.2)
      let tok := token (P σ "IdP") (P σ "userID") (P σ "client_id") (v (msg σ "nonce"))
      let signed := V.signed tok (lit "0") (F σ "ltk")
      change Server ctx (P σ "IdP") (F σ "browser_ID_TLS") (redirect (P σ "redirect_uri_RP")
        (resp (P σ "IdP") (P σ "userID") (P σ "client_id") (v (msg σ "nonce")) signed))
      rw [h.2]
      exact .response rfl ses (h.1 ▸ prev.2.1) done
  · exact pre _ (.head _)
  · exact pre _ (.head _)
  · exact (allocation ctx f "x" (.head _)).mpr (fun h => h)
  · exact publicSafe ctx f "x"
  · exact ⟨pre _ (.head _),pre _ (.tail _ (.head _))⟩
  · exact (projections (a := v (msg σ "x1")) (pre _ (.head _))).1
  · exact (projections (a := v (msg σ "x1")) (pre _ (.head _))).2
  · exact ⟨pre _ (.head _),pre _ (.tail _ (.head _)),pre _ (.tail _ (.tail _ (.head _)))⟩
  · exact mangle (a := v (msg σ "x1")) (b := v (msg σ "x2")) (pre _ (.head _)) (pre _ (.tail _ (.head _)))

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

end OIDC_Implicit.Login
