import External.oauth_wim.OAuth_proof.Theory
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace OAuth.Redirect
open Tamarin.Semantics CausalPredecessor
abbrev T := OAuth.deep
abbrev E := T.sig.equations
abbrev V := {m : Msg FV PV // m.Built T.sig}
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev C := MsgE FV PV E
abbrev Tr := Trace FV PV E

def Root (tr : Tr) (browser chain : C) (i : V) (t : Rat) : Prop :=
  ∃ body dom scheme : V, tr.actionOccursAt ⟨"Fresh_Redirnonce", false,
    [browser, chain, cls body, cls dom, cls scheme, cls i]⟩ t

def Hop (tr : Tr) (browser chain : C) (i o : V) (t : Rat) : Prop :=
  ∃ dom status body : V, tr.actionOccursAt ⟨"Continue_Redir", false,
    [browser, cls dom, cls i, chain, cls status, cls o, cls body]⟩ t

def cols (name : String) (is : List Nat) : Projection := ⟨name, false, some is⟩

private def prevHop := cols "Continue_Redir" [0,3,5]
private def rootMsg := cols "Fresh_Redirnonce" [0,1,5]
private def nextHop := cols "Continue_Redir" [0,3,2]
private def request := cols "SentRequest" [0,3,4]
private def route : Route := ⟨[prevHop, rootMsg], [
  cols "BrowserData" [0,13,5], cols "Browser_Out" [0,17,6],
  cols "Browser_Send_HTTP" [0,15,16], cols "Browser_Send_HTTP_Post_Ref" [0,14,15],
  cols "ProcessRedirect" [1,19,2], cols "ProcessRedirectFinish" [1,14,2],
  cols "ProcessRedirectFragment" [1,18,2], cols "ProcessRedirectOrigin" [1,14,2]], [nextHop,request]⟩

private theorem natSymbols : TamarinDyLean.NatSyms T.sig := by
  intro enabled; contradiction

private theorem parentOf {tr : Tr} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {b n : C} {i : V} {t : Rat} {f : GFact FV PV E} (event : tr.actionOccursAt f t)
    (target : Matches route.targets [b,n,cls i] f) :
    (∃ (x : V) (q : Rat), Hop tr b n x i q ∧ q < t) ∨ ∃ q, Root tr b n i q ∧ q < t := by
  obtain ⟨q, s, seen, ⟨p, hm, key⟩, earlier⟩ :=
    Route.sound route (by decide +kernel) [b,n,cls i] valid event target
  change p ∈ [prevHop,rootMsg] at hm
  rcases List.mem_cons.mp hm with rfl | hm
  · obtain ⟨xs, built, rfl⟩ := prevHop.arguments T 7 natSymbols (by decide +kernel) valid seen key
    change some [cls (xs 0),cls (xs 3),cls (xs 5)] = some [b,n,cls i] at key
    simp only [Option.some.injEq, List.cons.injEq, and_true] at key
    obtain ⟨hb,hn,hi⟩ := key
    change tr.actionOccursAt ⟨"Continue_Redir",false,[cls (xs 0),cls (xs 1),cls (xs 2),
      cls (xs 3),cls (xs 4),cls (xs 5),cls (xs 6)]⟩ q at seen
    rw [hb, hn, hi] at seen
    exact .inl ⟨⟨xs 2,built 2⟩, q, ⟨⟨xs 1,built 1⟩,⟨xs 4,built 4⟩,⟨xs 6,built 6⟩,seen⟩, earlier⟩
  · obtain rfl := List.mem_singleton.mp hm
    obtain ⟨xs, built, rfl⟩ := rootMsg.arguments T 6 natSymbols (by decide +kernel) valid seen key
    change some [cls (xs 0),cls (xs 1),cls (xs 5)] = some [b,n,cls i] at key
    simp only [Option.some.injEq, List.cons.injEq, and_true] at key
    obtain ⟨hb,hn,hi⟩ := key
    change tr.actionOccursAt ⟨"Fresh_Redirnonce",false,[cls (xs 0),cls (xs 1),cls (xs 2),
      cls (xs 3),cls (xs 4),cls (xs 5)]⟩ q at seen
    rw [hb,hn,hi] at seen
    exact .inr ⟨q, ⟨⟨xs 2,built 2⟩,⟨xs 3,built 3⟩,⟨xs 4,built 4⟩,seen⟩, earlier⟩

theorem parent {tr : Tr} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {b n i o t} (hop : Hop tr b n i o t) :
    (∃ (x : V) (q : Rat), Hop tr b n x i q ∧ q < t) ∨ ∃ q, Root tr b n i q ∧ q < t := by
  obtain ⟨dom,status,body,event⟩ := hop
  exact parentOf valid event ⟨nextHop,.head _,rfl⟩

theorem requestParent {tr : Tr} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {b n d scheme : C} {i : V} {t : Rat}
    (event : tr.actionOccursAt ⟨"SentRequest",false,[b,d,scheme,n,cls i]⟩ t) :
    (∃ (x : V) (q : Rat), Hop tr b n x i q ∧ q < t) ∨ ∃ q, Root tr b n i q ∧ q < t :=
  parentOf valid event ⟨request,.tail _ (.head _),rfl⟩

theorem beginning {tr : Tr} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {b n i o t} (hop : Hop tr b n i o t) :
    (∃ (x y : V) (k l : Rat), Root tr b n x l ∧ Hop tr b n x y k ∧ k < t) ∨ ∃ q, Root tr b n i q := by
  have indexed {i o t} (h : Hop tr b n i o t) : ∃ k : Nat, t = ↑k := by
    obtain ⟨_,_,_,k,eq,_⟩ := h
    exact ⟨k,eq⟩
  obtain ⟨k,rfl⟩ := indexed hop
  induction k using Nat.strongRecOn generalizing i o with
  | ind k ih =>
    rcases parent valid hop with ⟨x,q,prev,lt⟩ | ⟨q,root,_⟩
    · obtain ⟨j,rfl⟩ := indexed prev
      rcases ih j (by exact_mod_cast lt) prev with ⟨a,c,u,v,ha,hc,hu⟩ | ⟨v,hv⟩
      · exact .inl ⟨a,c,u,v,ha,hc,Std.lt_trans hu lt⟩
      · exact .inl ⟨x,i,_,v,hv,prev,lt⟩
    · exact .inr ⟨q,root⟩

end OAuth.Redirect
