import External.oauth_wim.OAuth_proof.Redirect
import TamarinDyLean.ProtocolProofs.Coaction
import TamarinDyLean.ProtocolProofs.FreshDetermines
import TamarinDyLean.ProtocolProofs.IndexedBudget

namespace OAuth.Redirect
open Tamarin.Semantics

variable {tr : Tr} (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {b n : C}

include valid

theorem rootMessage {x y : V} {s t} (a : Root tr b n x s) (c : Root tr b n y t) : cls x = cls y := by
  obtain ⟨_,_,_,ha⟩ := a
  obtain ⟨_,_,_,hc⟩ := c
  obtain rfl : s = t := Theory.fresh_action_time valid (by decide +kernel) 1 1
    (by dsimp only; decide +kernel) (by dsimp only; decide +kernel) (x := n) rfl rfl ha hc
  have eq := Theory.sameTimeAction valid "Fresh_Redirnonce" (by decide +kernel) rfl rfl ha hc
  exact Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[5]?) eq)

theorem inputTime {i j o p : V} {s t} (a : Hop tr b n i o s) (c : Hop tr b n j p t)
    (eq : cls i = cls j) : s = t := by
  obtain ⟨_,_,_,ha⟩ := a
  obtain ⟨_,_,_,hc⟩ := c
  exact IndexedBudget.uniqueTime (T := T) [("ProcessRedirectFinish",2), ("ProcessRedirectOrigin",2),
    ("ProcessRedirectFragment",2), ("ProcessRedirect",2), ("BrowserData",5), ("Browser_Out",6),
    ("Browser_Send_HTTP_Post_Ref",15), ("Browser_Send_HTTP",16), ("Send_Request",3)]
    [("Continue_Redir",2)] (by decide +kernel) (by decide +kernel) valid (cls j)
    (by exact congrArg some eq) rfl ha hc

theorem outputTime {i j o p : V} {s t} (a : Hop tr b n i o s) (c : Hop tr b n j p t)
    (eq : cls o = cls p) : s = t := by
  obtain ⟨_,_,_,ha⟩ := a
  obtain ⟨_,_,_,hc⟩ := c
  exact Theory.fresh_action_time valid (by decide +kernel) 5 5 (by dsimp only; decide +kernel) (by dsimp only; decide +kernel)
    (by exact congrArg some eq) rfl ha hc

theorem outputAt {i j o p : V} {t} (a : Hop tr b n i o t) (c : Hop tr b n j p t) : cls o = cls p := by
  obtain ⟨_,_,_,ha⟩ := a
  obtain ⟨_,_,_,hc⟩ := c
  have eq := Theory.sameTimeAction valid "Continue_Redir" (by decide +kernel) rfl rfl ha hc
  exact Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[5]?) eq)

theorem outputNotRoot {x i o : V} {s t} (a : Hop tr b n i o s) (c : Root tr b n x t) : cls o ≠ cls x := by
  obtain ⟨_,_,_,ha⟩ := a
  obtain ⟨_,_,_,hc⟩ := c
  intro eq
  obtain rfl : s = t := IndexedBudget.uniqueTime (T := T) [("Send_Request",3)]
    [("Continue_Redir",5),("Fresh_Redirnonce",5)] (by decide +kernel) (by decide +kernel) valid (cls x)
    (by exact congrArg some eq) rfl ha hc
  exact Theory.exclusive_actions valid "Continue_Redir" "Fresh_Redirnonce" rfl rfl (by decide +kernel) ha hc

theorem linkedBefore {i o p : V} {s t} (a : Hop tr b n i o s) (c : Hop tr b n o p t) : s < t := by
  rcases parent valid c with ⟨x,q,h,lt⟩ | ⟨q,h,_⟩
  · exact outputTime valid a h rfl ▸ lt
  · exact False.elim (outputNotRoot valid a h rfl)

theorem firstBefore {i o j p : V} {l s t} (r : Root tr b n i l) (a : Hop tr b n i o s)
    (c : Hop tr b n j p t) : s ≤ t := by
  rcases beginning valid c with ⟨x,y,k,q,hr,hc,lt⟩ | ⟨q,hr⟩
  · have eq := inputTime valid a hc (rootMessage valid r hr)
    exact eq ▸ Std.le_of_lt lt
  · exact Std.le_of_eq (inputTime valid a c (rootMessage valid r hr))

theorem nextBefore {i o j p : V} {s t} (a : Hop tr b n i o s) (c : Hop tr b n j p t) (lt : s < t) :
    cls o = cls j ∨ ∃ (y : V) (q : Rat), Hop tr b n o y q ∧ q < t := by
  have indexed {i o t} (h : Hop tr b n i o t) : ∃ k : Nat, t = ↑k := by
    obtain ⟨_,_,_,k,eq,_⟩ := h
    exact ⟨k,eq⟩
  obtain ⟨k,rfl⟩ := indexed c
  induction k using Nat.strongRecOn generalizing i o j p s with
  | ind k ih =>
    rcases parent valid c with ⟨x,q,prev,hq⟩ | ⟨q,root,_⟩
    · obtain ⟨v,rfl⟩ := indexed prev
      rcases Std.lt_trichotomy s (v : Rat) with left | eq | right
      · rcases ih v (by exact_mod_cast hq) a prev left with matchIn | ⟨y,u,step,hu⟩
        · obtain ⟨dom,status,body,seen⟩ := prev
          rw [← matchIn] at seen
          exact .inr ⟨j,_,⟨dom,status,body,seen⟩,hq⟩
        · exact .inr ⟨y,u,step,Std.lt_trans hu hq⟩
      · exact .inl (outputAt valid (eq ▸ a) prev)
      · obtain ⟨u,rfl⟩ := indexed a
        rcases ih u (by exact_mod_cast lt) prev a right with matchIn | ⟨y,w,step,hw⟩
        · have eq := inputTime valid c a matchIn
          exact False.elim (Rat.lt_irrefl (eq ▸ lt))
        · have eq := inputTime valid c step rfl
          exact False.elim (Rat.lt_irrefl (Std.lt_trans (eq ▸ hw) lt))
    · exact False.elim (Rat.not_lt.mpr (firstBefore valid root c a) lt)

theorem outsideLink {i o p a c : V} {s t u} (left : Hop tr b n i o s) (right : Hop tr b n o p t)
    (third : Hop tr b n a c u) (hs : u ≠ s) (ht : u ≠ t) :
    (u < s ∧ u < t) ∨ (s < u ∧ t < u) := by
  have lt := linkedBefore valid left right
  rcases Std.lt_trichotomy u s with before | eq | after
  · exact .inl ⟨before,Std.lt_trans before lt⟩
  · exact False.elim (hs eq)
  · rcases nextBefore valid left third after with matchIn | ⟨_,q,step,earlier⟩
    · exact False.elim (ht (inputTime valid third right matchIn.symm))
    · exact .inr ⟨after,inputTime valid right step rfl ▸ earlier⟩

end OAuth.Redirect
