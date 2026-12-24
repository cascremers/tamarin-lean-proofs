import External.ikev2_rfc8784_psk.IKEv2_PSK_main.SessionParameters

namespace IKEv2PSK_main.ChildKeys
open Tamarin.Semantics PresharedKeys AuthPayload AuthOrigin AuthAgreement SessionParameters

abbrev schedule (input : M) := pair (selectKey input "d") (pair (selectKey input "ai")
  (pair (selectKey input "ar") (pair (selectKey input "ei") (selectKey input "er"))))

abbrev keys (d : M) (σ : GSubst FV PV) := schedule (pair d (pair (v σ "n_init") (v σ "n_resp")))

theorem derived {a b c d : M} (h : cls a = cls c) (k : cls b = cls d) (l : String) :
    cls (authKey a b l) = cls (authKey c d l) := by
  simp only [cls,authKey,prf,pair,selectKey,AuthPayload.hash,Msg.cls_app,List.map_cons,List.map_nil] at *
  rw [h,k]

private theorem congruent {σ τ} {d e : M} (h : cls d = cls e) (pm : Matching σ τ) :
    cls (keys d σ) = cls (keys e τ) := by
  have eq := pairClassCong h (pairClassCong pm.nonceI pm.nonceR)
  change cls (pair d (pair (v σ "n_init") (v σ "n_resp"))) = cls (pair e (pair (v τ "n_init") (v τ "n_resp"))) at eq
  have congruent {u v : M} (z : cls u = cls v) : cls (schedule u) = cls (schedule v) := by
    simp only [cls,schedule,selectKey,AuthPayload.hash,pair,Msg.cls_app,List.map_cons,List.map_nil] at *
    rw [z]
  exact congruent eq

theorem responderKey {σ τ} (h : Agreement σ τ (materialR σ) (materialI τ)) (pm : Matching σ τ)
    (ppk : cls (v τ "ppk") = cls (v σ "ppk")) :
    cls (keys (authKey (v σ "ppk") (materialR σ) "d") σ) = cls (keys (authKey (v τ "ppk") (materialI τ) "d") τ) :=
  congruent (derived ppk.symm h.material _) pm

theorem initiatorKey {σ τ κ} (pm : Matching σ τ) (mat : cls (materialI κ) = cls (materialR τ))
    (ppk : cls (v κ "ppk") = cls (v τ "ppk")) (d : cls (authKey (v κ "ppk") (materialI κ) "d") = cls (v σ "SK_d")) :
    cls (keys (v σ "SK_d") σ) = cls (keys (authKey (v τ "ppk") (materialR τ) "d") τ) :=
  congruent (d.symm.trans (derived ppk mat _)) pm

theorem nonces {σ τ} {d e : M} (eq : cls (keys d σ) = cls (keys e τ)) :
    cls (v σ "n_init") = cls (v τ "n_init") ∧ cls (v σ "n_resp") = cls (v τ "n_resp") := by
  have first := (parts eq).1
  have hashed := (List.cons.inj (ConstructorOccurrence.application_fields "h" _ _ (ok _) first)).1
  have selected := (List.cons.inj (ConstructorOccurrence.application_fields "select" _ _ (constructorOK _ (by decide) _) hashed)).1
  exact parts (parts selected).2

end IKEv2PSK_main.ChildKeys
