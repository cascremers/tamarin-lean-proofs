import Distribution.examples.asiaccs20_eccDAA.CERTIFY.TPM_DAA_JoinCertify_with_fix_noBSN.ReplayModel
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace TPM_DAA_JoinCertify_with_fix_noBSN
open Tamarin.Semantics CausalPredecessor

theorem auto_bind_restriction_proof : auto_bind_restriction := by
  intro tr adm θ sorted tpm ht host hh issuer hi time event
  let cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) deep.sig.equations
  obtain ⟨t0, xs0, _, ⟨seen0, eq0⟩, _⟩ :=
    priorArguments deep ⟨"TPM_Init", false, some [0]⟩ ⟨"Bind", false, some [0]⟩
      [⟨"TPM_Initialised", false, some [0]⟩] 1
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      adm.1 event (k := [cls tpm]) rfl
  change some [cls (xs0 0)] = some [cls tpm] at eq0
  change tr.actionOccursAt ⟨"TPM_Init", false, [cls (xs0 0)]⟩ t0 at seen0
  rw [(List.cons.inj (Option.some.inj eq0)).1] at seen0
  obtain ⟨t1, xs1, _, ⟨seen1, eq1⟩, _⟩ :=
    priorArguments deep ⟨"Host_Init", false, some [0]⟩ ⟨"Bind", false, some [1]⟩
      [⟨"Host_Initialised", false, some [0]⟩] 1
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      adm.1 event (k := [cls host]) rfl
  change some [cls (xs1 0)] = some [cls host] at eq1
  change tr.actionOccursAt ⟨"Host_Init", false, [cls (xs1 0)]⟩ t1 at seen1
  rw [(List.cons.inj (Option.some.inj eq1)).1] at seen1
  obtain ⟨t2, xs2, _, ⟨seen2, eq2⟩, _⟩ :=
    priorArguments deep ⟨"Issuer_Init", false, some [0]⟩ ⟨"Bind", false, some [2]⟩
      [⟨"Issuer_Initialised", true, some [0]⟩] 1
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      adm.1 event (k := [cls issuer]) rfl
  change some [cls (xs2 0)] = some [cls issuer] at eq2
  change tr.actionOccursAt ⟨"Issuer_Init", false, [cls (xs2 0)]⟩ t2 at seen2
  rw [(List.cons.inj (Option.some.inj eq2)).1] at seen2
  have distinct := adm.2 deep.restrictions[4] (List.getElem_mem ..) θ sorted
    host hh tpm ht issuer hi t1 t0 t2 ⟨seen1, seen0, seen2⟩
  exact ⟨fun same => distinct.1 (EqE.symm same), distinct.2.2, distinct.2.1⟩

end TPM_DAA_JoinCertify_with_fix_noBSN
