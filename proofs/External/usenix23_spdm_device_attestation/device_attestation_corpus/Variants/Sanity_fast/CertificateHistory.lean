import External.usenix23_spdm_device_attestation.device_attestation_corpus.Variants.Sanity_fast.Theory
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.ProtocolProofs.FiringOrigin
import TamarinDyLean.Replay.Kernel

namespace initphase_device_attestation.CertificateHistory
open Tamarin.Semantics CausalPredecessor
abbrev T := initphase_device_attestation.deep
abbrev E := T.sig.equations
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E

private def source : Projection := ⟨"FinishCertificate",false,some [0,1,2,3]⟩
private def reset (k : List TheoryTerm) := k[3]? == some (.pub "NULL")

/-- The state either carries its original NULL marker or a public key
installed by certificate verification. Both uses exclude the marker. -/
theorem prior (name : String)
    (guard : (T.emitters name).all (fun ep =>
      ep.1.actions.contains ⟨"Neq",false,[ep.2.args[3]?.getD (.pub ""),.pub "NULL"]⟩) = true)
    (checked : (T.protocolAndDeductionRules ++ [freshRule]).all
      (ProjectedRoute.checkExcept Projection.key
        ⟨[source],[⟨"StateInit",false,some [0,1,2,8]⟩],[⟨name,false,none⟩]⟩ reset) = true)
    {tr : Trace FV PV E} (adm : T.IsAdmissibleTrace tr)
    (θ : Valuation FV PV) (sorted : θ.RespectsSorts T.sig)
    (tid a b pk : Msg FV PV) (built : pk.Built T.sig) {t}
    (seen : tr.actionOccursAt ⟨name,false,[cls tid,cls a,cls b,cls pk]⟩ t) :
    ∃ cert : Msg FV PV, cert.Built T.sig ∧ ∃ q,
      tr.actionOccursAt ⟨"FinishCertificate",false,[cls tid,cls a,cls b,cls pk,cls cert]⟩ q ∧ q < t := by
  have nonnull : cls pk ≠ cls (.pub "NULL".toUTF8) := by
    obtain ⟨ep,he,σ,fire,same⟩ := T.firing_of_action adm.1 seen
    have neq := fire.action _ (List.contains_iff_mem.mp (List.all_eq_true.mp guard ep he))
    have value := congrArg (fun f => f.args[3]?) same
    change (ep.2.args.map (fun x => cls (x.inst σ)))[3]? = some (cls pk) at value
    rw [List.getElem?_map,Option.map_eq_some_iff] at value
    obtain ⟨x,hx,key⟩ := value
    rw [hx] at neq
    change tr.actionOccursAt ⟨"Neq",false,[cls (x.inst σ),cls (.pub "NULL".toUTF8)]⟩ t at neq
    rw [key] at neq
    exact fun eq => adm.2 inequality.deep (List.getElem_mem (l := T.restrictions) (n := 5) (by decide))
      θ sorted pk built (.pub "NULL".toUTF8) (.pub _) t neq (Msg.cls_eq_iff.mp eq)
  have outside : ∀ raw (σ : GSubst FV PV), reset raw = true →
      [cls tid,cls a,cls b,cls pk] ≠ raw.map (fun x => cls (x.inst σ)) := by
    intro raw σ cleared eq
    have h : raw[3]? = some (.pub "NULL") := eq_of_beq cleared
    have k := congrArg (fun xs => xs[3]?) eq
    rw [List.getElem?_map,h] at k
    exact nonnull (Option.some.inj k)
  obtain ⟨q,f,hf,⟨p,hp,key⟩,lt⟩ := Route.soundExcept _ reset checked _ outside adm.1 seen (matches_full.mpr rfl)
  obtain rfl := List.mem_singleton.mp hp
  obtain ⟨xs,ok,rfl⟩ := source.arguments T 5 (by intro h; contradiction) (by decide +kernel) adm.1 hf key
  change some [cls (xs 0),cls (xs 1),cls (xs 2),cls (xs 3)] = some [cls tid,cls a,cls b,cls pk] at key
  simp only [Option.some.injEq,List.cons.injEq,and_true] at key
  change tr.actionOccursAt ⟨"FinishCertificate",false,
    [cls (xs 0),cls (xs 1),cls (xs 2),cls (xs 3),cls (xs 4)]⟩ q at hf
  rw [key.1,key.2.1,key.2.2.1,key.2.2.2] at hf
  exact ⟨xs 4,ok 4,q,hf,lt⟩

end initphase_device_attestation.CertificateHistory
