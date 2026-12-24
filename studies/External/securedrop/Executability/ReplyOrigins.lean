import External.securedrop.Executability.CipherOrigins
import External.securedrop.Executability.RegisteredJournalist

namespace SecureDrop.ReplyOrigins
open Tamarin.Semantics GroundExecution Exposure ConstructorOccurrence CipherFields
open CipherOrigins (cols sym sites power)
open SourceKeys (col)
set_option maxHeartbeats 1500000

abbrev recvArgs (σ : GSubst FV PV) (signer : M) := [signer,pk (msg σ "s_apke_sk"),
  pair (lit "submission") (msg σ "m"),pub σ "NR",power (msg σ "s_fetching_sk")]
abbrev sendArgs (ν : GSubst FV PV) := [fr ν "j_apke_sk",msg ν "s_apke_pk",
  pair (lit "submission") (fr ν "msg"),pub ν "NR",msg ν "s_fetching_pk"]

theorem submitted {ex : PrivateKeys.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {j τ tag} (issue : Execution.Fired T ex j R[22] τ) (value : fr τ "j_apke_sk" = .fresh tag)
    {i σ} (finish : Execution.Fired T ex i R[32] σ) (quiet : PrivateKeys.Quiet ex.trace .journalistLongTerm (.fresh tag) i)
    {pass : M} (recipient : cls (msg σ "s_apke_sk") = cls (PrivateKeys.sourceSecret pass))
    (auth : cls (msg σ "ct1") = cls (.app "APKE_Enc" (recvArgs σ (.fresh tag)))) :
    ∃ ν u, u < i ∧ Execution.Fired T ex u R[36] ν ∧ (sendArgs ν).map cls = (recvArgs σ (.fresh tag)).map cls := by
  classical
  let guard := exactArgs ((recvArgs σ (.fresh tag)).map cls)
  have dirty := dirtyVariable (symbol := sym) (σ := σ) (respects .ciphertext guard) cols
    (p := R[32].premises[1]) (t := R[32].premises[1].args[2]) (List.mem_singleton_self _)
    (v := ⟨"ct1",.msg⟩) (by decide +kernel) auth (decide_eq_true rfl)
  obtain ⟨ep,he,ρ,u,lt,step,hit⟩ := earlier sym guard (respects .ciphertext guard) cols valid finish _ (List.getElem_mem ..) dirty
  change ep ∈ [sites[0],sites[1],sites[2],sites[3]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · have key : cls (fr ρ "x") = cls (msg σ "s_apke_sk") :=
      SignatureChecks.pkInj (List.cons.inj (List.cons.inj (arguments_of_hit hit)).2).1
    obtain ⟨n,raw⟩ := (show ∃ n, fr ρ "x" = .fresh n from step.sorted ⟨"x",.fresh⟩)
    exact False.elim (CipherOrigins.fresh_ne_derived n _ (raw ▸ key.trans recipient))
  · have key : cls (msg ρ "s_apke_sk") = cls (.fresh tag) := (List.cons.inj (arguments_of_hit hit)).1
    obtain ⟨ep,he,ν,v,_,reg,eq⟩ := step.origin valid R[29].premises[0] (List.getElem_mem ..)
    change ep ∈ [(R[17],R[17].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    have generated : cls (PrivateKeys.sourceSecret (fr ν "passphrase")) = cls (msg ρ "s_apke_sk") := Option.some.inj (col eq 2)
    exact False.elim (CipherOrigins.fresh_ne_derived tag _ (generated.trans key).symm)
  · exact ⟨ρ,u,lt,step,arguments_of_hit hit⟩
  · have key : cls (msg ρ "x1") = cls (.fresh tag) := (List.cons.inj (arguments_of_hit hit)).1
    have safe := PrivateKeys.clearBefore valid .journalistLongTerm issue value quiet step (Nat.le_of_lt lt)
      rules[55].premises[0] (List.getElem_mem ..)
    have off := safe (cls (msg ρ "x1")) (List.mem_singleton_self _)
    rw [key] at off
    have impossible := congrFun off []
    change decide (tag = tag) = false at impossible
    simp at impossible

end SecureDrop.ReplyOrigins
