/-
  Tactics shared by the proofs of `auth` of the two KEMTLS models (`Distribution/examples/sapic/export/KEMTLS/kemtls/Proofs.lean`,
  `Distribution/examples/sapic/export/KEMTLS/kemtls_noaead/Proofs.lean`).

  Both proofs declare the same helper lemmas (`kemencHonest`, `certPub`, `sencPub`, `hmacPub`, …) for
  their theory, and the fact invariants of both are built from the
  same atoms (a value is publishable, invariant, a key with the label `kL` (`KK`), a server's public key
  (`SrvPk`), a pair with a publishable first component (`FstPub`), a server key (`SrvKey`), a logged
  action). These tactics are not hygienic: they name the helpers of the proof in which they are used.
  * `kem_pubt`: a publishable message, built from publishable values, public keys, certificates of
    server keys, honest encapsulations and MACs, and encryptions of publishable messages;
  * `kem_invt`: an invariant message (keys derived from the client's or server's KEM secret);
  * `kem_rule r`: a rule obligation whose conclusions' atoms come from the premises' (`kem_pre r`,
    `kem_post r`), as `sapic_rule` of `SapicBigKit` (proofs-15).
-/
import Distribution.examples.sapic.export.Shared.SapicBigKit
import TamarinDyLean.ProtocolProofs.ProofSetup

set_option autoImplicit false

namespace Tamarin.SapicKem

set_option hygiene false in
/-- A publishable message (see the module doc). -/
syntax "kem_pubt" : tactic
set_option hygiene false in
/-- An invariant message (see the module doc). -/
syntax "kem_invt" : tactic

set_option hygiene false in
macro_rules
  | `(tactic| kem_invt) => `(tactic| first
      | with_reducible assumption
      | exact KK.inv (by with_reducible assumption)
      | (guard_arg_head Tamarin.app
         first
         | (guard_app_sym "hkdfexp"
            refine genInv (by decide) (by decide) ?_
            simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            split_conj <;> kem_invt)
         | (guard_app_sym "hkdfext"
            refine genInv (by decide) (by decide) ?_
            simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            split_conj <;> kem_invt)
         | (apply inv_of_pub; kem_pubt))
      | (apply inv_of_pub; kem_pubt))

set_option hygiene false in
macro_rules
  | `(tactic| kem_pubt) => `(tactic| first
      | with_reducible assumption
      | exact pub_publishable _ _
      | exact SrvPk.pub (by with_reducible assumption)
      | exact KK.pubC (by with_reducible assumption) (by with_reducible assumption)
      | (guard_arg_head Tamarin.tuple
         refine tuple_pub (by simp) ?_
         simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
         split_conj <;> kem_pubt)
      | (guard_arg_head Tamarin.app
         first
         | (guard_app_sym "kempk"; exact kempkPub (by kem_invt))
         | (guard_app_sym "cert"; exact certPub (by with_reducible assumption) (by with_reducible assumption))
         | (guard_app_sym "kemenc"
            first
            | exact kemencHonest (by with_reducible assumption) (by with_reducible assumption)
            | exact kemencPubX (by kem_pubt) (by kem_invt))
         | (guard_app_sym "hmac"
            exact hmacPub (by kem_invt) (by kem_invt)
              (by first
                  | exact fun _ _ => by with_reducible assumption
                  | exact fun _ he => absurd he cfin_ne))
         | (guard_app_sym "senc"; exact sencPub (by kem_pubt) (by kem_invt))
         | (guard_app_sym "senc_u"; exact sencPub (by kem_pubt) (by kem_invt))
         | ((first | guard_app_sym "hkdfexp" | guard_app_sym "hkdfext" | guard_app_sym "htrans")
            refine genPub (by decide) (by decide) ?_
            simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            split_conj <;> kem_pubt)))

set_option hygiene false in
/-- An atom of a conclusion's invariant, on the trace before the step. -/
syntax "kem_atom" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| kem_atom) => `(tactic| first
      | with_reducible assumption
      | exact pub_of_fresh hf0
      | exact KK.ofFresh hf0
      | exact kemDecT (by with_reducible assumption)
      | exact fstPub_senc (by with_reducible assumption)
      | exact fstPub_kem (by with_reducible assumption)
      | exact srvPk_of_cert hinv (by with_reducible assumption)
      | exact FstPub.of_pub (by with_reducible assumption)
      | exact (tuple2_pub (by with_reducible assumption)).1
      | exact (tuple2_pub (by with_reducible assumption)).2
      | exact (tuple3_pub (by with_reducible assumption)).1
      | exact (tuple3_pub (by with_reducible assumption)).2.1
      | exact (tuple3_pub (by with_reducible assumption)).2.2
      | kem_pubt
      | kem_invt)

set_option hygiene false in
/-- An atom of a conclusion's invariant, on the trace `tr'` after the step: from the trace before,
    or the step's own action. -/
macro "kem_conc " r:ident : tactic => `(tactic| first
  | exact pub_later hle (by kem_atom)
  | exact inv_later hle (by kem_atom)
  | exact KK.later hle (by kem_atom)
  | exact SrvPk.later hle (by kem_atom)
  | exact FstPub.later hle (by kem_atom)
  | exact SrvKey.later (Trace.erase.mono _ _ hle) (by with_reducible assumption)
  | exact Logged.later (Trace.erase.mono _ _ hle) (by with_reducible assumption)
  | exact AuthOK.later hle (by with_reducible assumption)
  | exact ⟨_, actionAt_of_loggedAt hlog (by simp [$r:ident]; done)⟩)

set_option hygiene false in
/-- The premises of a rule obligation (`RuleInvR`), split into their atoms. -/
macro "kem_pre " r:ident : tactic => `(tactic| (
  intro σ hs fr tr hwf hinv hfr hpos hlen hprems hst hex
  simp only [$r:ident, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, forall_const,
    implies_true, and_true, Prem.fact, stateInv_user, stateInv_In] at hprems
  split_hyps
  try (have hf0 := hfr 0 (by decide))))

set_option hygiene false in
/-- The rest of a rule obligation after `kem_pre`: the event invariant follows from the premises,
    and the conclusions and outputs are built from the premises' atoms and the step's actions. -/
macro "kem_post " r:ident : tactic => `(tactic| (
  refine ⟨?_, fun tr' hle hinv' hlog hP => ⟨?_, ?_⟩⟩
  · simp [Tamarin.eventInv_mkInstance, $r:ident, Tamarin.ActInv.inv] <;>
      first | with_reducible assumption | exact ⟨_, (by with_reducible assumption)⟩
  · rule_concs $r
    all_goals (split_conj; all_goals kem_conc $r)
  · intro m hm
    simp only [$r:ident, List.mem_cons, List.not_mem_nil, or_false] at hm
    all_goals (subst hm; exact pub_later hle (by kem_pubt))))

set_option hygiene false in
/-- A rule obligation whose event invariant follows from the premises, and whose conclusions and
    outputs are built from the premises' atoms and the step's actions. -/
macro "kem_rule " r:ident : tactic => `(tactic| (kem_pre $r; kem_post $r))

end Tamarin.SapicKem
