import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.FinishChecks

namespace spdm_kex.FinishRecords
open Tamarin.Semantics GroundExecution Certificates SignedRecord HandshakeSecrets StatePhases TranscriptTerms MacOrigins FinishChecks
open RootProtection (T E cls)
open TamarinDyLean.Transcript
open Transcripts (laws)
set_option maxRecDepth 8192

theorem binary (f : String) {a b c d : Message} (h : cls a = cls c) (k : cls b = cls d) :
    cls (.app f [a,b]) = cls (.app f [c,d]) :=
  TamarinDyLean.cls_app_congr f [] [a,b] [c,d] (by simp only [List.map_cons,List.map_nil,List.cons.injEq]; exact ⟨h,k,True.intro⟩)

abbrev sentBag (n : Nat) := if n = 19 then tail 2 (body n) else arg (tail 2 (body n)) 0
abbrev recvBag (n : Nat) := if n = 20 then tail 2 (expected n) else arg (tail 2 (expected n)) 0

theorem match20 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ}
    (accept : Execution.Fired T ex i R[20] σ) (sent : Execution.Fired T ex j R[19] τ)
    (whole : cls ((body 19).inst τ) = cls ((expected 20).inst σ))
    (mac : values (send 19) τ = values (recv 20) σ) :
    cls (R[19].actions[6].args[4].inst τ) = cls (R[20].actions[6].args[5].inst σ) := by
  let a := sentBag 19
  let b := R[19].actions[6].args[4]
  let c := recvBag 20
  let d := R[20].actions[6].args[5]
  have bags : Msg.cls E (a.inst τ) = Msg.cls E (c.inst σ) := (parts (parts whole).2).2
  have prior := invariant laws tags "KeyExchangeInit" "KETranscriptI" 8 (by decide +kernel)
    (q := cls (R[20].actions[4].args[0].inst σ)) ⟨ex,valid,rfl⟩ ((accept.firingAt valid).action R[20].actions[4] (List.getElem_mem ..))
  have record := Pattern.replace_sound laws (a := R[20].actions[4].args[0]) (b := c) (by decide +kernel) σ accept.sorted prior
  have x := Pattern.field_mem laws τ sent.sorted a rfl (by decide +kernel) "Finish_Rsp" (item a "Finish_Rsp") (by decide +kernel) (by decide +kernel)
  have y := Pattern.field_mem laws σ accept.sorted c rfl (by decide +kernel) "Finish_Rsp" (item c "Finish_Rsp") (by decide +kernel) (by decide +kernel)
  rw [bags] at x
  have before := Pattern.field_eq laws (by decide : tags.Nodup) record x y
  have version : cls (v τ "version") = cls (v σ "version") := (parts before).1
  have macClass := TamarinDyLean.cls_app_congr "hmac" [] (((args (send 19)).map (Term.inst τ)))
    (((args (recv 20)).map (Term.inst σ))) (by simpa only [List.map_map,Function.comp_def] using mac)
  have after : cls ((item b "Finish_Rsp").inst τ) = cls ((item d "Finish_Rsp").inst σ) := by
    apply binary "pair" rfl
    apply binary "pair" version
    exact macClass
  exact Pattern.edit_congr laws sent.sorted accept.sorted (a := a) (b := b) (c := c) (d := d)
    (k := "Finish_Rsp") (x := item a "Finish_Rsp") (y := item b "Finish_Rsp") (u := item c "Finish_Rsp") (v := item d "Finish_Rsp")
    (by decide +kernel) (by decide +kernel) (by decide +kernel) bags before after

theorem match28 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ}
    (accept : Execution.Fired T ex i R[28] σ) (sent : Execution.Fired T ex j R[27] τ)
    (whole : cls ((body 27).inst τ) = cls ((expected 28).inst σ))
    (mac : values (send 27) τ = values (recv 28) σ) :
    cls (R[27].actions[6].args[5].inst τ) = cls (R[28].actions[9].args[5].inst σ) := by
  let a := sentBag 27
  let b := R[27].actions[6].args[5]
  let c := recvBag 28
  let d := R[28].actions[9].args[5]
  have bags : Msg.cls E (a.inst τ) = Msg.cls E (c.inst σ) := (parts (parts (parts whole).2).2).1
  have prior := invariant laws tags "KeyExchangeResp" "KETranscriptR" 8 (by decide +kernel)
    (q := cls (R[28].actions[5].args[0].inst σ)) ⟨ex,valid,rfl⟩ ((accept.firingAt valid).action R[28].actions[5] (List.getElem_mem ..))
  have record := Pattern.replace_sound laws (a := R[28].actions[5].args[0]) (b := c) (by decide +kernel) σ accept.sorted prior
  have x := Pattern.field_mem laws τ sent.sorted a rfl (by decide +kernel) "Finish" (item a "Finish") (by decide +kernel) (by decide +kernel)
  have y := Pattern.field_mem laws σ accept.sorted c rfl (by decide +kernel) "Finish" (item c "Finish") (by decide +kernel) (by decide +kernel)
  rw [bags] at x
  have before := Pattern.field_eq laws (by decide : tags.Nodup) record x y
  have version : cls (v τ "version") = cls (v σ "version") := (parts (parts before).2).1
  have macClass := TamarinDyLean.cls_app_congr "hmac" [] (((args (send 27)).map (Term.inst τ)))
    (((args (recv 28)).map (Term.inst σ))) (by simpa only [List.map_map,Function.comp_def] using mac)
  have after : cls ((item b "Finish").inst τ) = cls ((item d "Finish").inst σ) := by
    apply binary "pair" rfl
    apply binary "pair" version
    apply binary "pair" (parts (parts (parts (parts whole).2).2).2).2
    exact macClass
  exact Pattern.edit_congr laws sent.sorted accept.sorted (a := a) (b := b) (c := c) (d := d)
    (k := "Finish") (x := item a "Finish") (y := item b "Finish") (u := item c "Finish") (v := item d "Finish")
    (by decide +kernel) (by decide +kernel) (by decide +kernel) bags before after

theorem match29 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j σ τ}
    (accept : Execution.Fired T ex i R[29] σ) (sent : Execution.Fired T ex j R[28] τ)
    (whole : cls ((body 28).inst τ) = cls ((expected 29).inst σ))
    (mac : values (send 28) τ = values (recv 29) σ) :
    cls (R[28].actions[8].args[5].inst τ) = cls (R[29].actions[5].args[5].inst σ) := by
  let a := sentBag 28
  let b := R[28].actions[8].args[5]
  let c := recvBag 29
  let d := R[29].actions[5].args[5]
  have bags : Msg.cls E (a.inst τ) = Msg.cls E (c.inst σ) := (parts (parts (parts whole).2).2).1
  have prior := invariant laws tags "KeyExchangeResp" "KETranscriptR" 8 (by decide +kernel)
    (q := cls (R[28].actions[5].args[0].inst τ)) ⟨ex,valid,rfl⟩ ((sent.firingAt valid).action R[28].actions[5] (List.getElem_mem ..))
  have record := Pattern.replace_sound laws (a := R[28].actions[5].args[0]) (b := a) (by decide +kernel) τ sent.sorted prior
  have x := Pattern.field_mem laws τ sent.sorted a rfl (by decide +kernel) "Finish_Rsp" (item a "Finish_Rsp") (by decide +kernel) (by decide +kernel)
  have y := Pattern.field_mem laws σ accept.sorted c rfl (by decide +kernel) "Finish_Rsp" (item c "Finish_Rsp") (by decide +kernel) (by decide +kernel)
  rw [← bags] at y
  have before := Pattern.field_eq laws (by decide : tags.Nodup) record x y
  have version : cls (v τ "version") = cls (v σ "version") := (parts (parts before).2).1
  have macClass := TamarinDyLean.cls_app_congr "hmac" [] (((args (send 28)).map (Term.inst τ)))
    (((args (recv 29)).map (Term.inst σ))) (by simpa only [List.map_map,Function.comp_def] using mac)
  have after : cls ((item b "Finish_Rsp").inst τ) = cls ((item d "Finish_Rsp").inst σ) := by
    apply binary "pair" rfl
    apply binary "pair" version
    exact macClass
  exact Pattern.edit_congr laws sent.sorted accept.sorted (a := a) (b := b) (c := c) (d := d)
    (k := "Finish_Rsp") (x := item a "Finish_Rsp") (y := item b "Finish_Rsp") (u := item c "Finish_Rsp") (v := item d "Finish_Rsp")
    (by decide +kernel) (by decide +kernel) (by decide +kernel) bags before after

end spdm_kex.FinishRecords
