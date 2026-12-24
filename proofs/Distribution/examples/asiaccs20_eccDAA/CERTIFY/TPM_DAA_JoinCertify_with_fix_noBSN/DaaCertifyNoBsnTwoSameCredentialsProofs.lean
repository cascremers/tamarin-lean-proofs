import Distribution.examples.asiaccs20_eccDAA.CERTIFY.TPM_DAA_JoinCertify_with_fix_noBSN.ReplayModel
import Distribution.examples.asiaccs20_eccDAA.CERTIFY.TPM_DAA_JoinCertify_with_fix_noBSN.Replay.oracle_correctness_no_verify

namespace TPM_DAA_JoinCertify_with_fix_noBSN.Replay.SameCredentials
open DY Tamarin

/-- Create_Generic_DAA_Key in the honest transcript. -/
def bs68 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"aes_key", .msg⟩, .app "KDF_AES" [.fresh 9]),
   (⟨"g", .fresh⟩, .fresh 185),
   (⟨"genP", .fresh⟩, .fresh 186),
   (⟨"keyID", .fresh⟩, .fresh 187),
   (⟨"AS", .pub⟩, .pub "$AS")]
def i68 : transition.Input := ⟨.rule ⟨33, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs68, [12])⟩
def s68 : ExecTrace := runStep transition s67 i68
theorem r68 : s68.Reachable transition := reachable_step r67 i68
  (TamarinDyLean.Replay.wf sig Create_Generic_DAA_Key.deep bs68 (by decide +kernel) (by native_decide))

/-- Host_Load_Qk_For_Ceritfication in the honest transcript. -/
def bs69 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"keyID", .msg⟩, .fresh 187),
   (⟨"g", .msg⟩, .fresh 185),
   (⟨"aes_key", .msg⟩, .app "KDF_AES" [.fresh 9]),
   (⟨"genP", .msg⟩, .fresh 186),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"basename", .msg⟩, .pub "bottom"),
   (⟨"sl", .msg⟩, .fresh 147),
   (⟨"r", .msg⟩, .fresh 123),
   (⟨"y", .msg⟩, .fresh 1),
   (⟨"x", .msg⟩, .fresh 0),
   (⟨"Q", .msg⟩, .app "multp" [.fresh 38, .pub "P1"]),
   (⟨"E", .msg⟩, .app "E_S" [.fresh 157, .app "multp" [.fresh 147, TamarinDyLean.Replay.ground bs54 ⟨"B", .msg⟩]]),
   (⟨"cv1", .msg⟩, .fresh 156)]
def i69 : transition.Input := ⟨.rule ⟨35, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs69, [189, 168])⟩
def s69 : ExecTrace := runStep transition s68 i69
theorem r69 : s69.Reachable transition := reachable_step r68 i69
  (TamarinDyLean.Replay.wf sig Host_Load_Qk_For_Ceritfication.deep bs69 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the honest transcript. -/
def bs70 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, .app "pair" [.app "pk" [.app "KDF_EK" [.fresh 10]], .app "pair" [.app "DAAKeyID" [.fresh 187], .app "pair" [.app "senc" [.fresh 185, .app "KDF_AES" [.fresh 9]], .app "pair" [.app "QPub" [.pub "Generic_DAA_public_data", .app "multp" [.fresh 185, .fresh 186]], .app "pair" [.app "H_k_6" [.pub "CredentialData", .app "multp" [.fresh 147, .app "multp" [.fresh 123, .pub "P1"]], .app "multp" [.fresh 147, TamarinDyLean.Replay.ground bs54 ⟨"B", .msg⟩], .app "multp" [.fresh 147, TamarinDyLean.Replay.ground bs54 ⟨"C", .msg⟩], .app "multp" [.fresh 147, TamarinDyLean.Replay.ground bs54 ⟨"D", .msg⟩], TamarinDyLean.Replay.ground bs69 ⟨"E", .msg⟩], .app "pair" [.app "Nonce" [.fresh 156], .pub "TPM2_Certify"]]]]]])]
def i70 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs70, [192, 17])⟩
def s70 : ExecTrace := runStep transition s69 i70
theorem r70 : s70.Reachable transition := reachable_step r69 i70
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs70 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the honest transcript. -/
def bs71 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$AS"),
   (⟨"B", .pub⟩, .pub "$PS"),
   (⟨"x", .msg⟩, TamarinDyLean.Replay.ground bs70 ⟨"x", .msg⟩)]
def i71 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs71, [195])⟩
def s71 : ExecTrace := runStep transition s70 i71
theorem r71 : s71.Reachable transition := reachable_step r70 i71
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs71 (by decide +kernel) (by native_decide))

/-- TPM2_Load_And_Certify in the honest transcript. -/
def bs72 : TamarinDyLean.Replay.Bindings :=
  [(⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"keyID", .msg⟩, .fresh 187),
   (⟨"g", .fresh⟩, .fresh 185),
   (⟨"aes_key", .msg⟩, .app "KDF_AES" [.fresh 9]),
   (⟨"genP", .fresh⟩, .fresh 186),
   (⟨"R", .msg⟩, .app "multp" [.fresh 147, .app "multp" [.fresh 123, .pub "P1"]]),
   (⟨"S", .msg⟩, .app "multp" [.fresh 147, TamarinDyLean.Replay.ground bs54 ⟨"B", .msg⟩]),
   (⟨"T", .msg⟩, .app "multp" [.fresh 147, TamarinDyLean.Replay.ground bs54 ⟨"C", .msg⟩]),
   (⟨"W", .msg⟩, .app "multp" [.fresh 147, TamarinDyLean.Replay.ground bs54 ⟨"D", .msg⟩]),
   (⟨"E", .msg⟩, TamarinDyLean.Replay.ground bs69 ⟨"E", .msg⟩),
   (⟨"cv1val_in", .msg⟩, .app "Nonce" [.fresh 156]),
   (⟨"f", .fresh⟩, .fresh 38),
   (⟨"cv1val", .msg⟩, .app "Nonce" [.fresh 156]),
   (⟨"r_cv1", .fresh⟩, .fresh 157),
   (⟨"rnd_n_C", .fresh⟩, .fresh 198)]
def i72 : transition.Input := ⟨.rule ⟨36, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs72, [197, 41, 12, 160])⟩
def s72 : ExecTrace := runStep transition s71 i72
theorem r72 : s72.Reachable transition := reachable_step r71 i72
  (TamarinDyLean.Replay.wf sig TPM2_Load_And_Certify.deep bs72 (by decide +kernel) (by native_decide))

/-- ChanOut_S in the honest transcript. -/
def bs73 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$PS"),
   (⟨"B", .pub⟩, .pub "$AS"),
   (⟨"x", .msg⟩, .app "pair" [.app "DAAKeyID" [.fresh 187], .app "pair" [.app "certData" [.pub "certificationData", .app "QName" [.pub "SHA256", .app "H_SHA256" [.app "QPub" [.pub "Generic_DAA_public_data", .app "multp" [.fresh 185, .fresh 186]]]]], .app "pair" [.app "plus" [.fresh 157, .app "multp" [.app "H_n_2" [.app "Nonce" [.fresh 198], .app "H_k_2" [.app "H_k_6" [.pub "CredentialData", TamarinDyLean.Replay.ground bs72 ⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs72 ⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs72 ⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs72 ⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs69 ⟨"E", .msg⟩], .app "H_6" [.app "certData" [.pub "certificationData", .app "QName" [.pub "SHA256", .app "H_SHA256" [.app "QPub" [.pub "Generic_DAA_public_data", .app "multp" [.fresh 185, .fresh 186]]]]]]]], .fresh 38]], .app "pair" [.app "Nonce" [.fresh 198], .pub "ret_TPM2_Certify"]]]])]
def i73 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs73, [200, 18])⟩
def s73 : ExecTrace := runStep transition s72 i73
theorem r73 : s73.Reachable transition := reachable_step r72 i73
  (TamarinDyLean.Replay.wf sig ChanOut_S.deep bs73 (by decide +kernel) (by native_decide))

/-- ChanIn_S in the honest transcript. -/
def bs74 : TamarinDyLean.Replay.Bindings :=
  [(⟨"A", .pub⟩, .pub "$PS"),
   (⟨"B", .pub⟩, .pub "$AS"),
   (⟨"x", .msg⟩, TamarinDyLean.Replay.ground bs73 ⟨"x", .msg⟩)]
def i74 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs74, [202])⟩
def s74 : ExecTrace := runStep transition s73 i74
theorem r74 : s74.Reachable transition := reachable_step r73 i74
  (TamarinDyLean.Replay.wf sig ChanIn_S.deep bs74 (by decide +kernel) (by native_decide))

/-- Host_Receive_Certified_Q_k in the honest transcript. -/
def bs75 : TamarinDyLean.Replay.Bindings :=
  [(⟨"PS", .pub⟩, .pub "$PS"),
   (⟨"AS", .pub⟩, .pub "$AS"),
   (⟨"keyID", .msg⟩, .fresh 187),
   (⟨"g", .msg⟩, .fresh 185),
   (⟨"genP", .msg⟩, .fresh 186),
   (⟨"r_cv1", .msg⟩, .fresh 157),
   (⟨"h2", .msg⟩, .app "H_n_2" [.app "Nonce" [.fresh 198], .app "H_k_2" [.app "H_k_6" [.pub "CredentialData", TamarinDyLean.Replay.ground bs72 ⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs72 ⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs72 ⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs72 ⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs69 ⟨"E", .msg⟩], .app "H_6" [.app "certData" [.pub "certificationData", .app "QName" [.pub "SHA256", .app "H_SHA256" [.app "QPub" [.pub "Generic_DAA_public_data", .app "multp" [.fresh 185, .fresh 186]]]]]]]]),
   (⟨"f", .msg⟩, .fresh 38),
   (⟨"rnd_n_C", .msg⟩, .fresh 198),
   (⟨"TPM_EK_Seed", .fresh⟩, .fresh 10),
   (⟨"small_c", .msg⟩, .app "H_k_6" [.pub "CredentialData", TamarinDyLean.Replay.ground bs72 ⟨"R", .msg⟩, TamarinDyLean.Replay.ground bs72 ⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs72 ⟨"T", .msg⟩, TamarinDyLean.Replay.ground bs72 ⟨"W", .msg⟩, TamarinDyLean.Replay.ground bs69 ⟨"E", .msg⟩]),
   (⟨"sl", .msg⟩, .fresh 147),
   (⟨"A", .msg⟩, .app "multp" [.fresh 123, .pub "P1"]),
   (⟨"B", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"B", .msg⟩),
   (⟨"C", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"C", .msg⟩),
   (⟨"D", .msg⟩, TamarinDyLean.Replay.ground bs54 ⟨"D", .msg⟩),
   (⟨"S", .msg⟩, TamarinDyLean.Replay.ground bs72 ⟨"S", .msg⟩)]
def i75 : transition.Input := ⟨.rule ⟨37, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs75, [204, 193])⟩
def s75 : ExecTrace := runStep transition s74 i75
theorem r75 : s75.Reachable transition := reachable_step r74 i75
  (TamarinDyLean.Replay.wf sig Host_Receive_Certified_Q_k.deep bs75 (by decide +kernel) (by native_decide))

theorem oracle_correctness_two_certs_same_credentials_proof : oracle_correctness_two_certs_same_credentials := by
  apply (semantics_iff oracle_correctness_two_certs_same_credentials.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s75, r75, linear_of_nodup s75 (by native_decide),
    TamarinDyLean.Replay.restrictions _ _ (by native_decide),
    TamarinDyLean.ev_true (actionAt_iff s75) (by native_decide)⟩

end TPM_DAA_JoinCertify_with_fix_noBSN.Replay.SameCredentials
