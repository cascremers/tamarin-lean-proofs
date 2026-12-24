-- The replay of Tamarin's trace for lemma `exists_trace` of `examples/jcs18/trace-existence.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.jcs18.trace_existence.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.jcs18.trace_existence.ReplayModel

set_option tamarin.corpusLemmas true

namespace DNP3AsymmTraceExists.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "$USR" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"AK", .fresh⟩, .fresh 2)]
def i2 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"AK", .fresh⟩, .fresh 2), (⟨"UK_i_USR_O", .fresh⟩, .fresh 5), (⟨"linkid", .fresh⟩, .fresh 12), (⟨"oid", .fresh⟩, .fresh 7), (⟨"os", .fresh⟩, .fresh 11), (⟨"ou", .fresh⟩, .fresh 9), (⟨"outstation_priv_key", .fresh⟩, .fresh 14), (⟨"uid", .fresh⟩, .fresh 6), (⟨"us", .fresh⟩, .fresh 10), (⟨"user_priv_key", .fresh⟩, .fresh 13), (⟨"uu", .fresh⟩, .fresh 8), (⟨"OUTSTATION", .pub⟩, .pub "$OSID"), (⟨"USR", .pub⟩, .pub "$USR")]
def i3 : transition.Input := ⟨.rule ⟨17, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [4])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"linkid", .fresh⟩, .fresh 12), (⟨"outstation_priv_key", .fresh⟩, .fresh 14), (⟨"uid", .fresh⟩, .fresh 6), (⟨"us", .fresh⟩, .fresh 10), (⟨"user_priv_key", .fresh⟩, .fresh 13), (⟨"uu", .fresh⟩, .fresh 8), (⟨"AK", .msg⟩, .fresh 2), (⟨"anystate", .msg⟩, .pub "Init"), (⟨"cCS", .msg⟩, .app "pair" [.pub "0", .pub "none"]), (⟨"mCS", .msg⟩, .app "pair" [.pub "0", .pub "none"]), (⟨"OSID", .pub⟩, .pub "$OSID"), (⟨"USR", .pub⟩, .pub "$USR")]
def i4 : transition.Input := ⟨.rule ⟨18, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [16, 18])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"CD_j", .fresh⟩, .fresh 33), (⟨"linkid", .fresh⟩, .fresh 12), (⟨"oid", .fresh⟩, .fresh 7), (⟨"os", .fresh⟩, .fresh 11), (⟨"ou", .fresh⟩, .fresh 9), (⟨"outstation_priv_key", .fresh⟩, .fresh 14), (⟨"user_priv_key", .fresh⟩, .fresh 13), (⟨"AK", .msg⟩, .fresh 2), (⟨"CDSK", .msg⟩, .pub "undefined"), (⟨"KSQ", .msg⟩, .pub "0"), (⟨"MDSK", .msg⟩, .pub "undefined"), (⟨"UK_i_USR_O", .msg⟩, .fresh 5), (⟨"auth_keys_used", .msg⟩, .pub "usb_stick"), (⟨"cCSQ", .msg⟩, .pub "0"), (⟨"cChal", .msg⟩, .pub "none"), (⟨"keystatus", .msg⟩, .pub "NOT_INIT"), (⟨"lastkeystatus", .msg⟩, .pub "none"), (⟨"mCSQ", .msg⟩, .pub "0"), (⟨"mChal", .msg⟩, .pub "none"), (⟨"update_key_method", .msg⟩, .pub "Initial"), (⟨"OSID", .pub⟩, .pub "$OSID"), (⟨"USR", .pub⟩, .pub "$USR")]
def i5 : transition.Input := ⟨.rule ⟨19, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [17, 24, 19, 23, 1])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"CD_b", .fresh⟩, .fresh 38), (⟨"linkid", .fresh⟩, .fresh 12), (⟨"oid", .fresh⟩, .fresh 7), (⟨"outstation_priv_key", .fresh⟩, .fresh 14), (⟨"user_priv_key", .fresh⟩, .fresh 13), (⟨"AK", .msg⟩, .fresh 2), (⟨"OSID", .pub⟩, .pub "$OSID"), (⟨"USR", .pub⟩, .pub "$USR")]
def i6 : transition.Input := ⟨.rule ⟨13, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [19])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 7), (⟨"val", .msg⟩, .pub "0")]
def i7 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [26])⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "pair" [.app "h" [.pub "0"], .app "pair" [.pub "$USR", .app "pair" [.pub "NOT_INIT", .fresh 33]]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"CDSK_j_USR_O", .fresh⟩, .fresh 48), (⟨"MDSK_j_USR_O", .fresh⟩, .fresh 49), (⟨"linkid", .fresh⟩, .fresh 12), (⟨"newus", .fresh⟩, .fresh 50), (⟨"outstation_priv_key", .fresh⟩, .fresh 14), (⟨"uid", .fresh⟩, .fresh 6), (⟨"us", .fresh⟩, .fresh 10), (⟨"user_priv_key", .fresh⟩, .fresh 13), (⟨"uu", .fresh⟩, .fresh 8), (⟨"AK", .msg⟩, .fresh 2), (⟨"CD_j", .msg⟩, .fresh 33), (⟨"KSQ", .msg⟩, .app "h" [.pub "0"]), (⟨"UK_i_USR_O", .msg⟩, .fresh 5), (⟨"auth_keys_used", .msg⟩, .pub "usb_stick"), (⟨"cCS", .msg⟩, .app "pair" [.pub "0", .pub "none"]), (⟨"keystatus", .msg⟩, .pub "NOT_INIT"), (⟨"mCS", .msg⟩, .app "pair" [.pub "0", .pub "none"]), (⟨"update_key_method", .msg⟩, .pub "Initial"), (⟨"OSID", .pub⟩, .pub "$OSID"), (⟨"USR", .pub⟩, .pub "$USR")]
def i9 : transition.Input := ⟨.rule ⟨11, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [31, 18, 20, 47])⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.app "pair" [.app "h" [.app "h" [.pub "0"]], .app "pair" [.pub "$USR", .fresh 38]] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 6), (⟨"val", .msg⟩, .pub "0")]
def i11 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [25])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 7), (⟨"val", .msg⟩, .app "h" [.pub "0"])]
def i12 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [43])⟩
def s12 : ExecTrace := runStep transition s11 i12
def i13 : transition.Input := ⟨.isend, (.app "pair" [.app "h" [.pub "0"], .app "pair" [.pub "$USR", .app "senc" [.app "pair" [.fresh 48, .app "pair" [.fresh 49, .app "pair" [.app "h" [.pub "0"], .app "pair" [.pub "$USR", .app "pair" [.pub "NOT_INIT", .fresh 33]]]]], .fresh 5]]] : GTerm).eval sig⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"CD_j_plus_1", .fresh⟩, .fresh 69), (⟨"linkid", .fresh⟩, .fresh 12), (⟨"newos", .fresh⟩, .fresh 70), (⟨"oid", .fresh⟩, .fresh 7), (⟨"os", .fresh⟩, .fresh 11), (⟨"ou", .fresh⟩, .fresh 9), (⟨"outstation_priv_key", .fresh⟩, .fresh 14), (⟨"user_priv_key", .fresh⟩, .fresh 13), (⟨"AK", .msg⟩, .fresh 2), (⟨"CDSK_j_USR_O", .msg⟩, .fresh 48), (⟨"CD_j", .msg⟩, .fresh 33), (⟨"KSQ", .msg⟩, .app "h" [.pub "0"]), (⟨"MDSK_j_USR_O", .msg⟩, .fresh 49), (⟨"UK_i_USR_O", .msg⟩, .fresh 5), (⟨"auth_keys_used", .msg⟩, .pub "usb_stick"), (⟨"cCSQ", .msg⟩, .pub "0"), (⟨"cChal", .msg⟩, .pub "none"), (⟨"keystatus", .msg⟩, .pub "NOT_INIT"), (⟨"mCSQ", .msg⟩, .pub "0"), (⟨"mChal", .msg⟩, .pub "none"), (⟨"update_key_method", .msg⟩, .pub "Initial"), (⟨"OSID", .pub⟩, .pub "$OSID"), (⟨"USR", .pub⟩, .pub "$USR")]
def i14 : transition.Input := ⟨.rule ⟨12, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [35, 44, 36, 19, 21, 68])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"CD", .fresh⟩, .fresh 76), (⟨"linkid", .fresh⟩, .fresh 12), (⟨"oid", .fresh⟩, .fresh 7), (⟨"os", .fresh⟩, .fresh 70), (⟨"ou", .fresh⟩, .fresh 9), (⟨"outstation_priv_key", .fresh⟩, .fresh 14), (⟨"user_priv_key", .fresh⟩, .fresh 13), (⟨"AK", .msg⟩, .fresh 2), (⟨"KSQ", .msg⟩, .app "h" [.app "h" [.pub "0"]]), (⟨"cCSQ", .msg⟩, .app "h" [.pub "0"]), (⟨"cChal", .msg⟩, .pub "none"), (⟨"mCS", .msg⟩, .app "pair" [.app "h" [.pub "0"], .pub "none"]), (⟨"OSID", .pub⟩, .pub "$OSID"), (⟨"USR", .pub⟩, .pub "$USR")]
def i15 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [72, 65, 19])⟩
def s15 : ExecTrace := runStep transition s14 i15
def i16 : transition.Input := ⟨.isend, (.app "pair" [.app "h" [.app "h" [.pub "0"]], .app "pair" [.pub "$USR", .fresh 76]] : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
def i17 : transition.Input := ⟨.isend, (.app "pair" [.pub "?KSQ", .app "pair" [.pub "$USR", .app "pair" [.pub "OK", .app "pair" [.pub "?CD_j_plus_1.1", .app "hmac" [.app "pair" [.app "h" [.pub "0"], .app "pair" [.pub "$USR", .app "senc" [.app "pair" [.fresh 48, .app "pair" [.fresh 49, .app "pair" [.app "h" [.pub "0"], .app "pair" [.pub "$USR", .app "pair" [.pub "NOT_INIT", .fresh 33]]]]], .fresh 5]]], .fresh 49]]]]] : GTerm).eval sig⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"cid", .fresh⟩, .fresh 86), (⟨"linkid", .fresh⟩, .fresh 12), (⟨"outstation_priv_key", .fresh⟩, .fresh 14), (⟨"uid", .fresh⟩, .fresh 6), (⟨"us", .fresh⟩, .fresh 50), (⟨"user_priv_key", .fresh⟩, .fresh 13), (⟨"uu", .fresh⟩, .fresh 8), (⟨"AK", .msg⟩, .fresh 2), (⟨"CDSK_j_USR_O", .msg⟩, .fresh 48), (⟨"CD_j_plus_1", .msg⟩, .pub "?CD_j_plus_1.1"), (⟨"KSQ", .msg⟩, .pub "?KSQ"), (⟨"MDSK_j_USR_O", .msg⟩, .fresh 49), (⟨"SKCM_j", .msg⟩, .app "pair" [.app "h" [.pub "0"], .app "pair" [.pub "$USR", .app "senc" [.app "pair" [.fresh 48, .app "pair" [.fresh 49, .app "pair" [.app "h" [.pub "0"], .app "pair" [.pub "$USR", .app "pair" [.pub "NOT_INIT", .fresh 33]]]]], .fresh 5]]]), (⟨"cCSQ", .msg⟩, .pub "0"), (⟨"cChal", .msg⟩, .pub "none"), (⟨"mCSQ", .msg⟩, .pub "0"), (⟨"OSID", .pub⟩, .pub "$OSID"), (⟨"USR", .pub⟩, .pub "$USR")]
def i18 : transition.Input := ⟨.rule ⟨16, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [52, 61, 18, 85])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"cinvar", .fresh⟩, .fresh 89), (⟨"linkid", .fresh⟩, .fresh 12), (⟨"outstation_priv_key", .fresh⟩, .fresh 14), (⟨"uid", .fresh⟩, .fresh 6), (⟨"us", .fresh⟩, .fresh 50), (⟨"user_priv_key", .fresh⟩, .fresh 13), (⟨"uu", .fresh⟩, .fresh 8), (⟨"AK", .msg⟩, .fresh 2), (⟨"CD", .msg⟩, .fresh 76), (⟨"CDSK_j_USR_O", .msg⟩, .fresh 48), (⟨"CSQ", .msg⟩, .app "h" [.app "h" [.pub "0"]]), (⟨"MDSK_j_USR_O", .msg⟩, .fresh 49), (⟨"UK_i_USR_O", .msg⟩, .fresh 5), (⟨"auth_keys_used", .msg⟩, .pub "usb_stick"), (⟨"cCS", .msg⟩, .app "pair" [.app "h" [.pub "0"], .pub "none"]), (⟨"mCS", .msg⟩, .app "pair" [.app "h" [.pub "0"], .pub "none"]), (⟨"update_key_method", .msg⟩, .pub "Initial"), (⟨"ASDU", .pub⟩, .pub "$ASDU"), (⟨"OSID", .pub⟩, .pub "$OSID"), (⟨"USR", .pub⟩, .pub "$USR")]
def i19 : transition.Input := ⟨.rule ⟨20, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [88, 18, 53, 83])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"AK", .fresh⟩, .fresh 2), (⟨"CD_a", .fresh⟩, .fresh 94), (⟨"UK_i_USR_O", .fresh⟩, .fresh 95), (⟨"linkid", .fresh⟩, .fresh 12), (⟨"outstation_priv_key", .fresh⟩, .fresh 14), (⟨"uid", .fresh⟩, .fresh 6), (⟨"us", .fresh⟩, .fresh 50), (⟨"user_priv_key", .fresh⟩, .fresh 13), (⟨"uu", .fresh⟩, .fresh 8), (⟨"CD_b", .msg⟩, .fresh 38), (⟨"KSQ", .msg⟩, .app "h" [.app "h" [.pub "0"]]), (⟨"cCS", .msg⟩, .app "pair" [.app "h" [.app "h" [.pub "0"]], .app "pair" [.fresh 89, .app "pair" [.app "h" [.app "h" [.pub "0"]], .app "pair" [.pub "$USR", .fresh 76]]]]), (⟨"mCS", .msg⟩, .app "pair" [.app "h" [.pub "0"], .pub "none"]), (⟨"OSID", .pub⟩, .pub "$OSID"), (⟨"USR", .pub⟩, .pub "$USR")]
def i20 : transition.Input := ⟨.rule ⟨15, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [91, 18, 58])⟩
def s20 : ExecTrace := runStep transition s19 i20
def i21 : transition.Input := ⟨.isend, (.app "pair" [.app "h" [.app "h" [.pub "0"]], .app "pair" [.pub "$USR", .app "hmac" [.app "pair" [.app "h" [.app "h" [.pub "0"]], .app "pair" [.app "pair" [.app "h" [.app "h" [.pub "0"]], .app "pair" [.pub "$USR", .fresh 76]], .pub "$ASDU"]], .fresh 48]]] : GTerm).eval sig⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"linkid", .fresh⟩, .fresh 12), (⟨"oid", .fresh⟩, .fresh 7), (⟨"os", .fresh⟩, .fresh 70), (⟨"ou", .fresh⟩, .fresh 9), (⟨"outstation_priv_key", .fresh⟩, .fresh 14), (⟨"user_priv_key", .fresh⟩, .fresh 13), (⟨"AK", .msg⟩, .fresh 2), (⟨"CD", .msg⟩, .fresh 76), (⟨"CDSK_j_USR_O", .msg⟩, .fresh 48), (⟨"CSQ", .msg⟩, .app "h" [.app "h" [.pub "0"]]), (⟨"KSQ", .msg⟩, .app "h" [.app "h" [.pub "0"]]), (⟨"MDSK_j_USR_O", .msg⟩, .fresh 49), (⟨"UK_i_USR_O", .msg⟩, .fresh 5), (⟨"auth_keys_used", .msg⟩, .pub "usb_stick"), (⟨"cCS", .msg⟩, .app "pair" [.app "h" [.pub "0"], .pub "none"]), (⟨"mCS", .msg⟩, .app "pair" [.app "h" [.pub "0"], .pub "none"]), (⟨"update_key_method", .msg⟩, .pub "Initial"), (⟨"ASDU", .pub⟩, .pub "$ASDU"), (⟨"OSID", .pub⟩, .pub "$OSID"), (⟨"USR", .pub⟩, .pub "$USR")]
def i22 : transition.Input := ⟨.rule ⟨22, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [78, 79, 19, 74, 102])⟩
def s22 : ExecTrace := runStep transition s21 i22
def i23 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.app "h" [.app "h" [.app "h" [.pub "0"]]], .app "pair" [.pub "$USR", .app "aenc" [.app "pair" [.pub "$USR", .app "pair" [.fresh 95, .fresh 38]], .app "pk" [.fresh 14]]]], .app "sign" [.app "pair" [.app "pair" [.pub "$OSID", .app "pair" [.fresh 94, .app "pair" [.fresh 38, .app "h" [.app "h" [.pub "0"]]]]], .app "aenc" [.app "pair" [.pub "$USR", .app "pair" [.fresh 95, .fresh 38]], .app "pk" [.fresh 14]]], .fresh 13]] : GTerm).eval sig⟩
def s23 : ExecTrace := runStep transition s22 i23
def i24 : transition.Input := ⟨.isend, (.fresh 94 : GTerm).eval sig⟩
def s24 : ExecTrace := runStep transition s23 i24
def bs25 : TamarinDyLean.Replay.Bindings := [(⟨"linkid", .fresh⟩, .fresh 12), (⟨"newou", .fresh⟩, .fresh 109), (⟨"oid", .fresh⟩, .fresh 7), (⟨"os", .fresh⟩, .fresh 70), (⟨"ou", .fresh⟩, .fresh 9), (⟨"outstation_priv_key", .fresh⟩, .fresh 14), (⟨"user_priv_key", .fresh⟩, .fresh 13), (⟨"AK", .msg⟩, .fresh 2), (⟨"CD_a", .msg⟩, .fresh 94), (⟨"CD_b", .msg⟩, .fresh 38), (⟨"KSQ", .msg⟩, .app "h" [.app "h" [.pub "0"]]), (⟨"UK_i_USR_O", .msg⟩, .fresh 95), (⟨"cCS", .msg⟩, .app "pair" [.app "h" [.app "h" [.pub "0"]], .app "pair" [.app "h" [.app "h" [.pub "0"]], .app "pair" [.pub "$USR", .fresh 76]]]), (⟨"mCS", .msg⟩, .app "pair" [.app "h" [.pub "0"], .pub "none"]), (⟨"ukcsu1", .msg⟩, .app "sign" [.app "pair" [.app "pair" [.pub "$OSID", .app "pair" [.fresh 94, .app "pair" [.fresh 38, .app "h" [.app "h" [.pub "0"]]]]], .app "aenc" [.app "pair" [.pub "$USR", .app "pair" [.fresh 95, .fresh 38]], .app "pk" [.fresh 14]]], .fresh 13]), (⟨"OSID", .pub⟩, .pub "$OSID"), (⟨"USR", .pub⟩, .pub "$USR")]
def i25 : transition.Input := ⟨.rule ⟨34, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs25, [104, 40, 19, 108, 106])⟩
def s25 : ExecTrace := runStep transition s24 i25
def i26 : transition.Input := ⟨.isend, (.app "hmac" [.app "pair" [.pub "$USR", .app "pair" [.fresh 38, .app "pair" [.fresh 94, .app "h" [.app "h" [.app "h" [.pub "0"]]]]]], .fresh 95] : GTerm).eval sig⟩
def s26 : ExecTrace := runStep transition s25 i26
def bs27 : TamarinDyLean.Replay.Bindings := [(⟨"CD_a", .fresh⟩, .fresh 94), (⟨"UK_i_USR_O", .fresh⟩, .fresh 95), (⟨"linkid", .fresh⟩, .fresh 12), (⟨"newuu", .fresh⟩, .fresh 116), (⟨"outstation_priv_key", .fresh⟩, .fresh 14), (⟨"uid", .fresh⟩, .fresh 6), (⟨"us", .fresh⟩, .fresh 50), (⟨"user_priv_key", .fresh⟩, .fresh 13), (⟨"uu", .fresh⟩, .fresh 8), (⟨"AK", .msg⟩, .fresh 2), (⟨"CD_b", .msg⟩, .fresh 38), (⟨"KSQ", .msg⟩, .app "h" [.app "h" [.pub "0"]]), (⟨"cCS", .msg⟩, .app "pair" [.app "h" [.app "h" [.pub "0"]], .app "pair" [.fresh 89, .app "pair" [.app "h" [.app "h" [.pub "0"]], .app "pair" [.pub "$USR", .fresh 76]]]]), (⟨"mCS", .msg⟩, .app "pair" [.app "h" [.pub "0"], .pub "none"]), (⟨"OSID", .pub⟩, .pub "$OSID"), (⟨"USR", .pub⟩, .pub "$USR")]
def i27 : transition.Input := ⟨.rule ⟨35, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs27, [97, 98, 18, 115])⟩
def s27 : ExecTrace := runStep transition s26 i27

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "$USR") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig DNP3AsymmTraceExists.Authority_Symm_Key.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig DNP3AsymmTraceExists.Initial_key_pre_distribution.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig DNP3AsymmTraceExists.S1_SKSR_session_key_status_request.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig DNP3AsymmTraceExists.S2_SKS_session_key_status.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig DNP3AsymmTraceExists.U2_UKCRp_Key_Change_Reply.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig DNP3AsymmTraceExists.CountUp.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.app "h" [.pub "0"], .app "pair" [.pub "$USR", .app "pair" [.pub "NOT_INIT", .app "snd" [.app "snd" [.app "snd" [.sent 37]]]]]]) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig DNP3AsymmTraceExists.S3_SKC_session_key_change.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.app "pair" [.app "h" [.app "h" [.pub "0"]], .app "pair" [.pub "$USR", .app "snd" [.sent 41]]]) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig DNP3AsymmTraceExists.CountUp.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig DNP3AsymmTraceExists.CountUp.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (Deriv.sound sig s12 (.app "pair" [.app "h" [.pub "0"], .app "pair" [.pub "$USR", .app "snd" [.app "snd" [.sent 56]]]]) _ (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig DNP3AsymmTraceExists.S4_SKS_session_key_status.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig DNP3AsymmTraceExists.A2_C_AC_Authentication_Challenge.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.app "pair" [.app "h" [.app "h" [.pub "0"]], .app "pair" [.pub "$USR", .app "snd" [.app "snd" [.sent 81]]]]) _ (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (Deriv.sound sig s16 (.app "pair" [.pub "?KSQ", .app "pair" [.pub "$USR", .app "pair" [.pub "OK", .app "pair" [.pub "?CD_j_plus_1.1", .app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 75]]]]]]]]) _ (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig DNP3AsymmTraceExists.S5_receive_SKS_confirmation.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig DNP3AsymmTraceExists.A3_C_AR_Authentication_Reply.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig DNP3AsymmTraceExists.U3_U4_U5_new_update_key_asymmetric_mode.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (Deriv.sound sig s20 (.app "pair" [.app "h" [.app "h" [.pub "0"]], .app "pair" [.pub "$USR", .app "snd" [.app "snd" [.sent 93]]]]) _ (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig DNP3AsymmTraceExists.A4_receive_C_AC_of_ASDU.deep bs22 (by native_decide) (by native_decide))
theorem r23 : s23.Reachable transition := reachable_step r22 i23 (Deriv.sound sig s22 (.app "pair" [.app "pair" [.app "h" [.app "h" [.app "h" [.pub "0"]]], .app "pair" [.pub "$USR", .app "snd" [.app "snd" [.app "fst" [.app "snd" [.sent 100]]]]]], .app "snd" [.app "snd" [.sent 100]]]) _ (by native_decide))
theorem r24 : s24.Reachable transition := reachable_step r23 i24 (Deriv.sound sig s23 (.app "fst" [.sent 100]) _ (by native_decide))
theorem r25 : s25.Reachable transition := reachable_step r24 i25 (TamarinDyLean.Replay.wf sig DNP3AsymmTraceExists.U6_UKCS_Update_Key_Change_Signature.deep bs25 (by native_decide) (by native_decide))
theorem r26 : s26.Reachable transition := reachable_step r25 i26 (Deriv.sound sig s25 (.sent 113) _ (by native_decide))
theorem r27 : s27.Reachable transition := reachable_step r26 i27 (TamarinDyLean.Replay.wf sig DNP3AsymmTraceExists.U7_receive_UKCC_from_Outstation_asymm.deep bs27 (by native_decide) (by native_decide))

theorem reachable : s27.Reachable transition := r27

theorem linear : Linear TamarinDyLean.DFact s27 := linear_of_nodup s27 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s27).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s27 DNP3AsymmTraceExists.exists_trace.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s27))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s27 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : DNP3AsymmTraceExists.exists_trace := (semantics_iff DNP3AsymmTraceExists.exists_trace.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s27, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s27) (by native_decide)⟩
end DNP3AsymmTraceExists.Replay
