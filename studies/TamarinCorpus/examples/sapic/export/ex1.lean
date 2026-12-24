-- The theory of `examples/sapic/export/ex1.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `ex1.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory ChannelsTestOne

begin

// Function signature and definition of the equational theory E

builtins: dest-pairing
functions: bij/1, kdf/1, pair/2, sdec/2 [destructor],
           senc/2, unbij/1
equations:
    bij(unbij(x)) = x,
    fst(<x.1, x.2>) = x.1,
    sdec(senc(x.1, x.2), x.2) = x.1,
    snd(<x.1, x.2>) = x.2

heuristic: p

lemma secret:
  all-traces "¬(∃ x #i #j. (Secret( x ) @ #i) ∧ (!KU( x ) @ #j))"
/*
guarded formula characterizing all counter-examples:
"∃ x #i #j. (Secret( x ) @ #i) ∧ (!KU( x ) @ #j)"
*/
by sorry

lemma received:
  exists-trace "∃ x #i. Received( x ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ x #i. (Received( x ) @ #i)"
*/
by sorry

// process: new sk.1:skey;
rule (modulo E) Init[color=#ffffff,
                     issapicrule, role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: new sk.1:skey;
rule (modulo E) newskskey_0_[color=#ffffff,
                             issapicrule, role='Process']:
   [ State_( ), Fr( sk.1 ) ] --> [ State_1( sk.1 ) ]

// process: |
rule (modulo E) p_0_1[color=#ffffff, issapicrule,
                      role='Process']:
   [ State_1( sk.1 ) ] --> [ State_11( sk.1 ), State_12( sk.1 ) ]

// process: P();
rule (modulo E) P_0_11[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_11( sk.1 ) ] --> [ State_111( sk.1 ) ]

// process: new a.1;
rule (modulo E) newa_0_111[color=#6c8040,
                           issapicrule, role='P']:
   [ State_111( sk.1 ), Fr( a.1 ) ] --> [ State_1111( a.1, sk.1 ) ]

// process: event Secret( a.1 );
rule (modulo E) eventSecreta_0_1111[color=#6c8040, issapicrule, role='P']:
   [ State_1111( a.1, sk.1 ) ]
  --[ Secret( a.1 ) ]->
   [ State_11111( a.1, sk.1 ) ]

// process: out(senc(<a.1, 'test'>, sk.1:skey));
rule (modulo E) outsencatestskskey_0_11111[color=#6c8040, issapicrule,
                                           role='P']:
   [ State_11111( a.1, sk.1 ) ]
  -->
   [ State_111111( a.1, sk.1 ), Out( senc(<a.1, 'test'>, sk.1) ) ]

// process: 0
rule (modulo E) p_0_111111[color=#6c8040, issapicrule,
                           role='P']:
   [ State_111111( a.1, sk.1 ) ] --> [ ]

// process: Q();
rule (modulo E) Q_0_12[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_12( sk.1 ) ] --> [ State_121( sk.1 ) ]

// process: in(m.1:bitstring);
rule (modulo E) inmbitstring_0_121[color=#807140, issapicrule, role='Q']:
   [ State_121( sk.1 ), In( m.1 ) ] --> [ State_1211( m.1, sk.1 ) ]

// process: let <md.1, 'test'>=sdec(m.1:bitstring, sk.1:skey)
rule (modulo E) letmdtestsdecmbitstringskskey_0_1211[color=#807140,
                                                     issapicrule, role='Q']:
   [ State_1211( m.1, sk.1 ) ] --> [ Let_12111( <m.1, sk.1>, m.1, sk.1 ) ]

// process: let <md.1, 'test'>=sdec(m.1:bitstring, sk.1:skey)
rule (modulo E) letmdtestsdecmbitstringskskey_1_1211[color=#807140,
                                                     no_derivcheck, issapicrule, role='Q']:
   [ Let_12111( <senc(x.2, x.3), x.3>, m.1, sk.1 ) ]
  -->
   [ Let_121101( x.2, m.1, sk.1 ) ]

// process: let <md.1, 'test'>=sdec(m.1:bitstring, sk.1:skey)
rule (modulo E) letmdtestsdecmbitstringskskey_2_1211[color=#807140,
                                                     issapicrule, role='Q']:
   [ Let_121101( <md.1, 'test'>, m.1, sk.1 ) ]
  -->
   [ State_12111( m.1, md.1, sk.1 ) ]

// process: event Received( md.1 );
rule (modulo E) eventReceivedmd_0_12111[color=#807140, issapicrule, role='Q']:
   [ State_12111( m.1, md.1, sk.1 ) ]
  --[ Received( md.1 ) ]->
   [ State_121111( m.1, md.1, sk.1 ) ]

// process: 0
rule (modulo E) p_0_121111[color=#807140, issapicrule,
                           role='Q']:
   [ State_121111( m.1, md.1, sk.1 ) ] --> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean ChannelsTestOne.deep as ChannelsTestOne.Replay
