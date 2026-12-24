-- The theory of `examples/regression/trace/soundness-sapic-channel-pattern.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `soundness-sapic-channel-pattern.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory SoundnessSapicChannelPattern

begin

// Function signature and definition of the equational theory E

functions: fst/1, pair/2, snd/1
equations: fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

lemma injection:
  exists-trace "∃ #i. Recv( 'adv' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Recv( 'adv' ) @ #i)"
*/
by sorry

lemma only_ok:
  all-traces "∀ y #i. (Recv( y ) @ #i) ⇒ (y = 'ok')"
/*
guarded formula characterizing all counter-examples:
"∃ y #i. (Recv( y ) @ #i) ∧ ¬(y = 'ok')"
*/
by sorry

// process: new c.1;
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: new c.1;
rule (modulo E) newc_0_[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_( ), Fr( c.1 ) ] --> [ State_1( c.1 ) ]

// process: let <x.1, z.1>=<c.1, 'tag'>
rule (modulo E) letxzctag_0_1[color=#ffffff, issapicrule, role='Process']:
   [ State_1( c.1 ) ] --> [ Let_11( <c.1, 'tag'>, c.1 ) ]

// process: let <x.1, z.1>=<c.1, 'tag'>
rule (modulo E) letxzctag_1_1[color=#ffffff, issapicrule, role='Process']:
   [ Let_11( <x.1, z.1>, c.1 ) ] --> [ State_11( c.1, x.1, z.1 ) ]

// process: out(x.1);
rule (modulo E) outx_0_11[color=#ffffff,
                          issapicrule, role='Process']:
   [ State_11( c.1, x.1, z.1 ) ]
  -->
   [ State_111( c.1, x.1, z.1 ), Out( x.1 ) ]

// process: |
rule (modulo E) p_0_111[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_111( c.1, x.1, z.1 ) ]
  -->
   [ State_1111( c.1, x.1, z.1 ), State_1112( c.1, x.1, z.1 ) ]

// process: out(c.1,'ok');
rule (modulo E) outcok_0_1111[color=#ffffff,
                              issapicrule, role='Process']:
   [ State_1111( c.1, x.1, z.1 ), In( c.1 ) ]
  -->
   [ Out( 'ok' ), State_11111( c.1, x.1, z.1 ) ]

// process: out(c.1,'ok');
rule (modulo E) outcok_1_1111[color=#ffffff,
                              issapicrule, role='Process']:
   [ State_1111( c.1, x.1, z.1 ) ]
  -->
   [ Message( c.1, 'ok' ), Semistate_11111( c.1, x.1, z.1 ) ]

// process: out(c.1,'ok');
rule (modulo E) outcok_2_1111[color=#ffffff,
                              issapicrule, role='Process']:
   [ Semistate_11111( c.1, x.1, z.1 ), Ack( c.1, 'ok' ) ]
  -->
   [ State_11111( c.1, x.1, z.1 ) ]

// process: 0
rule (modulo E) p_0_11111[color=#ffffff, issapicrule,
                          role='Process']:
   [ State_11111( c.1, x.1, z.1 ) ] --> [ ]

// process: in(c.1,y.1);
rule (modulo E) incy_0_1112[color=#ffffff,
                            issapicrule, role='Process']:
   [ State_1112( c.1, x.1, z.1 ), Message( c.1, x.2 ) ]
  -->
   [ Let_11121( x.2, c.1, x.1, z.1 ), Ack( c.1, x.2 ) ]

// process: in(c.1,y.1);
rule (modulo E) incy_1_1112[color=#ffffff,
                            issapicrule, role='Process']:
   [ Let_11121( y.1, c.1, x.1, z.1 ) ]
  -->
   [ State_11121( c.1, x.1, y.1, z.1 ) ]

// process: in(c.1,y.1);
rule (modulo E) incy_2_1112[color=#ffffff,
                            issapicrule, role='Process']:
   [ State_1112( c.1, x.1, z.1 ), In( <c.1, x.2> ) ]
  -->
   [ Let_11121( x.2, c.1, x.1, z.1 ) ]

// process: in(c.1,y.1);
rule (modulo E) incy_3_1112[color=#ffffff,
                            issapicrule, role='Process']:
   [ Let_11121( y.1, c.1, x.1, z.1 ) ]
  -->
   [ State_11121( c.1, x.1, y.1, z.1 ) ]

// process: event Recv( y.1 );
rule (modulo E) eventRecvy_0_11121[color=#ffffff, issapicrule, role='Process']:
   [ State_11121( c.1, x.1, y.1, z.1 ) ]
  --[ Recv( y.1 ) ]->
   [ State_111211( c.1, x.1, y.1, z.1 ) ]

// process: 0
rule (modulo E) p_0_111211[color=#ffffff, issapicrule,
                           role='Process']:
   [ State_111211( c.1, x.1, y.1, z.1 ) ] --> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean SoundnessSapicChannelPattern.deep as SoundnessSapicChannelPattern.Replay
