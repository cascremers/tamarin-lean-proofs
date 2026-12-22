-- The theory of `examples/regression/sapic/sapic-let-macros.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `sapic-let-macros.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true

theory SapicLetMacros

begin

// Function signature and definition of the equational theory E

functions: absent/1 [destructor], c/1, d/1 [destructor], fst/1, pair/2,
           snd/1
equations: d(c(x)) = x, fst(<x.1, x.2>) = x.1, snd(<x.1, x.2>) = x.2

heuristic: p

macros: wrap( x ) =  <x, 'tag'>,
        open( x ) =  d(x),
        twice( x ) =  open(c(open(c(x)))),
        ignore( x ) =  'ok'

lemma root:
  exists-trace "∃ y e #i. Result( 'root', y, e ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ y e #i. (Result( 'root', y, e ) @ #i)"
*/
by sorry

lemma nested:
  exists-trace "∃ y e #i. Result( 'nested', y, e ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ y e #i. (Result( 'nested', y, e ) @ #i)"
*/
by sorry

lemma pattern:
  exists-trace "∃ y e #i. Result( 'pattern', y, e ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ y e #i. (Result( 'pattern', y, e ) @ #i)"
*/
by sorry

lemma pattern_macro:
  exists-trace "∃ y e #i. Result( 'pattern_macro', y, e ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ y e #i. (Result( 'pattern_macro', y, e ) @ #i)"
*/
by sorry

lemma composed:
  exists-trace "∃ y e #i. Result( 'composed', y, e ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ y e #i. (Result( 'composed', y, e ) @ #i)"
*/
by sorry

lemma evaluation:
  exists-trace "∃ y e #i. Result( 'evaluation', y, e ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ y e #i. (Result( 'evaluation', y, e ) @ #i)"
*/
by sorry

lemma argument:
  exists-trace "∃ y e #i. Result( 'argument', y, e ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ y e #i. (Result( 'argument', y, e ) @ #i)"
*/
by sorry

lemma discarded:
  exists-trace "∃ y e #i. Result( 'discarded', y, e ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ y e #i. (Result( 'discarded', y, e ) @ #i)"
*/
by sorry

lemma typed:
  exists-trace "∃ y e #i. Result( 'typed', y, e ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ y e #i. (Result( 'typed', y, e ) @ #i)"
*/
by sorry

lemma destructor_failure:
  exists-trace "∃ #i. Failed( 'destructor' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Failed( 'destructor' ) @ #i)"
*/
by sorry

lemma undefined_failure:
  exists-trace "∃ #i. Failed( 'undefined' ) @ #i"
/*
guarded formula characterizing all satisfying traces:
"∃ #i. (Failed( 'undefined' ) @ #i)"
*/
by sorry

lemma values:
  all-traces
  "∀ label y expected #i.
    (Result( label, y, expected ) @ #i) ⇒ (y = expected)"
/*
guarded formula characterizing all counter-examples:
"∃ label y expected #i.
  (Result( label, y, expected ) @ #i) ∧ ¬(y = expected)"
*/
by sorry

lemma no_wrong:
  all-traces "∀ #i. (Wrong( ) @ #i) ⇒ (⊥)"
/*
guarded formula characterizing all counter-examples:
"∃ #i. (Wrong( ) @ #i)"
*/
by sorry

// process: |
rule (modulo E) Init[color=#ffffff, issapicrule,
                     role='Process']:
   [ ] --[ Init( ) ]-> [ State_( ) ]

// process: |
rule (modulo E) p_0_[color=#ffffff, issapicrule,
                     role='Process']:
   [ State_( ) ] --> [ State_1( ), State_2( ) ]

// process: |
rule (modulo E) p_0_1[color=#ffffff, issapicrule,
                      role='Process']:
   [ State_1( ) ] --> [ State_11( ), State_12( ) ]

// process: |
rule (modulo E) p_0_11[color=#ffffff, issapicrule,
                       role='Process']:
   [ State_11( ) ] --> [ State_111( ), State_112( ) ]

// process: |
rule (modulo E) p_0_111[color=#ffffff, issapicrule,
                        role='Process']:
   [ State_111( ) ] --> [ State_1111( ), State_1112( ) ]

// process: |
rule (modulo E) p_0_1111[color=#ffffff, issapicrule,
                         role='Process']:
   [ State_1111( ) ] --> [ State_11111( ), State_11112( ) ]

// process: |
rule (modulo E) p_0_11111[color=#ffffff, issapicrule,
                          role='Process']:
   [ State_11111( ) ] --> [ State_111111( ), State_111112( ) ]

// process: |
rule (modulo E) p_0_111111[color=#ffffff, issapicrule,
                           role='Process']:
   [ State_111111( ) ] --> [ State_1111111( ), State_1111112( ) ]

// process: |
rule (modulo E) p_0_1111111[color=#ffffff, issapicrule,
                            role='Process']:
   [ State_1111111( ) ] --> [ State_11111111( ), State_11111112( ) ]

// process: |
rule (modulo E) p_0_11111111[color=#ffffff, issapicrule,
                             role='Process']:
   [ State_11111111( ) ] --> [ State_111111111( ), State_111111112( ) ]

// process: |
rule (modulo E) p_0_111111111[color=#ffffff, issapicrule,
                              role='Process']:
   [ State_111111111( ) ] --> [ State_1111111111( ), State_1111111112( ) ]

// process: Root();
rule (modulo E) Root_0_1111111111[color=#ffffff,
                                  issapicrule, role='Process']:
   [ State_1111111111( ) ] --> [ State_11111111111( ) ]

// process: event Result( 'root', <'ok', 'tag'>, <'ok', 'tag'> );
rule (modulo E) eventResultrootoktagoktag_0_11111111111[color=#807d40,
                                                        issapicrule, role='Root']:
   [ State_11111111111( ) ]
  --[ Result( 'root', <'ok', 'tag'>, <'ok', 'tag'> ) ]->
   [ State_111111111111( ) ]

// process: 0
rule (modulo E) p_0_111111111111[color=#807d40, issapicrule,
                                 role='Root']:
   [ State_111111111111( ) ] --> [ ]

// process: Nested();
rule (modulo E) Nested_0_1111111112[color=#ffffff,
                                    issapicrule, role='Process']:
   [ State_1111111112( ) ] --> [ State_11111111121( ) ]

// process: event Result( 'nested', <<'ok', 'tag'>, 'tail'>, <<'ok', 'tag'>, 'tail'> );
rule (modulo E) eventResultnestedoktagtailoktagtail_0_11111111121[color=#7b4080,
                                                                  issapicrule, role='Nested']:
   [ State_11111111121( ) ]
  --[ Result( 'nested', <<'ok', 'tag'>, 'tail'>, <<'ok', 'tag'>, 'tail'> )
  ]->
   [ State_111111111211( ) ]

// process: 0
rule (modulo E) p_0_111111111211[color=#7b4080, issapicrule,
                                 role='Nested']:
   [ State_111111111211( ) ] --> [ ]

// process: Pattern();
rule (modulo E) Pattern_0_111111112[color=#ffffff,
                                    issapicrule, role='Process']:
   [ State_111111112( ) ] --> [ State_1111111121( ) ]

// process: let <y.3, 'tag'>=<'ok', 'tag'>
rule (modulo E) letytagoktag_0_1111111121[color=#805040, issapicrule,
                                          role='Pattern']:
   [ State_1111111121( ) ] --> [ Let_11111111211( <'ok', 'tag'> ) ]

// process: let <y.3, 'tag'>=<'ok', 'tag'>
rule (modulo E) letytagoktag_1_1111111121[color=#805040, issapicrule,
                                          role='Pattern']:
   [ Let_11111111211( <y.3, 'tag'> ) ] --> [ State_11111111211( y.3 ) ]

restriction Restr_letytagoktag_2_1111111121_1:
  "∀ #NOW.
    (Restr_letytagoktag_2_1111111121_1( ) @ #NOW) ⇒
    (∀ y. (<y, 'tag'> = <'ok', 'tag'>) ⇒ (⊥))"
  // safety formula

// process: let <y.3, 'tag'>=<'ok', 'tag'>
rule (modulo E) letytagoktag_2_1111111121[color=#805040, issapicrule,
                                          role='Pattern']:
   [ Let_11111111211( <'ok', 'tag'> ) ]
  --[ Restr_letytagoktag_2_1111111121_1( ) ]->
   [ State_11111111212( ) ]

// process: event Result( 'pattern', y.3, 'ok' );
rule (modulo E) eventResultpatternyok_0_11111111211[color=#805040,
                                                    issapicrule, role='Pattern']:
   [ State_11111111211( y.3 ) ]
  --[ Result( 'pattern', y.3, 'ok' ) ]->
   [ State_111111112111( y.3 ) ]

// process: 0
rule (modulo E) p_0_111111112111[color=#805040, issapicrule,
                                 role='Pattern']:
   [ State_111111112111( y.3 ) ] --> [ ]

// process: event Wrong( );
rule (modulo E) eventWrong_0_11111111212[color=#805040, issapicrule, role='Pattern']:
   [ State_11111111212( ) ] --[ Wrong( ) ]-> [ State_111111112121( ) ]

// process: 0
rule (modulo E) p_0_111111112121[color=#805040, issapicrule,
                                 role='Pattern']:
   [ State_111111112121( ) ] --> [ ]

// process: PatternMacro();
rule (modulo E) PatternMacro_0_11111112[color=#ffffff, issapicrule, role='Process']:
   [ State_11111112( ) ] --> [ State_111111121( ) ]

// process: let <y.4, 'tag'>=<'ok', 'tag'>
rule (modulo E) letytagoktag_0_111111121[color=#407880, issapicrule,
                                         role='PatternMacro']:
   [ State_111111121( ) ] --> [ Let_1111111211( <'ok', 'tag'> ) ]

// process: let <y.4, 'tag'>=<'ok', 'tag'>
rule (modulo E) letytagoktag_1_111111121[color=#407880, issapicrule,
                                         role='PatternMacro']:
   [ Let_1111111211( <y.4, 'tag'> ) ] --> [ State_1111111211( y.4 ) ]

restriction Restr_letytagoktag_2_111111121_1:
  "∀ #NOW.
    (Restr_letytagoktag_2_111111121_1( ) @ #NOW) ⇒
    (∀ y. (<y, 'tag'> = <'ok', 'tag'>) ⇒ (⊥))"
  // safety formula

// process: let <y.4, 'tag'>=<'ok', 'tag'>
rule (modulo E) letytagoktag_2_111111121[color=#407880, issapicrule,
                                         role='PatternMacro']:
   [ Let_1111111211( <'ok', 'tag'> ) ]
  --[ Restr_letytagoktag_2_111111121_1( ) ]->
   [ State_1111111212( ) ]

// process: event Result( 'pattern_macro', y.4, 'ok' );
rule (modulo E) eventResultpatternmacroyok_0_1111111211[color=#407880,
                                                        issapicrule, role='PatternMacro']:
   [ State_1111111211( y.4 ) ]
  --[ Result( 'pattern_macro', y.4, 'ok' ) ]->
   [ State_11111112111( y.4 ) ]

// process: 0
rule (modulo E) p_0_11111112111[color=#407880, issapicrule,
                                role='PatternMacro']:
   [ State_11111112111( y.4 ) ] --> [ ]

// process: event Wrong( );
rule (modulo E) eventWrong_0_1111111212[color=#407880, issapicrule, role='PatternMacro']:
   [ State_1111111212( ) ] --[ Wrong( ) ]-> [ State_11111112121( ) ]

// process: 0
rule (modulo E) p_0_11111112121[color=#407880, issapicrule,
                                role='PatternMacro']:
   [ State_11111112121( ) ] --> [ ]

// process: Composed();
rule (modulo E) Composed_0_1111112[color=#ffffff,
                                   issapicrule, role='Process']:
   [ State_1111112( ) ] --> [ State_11111121( ) ]

// process: event Result( 'composed', <<'ok', 'tag'>, 'tag'>, <<'ok', 'tag'>, 'tag'> );
rule (modulo E) eventResultcomposedoktagtagoktagtag_0_11111121[color=#804f40,
                                                               issapicrule, role='Composed']:
   [ State_11111121( ) ]
  --[ Result( 'composed', <<'ok', 'tag'>, 'tag'>, <<'ok', 'tag'>, 'tag'> )
  ]->
   [ State_111111211( ) ]

// process: 0
rule (modulo E) p_0_111111211[color=#804f40, issapicrule,
                              role='Composed']:
   [ State_111111211( ) ] --> [ ]

// process: Evaluation();
rule (modulo E) Evaluation_0_111112[color=#ffffff, issapicrule, role='Process']:
   [ State_111112( ) ] --> [ State_1111121( ) ]

// process: let y.6=d(c(d(c('ok'))))
rule (modulo E) letydcdcok_0_1111121[color=#804042, issapicrule, role='Evaluation']:
   [ State_1111121( ) ] --> [ Let_11111211( c('ok') ) ]

// process: let y.6=d(c(d(c('ok'))))
rule (modulo E) letydcdcok_1_1111121[color=#804042, no_derivcheck, issapicrule,
                                     role='Evaluation']:
   [ Let_11111211( c(x.12) ) ] --> [ Let_111112101( x.12 ) ]

restriction Restr_letydcdcok_2_1111121_1:
  "∀ #NOW.
    (Restr_letydcdcok_2_1111121_1( ) @ #NOW) ⇒ (∀ x. (c(x) = c('ok')) ⇒ (⊥))"
  // safety formula

// process: let y.6=d(c(d(c('ok'))))
rule (modulo E) letydcdcok_2_1111121[color=#804042, issapicrule, role='Evaluation']:
   [ Let_11111211( c('ok') ) ]
  --[ Restr_letydcdcok_2_1111121_1( ) ]->
   [ State_11111212( ) ]

// process: let y.6=d(c(d(c('ok'))))
rule (modulo E) letydcdcok_3_1111121[color=#804042, issapicrule, role='Evaluation']:
   [ Let_111112101( destructor.14 ) ]
  -->
   [ Let_111112102( c(destructor.14), destructor.14 ) ]

restriction Restr_letydcdcok_4_1111121_1:
  "∀ x #NOW.
    (Restr_letydcdcok_4_1111121_1( x ) @ #NOW) ⇒
    (∀ destructor. (destructor = x) ⇒ (⊥))"
  // safety formula

// process: let y.6=d(c(d(c('ok'))))
rule (modulo E) letydcdcok_4_1111121[color=#804042, issapicrule, role='Evaluation']:
   [ Let_111112101( destructor.15 ) ]
  --[ Restr_letydcdcok_4_1111121_1( destructor.15 ) ]->
   [ State_11111212( ) ]

// process: let y.6=d(c(d(c('ok'))))
rule (modulo E) letydcdcok_5_1111121[color=#804042, no_derivcheck, issapicrule,
                                     role='Evaluation']:
   [ Let_111112102( c(x.12), destructor.14 ) ] --> [ Let_111112103( x.12 ) ]

restriction Restr_letydcdcok_6_1111121_1:
  "∀ x #NOW.
    (Restr_letydcdcok_6_1111121_1( x ) @ #NOW) ⇒ (∀ x.1. (c(x.1) = x) ⇒ (⊥))"
  // safety formula

// process: let y.6=d(c(d(c('ok'))))
rule (modulo E) letydcdcok_6_1111121[color=#804042, issapicrule, role='Evaluation']:
   [ Let_111112102( c(destructor.14), destructor.14 ) ]
  --[ Restr_letydcdcok_6_1111121_1( c(destructor.14) ) ]->
   [ State_11111212( ) ]

// process: let y.6=d(c(d(c('ok'))))
rule (modulo E) letydcdcok_7_1111121[color=#804042, issapicrule, role='Evaluation']:
   [ Let_111112103( y.6 ) ] --> [ State_11111211( y.6 ) ]

restriction Restr_letydcdcok_8_1111121_1:
  "∀ x #NOW.
    (Restr_letydcdcok_8_1111121_1( x ) @ #NOW) ⇒ (∀ y. (y = x) ⇒ (⊥))"
  // safety formula

// process: let y.6=d(c(d(c('ok'))))
rule (modulo E) letydcdcok_8_1111121[color=#804042, issapicrule, role='Evaluation']:
   [ Let_111112103( destructor.16 ) ]
  --[ Restr_letydcdcok_8_1111121_1( destructor.16 ) ]->
   [ State_11111212( ) ]

// process: event Result( 'evaluation', y.6, 'ok' );
rule (modulo E) eventResultevaluationyok_0_11111211[color=#804042,
                                                    issapicrule, role='Evaluation']:
   [ State_11111211( y.6 ) ]
  --[ Result( 'evaluation', y.6, 'ok' ) ]->
   [ State_111112111( y.6 ) ]

// process: 0
rule (modulo E) p_0_111112111[color=#804042, issapicrule,
                              role='Evaluation']:
   [ State_111112111( y.6 ) ] --> [ ]

// process: event Wrong( );
rule (modulo E) eventWrong_0_11111212[color=#804042, issapicrule, role='Evaluation']:
   [ State_11111212( ) ] --[ Wrong( ) ]-> [ State_111112121( ) ]

// process: 0
rule (modulo E) p_0_111112121[color=#804042, issapicrule,
                              role='Evaluation']:
   [ State_111112121( ) ] --> [ ]

// process: Argument();
rule (modulo E) Argument_0_11112[color=#ffffff,
                                 issapicrule, role='Process']:
   [ State_11112( ) ] --> [ State_111121( ) ]

// process: let y.7=d(c(<'ok', 'tag'>))
rule (modulo E) letydcoktag_0_111121[color=#80404d, issapicrule, role='Argument']:
   [ State_111121( ) ] --> [ Let_1111211( c(<'ok', 'tag'>) ) ]

// process: let y.7=d(c(<'ok', 'tag'>))
rule (modulo E) letydcoktag_1_111121[color=#80404d, no_derivcheck, issapicrule,
                                     role='Argument']:
   [ Let_1111211( c(x.12) ) ] --> [ Let_11112101( x.12 ) ]

restriction Restr_letydcoktag_2_111121_1:
  "∀ #NOW.
    (Restr_letydcoktag_2_111121_1( ) @ #NOW) ⇒
    (∀ x. (c(x) = c(<'ok', 'tag'>)) ⇒ (⊥))"
  // safety formula

// process: let y.7=d(c(<'ok', 'tag'>))
rule (modulo E) letydcoktag_2_111121[color=#80404d, issapicrule, role='Argument']:
   [ Let_1111211( c(<'ok', 'tag'>) ) ]
  --[ Restr_letydcoktag_2_111121_1( ) ]->
   [ State_1111212( ) ]

// process: let y.7=d(c(<'ok', 'tag'>))
rule (modulo E) letydcoktag_3_111121[color=#80404d, issapicrule, role='Argument']:
   [ Let_11112101( y.7 ) ] --> [ State_1111211( y.7 ) ]

restriction Restr_letydcoktag_4_111121_1:
  "∀ x #NOW.
    (Restr_letydcoktag_4_111121_1( x ) @ #NOW) ⇒ (∀ y. (y = x) ⇒ (⊥))"
  // safety formula

// process: let y.7=d(c(<'ok', 'tag'>))
rule (modulo E) letydcoktag_4_111121[color=#80404d, issapicrule, role='Argument']:
   [ Let_11112101( destructor.17 ) ]
  --[ Restr_letydcoktag_4_111121_1( destructor.17 ) ]->
   [ State_1111212( ) ]

// process: event Result( 'argument', y.7, <'ok', 'tag'> );
rule (modulo E) eventResultargumentyoktag_0_1111211[color=#80404d,
                                                    issapicrule, role='Argument']:
   [ State_1111211( y.7 ) ]
  --[ Result( 'argument', y.7, <'ok', 'tag'> ) ]->
   [ State_11112111( y.7 ) ]

// process: 0
rule (modulo E) p_0_11112111[color=#80404d, issapicrule,
                             role='Argument']:
   [ State_11112111( y.7 ) ] --> [ ]

// process: event Wrong( );
rule (modulo E) eventWrong_0_1111212[color=#80404d, issapicrule, role='Argument']:
   [ State_1111212( ) ] --[ Wrong( ) ]-> [ State_11112121( ) ]

// process: 0
rule (modulo E) p_0_11112121[color=#80404d, issapicrule,
                             role='Argument']:
   [ State_11112121( ) ] --> [ ]

// process: Discarded();
rule (modulo E) Discarded_0_1112[color=#ffffff,
                                 issapicrule, role='Process']:
   [ State_1112( ) ] --> [ State_11121( ) ]

// process: event Result( 'discarded', 'ok', 'ok' );
rule (modulo E) eventResultdiscardedokok_0_11121[color=#804066,
                                                 issapicrule, role='Discarded']:
   [ State_11121( ) ]
  --[ Result( 'discarded', 'ok', 'ok' ) ]->
   [ State_111211( ) ]

// process: 0
rule (modulo E) p_0_111211[color=#804066, issapicrule,
                           role='Discarded']:
   [ State_111211( ) ] --> [ ]

// process: Failing();
rule (modulo E) Failing_0_112[color=#ffffff,
                              issapicrule, role='Process']:
   [ State_112( ) ] --> [ State_1121( ) ]

// process: let y.9=<d('bad'), 'tag'>
rule (modulo E) letydbadtag_0_1121[color=#6f4080, issapicrule, role='Failing']:
   [ State_1121( ) ] --> [ Let_11211( 'bad' ) ]

// process: let y.9=<d('bad'), 'tag'>
rule (modulo E) letydbadtag_1_1121[color=#6f4080, no_derivcheck, issapicrule,
                                   role='Failing']:
   [ Let_11211( c(x.12) ) ] --> [ Let_112101( x.12 ) ]

restriction Restr_letydbadtag_2_1121_1:
  "∀ #NOW.
    (Restr_letydbadtag_2_1121_1( ) @ #NOW) ⇒ (∀ x. (c(x) = 'bad') ⇒ (⊥))"
  // safety formula

// process: let y.9=<d('bad'), 'tag'>
rule (modulo E) letydbadtag_2_1121[color=#6f4080, issapicrule, role='Failing']:
   [ Let_11211( 'bad' ) ]
  --[ Restr_letydbadtag_2_1121_1( ) ]->
   [ State_11212( ) ]

// process: let y.9=<d('bad'), 'tag'>
rule (modulo E) letydbadtag_3_1121[color=#6f4080, issapicrule, role='Failing']:
   [ Let_112101( destructor.18 ) ]
  -->
   [ Let_112102( <destructor.18, 'tag'>, destructor.18 ) ]

restriction Restr_letydbadtag_4_1121_1:
  "∀ x #NOW.
    (Restr_letydbadtag_4_1121_1( x ) @ #NOW) ⇒
    (∀ destructor. (destructor = x) ⇒ (⊥))"
  // safety formula

// process: let y.9=<d('bad'), 'tag'>
rule (modulo E) letydbadtag_4_1121[color=#6f4080, issapicrule, role='Failing']:
   [ Let_112101( destructor.19 ) ]
  --[ Restr_letydbadtag_4_1121_1( destructor.19 ) ]->
   [ State_11212( ) ]

// process: let y.9=<d('bad'), 'tag'>
rule (modulo E) letydbadtag_5_1121[color=#6f4080, issapicrule, role='Failing']:
   [ Let_112102( y.9, destructor.18 ) ] --> [ State_11211( y.9 ) ]

restriction Restr_letydbadtag_6_1121_1:
  "∀ x #NOW.
    (Restr_letydbadtag_6_1121_1( x ) @ #NOW) ⇒ (∀ y. (y = x) ⇒ (⊥))"
  // safety formula

// process: let y.9=<d('bad'), 'tag'>
rule (modulo E) letydbadtag_6_1121[color=#6f4080, issapicrule, role='Failing']:
   [ Let_112102( <destructor.18, 'tag'>, destructor.18 ) ]
  --[ Restr_letydbadtag_6_1121_1( <destructor.18, 'tag'> ) ]->
   [ State_11212( ) ]

// process: event Wrong( );
rule (modulo E) eventWrong_0_11211[color=#6f4080, issapicrule, role='Failing']:
   [ State_11211( y.9 ) ] --[ Wrong( ) ]-> [ State_112111( y.9 ) ]

// process: 0
rule (modulo E) p_0_112111[color=#6f4080, issapicrule,
                           role='Failing']:
   [ State_112111( y.9 ) ] --> [ ]

// process: event Failed( 'destructor' );
rule (modulo E) eventFaileddestructor_0_11212[color=#6f4080, issapicrule,
                                              role='Failing']:
   [ State_11212( ) ] --[ Failed( 'destructor' ) ]-> [ State_112121( ) ]

// process: 0
rule (modulo E) p_0_112121[color=#6f4080, issapicrule,
                           role='Failing']:
   [ State_112121( ) ] --> [ ]

// process: Undefined();
rule (modulo E) Undefined_0_12[color=#ffffff,
                               issapicrule, role='Process']:
   [ State_12( ) ] --> [ State_121( ) ]

// process: event Failed( 'undefined' );
rule (modulo E) eventFailedundefined_0_121[color=#804b40, issapicrule,
                                           role='Undefined']:
   [ State_121( ) ] --[ Failed( 'undefined' ) ]-> [ State_1211( ) ]

// process: 0
rule (modulo E) p_0_1211[color=#804b40, issapicrule,
                         role='Undefined']:
   [ State_1211( ) ] --> [ ]

// process: Typed();
rule (modulo E) Typed_0_2[color=#ffffff, issapicrule,
                          role='Process']:
   [ State_2( ) ] --> [ State_21( ) ]

// process: in(x.1:bitstring);
rule (modulo E) inxbitstring_0_21[color=#408055, issapicrule, role='Typed']:
   [ State_21( ), In( x.1 ) ] --> [ State_211( x.1 ) ]

// process: event Result( 'typed', <x.1:bitstring, 'tag'>, <x.1:bitstring, 'tag'> );
rule (modulo E) eventResulttypedxbitstringtagxbitstringtag_0_211[color=#408055,
                                                                 issapicrule, role='Typed']:
   [ State_211( x.1 ) ]
  --[ Result( 'typed', <x.1, 'tag'>, <x.1, 'tag'> ) ]->
   [ State_2111( x.1 ) ]

// process: 0
rule (modulo E) p_0_2111[color=#408055, issapicrule,
                         role='Typed']:
   [ State_2111( x.1 ) ] --> [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean SapicLetMacros.deep as SapicLetMacros.Replay
