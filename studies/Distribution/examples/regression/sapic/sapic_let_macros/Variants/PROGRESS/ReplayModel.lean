-- The theory of `examples/regression/sapic/sapic-let-macros+PROGRESS.spthy` for the modules of its replayed lemmas in `TamarinReplay/`
-- (spthy2lean replay, D398). Regenerate instead of editing.
/- The spthy file from `sapic-let-macros+PROGRESS.msr.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import TamarinDyLean.Replay.Semantics

open Tamarin.DSL
set_option tamarin.corpusLemmas true
set_option tamarin.flags "PROGRESS"
set_option tamarin.namespaceSuffix "_PROGRESS"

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

// process: 0
rule (modulo E) eventResultrootoktagoktag_0_11111111111[color=#807d40, issapicrule, role='Root']:
   [ State_11111111111( ~prog_ ) ]
  --[
  ProgressTo_111111111111( ~prog_ ),
  Result( 'root', <'ok', 'tag'>, <'ok', 'tag'> )
  ]->
   [ ]

// process: 0
rule (modulo E) eventResultnestedoktagtailoktagtail_0_11111111121[color=#7b4080, issapicrule, role='Nested']:
   [ State_11111111121( ~prog_ ) ]
  --[
  ProgressTo_111111111211( ~prog_ ),
  Result( 'nested', <<'ok', 'tag'>, 'tail'>, <<'ok', 'tag'>, 'tail'> )
  ]->
   [ ]

// process: let <y.3, 'tag'>=<'ok', 'tag'>
rule (modulo E) letytagoktag_1_1111111121[color=#805040, issapicrule,
                                          role='Pattern']:
   [ Let_11111111211( <y.3, 'tag'>, ~prog_ ) ]
  -->
   [ State_11111111211( ~prog_, y.3 ) ]

// process: 0
rule (modulo E) eventResultpatternyok_0_11111111211[color=#805040, issapicrule, role='Pattern']:
   [ State_11111111211( ~prog_, y.3 ) ]
  --[ ProgressTo_111111112111( ~prog_ ), Result( 'pattern', y.3, 'ok' ) ]->
   [ ]

restriction Restr_letytagoktag_2_1111111121_1:
  "∀ #NOW.
    (Restr_letytagoktag_2_1111111121_1( ) @ #NOW) ⇒
    (∀ y. (<y, 'tag'> = <'ok', 'tag'>) ⇒ (⊥))"
  // safety formula

// process: let <y.3, 'tag'>=<'ok', 'tag'>
rule (modulo E) letytagoktag_2_1111111121[color=#805040, issapicrule,
                                          role='Pattern']:
   [ Let_11111111211( <'ok', 'tag'>, ~prog_ ) ]
  --[ Restr_letytagoktag_2_1111111121_1( ) ]->
   [ State_11111111212( ~prog_ ) ]

// process: 0
rule (modulo E) eventWrong_0_11111111212[color=#805040,
                                         issapicrule, role='Pattern']:
   [ State_11111111212( ~prog_ ) ]
  --[ ProgressTo_111111112121( ~prog_ ), Wrong( ) ]->
   [ ]

// process: let <y.4, 'tag'>=<'ok', 'tag'>
rule (modulo E) PatternMacro_0_11111112[color=#407880, issapicrule,
                                        role='PatternMacro']:
   [ State_11111112( ~prog_ ) ]
  -->
   [ Let_1111111211( <'ok', 'tag'>, ~prog_ ) ]

// process: let <y.4, 'tag'>=<'ok', 'tag'>
rule (modulo E) letytagoktag_1_111111121[color=#407880, issapicrule,
                                         role='PatternMacro']:
   [ Let_1111111211( <y.4, 'tag'>, ~prog_ ) ]
  -->
   [ State_1111111211( ~prog_, y.4 ) ]

// process: 0
rule (modulo E) eventResultpatternmacroyok_0_1111111211[color=#407880, issapicrule, role='PatternMacro']:
   [ State_1111111211( ~prog_, y.4 ) ]
  --[
  ProgressTo_11111112111( ~prog_ ), Result( 'pattern_macro', y.4, 'ok' )
  ]->
   [ ]

restriction Restr_letytagoktag_2_111111121_1:
  "∀ #NOW.
    (Restr_letytagoktag_2_111111121_1( ) @ #NOW) ⇒
    (∀ y. (<y, 'tag'> = <'ok', 'tag'>) ⇒ (⊥))"
  // safety formula

// process: let <y.4, 'tag'>=<'ok', 'tag'>
rule (modulo E) letytagoktag_2_111111121[color=#407880, issapicrule,
                                         role='PatternMacro']:
   [ Let_1111111211( <'ok', 'tag'>, ~prog_ ) ]
  --[ Restr_letytagoktag_2_111111121_1( ) ]->
   [ State_1111111212( ~prog_ ) ]

// process: 0
rule (modulo E) eventWrong_0_1111111212[color=#407880,
                                        issapicrule, role='PatternMacro']:
   [ State_1111111212( ~prog_ ) ]
  --[ ProgressTo_11111112121( ~prog_ ), Wrong( ) ]->
   [ ]

// process: 0
rule (modulo E) Composed_0_1111112[color=#804f40,
                                   issapicrule, role='Composed']:
   [ State_1111112( ~prog_ ) ]
  --[
  ProgressTo_111111211( ~prog_ ),
  Result( 'composed', <<'ok', 'tag'>, 'tag'>, <<'ok', 'tag'>, 'tag'> )
  ]->
   [ ]

// process: let y.6=d(c(d(c('ok'))))
rule (modulo E) Evaluation_0_111112[color=#804042, issapicrule, role='Evaluation']:
   [ State_111112( ~prog_ ) ] --> [ Let_11111211( c('ok'), ~prog_ ) ]

// process: let y.6=d(c(d(c('ok'))))
rule (modulo E) letydcdcok_1_1111121[color=#804042, no_derivcheck, issapicrule,
                                     role='Evaluation']:
   [ Let_11111211( c(x.12), ~prog_ ) ] --> [ Let_111112101( x.12, ~prog_ ) ]

// process: let y.6=d(c(d(c('ok'))))
rule (modulo E) letydcdcok_3_1111121[color=#804042, issapicrule, role='Evaluation']:
   [ Let_111112101( destructor.14, ~prog_ ) ]
  -->
   [ Let_111112102( c(destructor.14), ~prog_, destructor.14 ) ]

// process: let y.6=d(c(d(c('ok'))))
rule (modulo E) letydcdcok_5_1111121[color=#804042, no_derivcheck, issapicrule,
                                     role='Evaluation']:
   [ Let_111112102( c(x.12), ~prog_, destructor.14 ) ]
  -->
   [ Let_111112103( x.12, ~prog_ ) ]

// process: let y.6=d(c(d(c('ok'))))
rule (modulo E) letydcdcok_7_1111121[color=#804042, issapicrule, role='Evaluation']:
   [ Let_111112103( y.6, ~prog_ ) ] --> [ State_11111211( ~prog_, y.6 ) ]

// process: 0
rule (modulo E) eventResultevaluationyok_0_11111211[color=#804042, issapicrule, role='Evaluation']:
   [ State_11111211( ~prog_, y.6 ) ]
  --[ ProgressTo_111112111( ~prog_ ), Result( 'evaluation', y.6, 'ok' ) ]->
   [ ]

restriction Restr_letydcdcok_2_1111121_1:
  "∀ #NOW.
    (Restr_letydcdcok_2_1111121_1( ) @ #NOW) ⇒ (∀ x. (c(x) = c('ok')) ⇒ (⊥))"
  // safety formula

// process: let y.6=d(c(d(c('ok'))))
rule (modulo E) letydcdcok_2_1111121[color=#804042, issapicrule, role='Evaluation']:
   [ Let_11111211( c('ok'), ~prog_ ) ]
  --[ Restr_letydcdcok_2_1111121_1( ) ]->
   [ State_11111212( ~prog_ ) ]

restriction Restr_letydcdcok_4_1111121_1:
  "∀ x #NOW.
    (Restr_letydcdcok_4_1111121_1( x ) @ #NOW) ⇒
    (∀ destructor. (destructor = x) ⇒ (⊥))"
  // safety formula

// process: let y.6=d(c(d(c('ok'))))
rule (modulo E) letydcdcok_4_1111121[color=#804042, issapicrule, role='Evaluation']:
   [ Let_111112101( destructor.15, ~prog_ ) ]
  --[ Restr_letydcdcok_4_1111121_1( destructor.15 ) ]->
   [ State_11111212( ~prog_ ) ]

restriction Restr_letydcdcok_6_1111121_1:
  "∀ x #NOW.
    (Restr_letydcdcok_6_1111121_1( x ) @ #NOW) ⇒ (∀ x.1. (c(x.1) = x) ⇒ (⊥))"
  // safety formula

// process: let y.6=d(c(d(c('ok'))))
rule (modulo E) letydcdcok_6_1111121[color=#804042, issapicrule, role='Evaluation']:
   [ Let_111112102( c(destructor.14), ~prog_, destructor.14 ) ]
  --[ Restr_letydcdcok_6_1111121_1( c(destructor.14) ) ]->
   [ State_11111212( ~prog_ ) ]

restriction Restr_letydcdcok_8_1111121_1:
  "∀ x #NOW.
    (Restr_letydcdcok_8_1111121_1( x ) @ #NOW) ⇒ (∀ y. (y = x) ⇒ (⊥))"
  // safety formula

// process: let y.6=d(c(d(c('ok'))))
rule (modulo E) letydcdcok_8_1111121[color=#804042, issapicrule, role='Evaluation']:
   [ Let_111112103( destructor.16, ~prog_ ) ]
  --[ Restr_letydcdcok_8_1111121_1( destructor.16 ) ]->
   [ State_11111212( ~prog_ ) ]

// process: 0
rule (modulo E) eventWrong_0_11111212[color=#804042,
                                      issapicrule, role='Evaluation']:
   [ State_11111212( ~prog_ ) ]
  --[ ProgressTo_111112121( ~prog_ ), Wrong( ) ]->
   [ ]

// process: let y.7=d(c(<'ok', 'tag'>))
rule (modulo E) Argument_0_11112[color=#80404d, issapicrule, role='Argument']:
   [ State_11112( ~prog_ ) ] --> [ Let_1111211( c(<'ok', 'tag'>), ~prog_ ) ]

// process: let y.7=d(c(<'ok', 'tag'>))
rule (modulo E) letydcoktag_1_111121[color=#80404d, no_derivcheck, issapicrule,
                                     role='Argument']:
   [ Let_1111211( c(x.12), ~prog_ ) ] --> [ Let_11112101( x.12, ~prog_ ) ]

// process: let y.7=d(c(<'ok', 'tag'>))
rule (modulo E) letydcoktag_3_111121[color=#80404d, issapicrule, role='Argument']:
   [ Let_11112101( y.7, ~prog_ ) ] --> [ State_1111211( ~prog_, y.7 ) ]

// process: 0
rule (modulo E) eventResultargumentyoktag_0_1111211[color=#80404d, issapicrule, role='Argument']:
   [ State_1111211( ~prog_, y.7 ) ]
  --[
  ProgressTo_11112111( ~prog_ ), Result( 'argument', y.7, <'ok', 'tag'> )
  ]->
   [ ]

restriction Restr_letydcoktag_2_111121_1:
  "∀ #NOW.
    (Restr_letydcoktag_2_111121_1( ) @ #NOW) ⇒
    (∀ x. (c(x) = c(<'ok', 'tag'>)) ⇒ (⊥))"
  // safety formula

// process: let y.7=d(c(<'ok', 'tag'>))
rule (modulo E) letydcoktag_2_111121[color=#80404d, issapicrule, role='Argument']:
   [ Let_1111211( c(<'ok', 'tag'>), ~prog_ ) ]
  --[ Restr_letydcoktag_2_111121_1( ) ]->
   [ State_1111212( ~prog_ ) ]

restriction Restr_letydcoktag_4_111121_1:
  "∀ x #NOW.
    (Restr_letydcoktag_4_111121_1( x ) @ #NOW) ⇒ (∀ y. (y = x) ⇒ (⊥))"
  // safety formula

// process: let y.7=d(c(<'ok', 'tag'>))
rule (modulo E) letydcoktag_4_111121[color=#80404d, issapicrule, role='Argument']:
   [ Let_11112101( destructor.17, ~prog_ ) ]
  --[ Restr_letydcoktag_4_111121_1( destructor.17 ) ]->
   [ State_1111212( ~prog_ ) ]

// process: 0
rule (modulo E) eventWrong_0_1111212[color=#80404d,
                                     issapicrule, role='Argument']:
   [ State_1111212( ~prog_ ) ]
  --[ ProgressTo_11112121( ~prog_ ), Wrong( ) ]->
   [ ]

// process: 0
rule (modulo E) Discarded_0_1112[color=#804066, issapicrule,
                                 role='Discarded']:
   [ State_1112( ~prog_ ) ]
  --[ ProgressTo_111211( ~prog_ ), Result( 'discarded', 'ok', 'ok' ) ]->
   [ ]

// process: let y.9=<d('bad'), 'tag'>
rule (modulo E) Failing_0_112[color=#6f4080, issapicrule, role='Failing']:
   [ State_112( ~prog_ ) ] --> [ Let_11211( 'bad', ~prog_ ) ]

// process: let y.9=<d('bad'), 'tag'>
rule (modulo E) letydbadtag_1_1121[color=#6f4080, no_derivcheck, issapicrule,
                                   role='Failing']:
   [ Let_11211( c(x.12), ~prog_ ) ] --> [ Let_112101( x.12, ~prog_ ) ]

// process: let y.9=<d('bad'), 'tag'>
rule (modulo E) letydbadtag_3_1121[color=#6f4080, issapicrule, role='Failing']:
   [ Let_112101( destructor.18, ~prog_ ) ]
  -->
   [ Let_112102( <destructor.18, 'tag'>, ~prog_, destructor.18 ) ]

// process: let y.9=<d('bad'), 'tag'>
rule (modulo E) letydbadtag_5_1121[color=#6f4080, issapicrule, role='Failing']:
   [ Let_112102( y.9, ~prog_, destructor.18 ) ]
  -->
   [ State_11211( ~prog_, y.9 ) ]

// process: 0
rule (modulo E) eventWrong_0_11211[color=#6f4080,
                                   issapicrule, role='Failing']:
   [ State_11211( ~prog_, y.9 ) ]
  --[ ProgressTo_112111( ~prog_ ), Wrong( ) ]->
   [ ]

restriction Restr_letydbadtag_2_1121_1:
  "∀ #NOW.
    (Restr_letydbadtag_2_1121_1( ) @ #NOW) ⇒ (∀ x. (c(x) = 'bad') ⇒ (⊥))"
  // safety formula

// process: let y.9=<d('bad'), 'tag'>
rule (modulo E) letydbadtag_2_1121[color=#6f4080, issapicrule, role='Failing']:
   [ Let_11211( 'bad', ~prog_ ) ]
  --[ Restr_letydbadtag_2_1121_1( ) ]->
   [ State_11212( ~prog_ ) ]

restriction Restr_letydbadtag_4_1121_1:
  "∀ x #NOW.
    (Restr_letydbadtag_4_1121_1( x ) @ #NOW) ⇒
    (∀ destructor. (destructor = x) ⇒ (⊥))"
  // safety formula

// process: let y.9=<d('bad'), 'tag'>
rule (modulo E) letydbadtag_4_1121[color=#6f4080, issapicrule, role='Failing']:
   [ Let_112101( destructor.19, ~prog_ ) ]
  --[ Restr_letydbadtag_4_1121_1( destructor.19 ) ]->
   [ State_11212( ~prog_ ) ]

restriction Restr_letydbadtag_6_1121_1:
  "∀ x #NOW.
    (Restr_letydbadtag_6_1121_1( x ) @ #NOW) ⇒ (∀ y. (y = x) ⇒ (⊥))"
  // safety formula

// process: let y.9=<d('bad'), 'tag'>
rule (modulo E) letydbadtag_6_1121[color=#6f4080, issapicrule, role='Failing']:
   [ Let_112102( <destructor.18, 'tag'>, ~prog_, destructor.18 ) ]
  --[ Restr_letydbadtag_6_1121_1( <destructor.18, 'tag'> ) ]->
   [ State_11212( ~prog_ ) ]

// process: 0
rule (modulo E) eventFaileddestructor_0_11212[color=#6f4080,
                                              issapicrule, role='Failing']:
   [ State_11212( ~prog_ ) ]
  --[ ProgressTo_112121( ~prog_ ), Failed( 'destructor' ) ]->
   [ ]

// process: 0
rule (modulo E) Undefined_0_12[color=#804b40, issapicrule,
                               role='Undefined']:
   [ State_12( ~prog_ ) ]
  --[ ProgressTo_1211( ~prog_ ), Failed( 'undefined' ) ]->
   [ ]

// process: let <y.3, 'tag'>=<'ok', 'tag'>
rule (modulo E) Init[color=#805040, issapicrule, role='Pattern']:
   [ Fr( ~prog_ ) ]
  --[ ProgressFrom_( ~prog_ ), Init( ) ]->
   [
   Let_11111111211( <'ok', 'tag'>, ~prog_ ), State_11111111121( ~prog_ ),
   State_11111111111( ~prog_ ), State_11111112( ~prog_ ),
   State_1111112( ~prog_ ), State_111112( ~prog_ ), State_11112( ~prog_ ),
   State_1112( ~prog_ ), State_112( ~prog_ ), State_12( ~prog_ ),
   State_2( ~prog_ )
   ]

// process: Typed();
rule (modulo E) Typed_0_2[color=#ffffff, issapicrule,
                          role='Process']:
   [ State_2( ~prog_ ) ]
  --[ ProgressTo_21( ~prog_ ) ]->
   [ State_21( ~prog_ ) ]

// process: in(x.1:bitstring);
rule (modulo E) inxbitstring_0_21[color=#408055, issapicrule, role='Typed']:
   [ Fr( ~prog_211 ), State_21( ~prog_ ), In( x.1 ) ]
  --[ ProgressFrom_211( ~prog_211 ) ]->
   [ State_211( ~prog_, ~prog_211, x.1 ) ]

// process: 0
rule (modulo E) eventResulttypedxbitstringtagxbitstringtag_0_211[color=#408055, issapicrule, role='Typed']:
   [ State_211( ~prog_, ~prog_211, x.1 ) ]
  --[
  ProgressTo_2111( ~prog_211 ),
  Result( 'typed', <x.1, 'tag'>, <x.1, 'tag'> )
  ]->
   [ ]

restriction single_session:
  "∀ #i #j. ((Init( ) @ #i) ∧ (Init( ) @ #j)) ⇒ (#i = #j)"
  // safety formula

restriction Progress__to_111111111111:
  "∀ prog_ #t.
    (ProgressFrom_( prog_ ) @ #t) ⇒
    (∃ #t.1. ProgressTo_111111111111( prog_ ) @ #t.1)"

restriction Progress__to_111111111211:
  "∀ prog_ #t.
    (ProgressFrom_( prog_ ) @ #t) ⇒
    (∃ #t.1. ProgressTo_111111111211( prog_ ) @ #t.1)"

restriction Progress__to_111111112111_or_111111112121:
  "∀ prog_ #t.
    (ProgressFrom_( prog_ ) @ #t) ⇒
    ((∃ #t.1. ProgressTo_111111112111( prog_ ) @ #t.1) ∨
     (∃ #t.1. ProgressTo_111111112121( prog_ ) @ #t.1))"

restriction Progress__to_11111112111_or_11111112121:
  "∀ prog_ #t.
    (ProgressFrom_( prog_ ) @ #t) ⇒
    ((∃ #t.1. ProgressTo_11111112111( prog_ ) @ #t.1) ∨
     (∃ #t.1. ProgressTo_11111112121( prog_ ) @ #t.1))"

restriction Progress__to_111111211:
  "∀ prog_ #t.
    (ProgressFrom_( prog_ ) @ #t) ⇒
    (∃ #t.1. ProgressTo_111111211( prog_ ) @ #t.1)"

restriction Progress__to_111112111_or_111112121:
  "∀ prog_ #t.
    (ProgressFrom_( prog_ ) @ #t) ⇒
    ((∃ #t.1. ProgressTo_111112111( prog_ ) @ #t.1) ∨
     (∃ #t.1. ProgressTo_111112121( prog_ ) @ #t.1))"

restriction Progress__to_11112111_or_11112121:
  "∀ prog_ #t.
    (ProgressFrom_( prog_ ) @ #t) ⇒
    ((∃ #t.1. ProgressTo_11112111( prog_ ) @ #t.1) ∨
     (∃ #t.1. ProgressTo_11112121( prog_ ) @ #t.1))"

restriction Progress__to_111211:
  "∀ prog_ #t.
    (ProgressFrom_( prog_ ) @ #t) ⇒
    (∃ #t.1. ProgressTo_111211( prog_ ) @ #t.1)"

restriction Progress__to_112111_or_112121:
  "∀ prog_ #t.
    (ProgressFrom_( prog_ ) @ #t) ⇒
    ((∃ #t.1. ProgressTo_112111( prog_ ) @ #t.1) ∨
     (∃ #t.1. ProgressTo_112121( prog_ ) @ #t.1))"

restriction Progress__to_1211:
  "∀ prog_ #t.
    (ProgressFrom_( prog_ ) @ #t) ⇒
    (∃ #t.1. ProgressTo_1211( prog_ ) @ #t.1)"

restriction Progress__to_21:
  "∀ prog_ #t.
    (ProgressFrom_( prog_ ) @ #t) ⇒ (∃ #t.1. ProgressTo_21( prog_ ) @ #t.1)"

restriction Progress_211_to_2111:
  "∀ prog_211 #t.
    (ProgressFrom_211( prog_211 ) @ #t) ⇒
    (∃ #t.1. ProgressTo_2111( prog_211 ) @ #t.1)"

restriction progressInit:
  "∃ #t. Init( ) @ #t"

/* All wellformedness checks were successful. */


end
#end_spthy

#tamarin_dylean SapicLetMacros_PROGRESS.deep as SapicLetMacros_PROGRESS.Replay
