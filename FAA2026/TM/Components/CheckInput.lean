import Cslib

/-!
TMcheckInput checks the input symbol without moving any working heads.
At the end of input, an empty work tape 0 means that the divisor divides the input length.

It assumes that the working tape 0 holds the remainder of the
inputh length modulo the divisor
-/


/-
States
-/
inductive TMcheckInput_States where
  | intro
  | not_none
  | does_divide
  | does_not_divide


/-
Input tape transitions
-/
def TMcheckInput_InputtapeTransitions
  (s : TMcheckInput_States)
  (input : Option Bool) :
    -- Option (Option Bool) represents with
    --  inner bool, which symbol has to be written on tape
    --  outer bool, if the machien writes it or not
    -- SignType represents where head moves to left/zero/right
    SignType :=
  match s, input with
  -- on last we move it back on input symbol
  | .intro, none      => SignType.neg
  -- any symbol we move input right
  | .intro, _         => SignType.pos
  | _, _              => SignType.zero


/-
Worktape transitions
-/
def TMcheckInput_WorktapeTransitions
  (_s : TMcheckInput_States)
  (_work : Fin 2 → Option Bool) :
    -- Option (Option Bool) represents with
    --  inner bool, which symbol has to be written on tape
    --  outer bool, if the machien writes it or not
    -- SignType represents where head moves to left/zero/right
    Fin 2 → (Option (Option Bool)) × SignType :=
  fun _ => (none, SignType.zero)


/-
State transitions
-/
def TMchceckInput_StateTransitions
  (s : TMcheckInput_States)
  (input : Option Bool)
  (work : Fin 2 → Option Bool) :
    Option TMcheckInput_States :=
  match s, input, (work 0) with
  -- if input tape is not empty, continue
  | .intro, some _, _      => some .not_none
  -- if no symbol on both, the input and the worktape 0 q divides n
  | .intro, none,   none   => some .does_divide
  -- if no symbol on input tape and in worktape 0 q doesnt divide n
  | .intro, none,   some _ => some .does_not_divide
  -- any other case is not handled, halted
  | _, _, _ => none


/-
Transition Function
-/
def TMcheckInput_TransitionFunction
  (s : TMcheckInput_States)
  (input : Option Bool)
  (work : Fin 2 → Option Bool) :
    Turing.Action 2 Bool TMcheckInput_States :=
  {
    inputTape := TMcheckInput_InputtapeTransitions s input
    workTapes := TMcheckInput_WorktapeTransitions s work
    output    := none
    state     := TMchceckInput_StateTransitions s input work
  }


/-
TMcheckInput definition
-/
def TMcheckInput : Turing.MultiTapeTM 2 Bool TMcheckInput_States :=
  Turing.MultiTapeTM.ofTr .intro TMcheckInput_TransitionFunction
