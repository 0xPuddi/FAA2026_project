import Cslib

/-!
TMcheckInput checks the input symbol without moving any heads.
At the end of input, an empty work tape 0 means that the divisor divides the input length.

It assumes that the working tape 0 holds the remainder of the
inputh length modulo the divisor
-/


/-
States
-/
inductive TMStates_check_input where
  | intro
  | not_none
  | does_divide
  | does_not_divide


/-
Worktape transitions
-/
def TMcheckInput_WorktapeTransitions
  (_s : TMStates_check_input)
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
  (s : TMStates_check_input)
  (input : Option Bool)
  (work : Fin 2 → Option Bool) :
    Option TMStates_check_input :=
  match s, input, (work 0) with
  -- ensures input tape is null???
  | .intro, some _, _      => some .not_none
  -- if no symbol in worktape 0 n divides q
  | .intro, none,   none   => some .does_divide
  -- if symbol in worktape 0 n doesnt divide q
  | .intro, none,   some _ => some .does_not_divide
  -- any other case is not handled
  | _, _, _ => none


/-
Transition Function
-/
def TMcheckInput_TransitionFunction
  (s : TMStates_check_input)
  (input : Option Bool)
  (work : Fin 2 → Option Bool) :
    Turing.Action 2 Bool TMStates_check_input :=
  {
    inputTape := SignType.zero
    workTapes := TMcheckInput_WorktapeTransitions s work
    output    := none
    state     := TMchceckInput_StateTransitions s input work
  }


/-
TMcheckInput definition
-/
def TMcheckInput : Turing.MultiTapeTM 2 Bool TMStates_check_input :=
  Turing.MultiTapeTM.ofTr .intro TMcheckInput_TransitionFunction
