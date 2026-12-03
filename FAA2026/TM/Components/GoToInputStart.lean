import Cslib

/-!
TMgoToInputStart moves the head of the input tape on the symbol
  to the complete right

It assumes the input head is anywhere on asserted input cells
-/


/-
States
-/
inductive TMgoToInputStartt_States where
  | intro
  | halt


/-
Input tape transitions
-/
def TMgoToInputStartt_InputtapeTransitions
  (s : TMgoToInputStartt_States)
  (input : Option Bool) :
    -- Option (Option Bool) represents with
    --  inner bool, which symbol has to be written on tape
    --  outer bool, if the machien writes it or not
    -- SignType represents where head moves to left/zero/right
    SignType :=
  match s, input with
  -- on last we move it back on input symbol
  | .intro, none      => SignType.pos
  -- any symbol we move input left
  | .intro, _         => SignType.neg
  -- on halt say still
  | .halt, _          => SignType.zero


/-
Worktape transitions
-/
def TMgoToInputStartt_WorktapeTransitions
  (_s : TMgoToInputStartt_States)
  (_work : Fin 2 → Option Bool) :
    Fin 2 → (Option (Option Bool)) × SignType :=
  fun _ => (none, SignType.zero)


/-
State transitions
-/
def TMchceckInput_StateTransitions
  (s : TMgoToInputStartt_States)
  (input : Option Bool) :
    Option TMgoToInputStartt_States :=
  match s, input with
  -- until we reach the right end of it
  | .intro, none  => some .halt
  -- intro stays intro
  | .intro, _     => some .intro
  -- on halt halt
  | _, _      => none


/-
Transition Function
-/
def TMgoToInputStartt_TransitionFunction
  (s : TMgoToInputStartt_States)
  (input : Option Bool)
  (work : Fin 2 → Option Bool) :
    Turing.Action 2 Bool TMgoToInputStartt_States :=
  {
    inputTape := TMgoToInputStartt_InputtapeTransitions s input
    workTapes := TMgoToInputStartt_WorktapeTransitions s work
    output    := none
    state     := TMchceckInput_StateTransitions s input
  }


/-
TMgoToInputStartt definition
-/
def TMgoToInputStartt : Turing.MultiTapeTM 2 Bool TMgoToInputStartt_States :=
  Turing.MultiTapeTM.ofTr .intro TMgoToInputStartt_TransitionFunction
