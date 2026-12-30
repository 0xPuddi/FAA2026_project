import Cslib

/-!
TMgoToInputStart moves the head of the input tape on the symbol
  to the complete right

It assumes the input head is anywhere on asserted, or
last blank, input cells
-/


/-
States
-/
inductive TMgoToInputStart_States where
  | start
  | intro
  | halt


/-
Input tape transitions
-/
def TMgoToInputStart_InputtapeTransitions
  (s : TMgoToInputStart_States)
  (input : Option Bool) :
    SignType :=
  match s, input with
  -- leave first cell in any case, may be symbol or right most
  -- blank cell
  | .start, _ => SignType.neg
  -- move left until we find the first blank cell,
  -- then move right to first symbol
  | .intro, none  => SignType.pos
  | .intro, _     => SignType.neg
  -- on halt stay still
  | .halt, _          => SignType.zero


/-
Worktape transitions
-/
def TMgoToInputStart_WorktapeTransitions
  (_s : TMgoToInputStart_States)
  (_work : Fin 2 → Option Bool) :
    Fin 2 → (Option (Option Bool)) × SignType :=
  fun _ => (none, SignType.zero)


/-
State transitions
-/
def TMgoToInputStart_StateTransitions
  (s : TMgoToInputStart_States)
  (input : Option Bool) :
    Option TMgoToInputStart_States :=
  match s, input with
  -- move to scan towards first symbol
  | .start, _ => some .intro
  -- scan until first symbol, then alt
  | .intro, none  => some .halt
  | .intro, _     => some .intro
  -- on halt halt
  | _, _  => none


/-
Transition Function
-/
def TMgoToInputStart_TransitionFunction
  (s : TMgoToInputStart_States)
  (input : Option Bool)
  (work : Fin 2 → Option Bool) :
    Turing.Action 2 Bool TMgoToInputStart_States :=
  {
    inputTape := TMgoToInputStart_InputtapeTransitions s input
    workTapes := TMgoToInputStart_WorktapeTransitions s work
    output    := none
    state     := TMgoToInputStart_StateTransitions s input
  }


/-
TMgoToInputStartt definition
-/
def TMgoToInputStart : Turing.MultiTapeTM 2 Bool TMgoToInputStart_States :=
  Turing.MultiTapeTM.ofTr .start TMgoToInputStart_TransitionFunction
