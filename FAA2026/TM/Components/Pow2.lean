import Cslib

/-!
TMpow2 assumes that p lies on worktape 0, the head is at its LSB,
  it then checks whether it is a power of 2.

The TM accepts or rejects (halts) immeditely if,
  respectively, p is a power of two or not.
-/


/-
States
-/
inductive TMpow2_States where
  | intro
deriving DecidableEq


/-
Worktape transitions
-/
def TMpow2_WorktapeTransitions
  (_s : TMpow2_States)
  (_work : Fin 2 → Option Bool) :
    Fin 2 → (Option (Option Bool)) × SignType :=
  -- no worktape work to do
  fun _ => (none, SignType.zero)


/-
State transitions
-/
def TMpow2_StateTransitions
  (s : TMpow2_States)
  (work : Fin 2 → Option Bool) :
    Option TMpow2_States :=
  -- intro has to read the LSB
  match s, (work 0) with
  | .intro, some true   => none
  | .intro, some false  => none
  | .intro, none        => none


/-
Output return
-/
def TMpow2_Output
    (s : TMpow2_States)
    (work : Fin 2 → Option Bool) :
    Option Bool :=
  -- output decides to accept/reject the string
  match s, (work 0) with
  -- reject if there is a one
  | .intro, some true  => some false
  -- accept if there is a zero
  | .intro, some false => some true
  -- reject if empty
  | .intro, none       => some false


/-
Transition Function
-/
def TMpow2_TransitionFunction
  (s : TMpow2_States)
  (_input : Option Bool)
  (work : Fin 2 → Option Bool) :
    Turing.Action 2 Bool TMpow2_States :=
  {
    inputTape := SignType.zero
    workTapes := TMpow2_WorktapeTransitions s work
    -- acceptance on output tape
    output    := TMpow2_Output s work
    state     := TMpow2_StateTransitions s work
  }


/-
TMpow2 definition
-/
def TMpow2 : Turing.MultiTapeTM 2 Bool TMpow2_States :=
  Turing.MultiTapeTM.ofTr .intro TMpow2_TransitionFunction
