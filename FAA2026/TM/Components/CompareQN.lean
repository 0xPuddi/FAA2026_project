import Cslib

/-!
TMcompareQN assumes that q is on worktape 1 and n is on worktape 0.

The TM compares whether q on worktape 0 and n on worktape 1 are equal.

Problem: shouldn't the TM check if the divisor n of q is a multiple
          instead od just checking that they are equal?
-/


/-
States
-/
inductive TMcompareQN_States where
  | intro
  | neq_right
  | eq_right
  | not_eq
  | is_eq


/-
Worktape transitions
-/
def TMcompareQN_WorktapeTransitions
  (s : TMcompareQN_States)
  (work : Fin 2 → Option Bool) :
    Fin 2 → (Option (Option Bool)) × SignType :=
  match s, (work 0), (work 1) with
  -- both q and n end together, move right as we go to LSB
  | .intro, none, none  =>  fun _ => (none, SignType.pos)
  -- both q and n yet to end, continue left
  | .intro, some true,  some true =>  fun _ => (none, SignType.neg)
  | .intro, some false, some false => fun _ => (none, SignType.neg)
  -- either one of q and n differ, move right as we go to LSB
  | .intro, _,  _ =>  fun _ => (none, SignType.pos)
  -- we continue to move until we reach LSB for both, holding not equality
  | .neq_right, none, none  =>  fun _ => (none, SignType.neg)
  | .neq_right, _,    _     =>  fun _ => (none, SignType.pos)
  -- we continue to move until we reach LSB for both, holding equality
  | .eq_right,  none, none  =>  fun _ => (none, SignType.neg)
  | .eq_right,  _,    _     =>  fun _ => (none, SignType.pos)
  -- not hanlded cases
  | _, _, _ =>  fun _ => (none, SignType.zero)


/-
State transitions
-/
def TMcompareQN_StateTransitions
  (s : TMcompareQN_States)
  (work : Fin 2 → Option Bool) :
   Option TMcompareQN_States :=
  match s, (work 0), (work 1) with
  -- both q and n end together, move to LSB and reqturn equality
  | .intro, none, none  =>  TMcompareQN_States.eq_right
  -- both q and n yet to end, continue left
  | .intro, some true,  some true   =>  TMcompareQN_States.intro
  | .intro, some false, some false  =>  TMcompareQN_States.intro
  -- either one of q and n differ, move to LSB and reqturn inequality
  | .intro, _,  _ =>  TMcompareQN_States.neq_right
  -- we continue to move until we reach LSB for both, holding not equality
  | .neq_right, none, none  =>  TMcompareQN_States.not_eq
  | .neq_right, _,    _     =>  TMcompareQN_States.neq_right
  -- we continue to move until we reach LSB for both, holding equality
  | .eq_right,  none, none  =>  TMcompareQN_States.is_eq
  | .eq_right,  _,    _     =>  TMcompareQN_States.eq_right
  -- not equal and equal halt
  | .not_eq,  _,  _ =>  none
  | .is_eq,   _,  _ =>  none


/-
Transition Function
-/
def TMcompareQN_TransitionFunction
  (s : TMcompareQN_States)
  (_input : Option Bool)
  (work : Fin 2 → Option Bool) :
    Turing.Action 2 Bool TMcompareQN_States :=
  {
    inputTape := SignType.zero
    workTapes := TMcompareQN_WorktapeTransitions s work
    output    := none
    state     := TMcompareQN_StateTransitions s work
  }


/-
TMcompareQN definition
-/
def TMcompareQN : Turing.MultiTapeTM 2 Bool TMcompareQN_States :=
  Turing.MultiTapeTM.ofTr .intro TMcompareQN_TransitionFunction
