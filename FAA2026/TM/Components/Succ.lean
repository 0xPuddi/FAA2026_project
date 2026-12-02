import Cslib

/-!
TMsucc increments worktape 0 by one and moves the input head one to the right.

When the TM reaches halt state, the head of worktape 0 is on the LSB.
-/


/-
States
-/
inductive TMsucc_States where
  | intro
  | incr
  | reset
  | halt
-- automatically generates decision procedure
deriving DecidableEq


/-
Worktape transitions
-/
def TMsucc_WorktapeTransitions
  (s : TMsucc_States)
  (work : Fin 2 → Option Bool) :
    Fin 2 → (Option (Option Bool)) × SignType :=
  -- working only on worktape 0
  match s, (work 0) with
  | .intro, _ =>
    -- from intro state we stay still
    fun _ => (none, SignType.zero)
  | .incr, some true =>
    -- from incr and 1 in worktape 0
    fun k =>
      if k = 0 then
        -- write 0 in worktape 0 and go left
        (some (some false), SignType.neg)
      else
        -- stay still on worktape 1
        (none, SignType.zero)
  | .incr, _ =>
    -- from incr and empty cell or zero
    fun k =>
      if k = 0 then
        -- write 1 in worktape 0 and stay
        (some (some true), SignType.zero)
      else
        -- stay still on worktape 1
        (none, SignType.zero)
  | .reset, none =>
    -- if reset and empty cell
    fun k => (
      -- no writing on both
      none,
      if k = 0 then
        -- go left worktape 0: LSB
        SignType.neg
      else
        -- stay still on wtape 1
        SignType.zero
    )
  | .reset, _ =>
    -- if reset and empty cell
    fun k => (
      -- no writing on both
      none,
      if k = 0 then
        -- go right worktape 0
        SignType.pos
      else
        -- stay still on wtape 1
        SignType.zero
    )
  | .halt, _ =>
    -- stop
    fun _ => (none, SignType.zero)


/-
State transitions
-/
def TMsucc_StateTransitions
  (s : TMsucc_States)
  (work : Fin 2 → Option Bool) :
    Option TMsucc_States :=
  -- directly on state and worktape 0 cells
  match s, work 0 with
  -- move to increment
  | .intro, _ =>          TMsucc_States.incr
  -- keep incrementing until empty or zero
  | .incr,  some true =>  TMsucc_States.incr
  -- we will write a one on wtape 0 then can move back to LSB
  | .incr,  _ =>          TMsucc_States.reset
  -- we reached cell before LSB
  | .reset, none =>       TMsucc_States.halt
  -- continue moving right
  | .reset, _ =>          TMsucc_States.reset
  -- stop
  | .halt,  _ =>          none


/-
Transition Function
-/
def TMsucc_TransitionFunction
  (s : TMsucc_States)
  (_input : Option Bool)
  (work : Fin 2 → Option Bool) :
    Turing.Action 2 Bool TMsucc_States :=
  {
    -- input head never moves
    inputTape := SignType.zero
    workTapes := TMsucc_WorktapeTransitions s work
    -- nothing on output tape
    output    := none
    state     := TMsucc_StateTransitions s work
  }


/-
TMsucc definition
-/
def TMsucc : Turing.MultiTapeTM 2 Bool TMsucc_States :=
  Turing.MultiTapeTM.ofTr .intro TMsucc_TransitionFunction
