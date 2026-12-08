import Cslib

/-!
TMsucc increments worktape t by one and moves the input head one to
  the right.

When the TM reaches halt state, the head of worktape t is on the LSB.

We parametrized the TM so that it could be used to increment the counter
  for compute divisibility and increment q within TMlam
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
  (t : Fin 2)
  (s : TMsucc_States)
  (work : Fin 2 → Option Bool) :
    Fin 2 → (Option (Option Bool)) × SignType :=
  -- working only on worktape t
  match s, (work t) with
  | .intro, _ =>
    -- from intro state we stay still
    fun _ => (none, SignType.zero)
  | .incr, some true =>
    -- from incr and 1 in worktape 0
    fun k =>
      if k = t then
        -- write 0 in worktape t and go left
        (some (some false), SignType.neg)
      else
        -- stay still on worktape t
        (none, SignType.zero)
  | .incr, _ =>
    -- from incr and empty cell or zero
    fun k =>
      if k = t then
        -- write 1 in worktape t and stay
        (some (some true), SignType.zero)
      else
        -- stay still on worktape t
        (none, SignType.zero)
  | .reset, none =>
    -- if reset and empty cell
    fun k => (
      -- no writing on both
      none,
      if k = t then
        -- go left worktape t: LSB
        SignType.neg
      else
        -- stay still on wtape t
        SignType.zero
    )
  | .reset, _ =>
    -- if reset and empty cell
    fun k => (
      -- no writing on both
      none,
      if k = t then
        -- go right worktape t
        SignType.pos
      else
        -- stay still on wtape t
        SignType.zero
    )
  | .halt, _ =>
    -- still
    fun _ => (none, SignType.zero)


/-
State transitions
-/
def TMsucc_StateTransitions
  (t : Fin 2)
  (s : TMsucc_States)
  (work : Fin 2 → Option Bool) :
    Option TMsucc_States :=
  -- directly on state and worktape 0 cells
  match s, work t with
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
  (t : Fin 2)
  (s : TMsucc_States)
  (_input : Option Bool)
  (work : Fin 2 → Option Bool) :
    Turing.Action 2 Bool TMsucc_States :=
  {
    -- input head never moves
    inputTape := SignType.zero
    workTapes := TMsucc_WorktapeTransitions t s work
    -- nothing on output tape
    output    := none
    state     := TMsucc_StateTransitions t s work
  }


/-
TMsucc definition
-/
def TMsucc (t : Fin 2) : Turing.MultiTapeTM 2 Bool TMsucc_States :=
  Turing.MultiTapeTM.ofTr .intro (TMsucc_TransitionFunction t)


/-!
## Time complexity

TMsucc propagates the carry towards the MSB
and then returns the work tape head to the LSB

For a binary number of length k, the carry
propagates through at most k digits.

Therefore, the time complexity is O(k).
-/

-- upper bound on the no. of transitions
def TMsucc_TimeBound (k : ℕ) : ℕ :=
  2 * k + 5


-- if the current bit is one, continue propagating the carry
theorem TMsucc_carry_step
    (t : Fin 2)
    (work : Fin 2 → Option Bool)
    (h : work t = some true) :
    TMsucc_StateTransitions t .incr work =
      some .incr := by
  simp [TMsucc_StateTransitions, h]


-- when a zero is encountered, enter the reset phase
theorem TMsucc_zero_step
    (t : Fin 2)
    (work : Fin 2 → Option Bool)
    (h : work t = some false) :
    TMsucc_StateTransitions t .incr work =
      some .reset := by
  simp [TMsucc_StateTransitions, h]


-- when a blank is encountered, enter the reset phase
theorem TMsucc_blank_step
    (t : Fin 2)
    (work : Fin 2 → Option Bool)
    (h : work t = none) :
    TMsucc_StateTransitions t .incr work =
      some .reset := by
  simp [TMsucc_StateTransitions, h]


-- the reset phase finishes when the head reaches
-- the blank cell after the LSB
theorem TMsucc_reset_finish
    (t : Fin 2)
    (work : Fin 2 → Option Bool)
    (h : work t = none) :
    TMsucc_StateTransitions t .reset work =
      some .halt := by
  simp [TMsucc_StateTransitions, h]


-- the halt state terminates the execution
theorem TMsucc_halt
    (t : Fin 2)
    (work : Fin 2 → Option Bool) :
    TMsucc_StateTransitions t .halt work =
      none := by
  simp [TMsucc_StateTransitions]


-- arithmetic time bound, where carrySteps is the
-- no. of trailing ones
theorem TMsucc_time
    (k carrySteps : ℕ)
    (h : carrySteps ≤ k) :
    2 * carrySteps + 5 ≤ TMsucc_TimeBound k := by
  unfold TMsucc_TimeBound
  omega
