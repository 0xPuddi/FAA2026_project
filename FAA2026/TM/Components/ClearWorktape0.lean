import Cslib

/-!
TMclearWorktape0 clears worktape 0

Returns the head in the the initial position and the entire tape is none (empty)
-/


/-
States
-/
inductive TMclearWorktape0_States where
  | intro
  | move_left
  | set_zero
  | halt


/-
Worktape transitions
-/
def TMclearWorktape0_WorktapeTransitions
  (s : TMclearWorktape0_States)
  (work : Fin 2 → Option Bool) :
    Fin 2 → (Option (Option Bool)) × SignType :=
  match s, (work 0) with
  | .intro, none => fun _ => (none, SignType.zero)
  -- move to MSB, leave wtape 1 head still
  | .intro, _ => fun k => if k = 0 then (none, SignType.neg) else (none, SignType.zero)
  -- move to MSB, first time we reach none move right as we are at MSB, wtape 1 still
  | .move_left, none  =>  fun k => if k = 0 then (none, SignType.pos) else (none, SignType.zero)
  | .move_left, _     =>  fun k => if k = 0 then (none, SignType.neg) else (none, SignType.zero)
  -- move to LSB, first time we reach none move left as we are at LSB,
  --  erase any symbol that we encounter, wtape 1 still
  | .set_zero, none =>  fun k => if k = 0 then (none,      SignType.neg) else (none, SignType.zero)
  | .set_zero, _    =>  fun k => if k = 0 then (some none, SignType.pos) else (none, SignType.zero)
  -- halt stay still on any wtape
  | .halt, _ => fun _ => (none, SignType.zero)


/-
State transitions
-/
def TMclearWorktape0_StateTransitions
  (s : TMclearWorktape0_States)
  (work : Fin 2 → Option Bool) :
    Option TMclearWorktape0_States :=
  match s, (work 0) with
  -- if already empty halt, else go to MSB
  | .intro, none  => TMclearWorktape0_States.halt
  | .intro, _     => TMclearWorktape0_States.move_left
  -- keep moving to MSB or start erasing on arrival
  | .move_left, none  => TMclearWorktape0_States.set_zero
  | .move_left, _     => TMclearWorktape0_States.move_left
  -- halt after complete erasion or keep moving to LSB erasing
  | .set_zero, none => TMclearWorktape0_States.halt
  | .set_zero, _    => TMclearWorktape0_States.set_zero
  -- halt
  | .halt, _ => none


/-
Transition Function
-/
def TMclearWorktape0_TransitionFunction
  (s : TMclearWorktape0_States)
  (_input : Option Bool)
  (work : Fin 2 → Option Bool) :
    Turing.Action 2 Bool TMclearWorktape0_States :=
  {
    inputTape := SignType.zero
    workTapes := TMclearWorktape0_WorktapeTransitions s work
    output    := none
    state     := TMclearWorktape0_StateTransitions s work
  }


/-
TMclearWorktape0 definition
-/
def TMclearWorktape0 : Turing.MultiTapeTM 2 Bool TMclearWorktape0_States :=
  Turing.MultiTapeTM.ofTr .intro TMclearWorktape0_TransitionFunction


/-!
## Time complexity

TMclearWorktape0 first moves towards the MSB
of the binary representation.

It then moves towards the LSB, erasing every
binary digit encountered.

For a binary representation of length k,
each traversal takes at most k transitions.

Therefore, the time complexity is O(k).
-/

-- upper bound on the no. of transitions
def TMclearWorktape0_TimeBound (k : ℕ) : ℕ :=
  2 * k + 3


-- if the work tape is already empty,
-- enter the halt state immediately
theorem TMclearWorktape0_empty
    (work : Fin 2 → Option Bool)
    (h : work 0 = none) :
    TMclearWorktape0_StateTransitions .intro work =
      some .halt := by
  simp [TMclearWorktape0_StateTransitions, h]


-- continue moving left while reading binary digits
theorem TMclearWorktape0_move_left
    (work : Fin 2 → Option Bool)
    (b : Bool)
    (h : work 0 = some b) :
    TMclearWorktape0_StateTransitions .move_left work =
      some .move_left := by
  simp [TMclearWorktape0_StateTransitions, h]


-- when the blank before the MSB is reached,
-- enter the erasing phase
theorem TMclearWorktape0_start_clear
    (work : Fin 2 → Option Bool)
    (h : work 0 = none) :
    TMclearWorktape0_StateTransitions .move_left work =
      some .set_zero := by
  simp [TMclearWorktape0_StateTransitions, h]


-- continue erasing binary digits and moving right
theorem TMclearWorktape0_clear_step
    (work : Fin 2 → Option Bool)
    (b : Bool)
    (h : work 0 = some b) :
    TMclearWorktape0_StateTransitions .set_zero work =
      some .set_zero ∧
    TMclearWorktape0_WorktapeTransitions .set_zero work 0 =
      (some none, SignType.pos) := by
  simp [TMclearWorktape0_StateTransitions,
    TMclearWorktape0_WorktapeTransitions, h]


-- when the blank after the LSB is reached,
-- enter the halt state
theorem TMclearWorktape0_finish
    (work : Fin 2 → Option Bool)
    (h : work 0 = none) :
    TMclearWorktape0_StateTransitions .set_zero work =
      some .halt := by
  simp [TMclearWorktape0_StateTransitions, h]


-- the halt state terminates the execution
theorem TMclearWorktape0_halt
    (work : Fin 2 → Option Bool) :
    TMclearWorktape0_StateTransitions .halt work =
      none := by
  simp [TMclearWorktape0_StateTransitions]


-- arithmetic upper bound for both traversals
theorem TMclearWorktape0_time
    (k leftSteps rightSteps : ℕ)
    (hl : leftSteps ≤ k)
    (hr : rightSteps ≤ k) :
    leftSteps + rightSteps + 3 ≤
      TMclearWorktape0_TimeBound k := by
  unfold TMclearWorktape0_TimeBound
  omega
