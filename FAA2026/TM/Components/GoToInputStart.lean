import Cslib

/-!
TMgoToInputStart moves the head of the input tape on the symbol
  to the complete right

It assumes the input head is anywhere on asserted input cells
-/


/-
States
-/
inductive TMgoToInputStart_States where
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
  -- on last we move it back on input symbol
  | .intro, none      => SignType.pos
  -- any symbol we move input left
  | .intro, _         => SignType.neg
  -- on halt say still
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
  -- until we reach the right end of it
  | .intro, none  => some .halt
  -- intro stays intro
  | .intro, _     => some .intro
  -- on halt halt
  | _, _      => none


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
  Turing.MultiTapeTM.ofTr .intro TMgoToInputStart_TransitionFunction


/-!
## Time complexity

TMgoToInputStartt moves the input head to the left
until it encounters a blank cell.

It then moves one position to the right and halts.

For an input of length n, at most n input symbols
are traversed, followed by two additional transitions.

Therefore, the time complexity is O(n).
-/

-- upper bound on the no. of transitions
def TMgoToInputStart_TimeBound (n : ℕ) : ℕ :=
  n + 2


-- continue moving left while reading an input symbol
theorem TMgoToInputStart_move_left
    (b : Bool) :
    TMgoToInputStart_StateTransitions .intro (some b) =
      some .intro ∧
    TMgoToInputStart_InputtapeTransitions .intro (some b) =
      SignType.neg := by
  simp [TMgoToInputStart_StateTransitions,
    TMgoToInputStart_InputtapeTransitions]


-- when a blank is encountered, move right
-- and enter the halt state
theorem TMgoToInputStart_finish :
    TMgoToInputStart_StateTransitions .intro none =
      some .halt ∧
    TMgoToInputStart_InputtapeTransitions .intro none =
      SignType.pos := by
  simp [TMgoToInputStart_StateTransitions,
    TMgoToInputStart_InputtapeTransitions]


-- the halt state terminates the execution
theorem TMgoToInputStart_halt
    (input : Option Bool) :
    TMgoToInputStart_StateTransitions .halt input =
      none := by
  simp [TMgoToInputStart_StateTransitions]


-- arithmetic upper bound on the execution time
theorem TMgoToInputStart_time
    (n steps : ℕ)
    (h : steps ≤ n) :
    steps + 2 ≤ TMgoToInputStart_TimeBound n := by
  unfold TMgoToInputStart_TimeBound
  omega
