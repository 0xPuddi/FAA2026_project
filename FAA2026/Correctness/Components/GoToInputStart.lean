import Cslib
import FAA2026.TM.Components.GoToInputStart

/-!
Correctness examples for TMgoToInputStart
-/


/-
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
