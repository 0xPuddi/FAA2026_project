import Cslib

/-!
TMpow2 assumes that q lies on worktape 1, head can be positioned anywhere as,
  long as it is on a non empty cell it then checks whether it is a power of 2
  by moving all th way to the MSB then ensuring it encounters at most one asserted
  bit moves all the way to the LSB.

The TM accepts or rejects (halts) if,
  respectively, q is a power of two or not.

It allows for any leading zeros
-/


/-
States
-/
inductive TMpow2_States where
  | intro
  | to_lsb
  | scan_zero
  | scan_one
deriving DecidableEq


/-
Worktape transitions
-/
def TMpow2_WorktapeTransitions
  (s : TMpow2_States)
  (work : Fin 2 → Option Bool) :
    Fin 2 → (Option (Option Bool)) × SignType :=
  match s, (work 1) with
  -- on intro dont move
  | .intro, _ => fun _ => (none, SignType.zero)
  -- on any non empty cell we move to the LSB
  | .to_lsb, some _ => fun k => if k = 1 then (none, SignType.pos) else (none, SignType.zero)
  -- on the first empty move to the actual LSB
  | .to_lsb, none   => fun k => if k = 1 then (none, SignType.neg) else (none, SignType.zero)
  -- move towards MSB
  | .scan_zero, some _ => fun k => if k = 1 then (none, SignType.neg) else (none, SignType.zero)
  | .scan_one,  some _ => fun k => if k = 1 then (none, SignType.neg) else (none, SignType.zero)
  -- reached empty cell, we stop
  | _, _ => fun _ => (none, SignType.zero)


/-
State transitions
-/
def TMpow2_StateTransitions
  (s : TMpow2_States)
  (work : Fin 2 → Option Bool) :
    Option TMpow2_States :=
  -- intro has to read the LSB
  match s, (work 1) with
  -- make sure we are not on empty cells
  | .intro, some _ => some .to_lsb
  -- find LSB
  | .to_lsb, some _ => some .to_lsb
  -- MSB found, move to check if LSB is zero
  | .to_lsb, none   => some .scan_zero
  -- go to MSB checking for first asserted bit
  | .scan_zero, some false => some .scan_zero
  | .scan_zero, some true  => some .scan_one
  -- exactly one asserted bit found
  | .scan_one, some false => some .scan_one
  -- scan_one sees one, intro sees none, scan_zero sees none
  -- terminate with by output
  | _, _ => none


/-
Output return
-/
def TMpow2_Output
    (s : TMpow2_States)
    (work : Fin 2 → Option Bool) :
    Option Bool :=
  -- output decides to accept/reject the string
  match s, (work 1) with
  -- on an empty cell at the beginning, reject
  | .intro,     none => some false
  -- never seen a one, reject
  | .scan_zero, none => some false
  -- seen single one, reached the end, accept
  | .scan_one,  none => some true
  -- seen the second one, not a power of teo, reject
  | .scan_one,  some true => some false
  -- anything else unhandled
  | _, _ => none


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


/-!
## Time complexity

TMpow2 first moves towards the LSB and then
scans towards the MSB, checking the asserted bits.

ach scan visits at most k binary digits

Therefore, the time complexity is O(k).
-/

-- upper bound on the no. of transitions
def TMpow2_TimeBound (k : ℕ) : ℕ :=
  2 * k + 3


-- continue moving towards the LSB
theorem TMpow2_to_lsb_step
    (work : Fin 2 → Option Bool)
    (b : Bool)
    (h : work 1 = some b) :
    TMpow2_StateTransitions .to_lsb work =
      some .to_lsb := by
  simp [TMpow2_StateTransitions, h]


-- after reaching the blank cell, begin scanning
-- towards the MSB
theorem TMpow2_start_scan
    (work : Fin 2 → Option Bool)
    (h : work 1 = none) :
    TMpow2_StateTransitions .to_lsb work =
      some .scan_zero := by
  simp [TMpow2_StateTransitions, h]


-- continue scanning while no asserted bit is found
theorem TMpow2_scan_zero_step
    (work : Fin 2 → Option Bool)
    (h : work 1 = some false) :
    TMpow2_StateTransitions .scan_zero work =
      some .scan_zero := by
  simp [TMpow2_StateTransitions, h]


-- the first asserted bit changes the state
-- from scan_zero to scan_one
theorem TMpow2_first_one
    (work : Fin 2 → Option Bool)
    (h : work 1 = some true) :
    TMpow2_StateTransitions .scan_zero work =
      some .scan_one := by
  simp [TMpow2_StateTransitions, h]


-- a second asserted bit terminates the execution
theorem TMpow2_second_one
    (work : Fin 2 → Option Bool)
    (h : work 1 = some true) :
    TMpow2_StateTransitions .scan_one work =
      none := by
  simp [TMpow2_StateTransitions, h]


-- reaching the end of the binary representation
-- terminates the scanning phase
theorem TMpow2_scan_finish
    (work : Fin 2 → Option Bool)
    (h : work 1 = none) :
    TMpow2_StateTransitions .scan_zero work = none ∧
    TMpow2_StateTransitions .scan_one work = none := by
  simp [TMpow2_StateTransitions, h]


-- arithmetic upper bound for the two scans
theorem TMpow2_time
    (k rightSteps leftSteps : ℕ)
    (hr : rightSteps ≤ k)
    (hl : leftSteps ≤ k) :
    rightSteps + leftSteps + 3 ≤
      TMpow2_TimeBound k := by
  unfold TMpow2_TimeBound
  omega
