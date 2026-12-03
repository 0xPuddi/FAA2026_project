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
  | to_msb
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
  -- on any non empty cell we move to the MSB
  | .to_msb, some _ => fun k => if k = 1 then (none, SignType.neg) else (none, SignType.zero)
  -- on the first empty move to the actual MSB
  | .to_msb, none   => fun k => if k = 1 then (none, SignType.pos) else (none, SignType.zero)
  -- move towards LSB
  | .scan_zero, some _ => fun k => if k = 1 then (none, SignType.pos) else (none, SignType.zero)
  | .scan_one,  some _ => fun k => if k = 1 then (none, SignType.pos) else (none, SignType.zero)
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
  | .intro, some _ => some .to_msb
  -- find MSB
  | .to_msb, some _ => some .to_msb
  -- MSB found, move to scan
  | .to_msb, none   => some .scan_zero
  -- go to LSB checking for first asserted bit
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
  | .intro, none => some false
  -- never seen a one, 0 = 2^0, accept
  | .scan_zero, none => some true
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
