import Cslib

/-!
This TM checks the input symbol without moving any heads.
At the end of input, an empty work tape 0 means that the divisor divides the input length.

It assumes that the working tape 0 holds the remainder of the
inputh length modulo the divisor
-/

/-
The TM state we are in
-/
inductive TMStates_check_input where
-- initial state
| intro
-- input contains a symbol
| not_none
-- input ended, work tape cell is empty
| does_divide
-- input has ended, work tape cell is not empty
| does_not_divide

/-
Work tape action:

Takes the current state and the work tape cell
and returns an action, which is
-/
def work_check_input
  (_s : TMStates_check_input)
  (_work : Fin 2 → Option Bool) :
    -- Option (Option Bool) represents with
    --  inner bool, which symbol has to be written on tape
    --  outer bool, if the machien writes it or not
    -- SignType represents where head moves to left/zero/right
    Fin 2 → (Option (Option Bool)) × SignType :=
  fun _ => (none, SignType.zero)

def determine_next_move_check_input
  (s : TMStates_check_input)
  (input : Option Bool)
  (work : Fin 2 → Option Bool) :
    Option TMStates_check_input :=
  -- given state s, input tape symbol, working tape 0
  match s, input, (work 0) with
  -- intro state with any symbol and any work tape
  --  moves to state not_none
  | .intro, some _, _      => some .not_none
  -- ...
  | .intro, none,   none   => some .does_divide
  -- ...
  | .intro, none,   some _ => some .does_not_divide
  -- any other case is not handled
  | _, _, _ => none

def trans_fun_check_input
  (s : TMStates_check_input)
  (input : Option Bool)
  -- Fin 2 holds work tape 0 and 1, and returns whether
  -- the cell is asserted (True) or not (False)
  (work : Fin 2 → Option Bool) :
    Turing.Action 2 Bool TMStates_check_input :=
  -- structure instance notation
  {
    -- do not move the input head
    inputTape := SignType.zero
    -- make work_check_input
    workTapes := work_check_input s work
    -- no output tape writing
    output := none
    -- state transition by determine_next_move_check_input
    state := determine_next_move_check_input s input work
  }

-- machine construction
def TMcheckInput : Turing.MultiTapeTM 2 Bool TMStates_check_input :=
  Turing.MultiTapeTM.ofTr .intro trans_fun_check_input
