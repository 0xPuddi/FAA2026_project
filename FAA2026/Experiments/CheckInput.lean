/-
This TM checks the input symbol without moving any heads.
At the end of input, an empty work tape 0 means that the divisor divides the input length.
-/

import Cslib


inductive TMStates_check_input where
| intro
| not_none
| does_divide
| does_not_divide

def work_check_input (_s : TMStates_check_input) (_work : Fin 2 → Option Bool) :
    Fin 2 → (Option (Option Bool)) × SignType :=
  fun _ => (none, SignType.zero)

def determine_next_move_check_input (s : TMStates_check_input) (input : Option Bool)
    (work : Fin 2 → Option Bool) : Option TMStates_check_input :=
  match s, input, work 0 with
  | .intro, some _, _ => some .not_none
  | .intro, none, none => some .does_divide
  | .intro, none, some _ => some .does_not_divide
  | _, _, _ => none

def trans_fun_check_input (s : TMStates_check_input) (input : Option Bool)
    (work : Fin 2 → Option Bool) : Turing.TransitionOut 2 Bool TMStates_check_input :=
  {
    inputMove := SignType.zero
    workActions := work_check_input s work
    outS := none
    q' := determine_next_move_check_input s input work
  }

def TMcheckInput : Turing.MultiTapeTM 2 Bool TMStates_check_input :=
  {q₀ := .intro, tr := trans_fun_check_input}
