/-
This TM clears worktape 0. i.e. afterwards we are on our initial poition and the entire tape is none (empty)
-/
import Cslib


inductive TMStatesClearWorkTape0 where
| intro -- goes left to MSB
| move_left
| set_zero
| halt

def work_clear_tape0 (s : TMStatesClearWorkTape0) (work : Fin 2 → Option Bool) :
    Fin 2 → (Option (Option Bool)) × SignType :=
  match s, work 0 with
  | .intro, none => fun _ => (none, SignType.zero)
  | .intro, _ => fun k => if k = 0 then (none, SignType.neg) else (none, SignType.zero)
  | .move_left, none => fun k => if k = 0 then (none, SignType.pos) else (none, SignType.zero)
  | .move_left, _ => fun k => if k = 0 then (none, SignType.neg) else (none, SignType.zero)
  | .set_zero, none => fun k => if k = 0 then (none, SignType.neg) else (none, SignType.zero)
  | .set_zero, _ =>  fun k => if k = 0 then (some none, SignType.pos) else (none, SignType.zero)
  | .halt, _ => fun _ => (none, SignType.zero)

def determine_next_move_clear_tape0 (s : TMStatesClearWorkTape0) (work : Fin 2 → Option Bool) :
    Option TMStatesClearWorkTape0 :=
  match s, work 0 with
  | .intro, none => TMStatesClearWorkTape0.halt
  | .intro, _ => TMStatesClearWorkTape0.move_left
  | .move_left, none => TMStatesClearWorkTape0.set_zero
  | .move_left, _ => TMStatesClearWorkTape0.move_left
  | .set_zero, none => TMStatesClearWorkTape0.halt
  | .set_zero, _ => TMStatesClearWorkTape0.set_zero
  | .halt, _ => none

def trans_fun_clear_tape0 (s : TMStatesClearWorkTape0) (input : Option Bool) (work : Fin 2 → Option Bool) :
    Turing.TransitionOut 2 Bool TMStatesClearWorkTape0 :=
  {
    inputMove:= SignType.zero
    workActions := work_clear_tape0 s work
    outS := none
    q' := determine_next_move_clear_tape0 s work
  }

def TMclearWorkTape0 : Turing.MultiTapeTM 2 Bool TMStatesClearWorkTape0 :=
  {q₀ := .intro, tr := trans_fun_clear_tape0}
