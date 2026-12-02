import Cslib

/-!
In our TM q is on worktape 1.
In Succ.lean we increment worktape 0 by one.
Here we compare whether worktape 0 and worktape 1 are already equal.
-/

inductive TMStates_cmp_Q where
| intro
| neq_right
| eq_right
| not_eq
| is_eq

def work_cmp_Q (s : TMStates_cmp_Q) (work : Fin 2 → Option Bool) :
    Fin 2 → (Option (Option Bool)) × SignType :=
  match s, work 0, work 1 with
  | .intro, none, none  => fun _ => (none, SignType.pos)
  | .intro, some true, some true => fun _ => (none, SignType.neg)
  | .intro, some false, some false => fun _ => (none, SignType.neg)
  | .intro, _ , _ => fun _ => (none, SignType.pos)
  | .neq_right, none, none => fun _ => (none, SignType.neg)
  | .neq_right, _ , _ => fun _ => (none, SignType.pos)
  | .eq_right, none, none => fun _ => (none, SignType.neg)
  | .eq_right, _ , _ => fun _ => (none, SignType.pos)
  | _, _, _ => fun _ => (none, SignType.zero)

def determine_next_move_cmp_Q (s : TMStates_cmp_Q) (work : Fin 2 → Option Bool) :
   Option TMStates_cmp_Q :=
  match s, work 0, work 1 with
  | .intro, none, none => TMStates_cmp_Q.eq_right
  | .intro, some true, some true => TMStates_cmp_Q.intro
  | .intro, some false, some false => TMStates_cmp_Q.intro
  | .intro, _ , _ => TMStates_cmp_Q.neq_right
  | .neq_right, none, none => TMStates_cmp_Q.not_eq
  | .neq_right, _, _ => TMStates_cmp_Q.neq_right
  | .eq_right, none , none => TMStates_cmp_Q.is_eq
  | .eq_right, _ , _ => TMStates_cmp_Q.eq_right
  | .not_eq, _, _ => none
  | .is_eq, _ , _ => none

def trans_fun_cmp_Q
  (s : TMStates_cmp_Q)
  (_input : Option Bool)
  (work : Fin 2 → Option Bool) :
    Turing.Action 2 Bool TMStates_cmp_Q :=
  {
    inputTape := SignType.zero
    workTapes := work_cmp_Q s work
    output := none
    state := determine_next_move_cmp_Q s work
  }

def TMcmp_Q : Turing.MultiTapeTM 2 Bool TMStates_cmp_Q :=
  Turing.MultiTapeTM.ofTr .intro trans_fun_cmp_Q
