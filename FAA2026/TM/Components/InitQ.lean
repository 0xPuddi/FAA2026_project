import Cslib

/-!
TMinitQ is responsible for setting q, on working tape 1, to 1
-/


/-
States
-/
inductive TMinitQ_States where
  | intro
  | halt
deriving DecidableEq


/-
Transition function
-/
def TMinitQ_TransitionFunction
  (s : TMinitQ_States)
  (_input : Option Bool)
  (_work : Fin 2 → Option Bool) :
  Turing.Action 2 Bool TMinitQ_States :=
  {
    inputTape := SignType.zero
    -- wokr tape transitions in line
    workTapes := fun k =>
      -- we write 1 to tape 1
      if k = 1 ∧ s = .intro then
        (some (some true), SignType.zero)
      else
        (none, SignType.zero)
    output := none
    -- state transitions too
    state := match s with
      -- we halt immediately
      | .intro => some .halt
      | .halt  => none
  }


/-
TMinitQ definition
-/
def TMinitQ : Turing.MultiTapeTM 2 Bool TMinitQ_States :=
  Turing.MultiTapeTM.ofTr .intro TMinitQ_TransitionFunction
