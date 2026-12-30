import Cslib

/-!
TMinitQ is responsible for setting q, on working tape 1, to 2

We make it initialize to 2 so that we can skip the first loop increase call
  and maintain algorithm correctness
-/


/-
States
-/
inductive TMinitQ_States where
  | intro
  | intro'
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
    -- work tape transitions inline
    workTapes := fun k =>
      -- we write 10 (2) to tape 1
      if k = 1 then
        match s with
        -- write 0 at cell 0, move left
        | .intro  => (some (some false), SignType.neg)
        -- write 1 at cell -1, move back to cell 0 (LSB)
        | .intro' => (some (some true), SignType.pos)
        | .halt   => (none, SignType.zero)
      else
        (none, SignType.zero)
    output := none
    -- state transitions too
    state := match s with
      -- we halt immediately
      | .intro => some .intro'
      | .intro' => some .halt
      | .halt  => none
  }


/-
TMinitQ definition
-/
def TMinitQ : Turing.MultiTapeTM 2 Bool TMinitQ_States :=
  Turing.MultiTapeTM.ofTr .intro TMinitQ_TransitionFunction
