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
    -- work tape transitions in line
    --
    workTapes := fun k =>
      -- we write 10 (2) to tape 1
      if k = 1 ∧ s ≠ .halt then
        -- 1 then 0
        (some (some (s = .intro)), SignType.zero)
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

/-!
## Time complexity

The control states follow `intro → intro' → halt → none` for any tape
contents.

This takes three transitions, so the time complexity is O(1).
-/

def TMinitQ_TimeBound : ℕ := 3

theorem TMinitQ_time {input : List Bool}
    (cfg : Turing.Cfg 2 Bool TMinitQ_States input)
    (h : cfg.state = some .intro) :
    (TMinitQ.runFrom cfg TMinitQ_TimeBound).state = none := by
  -- the first step uses the transition from the starting state
  have first : (TMinitQ.step cfg).state = some .intro' := by
    rw [Turing.MultiTapeTM.step_of_state h]
    simp [TMinitQ, Turing.MultiTapeTM.tr_ofTr, Turing.Action.apply, TMinitQ_TransitionFunction]
  -- use the state reached by the first step to show that the second reaches halt
  have second : (TMinitQ.step (TMinitQ.step cfg)).state = some .halt := by
    rw [Turing.MultiTapeTM.step_of_state first]
    simp [TMinitQ, Turing.MultiTapeTM.tr_ofTr, Turing.Action.apply, TMinitQ_TransitionFunction]
  -- write the bounded run as three applications of the step function
  change (TMinitQ.step (TMinitQ.step (TMinitQ.step cfg))).state = none
  -- the transition from halt sets the final state to none
  rw [Turing.MultiTapeTM.step_of_state second]
  simp [TMinitQ, Turing.MultiTapeTM.tr_ofTr, Turing.Action.apply, TMinitQ_TransitionFunction]
