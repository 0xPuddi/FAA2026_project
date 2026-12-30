import Cslib
import FAA2026.TM.Components.InitQ

/-!
Correctness examples for TMinitQ
-/


/-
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
