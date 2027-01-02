import Cslib
import FAA2026.TM.Components.InitQ

/-!
Correctness examples for TMinitQ

Correct, if the machine halts within its time bounds
and initializes q to 2 on worktape 1, then moves the ehad back to LSB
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


/-
Utility TM configuration that prepares blank working tapes,
by default with both heads at cell 0
-/
def initQCfg : Turing.Cfg 2 Bool TMinitQ_States [] :=
  Turing.Cfg.init
    (k := 2)
    (Symbol := Bool)
    (State := TMinitQ_States)
    .intro
    []

def two : List Bool := [false, true]

/-
Correctness of TMinitQ

After time bound steps the TM has halted and worktape 1 holds 2 LSB at cell 0.
  worktape 0 and input head are untouched
-/
theorem TMinitQ_Correct :
    let last := TMinitQ.runFrom initQCfg TMinitQ_TimeBound
    -- haltdd
    last.state = none ∧
    -- tape 1 holds 2 LSB wise at 0
    last.workTapes 1 =
      (fun pos => if 0 < pos then none else two[(-pos).toNat]?) ∧
    -- worktape 1 has head at LSB, that is, cell 0
    last.workTapePos 1 = 0 ∧
    -- worktape 0, input and output untouched
    last.workTapes 0 = initQCfg.workTapes 0 ∧
    last.workTapePos 0 = initQCfg.workTapePos 0 ∧
    last.inputPos = initQCfg.inputPos ∧
    last.output = [] := by
  -- ↓ MADE BY AI ↓ --
  intro last
  -- the states visited: intro, intro', halt
  have s1 : initQCfg.state = some .intro := rfl
  have s2 : (TMinitQ.step initQCfg).state = some .intro' := by
    rw [Turing.MultiTapeTM.step_of_state s1]
    simp [TMinitQ, Turing.MultiTapeTM.tr_ofTr, Turing.Action.apply,
      TMinitQ_TransitionFunction]
  have s3 : (TMinitQ.step (TMinitQ.step initQCfg)).state = some .halt := by
    rw [Turing.MultiTapeTM.step_of_state s2]
    simp [TMinitQ, Turing.MultiTapeTM.tr_ofTr, Turing.Action.apply,
      TMinitQ_TransitionFunction]
  -- tapes, heads and output after the three steps
  have e : last.workTapes 1 =
        Function.update (Function.update (fun _ => none) (0 : ℤ) (some false))
          (-1) (some true) ∧
      last.workTapePos 1 = 0 ∧
      last.workTapes 0 = initQCfg.workTapes 0 ∧
      last.workTapePos 0 = initQCfg.workTapePos 0 ∧
      last.inputPos = initQCfg.inputPos ∧
      last.output = [] := by
    have run : last = TMinitQ.step (TMinitQ.step (TMinitQ.step initQCfg)) := rfl
    rw [run, Turing.MultiTapeTM.step_of_state s3, Turing.MultiTapeTM.step_of_state s2,
      Turing.MultiTapeTM.step_of_state s1]
    simp [TMinitQ, Turing.MultiTapeTM.tr_ofTr, Turing.Action.apply,
      TMinitQ_TransitionFunction, initQCfg, Turing.Cfg.init, Turing.moveInputPos_zero]
  obtain ⟨tape1, rest⟩ := e
  refine ⟨TMinitQ_time initQCfg rfl, ?_, rest⟩
  rw [tape1]
  unfold two
  funext pos
  by_cases h1 : pos = -1
  · subst h1
    simp
  by_cases h0 : pos = 0
  · subst h0
    simp
  rw [Function.update_of_ne h1, Function.update_of_ne h0]
  split_ifs
  · rfl
  · have h2 : 2 ≤ (-pos).toNat := by omega
    exact (List.getElem?_eq_none (by simpa using h2)).symm
  -- ↑ MADE BY AI ↑ --


/-
worktape 1 end with 2, rest is untocuhed,
follows from theorem completely
-/
example :
  (TMinitQ.runFrom initQCfg TMinitQ_TimeBound).state = none ∧
  (TMinitQ.runFrom initQCfg TMinitQ_TimeBound).workTapes 1 =
    (fun pos => if 0 < pos then none else two[(-pos).toNat]?) ∧
  (TMinitQ.runFrom initQCfg TMinitQ_TimeBound).workTapes 0 = initQCfg.workTapes 0 ∧
  (TMinitQ.runFrom initQCfg TMinitQ_TimeBound).inputPos = initQCfg.inputPos := by
    have h := TMinitQ_Correct
    exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩
