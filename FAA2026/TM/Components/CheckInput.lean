import Cslib

/-!
TMcheckInput checks the input symbol without moving any working heads.
At the end of input, an empty work tape 0 means that the divisor divides the input length.

It assumes that the working tape 0 holds the remainder of the
inputh length modulo the divisor
-/


/-
States
-/
inductive TMcheckInput_States where
  | intro
  | not_none
  | does_divide
  | does_not_divide


/-
Input tape transitions
-/
def TMcheckInput_InputtapeTransitions
  (s : TMcheckInput_States)
  (input : Option Bool) :
    -- Option (Option Bool) represents with
    --  inner bool, which symbol has to be written on tape
    --  outer bool, if the machien writes it or not
    -- SignType represents where head moves to left/zero/right
    SignType :=
  match s, input with
  -- on last we move it back on input symbol
  | .intro, none      => SignType.neg
  -- any symbol we move input right
  | .intro, _         => SignType.pos
  | _, _              => SignType.zero


/-
Worktape transitions
-/
def TMcheckInput_WorktapeTransitions
  (_s : TMcheckInput_States)
  (_work : Fin 2 → Option Bool) :
    -- Option (Option Bool) represents with
    --  inner bool, which symbol has to be written on tape
    --  outer bool, if the machien writes it or not
    -- SignType represents where head moves to left/zero/right
    Fin 2 → (Option (Option Bool)) × SignType :=
  fun _ => (none, SignType.zero)


/-
State transitions
-/
def TMchceckInput_StateTransitions
  (s : TMcheckInput_States)
  (input : Option Bool)
  (work : Fin 2 → Option Bool) :
    Option TMcheckInput_States :=
  match s, input, (work 0) with
  -- if input tape is not empty, continue
  | .intro, some _, _      => some .not_none
  -- if no symbol on both, the input and the worktape 0 q divides n
  | .intro, none,   none   => some .does_divide
  -- if no symbol on input tape and in worktape 0 q doesnt divide n
  | .intro, none,   some _ => some .does_not_divide
  -- any other case is not handled, halted
  | _, _, _ => none


/-
Transition Function
-/
def TMcheckInput_TransitionFunction
  (s : TMcheckInput_States)
  (input : Option Bool)
  (work : Fin 2 → Option Bool) :
    Turing.Action 2 Bool TMcheckInput_States :=
  {
    inputTape := TMcheckInput_InputtapeTransitions s input
    workTapes := TMcheckInput_WorktapeTransitions s work
    output    := none
    state     := TMchceckInput_StateTransitions s input work
  }


/-
TMcheckInput definition
-/
def TMcheckInput : Turing.MultiTapeTM 2 Bool TMcheckInput_States :=
  Turing.MultiTapeTM.ofTr .intro TMcheckInput_TransitionFunction


/-!
## Time complexity

TMcheckInput always halts after two transitions:

1. from intro to not_none, does_divide or does_not_divide
2. from any of these states to none (halt)

Therefore, its time complexity is O(1), independent
of the input length and the divisor.
-/

-- upper bound on the no. of transitions
def TMcheckInput_TimeBound : ℕ := 2

-- the first transition always leaves the intro state
-- and enters a non-halting state
theorem TMcheckInput_first_step
    (input : Option Bool)
    (work : Fin 2 → Option Bool) :
    ∃ s : TMcheckInput_States,
      TMchceckInput_StateTransitions .intro input work =
        some s ∧ s ≠ .intro := by
  cases input <;>
    cases h : work 0 <;>
    simp [TMchceckInput_StateTransitions, h]

-- every state other than intro halts immediately
theorem TMcheckInput_second_step
    (s : TMcheckInput_States)
    (input : Option Bool)
    (work : Fin 2 → Option Bool)
    (hs : s ≠ .intro) :
    TMchceckInput_StateTransitions s input work = none := by
  cases s <;>
    simp_all [TMchceckInput_StateTransitions]

-- starting from intro, the machine reaches a halting
-- state after exactly two state transitions
theorem TMcheckInput_time
    (input₁ input₂ : Option Bool)
    (work₁ work₂ : Fin 2 → Option Bool) :
    ∃ s : TMcheckInput_States,
      TMchceckInput_StateTransitions .intro input₁ work₁ =
        some s ∧
      TMchceckInput_StateTransitions s input₂ work₂ =
        none := by
  obtain ⟨s, hstep, hs⟩ :=
    TMcheckInput_first_step input₁ work₁
  exact ⟨s, hstep,
    TMcheckInput_second_step s input₂ work₂ hs⟩
