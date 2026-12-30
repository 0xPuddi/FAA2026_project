import Cslib
import FAA2026.TM.Components.CheckInput

/-!
Time and Correctness examples for TMcheckInput

Correctness follows from the machine moving one step the
input head, and if reached the end of the input reaching
does_divide or does_not_divide
-/


/-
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


/-
Utility TM configuration that prepares the input tape with true,
the input head position and the remainder on work tape 0
-/
def checkInputCfg
  -- input length n
  (n : ℕ)
  -- input position is not the actual position of the head,
  -- it is the range of viable input cells as Fin list.
  -- two extra fron empty boundary cells
  -- then it is passed as Fin list of the single starting cell
  (ipos : Fin ((List.replicate n true).length + 2))
  -- possible remainder, defaults to none
  (reminder : Option Bool := none) :
    Turing.Cfg 2 Bool TMcheckInput_States (List.replicate n true) :=
  { Turing.Cfg.init
      (k := 2)
      (Symbol := Bool)
      (State := TMcheckInput_States)
      .intro
      (List.replicate n true) with
    -- input head positions
    inputPos := ipos
    -- work tape 0 at cell 0 set to the reminder
    workTapes := fun i z => if i = 0 ∧ z = 0 then reminder else none
  }


-- n of 4 and head on the first symbol
def cfgFirst := checkInputCfg 4 1
def cfgMiddle := checkInputCfg 4 2
def cfgLast := checkInputCfg 4 4
def cfgDivides := checkInputCfg 4 5
def cfgNotDivides := checkInputCfg 4 5 (some true)
def cfgLeft := checkInputCfg 4 0
def cfgEmptyInput := checkInputCfg 0 1


-- ↓ MADE BY AI ↓ --
/-! ## Proof of `TMcheckInput_correct` -/

/-! ### API shim (the only part that touches Cslib) -/

theorem checkInput_step_eq {input : List Bool}
    (c : Turing.Cfg 2 Bool TMcheckInput_States input) (q : TMcheckInput_States)
    (h : c.state = some q) :
    TMcheckInput.step c =
      (TMcheckInput_TransitionFunction q c.inputSymbol c.workTapeSymbols).apply c := by
  rw [Turing.MultiTapeTM.step_of_state h]
  simp only [TMcheckInput, Turing.MultiTapeTM.tr_ofTr]

/-! ### what the input head reads -/

theorem checkInput_sym (n : ℕ) (pos : Fin ((List.replicate n true).length + 2))
    (rem : Option Bool) :
    (checkInputCfg n pos rem).inputSymbol =
      if 1 ≤ pos.val ∧ pos.val ≤ n then some true else none := by
  have hlt : pos.val < n + 2 := by simpa using pos.isLt
  have hlen : (List.replicate n true).length = n := List.length_replicate
  split
  · rename_i h
    have h₁ : (checkInputCfg n pos rem).inputPos.val = 1 + (pos.val - 1) := by
      change pos.val = 1 + (pos.val - 1)
      omega
    rw [Turing.inputSymbolInner (pos.val - 1) h₁ (by omega)]
    exact congrArg some (List.getElem_replicate _)
  · rename_i h
    apply Turing.inputSymbol_eq_none_of_boundary
    change pos.val = 0 ∨ pos.val = (List.replicate n true).length + 1
    omega
-- ↑ MADE BY AI ↑ --


/-
Theorem to prove correctness.

The TM halts after TMcheckInput_TimeBound steps,
we want to make sure that it correctly does a step, which,
will end in does_divide and does_not_divide is the input string
has been traversed completely. Otherwise, it does a single
step of the input tape, without moving other tapes
-/
theorem TMcheckInput_correct
  (n : ℕ)
  (pos : Fin ((List.replicate n true).length + 2))
  (reminder : Option Bool) :
    -- do two steps
    let first := TMcheckInput.runFrom (checkInputCfg n pos reminder) 1
    let last := TMcheckInput.runFrom (checkInputCfg n pos reminder) TMcheckInput_TimeBound
    -- after one step, state
    first.state = some
      -- after the first step if the position was
      -- within the string, we should end up in
      -- not_none
      (if 1 ≤ pos.val ∧ pos.val ≤ n then
        .not_none
      -- else if we did the first step on a none
      -- cell, we end up in divide or not divide
      -- based on reminder
       else if reminder.isNone then
        .does_divide
       else
        .does_not_divide) ∧
    -- after one step, input head pos
    first.inputPos.val =
      -- since it uses Fin, it does not hold
      -- negative positions, if we are at 0,
      -- we read none but neg step doesnt show
      -- up because of Fin
      (if pos.val = 0 then
        0
      -- on any symbol move right
       else if pos.val ≤ n then
        pos.val + 1
       else
        -- if we passed the input string, that is we were
        -- at n + 1, it moves back to n
        n) ∧
    -- the second step moves to none, and
    -- leaves the input positio unchanged
    last.state = none ∧
    last.inputPos = first.inputPos ∧
    -- and output empty
    last.output = [] := by
  -- ↓ MADE BY AI ↓ --
  intro first last
  have hfirst : first = TMcheckInput.step (checkInputCfg n pos reminder) := rfl
  have hlast : last = TMcheckInput.step first := rfl
  have hlt : pos.val < n + 2 := by simpa using pos.isLt
  have e1 := checkInput_step_eq (checkInputCfg n pos reminder) .intro rfl
  -- state after the first step
  have h1 : first.state = some
      (if 1 ≤ pos.val ∧ pos.val ≤ n then .not_none
       else if reminder.isNone then .does_divide
       else .does_not_divide) := by
    rw [hfirst, e1]
    change TMchceckInput_StateTransitions .intro _ _ = _
    have hw : (checkInputCfg n pos reminder).workTapeSymbols 0 = reminder := by
      simp [Turing.Cfg.workTapeSymbols, checkInputCfg]
    rw [checkInput_sym]
    by_cases h : 1 ≤ pos.val ∧ pos.val ≤ n
    · simp only [ite_eq_left h, TMchceckInput_StateTransitions]
    · simp only [ite_eq_right h]
      cases reminder <;> simp [TMchceckInput_StateTransitions, hw]
  -- input head after the first step
  have h2 : first.inputPos.val =
      (if pos.val = 0 then 0 else if pos.val ≤ n then pos.val + 1 else n) := by
    rw [hfirst, e1]
    change (Turing.moveInputPos pos (TMcheckInput_InputtapeTransitions .intro
      (checkInputCfg n pos reminder).inputSymbol)).val = _
    have hm := Turing.val_moveInputPos_eq pos (TMcheckInput_InputtapeTransitions .intro
      (checkInputCfg n pos reminder).inputSymbol)
    have hlen : (List.replicate n true).length = n := List.length_replicate
    rw [checkInput_sym] at hm ⊢
    by_cases h : 1 ≤ pos.val ∧ pos.val ≤ n
    · simp only [ite_eq_left h, TMcheckInput_InputtapeTransitions, SignType.pos_eq_one,
        SignType.coe_one] at hm ⊢
      rw [ite_eq_right (by omega), ite_eq_left h.2]
      omega
    · simp only [ite_eq_right h, TMcheckInput_InputtapeTransitions, SignType.neg_eq_neg_one,
        SignType.coe_neg_one] at hm ⊢
      by_cases h0 : pos.val = 0
      · rw [ite_eq_left h0]
        omega
      · rw [ite_eq_right h0, ite_eq_right (by omega)]
        omega
  -- second step: halts without moving
  obtain ⟨s, hs, hne⟩ : ∃ s, first.state = some s ∧ s ≠ .intro :=
    ⟨_, h1, by split_ifs <;> simp⟩
  have e2 := checkInput_step_eq first s hs
  have h0 : ∀ (s : TMcheckInput_States) (i : Option Bool), s ≠ .intro →
      TMcheckInput_InputtapeTransitions s i = 0 := by
    intro s i h
    cases s
    · exact absurd rfl h
    all_goals rfl
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rw [hlast, e2]
    exact TMcheckInput_second_step s _ _ hne
  · rw [hlast, e2]
    simp [Turing.Action.apply, TMcheckInput_TransitionFunction, h0 s _ hne]
  · rw [hlast, e2, hfirst, e1]
    simp [Turing.Action.apply, TMcheckInput_TransitionFunction, checkInputCfg]
  -- ↑ MADE BY AI ↑ --

-- running from position 1 with length 4
example :
  -- sting is not done
  (TMcheckInput.runFrom cfgFirst 1).state = some .not_none ∧
  -- we'll end up at position 2
  (TMcheckInput.runFrom cfgFirst 1).inputPos.val = 2 ∧
  -- then move to none
  (TMcheckInput.runFrom cfgFirst TMcheckInput_TimeBound).state = none := by
    have h := TMcheckInput_correct 4 1 none
    exact ⟨h.1, h.2.1, h.2.2.1⟩

-- running from position 2 with length 4
example :
  (TMcheckInput.runFrom cfgMiddle 1).state = some .not_none ∧
  (TMcheckInput.runFrom cfgMiddle 1).inputPos.val = 3 ∧
  (TMcheckInput.runFrom cfgMiddle TMcheckInput_TimeBound).state = none := by
    have h := TMcheckInput_correct 4 2 none
    exact ⟨h.1, h.2.1, h.2.2.1⟩

-- running from position 4 with length 4
example :
  (TMcheckInput.runFrom cfgLast 1).state = some .not_none ∧
  (TMcheckInput.runFrom cfgLast 1).inputPos.val = 5 ∧
  (TMcheckInput.runFrom cfgLast TMcheckInput_TimeBound).state = none := by
    have h := TMcheckInput_correct 4 4 none
    exact ⟨h.1, h.2.1, h.2.2.1⟩

-- running from position 5 with length 4, no reminder
example :
  -- it checks reminder since intro sees empty none cell
  (TMcheckInput.runFrom cfgDivides 1).state = some .does_divide ∧
  (TMcheckInput.runFrom cfgDivides 1).inputPos.val = 4 ∧
  (TMcheckInput.runFrom cfgDivides TMcheckInput_TimeBound).state = none := by
    have h := TMcheckInput_correct 4 5 none
    exact ⟨h.1, h.2.1, h.2.2.1⟩

-- running from position 5 with length 4, reminder
example :
  (TMcheckInput.runFrom cfgNotDivides 1).state = some .does_not_divide ∧
  (TMcheckInput.runFrom cfgNotDivides 1).inputPos.val = 4 ∧
  (TMcheckInput.runFrom cfgNotDivides TMcheckInput_TimeBound).state = none := by
    have h := TMcheckInput_correct 4 5 (some true)
    exact ⟨h.1, h.2.1, h.2.2.1⟩

-- running from position 0 (none) with length 1, no reminder
example :
  -- side effect that sees none and thinks "input ended"
  (TMcheckInput.runFrom cfgLeft 1).state = some .does_divide ∧
  (TMcheckInput.runFrom cfgLeft 1).inputPos.val = 0 ∧
  (TMcheckInput.runFrom cfgLeft TMcheckInput_TimeBound).state = none := by
    have h := TMcheckInput_correct 4 0 none
    exact ⟨h.1, h.2.1, h.2.2.1⟩

-- running from position 1 with length 0, no reminder
example :
  -- input is empty sees none and correctly catches "input ended"
  (TMcheckInput.runFrom cfgEmptyInput 1).state = some .does_divide ∧
  (TMcheckInput.runFrom cfgEmptyInput 1).inputPos.val = 0 ∧
  (TMcheckInput.runFrom cfgEmptyInput TMcheckInput_TimeBound).state = none := by
    have h := TMcheckInput_correct 0 1 none
    exact ⟨h.1, h.2.1, h.2.2.1⟩
