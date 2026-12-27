import Cslib
import FAA2026.TM.Components.Succ
import FAA2026.TM.Components.CheckInput
import FAA2026.TM.Components.ClearWorktape0
import FAA2026.TM.Components.CompareQ
import FAA2026.Encoding.Binary

/-!
TMdivisibilityQN composition
-/

/-
Disjoint sets of components TMs to produce States
-/
abbrev TMsuccThenComp_States := TMsucc_States ⊕ TMcompareQ_States

abbrev TMsuccToClear_States := TMsuccThenComp_States ⊕ TMclearWorktape0_States

abbrev TMdivisibilityQN_States := TMsuccToClear_States ⊕ TMcheckInput_States


/-
Concatentaion of succ and clear
-/
noncomputable def TMsuccThenComp : Turing.MultiTapeTM 2 Bool TMsuccThenComp_States :=
  (TMsucc 0).seq TMcompareQ

/-
Concatentaion of succ and clear
-/
noncomputable def TMsuccToClear : Turing.MultiTapeTM 2 Bool TMsuccToClear_States :=
  TMsuccThenComp.combine TMclearWorktape0
    (fun k =>
      match k with
      | some (.inr .not_eq) => none
      | some (.inr .is_eq)  => some (.inr TMclearWorktape0_States.intro)
      | x                   => x.map .inl
    )
    (fun k =>
      match k with
      | some .halt  => none
      | x           => x.map .inr
    )
  (.inl TMsuccThenComp.q₀)


/-
TMdivisibilityQN definition
-/
noncomputable def TMdivisibilityQN : Turing.MultiTapeTM 2 Bool TMdivisibilityQN_States :=
  TMsuccToClear.combine TMcheckInput
  (fun k =>
    match k with
    | none  => some (.inr TMcheckInput.q₀)
    | x     => x.map .inl
  )
  (fun k =>
    match k with
    | some (.not_none)  => some (.inl TMsuccToClear.q₀)
    | x                 => x.map .inr
  )
  (.inr TMcheckInput.q₀)


/-
TMdivisibilityQN with defined initial state, where q is on tape?
-/
noncomputable def TMdivisibilityQN_InitCfg (input : List Bool) (q : ℕ) :
    Turing.Cfg 2 Bool TMdivisibilityQN_States input :=
  {
    TMdivisibilityQN.initCfg input with
      workTapes   := fun i => if i = 1 then natToTape q else fun _ => none
      workTapePos := fun _ => 1
  }


/-!
## Time complexity of TMdivisibilityQN

Let n be the length of the unary input and k the
length of the binary representation of the divisor q.

For each input symbol, the machine increments the
remainder, compares it with q and clears it if equal.

Each iteration takes O(k) transitions.
Since there are n iterations, the total time
complexity is O(n * log q).
-/

-- upper bound on the number of transitions
-- performed by the divisibility machine
def divisibilityTimeBound (n q : ℕ) : ℕ :=
  let k := (toBits q).length
  n * (TMcheckInput_TimeBound +
       TMsucc_TimeBound k +
       TMcompareQ_TimeBound k +
       (2 * k + 3) + -- ClearWorktape0
       7) +
  TMcheckInput_TimeBound


-- configuration after processing i input symbols
-- work tape 0 stores the remainder i % q,
-- while work tape 1 still stores q
noncomputable def divisibilityLoopCfg
    (input : List Bool) (q i : ℕ) :
    Turing.Cfg 2 Bool TMdivisibilityQN_States input :=
  {
    TMdivisibilityQN_InitCfg input q with
      inputPos :=
        ⟨min
          ((TMdivisibilityQN.initCfg input).inputPos.val + i)
          (input.length + 1),
          by omega⟩
      workTapes := fun j =>
        if j = 1 then natToTape q
        else natToTape (i % q)
  }

-- processing one input symbol takes at most
-- 6 * k + 20 transitions, where k is the
-- binary len of q
theorem divisibility_iteration_time
    (input : List Bool) (q i : ℕ)
    (hq : 0 < q)
    (hi : i < input.length) :
    ∃ t : ℕ,
      t ≤ 6 * (toBits q).length + 20 ∧
      Relation.RelatesInSteps
        (fun c c' =>
          (c, c') ∈ TMdivisibilityQN.stepRel input)
        (divisibilityLoopCfg input q i)
        (divisibilityLoopCfg input q (i + 1))
        t := by
  -- start after processing i input symbols
  let start := divisibilityLoopCfg input q i
  -- after CheckInput, control passes to Succ and the input head advances
  let afterCheck : Turing.Cfg 2 Bool TMdivisibilityQN_States input := { start with
    state := some (.inl TMsuccToClear.q₀)
    inputPos := (divisibilityLoopCfg input q (i + 1)).inputPos }
  -- the head is on input[i], CSLib puts the first symbol at position 1
  have readSymbol : start.inputSymbol = some input[i] := by
    apply Turing.inputSymbolInner i _ hi
    -- since i is in range, the position is not clamped to the end
    change min (1 + i) (input.length + 1) = 1 + i
    omega
  -- check that one actual machine step gives the config above
  have checkStep : TMdivisibilityQN.step start = afterCheck := by
    -- use the transition for the current CheckInput state
    rw [Turing.MultiTapeTM.step_of_state (q := .inr .intro) rfl]
    -- expand the combined transition and substitute the symbol we read
    simp only [TMdivisibilityQN, Turing.MultiTapeTM.combine, Turing.MultiTapeTM.tr_ofTr,
      Sum.elim_inr, Turing.MultiTapeTM.adaptedTr, TMcheckInput, readSymbol]
    -- compare the state, input position, work tapes, work heads, and output
    apply Turing.Cfg.ext
    · rfl
    · change Turing.moveInputPos start.inputPos SignType.pos = afterCheck.inputPos
      -- compare the numeric values of the bounded input positions
      apply Fin.ext
      -- CSLib clamps head moves to the tape boundaries
      have hmove := Turing.val_moveInputPos_eq start.inputPos SignType.pos
      -- compute the position before the move
      have hstart : start.inputPos.val = 1 + i := by
        change min (1 + i) (input.length + 1) = 1 + i
        omega
      -- compute the expected position after the move
      have hnext : afterCheck.inputPos.val = 1 + (i + 1) := by
        change min (1 + (i + 1)) (input.length + 1) = 1 + (i + 1)
        omega
      rw [hstart] at hmove
      rw [hnext]
      simp only [SignType.pos_eq_one, SignType.coe_one, Nat.cast_add, Nat.cast_one] at hmove
      -- tbe new position is in range, so neither boundary clamps it
      rw [max_eq_right (by omega), min_eq_right (by omega)] at hmove
      exact_mod_cast hmove
    · rfl
    -- each work head moves by zero
    · funext j
      change start.workTapePos j + (SignType.zero : ℤ) = start.workTapePos j
      simp
    · rfl
  -- turn the step function equality into a one-step relation
  have hcheck : (start, afterCheck) ∈ TMdivisibilityQN.stepRel input :=
    TMdivisibilityQN.step_iff.mpr checkStep
  -- leave one step for CheckInput and budget the rest for the other components
  have rest : ∃ t ≤ 6 * (toBits q).length + 19,
      Relation.RelatesInSteps
        (fun a b => (a, b) ∈ TMdivisibilityQN.stepRel input)
        afterCheck (divisibilityLoopCfg input q (i + 1)) t := by
    -- express the next remainder as an increment followed by a possible reset
    have updatedRemainder :
        (i + 1) % q = if i % q + 1 = q then 0 else i % q + 1 := by
      -- take the old remainder first, then add one
      rw [← Nat.mod_add_mod i q 1]
      have hlt := Nat.mod_lt i hq
      -- check whether the increment reaches q
      split
      · rename_i heq
        rw [heq, Nat.mod_self]
      · rename_i hne
        exact Nat.mod_eq_of_lt (by omega)
    -- put this remainder into the target tape config
    unfold divisibilityLoopCfg
    rw [updatedRemainder]
    -- the remaining machine steps implement this increment and conditional clear
    sorry
  -- put the CheckInput step before the rest of the run
  obtain ⟨t, ht, hrest⟩ := rest
  exact ⟨t + 1, by omega, hrest.head _ _ _ _ hcheck⟩

-- the divisibility machine terminates within
-- O(n * log q) transitions
theorem divisibilityQN_time
    (input : List Bool) (q : ℕ)
    (hq : 0 < q) :
    ∃ (t : ℕ)
      (c : Turing.Cfg 2 Bool
        TMdivisibilityQN_States input),
      t ≤ divisibilityTimeBound input.length q ∧
      Relation.RelatesInSteps
        (fun a b =>
          (a, b) ∈ TMdivisibilityQN.stepRel input)
        (TMdivisibilityQN_InitCfg input q)
        c t ∧
      c.state = none := by
  -- use R as one machine step
  let R := fun a b => (a, b) ∈ TMdivisibilityQN.stepRel input
  -- this is the step bound for one input symbol
  let cost := 6 * (toBits q).length + 20
  -- prove a bound for reaching the conig after any prefix
  have prefixRun (i : ℕ) (hi : i ≤ input.length) :
      ∃ t ≤ i * cost, Relation.RelatesInSteps R
        (TMdivisibilityQN_InitCfg input q) (divisibilityLoopCfg input q i) t := by
    -- induct on the number of symbols processed
    induction i with
    | zero =>
      -- processing zero symbols takes zero steps
      refine ⟨0, by simp, ?_⟩
      have hzero : divisibilityLoopCfg input q 0 = TMdivisibilityQN_InitCfg input q := by
        -- the binary encoding of zero leaves the remainder tape blank
        have emptyTape : natToTape 0 = fun _ => none := by
          funext pos
          simp [natToTape, toBits]
        simp [divisibilityLoopCfg, TMdivisibilityQN_InitCfg, Turing.MultiTapeNTM.initCfg,
          Turing.Cfg.init, emptyTape]
      -- the zero-step run stays at the starting config
      rw [hzero]
      exact .refl _
    | succ i ih =>
      -- get the run for the first i symbols
      obtain ⟨t, ht, run⟩ := ih (by omega)
      -- get the run for one more symbol
      obtain ⟨u, hu, next⟩ := divisibility_iteration_time input q i hq (by omega)
      -- join the runs and add their step counts
      refine ⟨t + u, ?_, run.trans next⟩
      -- the new budget is the old budget plus one round
      rw [Nat.succ_mul]
      exact Nat.add_le_add ht hu
  -- take the prefix to be the full input
  obtain ⟨t, ht, run⟩ := prefixRun input.length le_rfl
  let last := divisibilityLoopCfg input q input.length
  -- after the last symbol, the input head reads the right blank
  have hblank : last.inputSymbol = none := by
    apply Turing.inputSymbol_eq_none_of_boundary
    right
    simp [last, divisibilityLoopCfg, Turing.MultiTapeNTM.initCfg, Turing.Cfg.init, Nat.add_comm]
  have hcheck : last.state = some (.inr .intro) := rfl
  -- the first final step records whether there is a remainder
  let verdict := TMdivisibilityQN.step last
  -- the second final step halts
  let halted := TMdivisibilityQN.step verdict
  have hstate : verdict.state = some (.inr
      (if last.workTapeSymbols 0 = none then .does_divide else .does_not_divide)) := by
    dsimp only [verdict]
    rw [Turing.MultiTapeTM.step_of_state hcheck]
    -- expand the combined transition and substitute the symbol we read
    simp only [TMdivisibilityQN, Turing.MultiTapeTM.combine, Turing.MultiTapeTM.tr_ofTr,
      Sum.elim_inr, Turing.MultiTapeTM.adaptedTr, TMcheckInput,
      TMcheckInput_TransitionFunction, Turing.Action.apply, hblank]
    -- write out the state that the combined transition returns
    change (match TMchceckInput_StateTransitions .intro none last.workTapeSymbols with
      | some .not_none => some (Sum.inl TMsuccToClear.q₀)
      | x => x.map Sum.inr) = some (Sum.inr
        (if last.workTapeSymbols 0 = none then .does_divide else .does_not_divide))
    -- a blank remainder tape means the divisor divides the input len
    cases h : last.workTapeSymbols 0 <;> simp [TMchceckInput_StateTransitions, h]
  -- both verdict states lead to the halted state
  have hhalt : halted.state = none := by
    dsimp only [halted]
    rw [Turing.MultiTapeTM.step_of_state hstate]
    split <;> simp [TMdivisibilityQN, Turing.MultiTapeTM.combine,
      Turing.MultiTapeTM.tr_ofTr, Turing.MultiTapeTM.adaptedTr, TMcheckInput,
      TMcheckInput_TransitionFunction, TMchceckInput_StateTransitions, Turing.Action.apply]
  -- record the last two transitions as steps in R
  have step₁ : R last verdict := by
    change TMdivisibilityQN.Step last verdict
    exact TMdivisibilityQN.step_iff.mpr rfl
  have step₂ : R verdict halted := by
    change TMdivisibilityQN.Step verdict halted
    exact TMdivisibilityQN.step_iff.mpr rfl
  -- append both steps to the full-input run
  refine ⟨t + 2, halted, ?_, (run.tail _ _ _ _ step₁).tail _ _ _ _ step₂, hhalt⟩
  dsimp only [divisibilityTimeBound]
  -- check that the sum of the component bounds agrees with cost
  have hcost : TMcheckInput_TimeBound + TMsucc_TimeBound (toBits q).length +
      TMcompareQ_TimeBound (toBits q).length + (2 * (toBits q).length + 3) + 7 = cost := by
    simp only [TMcheckInput_TimeBound, TMsucc_TimeBound, TMcompareQ_TimeBound, cost]
    omega
  -- use the full-input bound and add the two final steps
  rw [hcost]
  exact Nat.add_le_add_right ht 2
