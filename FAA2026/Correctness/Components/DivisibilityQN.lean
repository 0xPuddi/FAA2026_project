import Cslib
import FAA2026.TM.Components.DivisibilityQN
import FAA2026.Correctness.Components.HelpersDivisibilityQN

/-!
Correctness examples for TMdivisibilityQN

We model acceptance based on the halting state,
  which within the CheckInput TM they are does_divide
  and does_not_divide
-/


/-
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
  -- ↓ MADE BY AI ↓ --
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
    /- Phase 1: successor -/
    let c1 : Turing.Cfg 2 Bool TMsucc_States input :=
      { state := some .intro
        inputPos := afterCheck.inputPos
        workTapes := afterCheck.workTapes
        workTapePos := afterCheck.workTapePos
        output := afterCheck.output }
    obtain ⟨t1, ht1, s1, w1, p1⟩ := succ_at c1 1 (toBits (i % q)) rfl rfl
      (by change natToTape (i % q) = _; exact natToTape_eq _)
    obtain ⟨ip1, o1, wt1, wp1⟩ := frame (TMsucc 0) 1
      (by
        intro s inp w
        simp only [TMsucc, Turing.MultiTapeTM.tr_ofTr]
        refine ⟨rfl, rfl, ?_⟩
        cases s <;> rcases h : w 0 with _ | _ | _ <;>
          simp [TMsucc_TransitionFunction, TMsucc_WorktapeTransitions, h])
      c1 t1
    obtain ⟨u1, hu1, run1⟩ := lift_run (input := input)
      (tm := TMsucc 0) (tm' := TMdivisibilityQN) φSucc (fun _ => True)
      (by
        intro c s hc _
        refine step_of_tr φSucc c s (.inl (.inl (.inl s))) hc rfl (fun i w => ?_)
        simp only [TMdivisibilityQN, TMsuccToClear, TMsuccThenComp, Turing.MultiTapeTM.seq,
          Turing.MultiTapeTM.combine, Turing.MultiTapeTM.tr_ofTr, Sum.elim_inl,
          adaptedTr_mapState]
        rcases h : ((TMsucc 0).tr s i w).state with _ | s'
        · rfl
        · cases s' <;> rfl)
      (fun _ _ _ h => absurd trivial h)
      c1 t1 (.inl (fun _ h => absurd trivial h))
    generalize hf1 : (TMsucc 0).runFrom c1 t1 = f1 at s1 w1 p1 ip1 o1 wt1 wp1 run1
    /- Phase 2: compare -/
    let c2 : Turing.Cfg 2 Bool TMcompareQ_States input :=
      { state := some .intro
        inputPos := f1.inputPos
        workTapes := f1.workTapes
        workTapePos := f1.workTapePos
        output := f1.output }
    have start1 : c1.mapState φSucc = afterCheck := rfl
    have join1 : f1.mapState φSucc = c2.mapState φCmp := by
      refine Turing.Cfg.ext ?_ rfl rfl rfl rfl
      change φSucc f1.state = φCmp (some .intro)
      rw [s1]
      rfl
    rw [start1, join1] at run1
    let d2 := cmpCfg (toBits q) (toBits (i % q + 1)) (some .intro) 0
    have m2 : Moved 1 c2 d2 := by
      refine ⟨rfl, Fin.forall_fin_two.mpr ⟨fun z => ?_, fun z => ?_⟩,
        Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
      · change f1.workTapes 0 (z + 1) = bitTape (toBits (i % q + 1)) z
        rw [w1, ← toBits_succ, emulate_shift]
        rfl
      · change f1.workTapes 1 (z + 1) = bitTape (toBits q) z
        rw [wt1]
        change natToTape q (z + 1) = _
        rw [natToTape_eq, emulate_shift]
        rfl
      · exact p1.trans (by simp [d2, cmpCfg])
      · exact wp1.trans (by change (1 : ℤ) = 0 + 1; omega)
    obtain ⟨m2', ip2, o2⟩ := moved_runFrom TMcompareQ
      (fun _ _ _ _ => by
        simp only [TMcompareQ, Turing.MultiTapeTM.tr_ofTr]
        rfl)
      (fun _ _ _ => by
        refine ⟨?_, ?_⟩ <;>
          simp [TMcompareQ, Turing.MultiTapeTM.tr_ofTr, TMcompareQ_TransitionFunction])
      1 c2 d2 m2 (2 + 2 * matchLen (toBits q) (toBits (i % q + 1)))
    rw [compare_exact] at m2'
    obtain ⟨u2, hu2, run2⟩ := lift_run (input := input)
      (tm := TMcompareQ) (tm' := TMdivisibilityQN) φCmp
      (fun s => s ≠ .is_eq ∧ s ≠ .not_eq)
      (by
        intro c s hc hl
        refine step_of_tr φCmp c s (.inl (.inl (.inr s))) hc
          (by cases s <;> first | rfl | exact absurd rfl hl.1 | exact absurd rfl hl.2)
          (fun i w => ?_)
        simp only [TMdivisibilityQN, TMsuccToClear, TMsuccThenComp, Turing.MultiTapeTM.seq,
          Turing.MultiTapeTM.combine, Turing.MultiTapeTM.tr_ofTr, Sum.elim_inl, Sum.elim_inr,
          adaptedTr_mapState]
        rcases h : (TMcompareQ.tr s i w).state with _ | s'
        · rfl
        · cases s' <;> rfl)
      (by
        intro c s hc hl
        have hv : s = .is_eq ∨ s = .not_eq := by
          cases s <;> simp_all
        have hw : ∀ w, TMcompareQ_WorktapeTransitions s w = fun _ => (none, 0) := by
          intro w
          rcases hv with rfl | rfl <;> rcases h0 : w 0 with _ | _ | _ <;>
            rcases h1 : w 1 with _ | _ | _ <;>
            simp [TMcompareQ_WorktapeTransitions]
        have hst : ∀ w, TMcompareQ_StateTransitions s w = none := by
          intro w
          rcases hv with rfl | rfl <;> rcases h0 : w 0 with _ | _ | _ <;>
            rcases h1 : w 1 with _ | _ | _ <;>
            simp [TMcompareQ_StateTransitions]
        rw [Turing.MultiTapeTM.step_of_state hc]
        refine Turing.Cfg.ext ?_ ?_ ?_ ?_ ?_ <;>
          simp [TMcompareQ, Turing.MultiTapeTM.tr_ofTr, Turing.Action.apply,
            TMcompareQ_TransitionFunction, Turing.moveInputPos_zero, hw, hst])
      c2 (2 + 2 * matchLen (toBits q) (toBits (i % q + 1)))
      (.inr (by rw [m2'.state]; simp [cmpCfg]))
    generalize hf2 : TMcompareQ.runFrom c2
      (2 + 2 * matchLen (toBits q) (toBits (i % q + 1))) = f2 at m2' ip2 o2 run2
    have s2 : f2.state =
        some (if toBits q = toBits (i % q + 1) then .is_eq else .not_eq) := m2'.state
    have tape2 : f2.workTapes = c2.workTapes := by
      funext j p
      have a := m2'.tapes j (p - 1)
      have b := m2.tapes j (p - 1)
      rw [sub_add_cancel] at a b
      exact a.trans b.symm
    have pos2 : ∀ j, f2.workTapePos j = 1 :=
      fun j => (m2'.pos j).trans (by simp [cmpCfg])
    -- time bounds of the first two phases
    have len1 : (toBits (i % q)).length ≤ (toBits q).length :=
      toBits_length_mono (Nat.le_of_lt (Nat.mod_lt i hq))
    have len2 := matchLen_le_min (toBits q) (toBits (i % q + 1))
    by_cases heq : i % q + 1 = q
    · /- Phase 3: clear the remainder -/
      let c3 : Turing.Cfg 2 Bool TMclearWorktape0_States input :=
        { state := some .intro
          inputPos := f2.inputPos
          workTapes := f2.workTapes
          workTapePos := f2.workTapePos
          output := f2.output }
      have join2 : f2.mapState φCmp = c3.mapState φClear := by
        refine Turing.Cfg.ext ?_ rfl rfl rfl rfl
        change φCmp f2.state = φClear (some .intro)
        rw [s2, ite_eq_left (by rw [heq])]
        rfl
      let d3 := clearWorktape0Cfg (toBits q) (toBits q)
      have m3 : Moved 1 c3 d3 := by
        refine ⟨rfl, Fin.forall_fin_two.mpr ⟨fun z => ?_, fun z => ?_⟩, fun j => ?_⟩
        · change f2.workTapes 0 (z + 1) = bitTape (toBits q) z
          rw [tape2]
          change f1.workTapes 0 (z + 1) = _
          rw [w1, ← toBits_succ, heq, emulate_shift]
          rfl
        · change f2.workTapes 1 (z + 1) = bitTape (toBits q) z
          rw [tape2]
          change f1.workTapes 1 (z + 1) = _
          rw [wt1]
          change natToTape q (z + 1) = _
          rw [natToTape_eq, emulate_shift]
          rfl
        · exact (pos2 j).trans (by change (1 : ℤ) = 0 + 1; omega)
      obtain ⟨_, hnone, htape0, hpos0, htape1, hpos1, _, _⟩ :=
        TMclearWorktape0_Correct (toBits q) (toBits q)
      obtain ⟨m3', ip3, o3⟩ := moved_runFrom TMclearWorktape0
        (fun _ _ _ _ => by
          simp only [TMclearWorktape0, Turing.MultiTapeTM.tr_ofTr]
          rfl)
        (fun _ _ _ => by
          refine ⟨?_, ?_⟩ <;>
            simp [TMclearWorktape0, Turing.MultiTapeTM.tr_ofTr,
              TMclearWorktape0_TransitionFunction])
        1 c3 d3 m3 (TMclearWorktape0_TimeBound (toBits q).length)
      obtain ⟨u3, hu3, run3⟩ := lift_run (input := input)
        (tm := TMclearWorktape0) (tm' := TMdivisibilityQN) φClear
        (fun s => s ≠ .halt)
        (by
          intro c s hc hl
          refine step_of_tr φClear c s (.inl (.inr s)) hc
            (by cases s <;> first | rfl | exact absurd rfl hl)
            (fun i w => ?_)
          simp only [TMdivisibilityQN, TMsuccToClear, Turing.MultiTapeTM.combine,
            Turing.MultiTapeTM.tr_ofTr, Sum.elim_inl, Sum.elim_inr, adaptedTr_mapState]
          rcases h : (TMclearWorktape0.tr s i w).state with _ | s'
          · rfl
          · cases s' <;> rfl)
        (by
          intro c s hc hl
          have hv : s = .halt := not_not.mp hl
          subst hv
          have hw : ∀ w, TMclearWorktape0_WorktapeTransitions .halt w =
              fun _ => (none, 0) := by
            intro w
            rcases h : w 0 with _ | _ | _ <;>
              simp [TMclearWorktape0_WorktapeTransitions]
          have hst : ∀ w, TMclearWorktape0_StateTransitions .halt w = none :=
            fun w => TMclearWorktape0_halt w
          rw [Turing.MultiTapeTM.step_of_state hc]
          refine Turing.Cfg.ext ?_ ?_ ?_ ?_ ?_ <;>
            simp [TMclearWorktape0, Turing.MultiTapeTM.tr_ofTr, Turing.Action.apply,
              TMclearWorktape0_TransitionFunction, Turing.moveInputPos_zero, hw, hst])
        c3 (TMclearWorktape0_TimeBound (toBits q).length)
        (.inl (fun s hl => by
          have hv : s = .halt := not_not.mp hl
          subst hv
          rfl))
      generalize hf3 : TMclearWorktape0.runFrom c3
        (TMclearWorktape0_TimeBound (toBits q).length) = f3 at m3' ip3 o3 run3
      have final : f3.mapState φClear = divisibilityLoopCfg input q (i + 1) := by
        refine Turing.Cfg.ext ?_ ?_ ?_ ?_ ?_
        · change φClear f3.state = some (.inr .intro)
          rw [m3'.state, hnone]
          rfl
        · exact ip3.trans (ip2.trans ip1)
        · funext j p
          have a := m3'.tapes j (p - 1)
          rw [sub_add_cancel] at a
          refine a.trans ?_
          revert j a
          refine Fin.forall_fin_two.mpr ⟨fun _ => ?_, fun _ => ?_⟩
          · rw [htape0]
            change none = natToTape ((i + 1) % q) p
            rw [updatedRemainder, ite_eq_left heq, natToTape_eq, toBits_zero]
            simp [emulateTape]
          · rw [htape1]
            change emulateTape (toBits q) 0 (p - 1) = natToTape q p
            rw [natToTape_eq, emulate_pred]
        · funext j
          refine (m3'.pos j).trans ?_
          revert j
          refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
          · rw [hpos0]
            change (0 : ℤ) + 1 = 1
            omega
          · rw [hpos1]
            change (0 : ℤ) + 1 = 1
            omega
        · exact o3.trans (o2.trans o1)
      rw [join2] at run2
      rw [final] at run3
      refine ⟨u1 + u2 + u3, ?_, (run1.trans run2).trans run3⟩
      unfold TMclearWorktape0_TimeBound at hu3
      omega
    · /- not equal: compare already hands over to CheckInput -/
      have final : f2.mapState φCmp = divisibilityLoopCfg input q (i + 1) := by
        refine Turing.Cfg.ext ?_ ?_ ?_ ?_ ?_
        · change φCmp f2.state = some (.inr .intro)
          rw [s2, ite_eq_right (fun h => heq (toBits_inj h).symm)]
          rfl
        · exact ip2.trans ip1
        · change f2.workTapes = (divisibilityLoopCfg input q (i + 1)).workTapes
          rw [tape2]
          funext j
          revert j
          refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
          · change f1.workTapes 0 = natToTape ((i + 1) % q)
            rw [w1, ← toBits_succ, updatedRemainder, ite_eq_right heq, natToTape_eq]
          · exact wt1
        · funext j
          exact pos2 j
        · exact o2.trans o1
      rw [final] at run2
      refine ⟨u1 + u2, ?_, run1.trans run2⟩
      omega
  -- put the CheckInput step before the rest of the run
  obtain ⟨t, ht, hrest⟩ := rest
  exact ⟨t + 1, by omega, hrest.head _ _ _ _ hcheck⟩
  -- ↑ MADE BY AI ↑ --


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
  -- ↓ MADE BY AI ↓ --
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
    unfold verdict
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
    unfold halted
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
  simp only [divisibilityTimeBound]
  -- check that the sum of the component bounds agrees with cost
  have hcost : TMcheckInput_TimeBound + TMsucc_TimeBound (toBits q).length +
      TMcompareQ_TimeBound (toBits q).length + (2 * (toBits q).length + 3) + 7 = cost := by
    simp only [TMcheckInput_TimeBound, TMsucc_TimeBound, TMcompareQ_TimeBound, cost]
    omega
  -- use the full-input bound and add the two final steps
  rw [hcost]
  exact Nat.add_le_add_right ht 2
  -- ↑ MADE BY AI ↑ --


noncomputable
def divisibilityQNCfg
  -- size of input n
  (n : ℕ)
  -- current q value
  (q : ℕ) :
    Turing.Cfg 2 Bool TMdivisibilityQN_States (List.replicate n true) :=
  { Turing.Cfg.init
      (k := 2)
      (Symbol := Bool)
      (State := TMdivisibilityQN_States)
      TMdivisibilityQN.q₀
      -- list of (Boolean but treated as unary) true symbols
      (List.replicate n true) with
    workTapes := fun i =>
      if i = 1 then
        fun pos => if 0 < pos then none else q.bits[(-pos).toNat]?
      else
        fun _ => none
    workTapePos := fun _ => 0
  }

noncomputable
def divisibleQNCfg := divisibilityQNCfg 9 3
noncomputable
def divisiblePow2QNCfg := divisibilityQNCfg 18 2
noncomputable
def nonDivisibleQNCfg := divisibilityQNCfg 18 7


-- ↓ MADE BY AI ↓ --
-- helper theorems to prove DvisibilityQN correctness
def shiftCfg {S : Type*} {input : List Bool} (h : ℤ) (c : Turing.Cfg 2 Bool S input) :
    Turing.Cfg 2 Bool S input :=
  { c with
    workTapes := fun i z => c.workTapes i (z - h)
    workTapePos := fun i => c.workTapePos i + h }

theorem step_shift {S : Type*} {input : List Bool} (tm : Turing.MultiTapeTM 2 Bool S)
    (h : ℤ) (c : Turing.Cfg 2 Bool S input) :
    tm.step (shiftCfg h c) = shiftCfg h (tm.step c) := by
  rcases hc : c.state with _ | s
  · have hc' : (shiftCfg h c).state = none := hc
    rw [Turing.MultiTapeTM.step_of_halt hc', Turing.MultiTapeTM.step_of_halt hc]
  have hc' : (shiftCfg h c).state = some s := hc
  have hi : (shiftCfg h c).inputSymbol = c.inputSymbol := rfl
  have hw : (shiftCfg h c).workTapeSymbols = c.workTapeSymbols := by
    funext i
    change c.workTapes i (c.workTapePos i + h - h) = c.workTapes i (c.workTapePos i)
    rw [add_sub_cancel_right]
  rw [Turing.MultiTapeTM.step_of_state hc', Turing.MultiTapeTM.step_of_state hc, hi, hw]
  generalize tm.tr s c.inputSymbol c.workTapeSymbols = a
  refine Turing.Cfg.ext rfl rfl ?_ ?_ rfl
  · funext i z
    simp only [Turing.Action.apply, shiftCfg]
    cases (a.workTapes i).1 with
    | none => rfl
    | some x => simp [Function.update_apply, sub_eq_iff_eq_add]
  · funext i
    simp only [Turing.Action.apply, shiftCfg]
    omega

theorem runFrom_shift {S : Type*} {input : List Bool} (tm : Turing.MultiTapeTM 2 Bool S)
    (h : ℤ) (c : Turing.Cfg 2 Bool S input) (t : ℕ) :
    tm.runFrom (shiftCfg h c) t = shiftCfg h (tm.runFrom c t) := by
  unfold Turing.MultiTapeTM.runFrom
  induction t with
  | zero => rfl
  | succ t ih => simp only [Function.iterate_succ_apply', ih, step_shift]

theorem runFrom_of_relates {S : Type*} {input : List Bool}
    {tm : Turing.MultiTapeTM 2 Bool S} {a b : Turing.Cfg 2 Bool S input} {t : ℕ}
    (h : Relation.RelatesInSteps (fun x y => (x, y) ∈ tm.stepRel input) a b t) :
    tm.runFrom a t = b := by
  unfold Turing.MultiTapeTM.runFrom
  induction h with
  | refl => rfl
  | tail _ _ _  _ hstep ih =>
    rw [Function.iterate_succ_apply', ih]
    exact tm.step_iff.mp hstep

theorem toBits_eq_bits (q : ℕ) : toBits q = q.bits := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    cases q with
    | zero => simp [toBits]
    | succ m =>
      have hb : Nat.bit ((m + 1) % 2 == 1) ((m + 1) / 2) = m + 1 := by
        rcases Nat.mod_two_eq_zero_or_one (m + 1) with h | h <;>
          rw [Nat.bit_val, h] <;> simp <;> omega
      rw [toBits_cons, ih _ (by omega)]
      conv_rhs => rw [← hb]
      rw [Nat.bits_append_bit]
      intro h0
      have h1 : (m + 1) % 2 = 1 := by omega
      simp [h1]

/- Part B: in Correctness/DivisibilityQN.lean, after
   `divisibility_iteration_time` and `divisibilityQNCfg` -/

theorem shift_divisibilityQNCfg (n q : ℕ) :
    shiftCfg 1 (divisibilityQNCfg n q) =
      TMdivisibilityQN_InitCfg (List.replicate n true) q := by
  refine Turing.Cfg.ext rfl rfl ?_ ?_ rfl
  · funext i z
    change (divisibilityQNCfg n q).workTapes i (z - 1) =
      (if i = 1 then natToTape q else fun _ => none) z
    by_cases hi : i = 1
    · subst hi
      change (if 0 < z - 1 then none else q.bits[(-(z - 1)).toNat]?) = natToTape q z
      unfold natToTape
      rw [toBits_eq_bits, show -(z - 1) = 1 - z by omega]
      split_ifs <;> first | rfl | (exfalso; omega)
    · simp [divisibilityQNCfg, hi]
  · funext i
    rfl
-- ↑ MADE BY AI ↑ --


/-
TMdivisibilityQN consumes any input string completely, to compute
whether q lying on working tape 0 divides n, which is the length of the
input
-/
theorem TMdivisibilityQN_Correct
  (n q : ℕ)
  -- q greater than 0, as starts at 2
  (hq : 0 < q) :
    ∃ t : ℕ,
      -- any time before the TM ends
      t + 1 ≤ divisibilityTimeBound n q ∧
      -- where the TM is in either divide or not divide
      (TMdivisibilityQN.runFrom (divisibilityQNCfg n q) t).state =
        some (.inr (if n % q = 0 then .does_divide else .does_not_divide)) ∧
      -- and halts completely after that step
      (TMdivisibilityQN.runFrom (divisibilityQNCfg n q) (t + 1)).state = none := by
  -- ↓ MADE BY AI ↓ --
  let input := List.replicate n true
  have hlen : input.length = n := List.length_replicate
  let R := fun a b => (a, b) ∈ TMdivisibilityQN.stepRel input
  let cost := 6 * (toBits q).length + 20
  -- run over any prefix of the input
  have prefixRun (i : ℕ) (hi : i ≤ input.length) :
      ∃ t ≤ i * cost, Relation.RelatesInSteps R
        (TMdivisibilityQN_InitCfg input q) (divisibilityLoopCfg input q i) t := by
    induction i with
    | zero =>
      refine ⟨0, by simp, ?_⟩
      have hzero : divisibilityLoopCfg input q 0 = TMdivisibilityQN_InitCfg input q := by
        have emptyTape : natToTape 0 = fun _ => none := by
          funext pos
          simp [natToTape, toBits]
        simp [divisibilityLoopCfg, TMdivisibilityQN_InitCfg, Turing.MultiTapeNTM.initCfg,
          Turing.Cfg.init, emptyTape]
      rw [hzero]
      exact .refl _
    | succ i ih =>
      obtain ⟨t, ht, run⟩ := ih (by omega)
      obtain ⟨u, hu, next⟩ := divisibility_iteration_time input q i hq (by omega)
      refine ⟨t + u, ?_, run.trans next⟩
      rw [Nat.succ_mul]
      exact Nat.add_le_add ht hu
  obtain ⟨t, ht, run⟩ := prefixRun input.length le_rfl
  let last := divisibilityLoopCfg input q input.length
  have hblank : last.inputSymbol = none := by
    apply Turing.inputSymbol_eq_none_of_boundary
    right
    simp [last, divisibilityLoopCfg, Turing.MultiTapeNTM.initCfg, Turing.Cfg.init,
      Nat.add_comm]
  have hcheck : last.state = some (.inr .intro) := rfl
  -- what CheckInput reads on the remainder tape
  have hread : last.workTapeSymbols 0 = (toBits (n % q))[0]? := by
    change natToTape (input.length % q) 1 = _
    rw [hlen]
    simp [natToTape]
  let verdict := TMdivisibilityQN.step last
  have hstate : verdict.state = some (.inr
      (if last.workTapeSymbols 0 = none then .does_divide else .does_not_divide)) := by
    unfold verdict
    rw [Turing.MultiTapeTM.step_of_state hcheck]
    simp only [TMdivisibilityQN, Turing.MultiTapeTM.combine, Turing.MultiTapeTM.tr_ofTr,
      Sum.elim_inr, Turing.MultiTapeTM.adaptedTr, TMcheckInput,
      TMcheckInput_TransitionFunction, Turing.Action.apply, hblank]
    change (match TMchceckInput_StateTransitions .intro none last.workTapeSymbols with
      | some .not_none => some (Sum.inl TMsuccToClear.q₀)
      | x => x.map Sum.inr) = some (Sum.inr
        (if last.workTapeSymbols 0 = none then .does_divide else .does_not_divide))
    cases h : last.workTapeSymbols 0 <;> simp [TMchceckInput_StateTransitions, h]
  have hhalt : (TMdivisibilityQN.step verdict).state = none := by
    rw [Turing.MultiTapeTM.step_of_state hstate]
    split <;> simp [TMdivisibilityQN, Turing.MultiTapeTM.combine,
      Turing.MultiTapeTM.tr_ofTr, Turing.MultiTapeTM.adaptedTr, TMcheckInput,
      TMcheckInput_TransitionFunction, TMchceckInput_StateTransitions, Turing.Action.apply]
  have step₁ : R last verdict := by
    change TMdivisibilityQN.Step last verdict
    exact TMdivisibilityQN.step_iff.mpr rfl
  have step₂ : R verdict (TMdivisibilityQN.step verdict) := by
    change TMdivisibilityQN.Step verdict (TMdivisibilityQN.step verdict)
    exact TMdivisibilityQN.step_iff.mpr rfl
  have run₁ := run.tail _ _ _ _ step₁
  have run₂ := run₁.tail _ _ _ _ step₂
  -- move the run to the configuration whose heads are at cell 0
  have transfer : ∀ k (c : Turing.Cfg 2 Bool TMdivisibilityQN_States input),
      Relation.RelatesInSteps R (TMdivisibilityQN_InitCfg input q) c k →
      (TMdivisibilityQN.runFrom (divisibilityQNCfg n q) k).state = c.state := by
    intro k c h
    have e := runFrom_of_relates h
    rw [← shift_divisibilityQNCfg, runFrom_shift] at e
    subst e
    rfl
  refine ⟨t + 1, ?_, ?_, ?_⟩
  · have hcost : TMcheckInput_TimeBound + TMsucc_TimeBound (toBits q).length +
        TMcompareQ_TimeBound (toBits q).length + (2 * (toBits q).length + 3) + 7 = cost := by
      simp only [TMcheckInput_TimeBound, TMsucc_TimeBound, TMcompareQ_TimeBound, cost]
      omega
    have h2 : TMcheckInput_TimeBound = 2 := rfl
    simp only [divisibilityTimeBound]
    rw [hcost, h2]
    rw [hlen] at ht
    omega
  · rw [transfer _ _ run₁, hstate, hread]
    rcases h : n % q with _ | r
    · simp [toBits]
    · simp [toBits_cons]
  · rw [transfer _ _ run₂]
    exact hhalt
  -- ↑ MADE BY AI ↑ --

-- 3 does divide 9
example : ∃ t : ℕ, t + 1 ≤ divisibilityTimeBound 9 3 ∧
  -- ends in does_divide, then halts
    (TMdivisibilityQN.runFrom divisibleQNCfg t).state = some (.inr .does_divide) ∧
    (TMdivisibilityQN.runFrom divisibleQNCfg (t + 1)).state = none :=
  TMdivisibilityQN_Correct 9 3 (by omega)

-- 2 does divide 18
example : ∃ t : ℕ, t + 1 ≤ divisibilityTimeBound 18 2 ∧
  -- ends in does_divide, then halts
    (TMdivisibilityQN.runFrom divisiblePow2QNCfg t).state = some (.inr .does_divide) ∧
    (TMdivisibilityQN.runFrom divisiblePow2QNCfg (t + 1)).state = none :=
  TMdivisibilityQN_Correct 18 2 (by omega)

-- 7 doesnt divide 18
example : ∃ t : ℕ, t + 1 ≤ divisibilityTimeBound 18 7 ∧
  -- ends in does_not_divide, then halts
    (TMdivisibilityQN.runFrom nonDivisibleQNCfg t).state = some (.inr .does_not_divide) ∧
    (TMdivisibilityQN.runFrom nonDivisibleQNCfg (t + 1)).state = none :=
  TMdivisibilityQN_Correct 18 7 (by omega)
