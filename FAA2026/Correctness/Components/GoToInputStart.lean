import Cslib
import FAA2026.TM.Components.GoToInputStart

/-!
Correctness examples for TMgoToInputStart

Correctness follows from the machine halting with the input head
on the input's first, non empty, cell and work tapes untouched
-/


/-
## Time complexity

TMgoToInputStartt moves the input head to the left
until it encounters a blank cell.

It then moves one position to the right and halts.

For an input of length n, at most n input symbols
are traversed, followed by two additional transitions.

Therefore, the time complexity is O(n).
-/

-- upper bound on the no. of transitions
def TMgoToInputStart_TimeBound (n : ℕ) : ℕ :=
  n + 3


-- continue moving left while reading an input symbol
theorem TMgoToInputStart_move_left
    (b : Bool) :
    TMgoToInputStart_StateTransitions .intro (some b) =
      some .intro ∧
    TMgoToInputStart_InputtapeTransitions .intro (some b) =
      SignType.neg := by
    simp [TMgoToInputStart_StateTransitions,
      TMgoToInputStart_InputtapeTransitions]


-- when a blank is encountered, move right
-- and enter the halt state
theorem TMgoToInputStart_finish :
    TMgoToInputStart_StateTransitions .intro none =
      some .halt ∧
    TMgoToInputStart_InputtapeTransitions .intro none =
      SignType.pos := by
  simp [TMgoToInputStart_StateTransitions,
    TMgoToInputStart_InputtapeTransitions]


-- the halt state terminates the execution
theorem TMgoToInputStart_halt
    (input : Option Bool) :
    TMgoToInputStart_StateTransitions .halt input =
      none := by
  simp [TMgoToInputStart_StateTransitions]


-- arithmetic upper bound on the execution time
theorem TMgoToInputStart_time
    (n steps : ℕ)
    (h : steps ≤ n) :
    steps + 2 ≤ TMgoToInputStart_TimeBound n := by
  unfold TMgoToInputStart_TimeBound
  omega


/-
Utility TM configuration that fils input tape with
assumed unary bool (only true) n symbols
-/
def goToInputStartCfg
  -- input length n
  (n : ℕ)
  -- Fin list with all cells, including empty boundary cells
  (ipos : Fin ((List.replicate n true).length + 2)) :
    Turing.Cfg 2 Bool TMgoToInputStart_States (List.replicate n true) :=
  { Turing.Cfg.init
      (k := 2)
      (Symbol := Bool)
      (State := TMgoToInputStart_States)
      .start
      (List.replicate n true) with
    inputPos := ipos
  }

def lastSymbolCfg := goToInputStartCfg 4 4
def afterLastSymbolCfg := goToInputStartCfg 4 5


-- ↓ MADE BY AI ↓ --
/-! ### one step -/

theorem goToInputStart_step {input : List Bool}
    (c : Turing.Cfg 2 Bool TMgoToInputStart_States input)
    (s : TMgoToInputStart_States) (h : c.state = some s) :
    (TMgoToInputStart.step c).state =
        TMgoToInputStart_StateTransitions s c.inputSymbol ∧
      (TMgoToInputStart.step c).inputPos =
        Turing.moveInputPos c.inputPos
          (TMgoToInputStart_InputtapeTransitions s c.inputSymbol) ∧
      (TMgoToInputStart.step c).workTapes = c.workTapes ∧
      (TMgoToInputStart.step c).workTapePos = c.workTapePos ∧
      (TMgoToInputStart.step c).output = c.output := by
  rw [Turing.MultiTapeTM.step_of_state h]
  simp only [TMgoToInputStart, Turing.MultiTapeTM.tr_ofTr]
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · funext i
    simp [Turing.Action.apply, TMgoToInputStart_TransitionFunction,
      TMgoToInputStart_WorktapeTransitions]
  · funext i
    simp [Turing.Action.apply, TMgoToInputStart_TransitionFunction,
      TMgoToInputStart_WorktapeTransitions]
  · simp [Turing.Action.apply, TMgoToInputStart_TransitionFunction]

/-! ### scanning left until the blank -/

theorem goToInputStart_scan {input : List Bool} (k : ℕ) :
    ∀ c : Turing.Cfg 2 Bool TMgoToInputStart_States input,
      c.state = some .intro → c.inputPos.val = k → k ≤ input.length →
      (TMgoToInputStart.runFrom c (k + 2)).state = none ∧
      (TMgoToInputStart.runFrom c (k + 2)).inputPos.val = 1 ∧
      (TMgoToInputStart.runFrom c (k + 2)).workTapes = c.workTapes ∧
      (TMgoToInputStart.runFrom c (k + 2)).workTapePos = c.workTapePos ∧
      (TMgoToInputStart.runFrom c (k + 2)).output = c.output := by
  induction k with
  | zero =>
    intro c hs hp _
    have hsym : c.inputSymbol = none := by
      apply Turing.inputSymbol_eq_none_of_boundary
      omega
    obtain ⟨a1, a2, a3, a4, a5⟩ := goToInputStart_step c _ hs
    rw [hsym] at a1 a2
    have s1 : (TMgoToInputStart.step c).state = some .halt := a1
    have p1 : (TMgoToInputStart.step c).inputPos.val = 1 := by
      rw [a2]
      have hm := Turing.val_moveInputPos_eq c.inputPos SignType.pos
      simp only [SignType.pos_eq_one, SignType.coe_one] at hm
      change (Turing.moveInputPos c.inputPos SignType.pos).val = 1
      simp only [SignType.pos_eq_one]
      omega
    obtain ⟨b1, b2, b3, b4, b5⟩ := goToInputStart_step _ _ s1
    have b1' : (TMgoToInputStart.step (TMgoToInputStart.step c)).state = none := by
      rw [b1]
      cases (TMgoToInputStart.step c).inputSymbol <;> rfl
    have b2' : (TMgoToInputStart.step (TMgoToInputStart.step c)).inputPos =
        (TMgoToInputStart.step c).inputPos := by
      rw [b2]
      cases (TMgoToInputStart.step c).inputSymbol <;>
        simp [TMgoToInputStart_InputtapeTransitions]
    change (TMgoToInputStart.step (TMgoToInputStart.step c)).state = none ∧
      (TMgoToInputStart.step (TMgoToInputStart.step c)).inputPos.val = 1 ∧
      (TMgoToInputStart.step (TMgoToInputStart.step c)).workTapes = c.workTapes ∧
      (TMgoToInputStart.step (TMgoToInputStart.step c)).workTapePos = c.workTapePos ∧
      (TMgoToInputStart.step (TMgoToInputStart.step c)).output = c.output
    exact ⟨b1', by rw [b2', p1], b3.trans a3, b4.trans a4, b5.trans a5⟩
  | succ k ih =>
    intro c hs hp hk
    have h1 : c.inputPos.val = 1 + k := by omega
    have hsym : ∃ b, c.inputSymbol = some b :=
      ⟨_, Turing.inputSymbolInner k h1 (by omega)⟩
    obtain ⟨b, hb⟩ := hsym
    obtain ⟨a1, a2, a3, a4, a5⟩ := goToInputStart_step c _ hs
    rw [hb] at a1 a2
    have p1 : (TMgoToInputStart.step c).inputPos.val = k := by
      rw [a2]
      have hm := Turing.val_moveInputPos_eq c.inputPos SignType.neg
      simp only [SignType.neg_eq_neg_one, SignType.coe_neg_one] at hm
      change (Turing.moveInputPos c.inputPos SignType.neg).val = k
      simp only [SignType.neg_eq_neg_one]
      omega
    have run : TMgoToInputStart.runFrom c (k + 1 + 2) =
        TMgoToInputStart.runFrom (TMgoToInputStart.step c) (k + 2) :=
      Function.iterate_succ_apply _ _ _
    obtain ⟨r1, r2, r3, r4, r5⟩ := ih (TMgoToInputStart.step c) a1 p1 (by omega)
    rw [run]
    exact ⟨r1, r2, r3.trans a3, r4.trans a4, r5.trans a5⟩
-- ↑ MADE BY AI ↑ --


/-
Correctness theorem of TMgoToInputStart

After time bound steps the TM halts with
input head on the first cell
-/
theorem TMgoToInputStart_Correct
    (n : ℕ)
    (pos : Fin ((List.replicate n true).length + 2)) :
    let first := goToInputStartCfg n pos
    let last := TMgoToInputStart.runFrom first (TMgoToInputStart_TimeBound n)
    -- last is halted
    last.state = none ∧
    -- at first non empty input cell blank (0), true, (1), ...
    last.inputPos.val = 1 ∧
    -- working tapes and output unchanged
    last.workTapes = first.workTapes ∧
    last.workTapePos = first.workTapePos ∧
    last.output = [] := by
  -- ↓ MADE BY AI ↓ --
  intro first last
  have hlen : (List.replicate n true).length = n := List.length_replicate
  have hpos : pos.val < n + 2 := by simpa using pos.isLt
  -- first step: leave the starting cell
  obtain ⟨a1, a2, a3, a4, a5⟩ := goToInputStart_step first .start rfl
  have s1 : (TMgoToInputStart.step first).state = some .intro := by
    rw [a1]
    cases first.inputSymbol <;> rfl
  have p1 : (TMgoToInputStart.step first).inputPos.val = pos.val - 1 := by
    have hn : TMgoToInputStart_InputtapeTransitions .start first.inputSymbol =
        SignType.neg := by
      cases first.inputSymbol <;> rfl
    rw [a2, hn]
    have hm := Turing.val_moveInputPos_eq first.inputPos SignType.neg
    simp only [SignType.neg_eq_neg_one, SignType.coe_neg_one] at hm
    have h0 : first.inputPos.val = pos.val := rfl
    simp only [SignType.neg_eq_neg_one]
    omega
  obtain ⟨r1, r2, r3, r4, r5⟩ :=
    goToInputStart_scan (pos.val - 1) (TMgoToInputStart.step first) s1 p1 (by omega)
  -- the machine halts early, the remaining steps do nothing
  have run : last = TMgoToInputStart.runFrom (TMgoToInputStart.step first)
      (pos.val - 1 + 2) := by
    have ht : TMgoToInputStart_TimeBound n =
        (n - (pos.val - 1)) + (pos.val - 1 + 2) + 1 := by
      unfold TMgoToInputStart_TimeBound
      omega
    unfold last Turing.MultiTapeTM.runFrom
    rw [ht, Function.iterate_succ_apply, Function.iterate_add_apply]
    exact Function.iterate_fixed (Turing.MultiTapeTM.step_of_halt r1) _
  rw [run]
  exact ⟨r1, r2, r3.trans a3, r4.trans a4, r5.trans a5⟩
  -- ↑ MADE BY AI ↑ --


-- from the last cell of the input symbol, back to the first cell
example :
  (TMgoToInputStart.runFrom lastSymbolCfg (TMgoToInputStart_TimeBound 4)).state = none ∧
  (TMgoToInputStart.runFrom lastSymbolCfg (TMgoToInputStart_TimeBound 4)).inputPos.val = 1 := by
    have h := TMgoToInputStart_Correct 4 4
    exact ⟨h.1, h.2.1⟩

-- from the last cell (empty) of an input, back to the first cell
example :
  (TMgoToInputStart.runFrom afterLastSymbolCfg (TMgoToInputStart_TimeBound 4)).state = none ∧
  (TMgoToInputStart.runFrom afterLastSymbolCfg
    (TMgoToInputStart_TimeBound 4)).inputPos.val = 1 := by
    have h := TMgoToInputStart_Correct 4 5
    exact ⟨h.1, h.2.1⟩
