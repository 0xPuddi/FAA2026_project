import Cslib
import FAA2026.TM.Components.ClearWorktape0
import FAA2026.Encoding.Tape

/-!
Correctness examples for TMclearWorktape0

TMclearWorktape0 never writes on the output tape: its result is the content
of work tape 0 when it halts.

The head of work tape 0 is assumed to start on the LSB (last symbol of the string),
which is also where the machine leaves it.
-/


/-
## Time complexity

TMclearWorktape0 first moves towards the MSB
of the binary representation.

It then moves towards the LSB, erasing every
binary digit encountered.

For a binary representation of length k,
each traversal takes at most k transitions.

Therefore, the time complexity is O(k).
-/

-- upper bound on the no. of transitions
def TMclearWorktape0_TimeBound (k : ℕ) : ℕ :=
  2 * k + 3


-- if the work tape is already empty,
-- enter the halt state immediately
theorem TMclearWorktape0_empty
    (work : Fin 2 → Option Bool)
    (h : work 0 = none) :
    TMclearWorktape0_StateTransitions .intro work =
      some .halt := by
  simp [TMclearWorktape0_StateTransitions, h]


-- continue moving left while reading binary digits
theorem TMclearWorktape0_move_left
    (work : Fin 2 → Option Bool)
    (b : Bool)
    (h : work 0 = some b) :
    TMclearWorktape0_StateTransitions .move_left work =
      some .move_left := by
  simp [TMclearWorktape0_StateTransitions, h]


-- when the blank before the MSB is reached,
-- enter the erasing phase
theorem TMclearWorktape0_start_clear
    (work : Fin 2 → Option Bool)
    (h : work 0 = none) :
    TMclearWorktape0_StateTransitions .move_left work =
      some .set_zero := by
  simp [TMclearWorktape0_StateTransitions, h]


-- continue erasing binary digits and moving right
theorem TMclearWorktape0_clear_step
    (work : Fin 2 → Option Bool)
    (b : Bool)
    (h : work 0 = some b) :
    TMclearWorktape0_StateTransitions .set_zero work =
      some .set_zero ∧
    TMclearWorktape0_WorktapeTransitions .set_zero work 0 =
      (some none, SignType.pos) := by
  simp [TMclearWorktape0_StateTransitions,
    TMclearWorktape0_WorktapeTransitions, h]


-- when the blank after the LSB is reached,
-- enter the halt state
theorem TMclearWorktape0_finish
    (work : Fin 2 → Option Bool)
    (h : work 0 = none) :
    TMclearWorktape0_StateTransitions .set_zero work =
      some .halt := by
  simp [TMclearWorktape0_StateTransitions, h]


-- the halt state terminates the execution
theorem TMclearWorktape0_halt
    (work : Fin 2 → Option Bool) :
    TMclearWorktape0_StateTransitions .halt work =
      none := by
  simp [TMclearWorktape0_StateTransitions]


-- arithmetic upper bound for both traversals
theorem TMclearWorktape0_time
    (k leftSteps rightSteps : ℕ)
    (hl : leftSteps ≤ k)
    (hr : rightSteps ≤ k) :
    leftSteps + rightSteps + 3 ≤
      TMclearWorktape0_TimeBound k := by
  unfold TMclearWorktape0_TimeBound
  omega


/-
Utility TM configuration that prepares the working tapes to make
the TMclearWorktape0 start from a proper configuration, as assumed
with tapes 0, the counter, and 1, current q, possibly filled
-/
def clearWorktape0Cfg
  (counter_bits : List Bool)
  (q_bits : List Bool := []) :
    Turing.Cfg 2 Bool TMclearWorktape0_States [] :=
  { Turing.Cfg.init
      (k := 2)
      (Symbol := Bool)
      (State := TMclearWorktape0_States)
      .intro
      [] with
    workTapes := fun i =>
      if i = 0 then
        fun pos =>
          if 0 < pos then none else counter_bits[(-pos).toNat]?
      else
        fun pos =>
          if 0 < pos then none else q_bits[(-pos).toNat]?
    workTapePos := fun _ => 0
  }


def cfg1000 := clearWorktape0Cfg [true, false, false, false]
def cfgZero := clearWorktape0Cfg [false]
def cfgEmpty := clearWorktape0Cfg []
-- work tape 1 holds a string that must be kept
def cfgEraseW0KeepW1 := clearWorktape0Cfg [true, true] [true, false, true]


/-
Utility theorem to prove examples.

First step: the state is move_left, the one that continues iterating,
or halt if work tape 0 is already empty.

At TMclearWorktape0_TimeBound the machine has halted, work tape 0 is completely
empty and its head is back on the initial cell. Everything else is left untouched.
-/
theorem clearWorktape0Cfg_correct
  (counter_bits : List Bool)
  (q_bits : List Bool) :
    -- here we need to states to be compared
    -- after the first step
    let first := TMclearWorktape0.runFrom (clearWorktape0Cfg counter_bits q_bits) 1
    -- after the last step
    let last := TMclearWorktape0.runFrom (clearWorktape0Cfg counter_bits q_bits)
      (TMclearWorktape0_TimeBound counter_bits.length)
    -- if counter is empty, the machien goes into halt, else moves left
    first.state = some (
      if counter_bits.isEmpty then
        .halt
      else
        .move_left) ∧
    -- at the end we reach none, could als be better to reduce by one and
    -- show it reaches halt instead
    last.state = none ∧
    -- worktape should be completely cleared
    last.workTapes 0 = (fun _ => none) ∧
    -- and head positioned back to the beginning of the cou
    last.workTapePos 0 = 0 ∧
    -- tape 1 should have been left as is
    last.workTapes 1 = emulateTape q_bits 0 ∧
    last.workTapePos 1 = 0 ∧
    -- same for input/output
    first.inputPos = last.inputPos ∧
    last.output = [] := by
  -- ↓ MADE BY AI ↓ --
  intro first last
  -- number of symbols of the counter
  let k : ℕ := counter_bits.length
  -- initial contents of the two work tapes
  let T0 : ℤ → Option Bool :=
    fun pos => if 0 < pos then none else counter_bits[(-pos).toNat]?
  let T1 : ℤ → Option Bool :=
    fun pos => if 0 < pos then none else q_bits[(-pos).toNat]?
  -- work tape 0 after erasing the `m` leftmost symbols
  let cleared : ℕ → ℤ → Option Bool :=
    fun m pos => if pos < 1 - (k : ℤ) + (m : ℤ) then none else T0 pos
  -- description of a configuration reached during the run
  let Inv : Turing.Cfg 2 Bool TMclearWorktape0_States [] →
      Option TMclearWorktape0_States → ℤ → (ℤ → Option Bool) → Prop :=
    fun c q p T => c.state = q ∧ c.workTapePos 0 = p ∧ c.workTapes 0 = T ∧
      c.workTapes 1 = T1 ∧ c.workTapePos 1 = 0 ∧ c.inputPos = 1 ∧ c.output = []
  have sym : ∀ c q p T, Inv c q p T → c.workTapeSymbols 0 = T p := by
    intro c q p T ⟨_, h2, h3, _⟩
    simp [Turing.Cfg.workTapeSymbols, h2, h3]
  -- one transition
  have move : ∀ c q p T (q' : Option TMclearWorktape0_States)
      (write : Option (Option Bool)) (dir : SignType),
      Inv c (some q) p T →
      TMclearWorktape0_StateTransitions q c.workTapeSymbols = q' →
      TMclearWorktape0_WorktapeTransitions q c.workTapeSymbols 0 = (write, dir) →
      Inv (TMclearWorktape0.step c) q' (p + (dir : ℤ))
        (match write with
          | none => T
          | some s => Function.update T p s) := by
    intro c q p T q' write dir ⟨h1, h2, h3, h4, h5, h6, h7⟩ hs ha
    -- work tape 1 is never touched
    have snd : TMclearWorktape0_WorktapeTransitions q c.workTapeSymbols 1 =
        (none, SignType.zero) := by
      cases q <;> cases h : c.workTapeSymbols 0 <;>
        simp [TMclearWorktape0_WorktapeTransitions, h]
    have e : TMclearWorktape0.step c =
        (TMclearWorktape0_TransitionFunction q c.inputSymbol c.workTapeSymbols).apply c := by
      rw [Turing.MultiTapeTM.step_of_state h1]
      simp only [TMclearWorktape0, Turing.MultiTapeTM.tr_ofTr]
    rw [e]
    refine ⟨hs, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Turing.Action.apply, TMclearWorktape0_TransitionFunction, ha, h2]
    · cases write <;>
        simp [Turing.Action.apply, TMclearWorktape0_TransitionFunction, ha, h2, h3]
    · simp [Turing.Action.apply, TMclearWorktape0_TransitionFunction, snd, h4]
    · simp [Turing.Action.apply, TMclearWorktape0_TransitionFunction, snd, h5]
    · simp [Turing.Action.apply, TMclearWorktape0_TransitionFunction, h6]
    · simp [Turing.Action.apply, TMclearWorktape0_TransitionFunction, h7]
  -- walk left: the head is on cell `-i`, `m` symbols are still to be read
  have left : ∀ (m i : ℕ), i + m = k → ∀ c,
      Inv c (some .move_left) (-(i : ℤ)) T0 →
      Inv (TMclearWorktape0.runFrom c (m+1)) (some .set_zero) (1 - (k : ℤ)) T0 := by
    intro m
    induction m with
    | zero =>
      intro i hi c hI
      have hsym : c.workTapeSymbols 0 = none := by
        have hlen : counter_bits.length ≤ i := by omega
        rw [sym _ _ _ _ hI]; simp [T0, hlen]
      have h := move c .move_left _ _ (some .set_zero) none .pos hI
        (TMclearWorktape0_start_clear _ hsym)
        (by simp [TMclearWorktape0_WorktapeTransitions, hsym])
      have hp : -(i : ℤ) + ((SignType.pos : SignType) : ℤ) = 1 - (k : ℤ) := by
        simp; omega
      rw [hp] at h
      exact h
    | succ m ih =>
      intro i hi c hI
      have hlt : i < counter_bits.length := by omega
      have hsym : c.workTapeSymbols 0 = some counter_bits[i] := by
        rw [sym _ _ _ _ hI]; simp [T0, hlt]
      have h := move c .move_left _ _ (some .move_left) none .neg hI
        (TMclearWorktape0_move_left _ _ hsym)
        (by simp [TMclearWorktape0_WorktapeTransitions, hsym])
      have hp : -(i : ℤ) + ((SignType.neg : SignType) : ℤ) = -((i+1 : ℕ) : ℤ) := by
        simp; omega
      rw [hp] at h
      exact ih (i+1) (by omega) _ h
  -- erase moving right: `m` symbols are erased, `n` are still to be erased
  have erase : ∀ (n m : ℕ), m + n = k → ∀ c,
      Inv c (some .set_zero) (1 - (k : ℤ) + (m : ℤ)) (cleared m) →
      Inv (TMclearWorktape0.runFrom c (n+1)) (some .halt) 0 (cleared k) := by
    intro n
    induction n with
    | zero =>
      intro m hm c hI
      have e : m = k := by omega
      subst e
      have hsym : c.workTapeSymbols 0 = none := by
        have hpos : 0 < 1 - (k : ℤ) + (k : ℤ) := by omega
        rw [sym _ _ _ _ hI]; simp [cleared, T0]
      have h := move c .set_zero _ _ (some .halt) none .neg hI
        (TMclearWorktape0_finish _ hsym)
        (by simp [TMclearWorktape0_WorktapeTransitions, hsym])
      have hp : 1 - (k : ℤ) + (k : ℤ) + ((SignType.neg : SignType) : ℤ) = 0 := by
        simp
      rw [hp] at h
      exact h
    | succ n ih =>
      intro m hm c hI
      have hlt : k - 1 - m < counter_bits.length := by omega
      have hsym : c.workTapeSymbols 0 = some counter_bits[k - 1 - m] := by
        have hpos : ¬ 0 < 1 - (k : ℤ) + (m : ℤ) := by omega
        have hidx : (-(1 - (k : ℤ) + (m : ℤ))).toNat = k - 1 - m := by omega
        rw [sym _ _ _ _ hI]
        simp only [cleared, T0, lt_irrefl, ite_false, ite_eq_right hpos, hidx]
        exact List.getElem?_eq_getElem hlt
      have update : Function.update (cleared m) (1 - (k : ℤ) + (m : ℤ)) none =
          cleared (m+1) := by
        funext z
        by_cases h : z = 1 - (k : ℤ) + (m : ℤ)
        · subst h
          have hz : 1 - (k : ℤ) + (m : ℤ) < 1 - (k : ℤ) + ((m+1 : ℕ) : ℤ) := by omega
          simp only [Function.update_self, cleared, ite_eq_left hz]
        · rw [Function.update_of_ne h]
          have e : (z < 1 - (k : ℤ) + (m : ℤ)) =
              (z < 1 - (k : ℤ) + ((m+1 : ℕ) : ℤ)) := propext (by omega)
          simp only [cleared, e]
      obtain ⟨hs, ha⟩ := TMclearWorktape0_clear_step _ _ hsym
      have h := move c .set_zero _ _ (some .set_zero) (some none) .pos hI hs ha
      simp only [update] at h
      have hp : 1 - (k : ℤ) + (m : ℤ) + ((SignType.pos : SignType) : ℤ) =
          1 - (k : ℤ) + ((m+1 : ℕ) : ℤ) := by
        simp; omega
      rw [hp] at h
      exact ih (m+1) (by omega) _ h
  have all_cleared : cleared k = fun _ => none := by
    funext z
    by_cases h : 0 < z
    · simp [cleared, T0, h]
    · have hz : z < 1 - (k : ℤ) + (k : ℤ) := by omega
      simp only [cleared, ite_eq_left hz]
  have start_cleared : cleared 0 = T0 := by
    funext z
    by_cases h : z < 1 - (k : ℤ) + ((0 : ℕ) : ℤ)
    · have h0 : ¬ 0 < z := by omega
      have hlen : counter_bits.length ≤ (-z).toNat := by omega
      simp only [cleared, ite_eq_left h, T0, ite_eq_right h0]
      exact (List.getElem?_eq_none hlen).symm
    · simp only [cleared, ite_eq_right h]
  have tape1 : T1 = emulateTape q_bits 0 := by
    funext z
    by_cases h : 0 < z
    · have h' : ¬ z ≤ 0 := by omega
      simp only [T1, emulateTape, ite_eq_left h, ite_eq_right h']
    · have h' : z ≤ 0 := by omega
      simp only [T1, emulateTape, ite_eq_right h, ite_eq_left h', zero_sub]
  have hI0 : Inv (clearWorktape0Cfg counter_bits q_bits) (some .intro) 0 T0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hfirst : first = TMclearWorktape0.step (clearWorktape0Cfg counter_bits q_bits) := rfl
  -- the first state and the final configuration
  suffices h : first.state = some (if counter_bits.isEmpty then .halt else .move_left) ∧
      first.inputPos = 1 ∧ Inv last none 0 (fun _ => none) by
    obtain ⟨hf, hin, a, b, d, e, f, g, o⟩ := h
    exact ⟨hf, a, d, b, e.trans tape1, f, hin.trans g.symm, o⟩
  by_cases hnil : counter_bits = []
  · -- empty counter: intro, halt, then one idle step
    have hsym : (clearWorktape0Cfg counter_bits q_bits).workTapeSymbols 0 = none := by
      rw [sym _ _ _ _ hI0]; simp [T0, hnil]
    have h1 := move _ .intro _ _ (some .halt) none .zero hI0
      (TMclearWorktape0_empty _ hsym)
      (by simp [TMclearWorktape0_WorktapeTransitions, hsym])
    have h2 := move _ .halt _ _ none none .zero h1 (TMclearWorktape0_halt _) rfl
    have hc : last = TMclearWorktape0.step (TMclearWorktape0.step
        (clearWorktape0Cfg counter_bits q_bits)) := by
      have ht : TMclearWorktape0_TimeBound counter_bits.length = 3 := by
        simp [TMclearWorktape0_TimeBound, hnil]
      change TMclearWorktape0.runFrom (clearWorktape0Cfg counter_bits q_bits)
        (TMclearWorktape0_TimeBound counter_bits.length) = _
      rw [ht]
      exact Turing.MultiTapeTM.step_of_halt h2.1
    have e : T0 = fun _ => none := by
      funext z; simp [T0, hnil]
    refine ⟨?_, ?_, ?_⟩
    · have he : counter_bits.isEmpty = true := by simp [hnil]
      rw [he, hfirst]
      exact h1.1
    · rw [hfirst]
      exact h1.2.2.2.2.2.1
    · rw [hc]
      rw [e] at h2
      exact h2
  · have hlen : 0 < counter_bits.length := List.length_pos_of_ne_nil hnil
    obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    -- intro: leave the LSB
    have hsym : (clearWorktape0Cfg counter_bits q_bits).workTapeSymbols 0 =
        some counter_bits[0] := by
      rw [sym _ _ _ _ hI0]; simp [T0, hlen]
    have h1 := move _ .intro _ _ (some .move_left) none .neg hI0
      (by simp [TMclearWorktape0_StateTransitions, hsym])
      (by simp [TMclearWorktape0_WorktapeTransitions, hsym])
    have hp : (0 : ℤ) + ((SignType.neg : SignType) : ℤ) = -((1 : ℕ) : ℤ) := by simp
    rw [hp] at h1
    -- walk left to the blank before the MSB
    have h2 := left j 1 (by omega) _ h1
    have hstart : (1 - (k : ℤ)) = 1 - (k : ℤ) + ((0 : ℕ) : ℤ) := by simp
    rw [← start_cleared] at h2
    conv at h2 => arg 3; rw [hstart]
    -- erase from MSB to LSB
    have h3 := erase k 0 (by omega) _ h2
    -- halt
    have h4 := move _ .halt _ _ none none .zero h3 (TMclearWorktape0_halt _) rfl
    have hc : last = TMclearWorktape0.step (TMclearWorktape0.runFrom
        (TMclearWorktape0.runFrom
          (TMclearWorktape0.step (clearWorktape0Cfg counter_bits q_bits))
          (j+1)) (k+1)) := by
      have ht : TMclearWorktape0_TimeBound counter_bits.length =
          1 + ((k+1) + ((j+1) + 1)) := by
        change 2 * k + 3 = _
        omega
      change TMclearWorktape0.runFrom (clearWorktape0Cfg counter_bits q_bits)
        (TMclearWorktape0_TimeBound counter_bits.length) = _
      rw [ht]
      unfold Turing.MultiTapeTM.runFrom
      rw [Function.iterate_add_apply, Function.iterate_add_apply]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · have he : counter_bits.isEmpty = false := by simpa using hnil
      rw [he, hfirst]
      exact h1.1
    · rw [hfirst]
      exact h1.2.2.2.2.2.1
    · rw [hc]
      have hq : (0 : ℤ) + ((SignType.zero : SignType) : ℤ) = 0 := by simp
      rw [hq] at h4
      simp only [all_cleared] at h4
      exact h4
  -- ↑ MADE BY AI ↑ --


-- worktape 0 holds 1000
example :
  -- one step leads to moving left
  (TMclearWorktape0.runFrom cfg1000 1).state = some .move_left ∧
  -- at the end, we are at none, worktape 0 is clear and head position is at zero
  (TMclearWorktape0.runFrom cfg1000 (TMclearWorktape0_TimeBound 4)).state = none ∧
  (TMclearWorktape0.runFrom cfg1000 (TMclearWorktape0_TimeBound 4)).workTapes 0 = (fun _ => none) ∧
  (TMclearWorktape0.runFrom cfg1000 (TMclearWorktape0_TimeBound 4)).workTapePos 0 = 0 := by
    have h := clearWorktape0Cfg_correct [true, false, false, false] []
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

-- worktape 0 holds 0
example :
  (TMclearWorktape0.runFrom cfgZero 1).state = some .move_left ∧
  (TMclearWorktape0.runFrom cfgZero (TMclearWorktape0_TimeBound 1)).state = none ∧
  (TMclearWorktape0.runFrom cfgZero (TMclearWorktape0_TimeBound 1)).workTapes 0 = (fun _ => none) ∧
  (TMclearWorktape0.runFrom cfgZero (TMclearWorktape0_TimeBound 1)).workTapePos 0 = 0 := by
    have h := clearWorktape0Cfg_correct [false] []
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

-- worktape 0 is already empty
example :
  (TMclearWorktape0.runFrom cfgEmpty 1).state = some .halt ∧
  (TMclearWorktape0.runFrom cfgEmpty (TMclearWorktape0_TimeBound 0)).state = none ∧
  (TMclearWorktape0.runFrom cfgEmpty (TMclearWorktape0_TimeBound 0)).workTapes 0 = (fun _ => none) ∧
  (TMclearWorktape0.runFrom cfgEmpty (TMclearWorktape0_TimeBound 0)).workTapePos 0 = 0 := by
    have h := clearWorktape0Cfg_correct [] []
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

-- worktape 0 is erased while 1 is kept
example :
  (TMclearWorktape0.runFrom cfgEraseW0KeepW1 1).state = some .move_left ∧
  (TMclearWorktape0.runFrom cfgEraseW0KeepW1 (TMclearWorktape0_TimeBound 2)).state = none ∧
  -- worktape 0 is empty
  (TMclearWorktape0.runFrom cfgEraseW0KeepW1 (TMclearWorktape0_TimeBound 2)).workTapes 0 =
    (fun _ => none) ∧
  -- worktape 1 is untouched
  (TMclearWorktape0.runFrom cfgEraseW0KeepW1 (TMclearWorktape0_TimeBound 2)).workTapes 1 =
    emulateTape [true, false, true] 0 := by
    have h := clearWorktape0Cfg_correct [true, true] [true, false, true]
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩
