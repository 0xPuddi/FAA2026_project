import Cslib
import FAA2026.TM.Components.Pow2

/-!
Correctness examples for TMpow2

We model acceptance following standard Cslib definition,
  by the output Bool of the TM
-/


/-
## Time complexity

TMpow2 first moves towards the LSB and then
scans towards the MSB, checking the asserted bits.

ach scan visits at most k binary digits

Therefore, the time complexity is O(k).
-/

-- upper bound on the no. of transitions
def TMpow2_TimeBound (k : ℕ) : ℕ :=
  2 * k + 3


-- continue moving towards the LSB
theorem TMpow2_to_lsb_step
    (work : Fin 2 → Option Bool)
    (b : Bool)
    (h : work 1 = some b) :
    TMpow2_StateTransitions .to_lsb work =
      some .to_lsb := by
  simp [TMpow2_StateTransitions, h]


-- after reaching the blank cell, begin scanning
-- towards the MSB
theorem TMpow2_start_scan
    (work : Fin 2 → Option Bool)
    (h : work 1 = none) :
    TMpow2_StateTransitions .to_lsb work =
      some .scan_zero := by
  simp [TMpow2_StateTransitions, h]


-- continue scanning while no asserted bit is found
theorem TMpow2_scan_zero_step
    (work : Fin 2 → Option Bool)
    (h : work 1 = some false) :
    TMpow2_StateTransitions .scan_zero work =
      some .scan_zero := by
  simp [TMpow2_StateTransitions, h]


-- the first asserted bit changes the state
-- from scan_zero to scan_one
theorem TMpow2_first_one
    (work : Fin 2 → Option Bool)
    (h : work 1 = some true) :
    TMpow2_StateTransitions .scan_zero work =
      some .scan_one := by
  simp [TMpow2_StateTransitions, h]


-- a second asserted bit terminates the execution
theorem TMpow2_second_one
    (work : Fin 2 → Option Bool)
    (h : work 1 = some true) :
    TMpow2_StateTransitions .scan_one work =
      none := by
  simp [TMpow2_StateTransitions, h]


-- reaching the end of the binary representation
-- terminates the scanning phase
theorem TMpow2_scan_finish
    (work : Fin 2 → Option Bool)
    (h : work 1 = none) :
    TMpow2_StateTransitions .scan_zero work = none ∧
    TMpow2_StateTransitions .scan_one work = none := by
  simp [TMpow2_StateTransitions, h]


-- arithmetic upper bound for the two scans
theorem TMpow2_time
    (k rightSteps leftSteps : ℕ)
    (hr : rightSteps ≤ k)
    (hl : leftSteps ≤ k) :
    rightSteps + leftSteps + 3 ≤
      TMpow2_TimeBound k := by
  unfold TMpow2_TimeBound
  omega


/-
utility TM configuration that prepares the working tape to make
the TMpow2 star from a proper configuration, as assumed
-/
def pow2Cfg
  -- given a bit configures tapes
  (bits : List Bool) :
  -- constructs initial configuration for TMpow2
    Turing.Cfg 2 Bool TMpow2_States [] :=
  { Turing.Cfg.init
      (k := 2)
      (Symbol := Bool)
      (State := TMpow2_States)
      .intro
      -- skipping input word
      [] with
    workTapes := fun i =>
      -- for worktape 0
      if i = 1 then
        fun pos =>
          -- reversed list with LSB at working tape cell 0
          -- MSB at -(n-1), n is lenght of bits
          if 0 < pos then none else bits[(-pos).toNat]?
      else
        fun _ => none
    -- all tapes start at position 0, MSB symbol of the string
    workTapePos := fun _ => 0
  }


-- output, true
def pow2Cfg1000 := pow2Cfg [false, false, false, true]
-- output, true
def pow2Cfg0001 := pow2Cfg [true, false, false, false]
-- output, false
def pow2Cfg0101 := pow2Cfg [true, false, true, false]
-- output, false
def pow2CfgZero := pow2Cfg [false]
-- output, true
def pow2CfgOne := pow2Cfg [true]
-- output, false
def pow2CfgEmpty := pow2Cfg []


-- ↓ MADE BY AI ↓ --
/-! ## Proof of `TMpow2_Correct` -/

/-! ### API shim (the only part that touches Cslib) -/

theorem pow2_step_eq (c : Turing.Cfg 2 Bool TMpow2_States []) (q : TMpow2_States)
    (h : c.state = some q) :
    TMpow2.step c = (TMpow2_TransitionFunction q c.inputSymbol c.workTapeSymbols).apply c := by
  rw [Turing.MultiTapeTM.step_of_state h]
  simp only [TMpow2, Turing.MultiTapeTM.tr_ofTr]

theorem pow2_step_halt (c : Turing.Cfg 2 Bool TMpow2_States []) (h : c.state = none) :
    TMpow2.step c = c :=
  Turing.MultiTapeTM.step_of_halt h

theorem pow2_runFrom_zero (c : Turing.Cfg 2 Bool TMpow2_States []) :
    TMpow2.runFrom c 0 = c := rfl

theorem pow2_runFrom_succ_right (c : Turing.Cfg 2 Bool TMpow2_States []) (t : Nat) :
    TMpow2.runFrom c (t+1) = TMpow2.step (TMpow2.runFrom c t) := by
  first
    | (unfold Turing.MultiTapeTM.runFrom; exact Function.iterate_succ_apply' _ _ _)

/-! ### derived run lemmas (pure Lean) -/

theorem pow2_runFrom_one (c : Turing.Cfg 2 Bool TMpow2_States []) :
    TMpow2.runFrom c 1 = TMpow2.step c := by
  rw [pow2_runFrom_succ_right, pow2_runFrom_zero]

theorem pow2_runFrom_succ (c : Turing.Cfg 2 Bool TMpow2_States []) (t : Nat) :
    TMpow2.runFrom c (t+1) = TMpow2.runFrom (TMpow2.step c) t := by
  induction t generalizing c with
  | zero => rw [pow2_runFrom_one, pow2_runFrom_zero]
  | succ t ih => rw [pow2_runFrom_succ_right, ih, pow2_runFrom_succ_right]

theorem pow2_runFrom_add (c : Turing.Cfg 2 Bool TMpow2_States []) (a b : Nat) :
    TMpow2.runFrom c (a+b) = TMpow2.runFrom (TMpow2.runFrom c b) a := by
  induction b generalizing c with
  | zero => rw [Nat.add_zero, pow2_runFrom_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, pow2_runFrom_succ, ih, pow2_runFrom_succ]

theorem pow2_runFrom_halt (c : Turing.Cfg 2 Bool TMpow2_States []) (h : c.state = none)
    (t : Nat) : TMpow2.runFrom c t = c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [pow2_runFrom_succ_right, ih, pow2_step_halt c h]

/-! ### one-step lemmas and the two phases -/

/-! ===== shared proof body ===== -/
theorem pow2_wt_fst (q : TMpow2_States) (w : Fin 2 → Option Bool) (i : Fin 2) :
    (TMpow2_WorktapeTransitions q w i).1 = none := by
  cases q <;> cases h : w 1 <;> simp only [TMpow2_WorktapeTransitions, Fin.isValue, h,
    SignType.neg_eq_neg_one, SignType.zero_eq_zero] <;>
    (by_cases hi : i = 1 <;> simp [hi])

theorem pow2_step_fields (c : Turing.Cfg 2 Bool TMpow2_States []) (q : TMpow2_States)
    (h : c.state = some q) :
    (TMpow2.step c).state = TMpow2_StateTransitions q c.workTapeSymbols ∧
    (TMpow2.step c).workTapes = c.workTapes ∧
    (TMpow2.step c).workTapePos 1 =
      c.workTapePos 1 + ((TMpow2_WorktapeTransitions q c.workTapeSymbols 1).2 : Int) ∧
    (TMpow2.step c).output = c.output ++ (TMpow2_Output q c.workTapeSymbols).toList := by
  rw [pow2_step_eq c q h]
  refine ⟨rfl, ?_, rfl, rfl⟩
  funext i
  simp [Turing.Action.apply, TMpow2_TransitionFunction, pow2_wt_fst]

def Pow2Inv (bits : List Bool) (c : Turing.Cfg 2 Bool TMpow2_States [])
    (q : TMpow2_States) (p : Int) : Prop :=
  c.state = some q ∧ c.workTapePos 1 = p ∧
    c.workTapes = (pow2Cfg bits).workTapes ∧ c.output = []

theorem pow2_sym_at (bits : List Bool) (c : Turing.Cfg 2 Bool TMpow2_States [])
    (q : TMpow2_States) (p : Int) (hI : Pow2Inv bits c q p) :
    c.workTapeSymbols 1 = if 0 < p then none else bits[(-p).toNat]? := by
  obtain ⟨_, h2, h3, _⟩ := hI
  simp [Turing.Cfg.workTapeSymbols, h3, h2, pow2Cfg]

theorem pow2_move (bits : List Bool) (c : Turing.Cfg 2 Bool TMpow2_States [])
    (q : TMpow2_States) (q' : Option TMpow2_States) (p d : Int) (o : Option Bool)
    (hI : Pow2Inv bits c q p)
    (hs : TMpow2_StateTransitions q c.workTapeSymbols = q')
    (hd : ((TMpow2_WorktapeTransitions q c.workTapeSymbols 1).2 : Int) = d)
    (ho : TMpow2_Output q c.workTapeSymbols = o) :
    (TMpow2.step c).state = q' ∧ (TMpow2.step c).workTapePos 1 = p + d ∧
    (TMpow2.step c).workTapes = (pow2Cfg bits).workTapes ∧
    (TMpow2.step c).output = o.toList := by
  obtain ⟨h1, h2, h3, h4⟩ := hI
  obtain ⟨f1, f2, f3, f4⟩ := pow2_step_fields c q h1
  refine ⟨by rw [f1, hs], by rw [f3, hd, h2], by rw [f2, h3], by rw [f4, h4, ho]; simp⟩

-- intro on a nonempty cell
theorem pow2_intro_some (bits : List Bool) (c) (b : Bool)
    (hI : Pow2Inv bits c .intro 0) (hb : bits[0]? = some b) :
    Pow2Inv bits (TMpow2.step c) .to_lsb 0 := by
  have hsym : c.workTapeSymbols 1 = some b := by
    rw [pow2_sym_at bits c _ 0 hI]; simpa using hb
  obtain ⟨a1, a2, a3, a4⟩ := pow2_move bits c .intro (some .to_lsb) 0 0 none hI
    (by simp [TMpow2_StateTransitions, hsym])
    (by simp [TMpow2_WorktapeTransitions, SignType.cast])
    (by simp [TMpow2_Output, hsym])
  exact ⟨a1, by simpa using a2, a3, by simpa using a4⟩

-- intro on an empty cell: reject
theorem pow2_intro_none (bits : List Bool) (c)
    (hI : Pow2Inv bits c .intro 0) (hb : bits[0]? = none) :
    (TMpow2.step c).state = none ∧ (TMpow2.step c).output = [false] := by
  have hsym : c.workTapeSymbols 1 = none := by
    rw [pow2_sym_at bits c _ 0 hI]; simpa using hb
  obtain ⟨a1, a2, a3, a4⟩ := pow2_move bits c .intro none 0 0 (some false) hI
    (by simp [TMpow2_StateTransitions, hsym])
    (by simp [TMpow2_WorktapeTransitions, SignType.cast])
    (by simp [TMpow2_Output, hsym])
  exact ⟨a1, by simpa using a4⟩

theorem pow2_to_lsb_some (bits : List Bool) (c) (b : Bool)
    (hI : Pow2Inv bits c .to_lsb 0) (hb : bits[0]? = some b) :
    Pow2Inv bits (TMpow2.step c) .to_lsb 1 := by
  have hsym : c.workTapeSymbols 1 = some b := by
    rw [pow2_sym_at bits c _ 0 hI]; simpa using hb
  obtain ⟨a1, a2, a3, a4⟩ := pow2_move bits c .to_lsb (some .to_lsb) 0 1 none hI
    (by simp [TMpow2_StateTransitions, hsym])
    (by simp [TMpow2_WorktapeTransitions, hsym, SignType.cast])
    (by simp [TMpow2_Output])
  exact ⟨a1, by simpa using a2, a3, by simpa using a4⟩

theorem pow2_to_lsb_none (bits : List Bool) (c)
    (hI : Pow2Inv bits c .to_lsb 1) :
    Pow2Inv bits (TMpow2.step c) .scan_zero 0 := by
  have hsym : c.workTapeSymbols 1 = none := by
    rw [pow2_sym_at bits c _ 1 hI]; simp
  obtain ⟨a1, a2, a3, a4⟩ := pow2_move bits c .to_lsb (some .scan_zero) 1 (-1) none hI
    (by simp [TMpow2_StateTransitions, hsym])
    (by simp [TMpow2_WorktapeTransitions, hsym, SignType.cast])
    (by simp [TMpow2_Output])
  exact ⟨a1, by simpa using a2, a3, by simpa using a4⟩

theorem pow2_scan_zero_false (bits : List Bool) (c) (k : Nat)
    (hI : Pow2Inv bits c .scan_zero (-(k : Int))) (hb : bits[k]? = some false) :
    Pow2Inv bits (TMpow2.step c) .scan_zero (-((k+1 : Nat) : Int)) := by
  have hsym : c.workTapeSymbols 1 = some false := by
    rw [pow2_sym_at bits c _ _ hI, ite_eq_right (by omega)]; simpa using hb
  obtain ⟨a1, a2, a3, a4⟩ := pow2_move bits c .scan_zero (some .scan_zero) (-(k : Int)) (-1)
    none hI
    (by simp [TMpow2_StateTransitions, hsym])
    (by simp [TMpow2_WorktapeTransitions, hsym, SignType.cast])
    (by simp [TMpow2_Output, hsym])
  exact ⟨a1, by rw [a2]; omega, a3, by simpa using a4⟩

theorem pow2_scan_zero_true (bits : List Bool) (c) (k : Nat)
    (hI : Pow2Inv bits c .scan_zero (-(k : Int))) (hb : bits[k]? = some true) :
    Pow2Inv bits (TMpow2.step c) .scan_one (-((k+1 : Nat) : Int)) := by
  have hsym : c.workTapeSymbols 1 = some true := by
    rw [pow2_sym_at bits c _ _ hI, ite_eq_right (by omega)]; simpa using hb
  obtain ⟨a1, a2, a3, a4⟩ := pow2_move bits c .scan_zero (some .scan_one) (-(k : Int)) (-1)
    none hI
    (by simp [TMpow2_StateTransitions, hsym])
    (by simp [TMpow2_WorktapeTransitions, hsym, SignType.cast])
    (by simp [TMpow2_Output, hsym])
  exact ⟨a1, by rw [a2]; omega, a3, by simpa using a4⟩

theorem pow2_scan_one_false (bits : List Bool) (c) (k : Nat)
    (hI : Pow2Inv bits c .scan_one (-(k : Int))) (hb : bits[k]? = some false) :
    Pow2Inv bits (TMpow2.step c) .scan_one (-((k+1 : Nat) : Int)) := by
  have hsym : c.workTapeSymbols 1 = some false := by
    rw [pow2_sym_at bits c _ _ hI, ite_eq_right (by omega)]; simpa using hb
  obtain ⟨a1, a2, a3, a4⟩ := pow2_move bits c .scan_one (some .scan_one) (-(k : Int)) (-1)
    none hI
    (by simp [TMpow2_StateTransitions, hsym])
    (by simp [TMpow2_WorktapeTransitions, hsym, SignType.cast])
    (by simp [TMpow2_Output, hsym])
  exact ⟨a1, by rw [a2]; omega, a3, by simpa using a4⟩

theorem pow2_scan_one_true (bits : List Bool) (c) (k : Nat)
    (hI : Pow2Inv bits c .scan_one (-(k : Int))) (hb : bits[k]? = some true) :
    (TMpow2.step c).state = none ∧ (TMpow2.step c).output = [false] := by
  have hsym : c.workTapeSymbols 1 = some true := by
    rw [pow2_sym_at bits c _ _ hI, ite_eq_right (by omega)]; simpa using hb
  obtain ⟨a1, a2, a3, a4⟩ := pow2_move bits c .scan_one none (-(k : Int)) (-1) (some false) hI
    (by simp [TMpow2_StateTransitions, hsym])
    (by simp [TMpow2_WorktapeTransitions, hsym, SignType.cast])
    (by simp [TMpow2_Output, hsym])
  exact ⟨a1, by simpa using a4⟩

theorem pow2_scan_end_zero (bits : List Bool) (c)
    (hI : Pow2Inv bits c .scan_zero (-(bits.length : Int))) :
    (TMpow2.step c).state = none ∧ (TMpow2.step c).output = [false] := by
  have hsym : c.workTapeSymbols 1 = none := by
    rw [pow2_sym_at bits c _ _ hI, ite_eq_right (by omega)]; simp
  obtain ⟨a1, a2, a3, a4⟩ := pow2_move bits c .scan_zero none (-(bits.length : Int)) 0
    (some false) hI
    (by simp [TMpow2_StateTransitions, hsym])
    (by simp [TMpow2_WorktapeTransitions, hsym, SignType.cast])
    (by simp [TMpow2_Output, hsym])
  exact ⟨a1, by simpa using a4⟩

-- scan_one reaching the end (exactly one 1 seen): accept
theorem pow2_scan_end_one (bits : List Bool) (c)
    (hI : Pow2Inv bits c .scan_one (-(bits.length : Int))) :
    (TMpow2.step c).state = none ∧ (TMpow2.step c).output = [true] := by
  have hsym : c.workTapeSymbols 1 = none := by
    rw [pow2_sym_at bits c _ _ hI, ite_eq_right (by omega)]; simp
  obtain ⟨a1, a2, a3, a4⟩ := pow2_move bits c .scan_one none (-(bits.length : Int)) 0
    (some true) hI
    (by simp [TMpow2_StateTransitions, hsym])
    (by simp [TMpow2_WorktapeTransitions, hsym, SignType.cast])
    (by simp [TMpow2_Output, hsym])
  exact ⟨a1, by simpa using a4⟩

/-- scanning phase: `k` bits have been read, `rest` is still to be read -/
theorem pow2_phase2 (bits : List Bool) :
    ∀ (rest : List Bool) (k : Nat), k + rest.length = bits.length → bits.drop k = rest →
      ∀ (c : Turing.Cfg 2 Bool TMpow2_States []),
      (bits.take k).count true ≤ 1 →
      Pow2Inv bits c (if (bits.take k).count true = 0 then .scan_zero else .scan_one)
        (-(k : Int)) →
      (TMpow2.runFrom c (rest.length+1)).state = none ∧
      (TMpow2.runFrom c (rest.length+1)).output =
        if bits.count true = 1 then [true] else [false] := by
  intro rest
  induction rest with
  | nil =>
    intro k hk _ c hs hI
    have hk' : k = bits.length := by simpa using hk
    subst hk'
    rw [List.take_length] at hs hI
    rw [List.length_nil, Nat.zero_add, pow2_runFrom_one]
    by_cases h0 : bits.count true = 0
    · rw [ite_eq_left h0] at hI
      obtain ⟨e1, e2⟩ := pow2_scan_end_zero bits c hI
      exact ⟨e1, by rw [e2, ite_eq_right (show ¬ bits.count true = 1 by omega)]⟩
    · rw [ite_eq_right h0] at hI
      obtain ⟨e1, e2⟩ := pow2_scan_end_one bits c hI
      exact ⟨e1, by rw [e2, ite_eq_left (show bits.count true = 1 by omega)]⟩
  | cons b rest ih =>
    intro k hk hdrop c hs hI
    rw [List.length_cons] at hk ⊢
    have hget : bits[k]? = some b := by
      rw [← List.head?_drop, hdrop]; rfl
    have hdrop' : bits.drop (k+1) = rest := by
      rw [← List.tail_drop, hdrop]; rfl
    have hcount : (bits.take (k+1)).count true =
        (bits.take k).count true + (if b = true then 1 else 0) := by
      rw [List.take_add_one, hget]; cases b <;> simp
    rw [pow2_runFrom_succ]
    by_cases h0 : (bits.take k).count true = 0
    · rw [ite_eq_left h0] at hI
      cases b
      · have h1 : (bits.take (k+1)).count true = 0 := by simp [hcount, h0]
        refine ih (k+1) (by omega) hdrop' _ (by omega) ?_
        rw [ite_eq_left h1]
        exact pow2_scan_zero_false bits c k hI hget
      · have h1 : (bits.take (k+1)).count true = 1 := by simp [hcount, h0]
        refine ih (k+1) (by omega) hdrop' _ (by omega) ?_
        rw [ite_eq_right (show ¬ (bits.take (k+1)).count true = 0 by omega)]
        exact pow2_scan_zero_true bits c k hI hget
    · rw [ite_eq_right h0] at hI
      cases b
      · have h1 : (bits.take (k+1)).count true = (bits.take k).count true := by simp [hcount]
        refine ih (k+1) (by omega) hdrop' _ (by omega) ?_
        rw [h1, ite_eq_right h0]
        exact pow2_scan_one_false bits c k hI hget
      · obtain ⟨e1, e2⟩ := pow2_scan_one_true bits c k hI hget
        have h1 : (bits.take (k+1)).count true = (bits.take k).count true + 1 := by
          simp [hcount]
        have hsum : (bits.take (k+1)).count true + (bits.drop (k+1)).count true
            = bits.count true := by
          rw [← List.count_append, List.take_append_drop]
        rw [pow2_runFrom_halt _ e1]
        exact ⟨e1, by rw [e2, ite_eq_right (show ¬ bits.count true = 1 by omega)]⟩
-- ↑ MADE BY AI ↑ --


/-
Utility theorem to prove examples, runs bits length plus two
  to make the TM terminate step of the TMpow2
-/
theorem TMpow2_Correct
    (bits : List Bool) :
    -- bounded by going all the way to LSB, to MSB and accepting
    (TMpow2.runFrom (pow2Cfg bits) (TMpow2_TimeBound bits.length)).output =
      if bits.isEmpty then
        [false]
      else if bits.count true = 1 then
        [true]
      else
        [false] := by
  -- ↓ MADE BY AI ↓ --
  unfold TMpow2_TimeBound
  have hI0 : Pow2Inv bits (pow2Cfg bits) .intro 0 := ⟨rfl, rfl, rfl, rfl⟩
  rcases hl : bits with _ | ⟨b, bs⟩
  · -- empty input: reject immediately
    subst hl
    obtain ⟨e1, e2⟩ := pow2_intro_none [] _ hI0 rfl
    rw [show 2 * ([] : List Bool).length + 3 = 2 + 1 from rfl, pow2_runFrom_add,
      pow2_runFrom_one, pow2_runFrom_halt _ e1, e2]
    rfl
  · subst hl
    -- intro, one step right, one step back onto the LSB
    have h1 := pow2_intro_some _ _ b hI0 (by simp)
    have h2 := pow2_to_lsb_some _ _ b h1 (by simp)
    have h3 : Pow2Inv (b :: bs) (TMpow2.runFrom (pow2Cfg (b :: bs)) 3) .scan_zero 0 :=
      pow2_to_lsb_none _ _ h2
    -- scan from LSB to MSB, then one final step
    obtain ⟨e1, e2⟩ := pow2_phase2 (b :: bs) (b :: bs) 0 (by simp) rfl
      (TMpow2.runFrom (pow2Cfg (b :: bs)) 3) (by simp) (by simpa using h3)
    -- the machine halts early, the remaining steps do nothing
    rw [show 2 * (b :: bs).length + 3 = bs.length + (((b :: bs).length + 1) + 3) by
        simp only [List.length_cons]; omega,
      pow2_runFrom_add, pow2_runFrom_add _ _ 3, pow2_runFrom_halt _ e1, e2]
    simp
  -- ↑ MADE BY AI ↑ --


example : (TMpow2.runFrom pow2Cfg1000 (TMpow2_TimeBound 4)).output = [true] := by
  exact TMpow2_Correct [false, false, false, true]

example : (TMpow2.runFrom pow2Cfg0001 (TMpow2_TimeBound 4)).output = [true] := by
  exact TMpow2_Correct [true, false, false, false]

example : (TMpow2.runFrom pow2Cfg0101 (TMpow2_TimeBound 4)).output = [false] := by
  exact TMpow2_Correct [true, false, true, false]

example : (TMpow2.runFrom pow2CfgZero 5).output = [false] := by
  exact TMpow2_Correct [false]

example : (TMpow2.runFrom pow2CfgOne 5).output = [true] := by
  exact TMpow2_Correct [true]

example : (TMpow2.runFrom pow2CfgEmpty 3).output = [false] := by
  exact TMpow2_Correct []
