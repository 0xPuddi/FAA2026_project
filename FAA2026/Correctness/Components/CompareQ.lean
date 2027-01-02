import Cslib
import FAA2026.TM.Components.CompareQ

/-!
Correctness examples for TMcompareQ

We model acceptance based on the halting state
-/

set_option linter.style.show false


/-
## Time complexity

Let k be the max binary length of the two numbers.

The machine scans at most k digits to the left
and at most k digits back to the right.

Including the transitions between phases and halting,
the time complexity is O(k), with a bound of 2 * k + 3.
-/

-- upper bound on the no. of transitions
def TMcompareQ_TimeBound (k : ℕ) : ℕ :=
  2 * k + 3


-- when both tapes contain matching binary digits,
-- the machine remains in the comparison phase
theorem TMcompareQ_matching_step
    (work : Fin 2 → Option Bool)
    (b : Bool)
    (h₀ : work 0 = some b)
    (h₁ : work 1 = some b) :
    TMcompareQ_StateTransitions .intro work =
      some .intro := by
  cases b <;>
    simp [TMcompareQ_StateTransitions, h₀, h₁]


-- when both tapes reach a blank cell during comparison,
-- the machine enters the equality return phase
theorem TMcompareQ_equal_step
    (work : Fin 2 → Option Bool)
    (h₀ : work 0 = none)
    (h₁ : work 1 = none) :
    TMcompareQ_StateTransitions .intro work =
      some .eq_right := by
  simp [TMcompareQ_StateTransitions, h₀, h₁]


-- once the equality return phase reaches the blank
-- cell after the LSB, the machine enters is_eq
theorem TMcompareQ_equal_finish
    (work : Fin 2 → Option Bool)
    (h₀ : work 0 = none)
    (h₁ : work 1 = none) :
    TMcompareQ_StateTransitions .eq_right work =
      some .is_eq := by
  simp [TMcompareQ_StateTransitions, h₀, h₁]


-- similarly, the inequality return phase ends
-- when both tape heads reach the blank cell
theorem TMcompareQ_unequal_finish
    (work : Fin 2 → Option Bool)
    (h₀ : work 0 = none)
    (h₁ : work 1 = none) :
    TMcompareQ_StateTransitions .neq_right work =
      some .not_eq := by
  simp [TMcompareQ_StateTransitions, h₀, h₁]


-- both final states halt immediately
theorem TMcompareQ_halt
    (work : Fin 2 → Option Bool) :
    TMcompareQ_StateTransitions .is_eq work = none ∧
    TMcompareQ_StateTransitions .not_eq work = none := by
  simp [TMcompareQ_StateTransitions]


-- if each scan takes at most k transitions,
-- the total execution satisfies the time bound
theorem TMcompareQ_time
    (k leftSteps rightSteps : ℕ)
    (hl : leftSteps ≤ k)
    (hr : rightSteps ≤ k) :
    leftSteps + rightSteps + 3 ≤
      TMcompareQ_TimeBound k := by
  unfold TMcompareQ_TimeBound
  omega


/-
utility TM configuration that prepares the working tape to make
the TMcompareQ start from a proper, as assumed, configuration
-/
def compareQCfg
  -- given a bit configures tapes
  (q_bits : List Bool)
  (n_bits : List Bool) :
  -- constructs initial configuration for TMcompareQ
    Turing.Cfg 2 Bool TMcompareQ_States [] :=
  { Turing.Cfg.init
      (k := 2)
      (Symbol := Bool)
      (State := TMcompareQ_States)
      .intro
      -- skipping input word
      [] with
    workTapes := fun i =>
      -- for worktape 0
      if i = 1 then
        fun pos =>
          -- q, each list element at its position, LSB first
          if 0 < pos then none else q_bits[(-pos).toNat]?
      else
        fun pos =>
          -- n, each list element at its position, LSB first
          if 0 < pos then none else n_bits[(-pos).toNat]?
    -- all tapes start at position 0, first symbol cell
    workTapePos := fun _ => 0
  }


def equalCfg := compareQCfg [true, false, true] [true, false, true]
def differentCfg := compareQCfg [true, true, true] [true, false, true]
def differentLengthCfg := compareQCfg [true, true, true, true, true] [true, true, true]
def differentLength'Cfg := compareQCfg [true, true, true] [true, true, true, true, true]
def emptyCfg := compareQCfg [] []


/-
Helper lemmas and theorems for the TMcompareQ_Correct theorem
-/

-- ↓ MADE BY AI ↓ --
/-- Tape holding a number: LSB at cell `0`, higher bits to the left. -/
def bitTape (bits : List Bool) : ℤ → Option Bool :=
  fun pos => if 0 < pos then none else bits[(-pos).toNat]?

/-- Configuration with both work heads on the same cell `h`. -/
def cmpCfg (q_bits n_bits : List Bool) (s : Option TMcompareQ_States) (h : ℤ) :
    Turing.Cfg 2 Bool TMcompareQ_States [] :=
  { Turing.Cfg.init (k := 2) (Symbol := Bool) (State := TMcompareQ_States) .intro [] with
    state := s
    workTapes := fun i => if i = 1 then bitTape q_bits else bitTape n_bits
    workTapePos := fun _ => h }

/-- The starting configuration is a `cmpCfg`. -/
lemma compareQCfg_eq (q_bits n_bits : List Bool) :
    compareQCfg q_bits n_bits = cmpCfg q_bits n_bits (some .intro) 0 := rfl

/-- The symbols read when both heads are on cell `h`. -/
def cmpRead (q_bits n_bits : List Bool) (h : ℤ) : Fin 2 → Option Bool :=
  fun i => (if i = 1 then bitTape q_bits else bitTape n_bits) h

/-- Length of the common prefix, starting from the LSB. -/
def matchLen : List Bool → List Bool → ℕ
  | a :: as, b :: bs => if a = b then matchLen as bs + 1 else 0
  | _, _ => 0

lemma matchLen_le_min (q n : List Bool) : matchLen q n ≤ min q.length n.length := by
  induction q generalizing n with
  | nil => simp [matchLen]
  | cons a as ih =>
    cases n with
    | nil => simp [matchLen]
    | cons b bs =>
      have := ih bs
      simp only [matchLen, List.length_cons]
      split <;> omega

/-- Below `matchLen`, both lists hold the same bit. -/
lemma bits_before_matchLen (q n : List Bool) (i : ℕ) (hi : i < matchLen q n) :
    ∃ b, q[i]? = some b ∧ n[i]? = some b := by
  induction q generalizing n i with
  | nil => simp [matchLen] at hi
  | cons a as ih =>
    cases n with
    | nil => simp [matchLen] at hi
    | cons b bs =>
      by_cases hab : a = b
      · subst hab
        cases i with
        | zero => exact ⟨a, by simp, by simp⟩
        | succ i =>
          have hi' : i < matchLen as bs := by
            simp [matchLen] at hi
            omega
          simpa using ih bs i hi'
      · simp [matchLen, hab] at hi

/-- At `matchLen`, the reads agree only if the lists are equal (both blank). -/
lemma bits_at_matchLen (q n : List Bool)
    (h : q[matchLen q n]? = n[matchLen q n]?) :
    q = n ∧ q[matchLen q n]? = none := by
  induction q generalizing n with
  | nil =>
    cases n with
    | nil => simp
    | cons b bs => simp [matchLen] at h
  | cons a as ih =>
    cases n with
    | nil => simp [matchLen] at h
    | cons b bs =>
      by_cases hab : a = b
      · subst hab
        have e : matchLen (a :: as) (a :: bs) = matchLen as bs + 1 := by
          simp [matchLen]
        rw [e] at h ⊢
        simp only [List.getElem?_cons_succ] at h ⊢
        obtain ⟨h1, h2⟩ := ih bs h
        exact ⟨by rw [h1], h2⟩
      · simp [matchLen, hab] at h

lemma cmpRead_zero (q n : List Bool) (i : ℕ) :
    cmpRead q n (-(i : ℤ)) 0 = n[i]? := by
  have h : ¬ (0 : ℤ) < -(i : ℤ) := by omega
  show bitTape n (-(i : ℤ)) = n[i]?
  simp only [bitTape, h, ite_false, Int.neg_neg, Int.toNat_natCast]

lemma cmpRead_one (q n : List Bool) (i : ℕ) :
    cmpRead q n (-(i : ℤ)) 1 = q[i]? := by
  have h : ¬ (0 : ℤ) < -(i : ℤ) := by omega
  show bitTape q (-(i : ℤ)) = q[i]?
  simp only [bitTape, h, ite_false, Int.neg_neg, Int.toNat_natCast]

/-- One step of the machine, expressed on `cmpCfg`. -/
lemma step_cmpCfg (q n : List Bool) (s : TMcompareQ_States)
    (s' : Option TMcompareQ_States) (h : ℤ) (d : SignType)
    (hw : TMcompareQ_WorktapeTransitions s (cmpRead q n h) = fun _ => (none, d))
    (hs : TMcompareQ_StateTransitions s (cmpRead q n h) = s') :
    TMcompareQ.step (cmpCfg q n (some s) h) = cmpCfg q n s' (h + (d : ℤ)) := by
  have hr : (cmpCfg q n (some s) h).workTapeSymbols = cmpRead q n h := rfl
  rw [Turing.MultiTapeTM.step_of_state (q := s) rfl]
  unfold TMcompareQ
  rw [Turing.MultiTapeTM.tr_ofTr, hr]
  apply Turing.Cfg.ext
  · exact hs
  · exact Turing.moveInputPos_zero (cmpCfg q n (some s) h).inputPos
  · funext i
    simp [Turing.Action.apply, TMcompareQ_TransitionFunction, hw, cmpCfg]
  · funext i
    simp [Turing.Action.apply, TMcompareQ_TransitionFunction, hw, cmpCfg]
  · simp [Turing.Action.apply, TMcompareQ_TransitionFunction, cmpCfg,
      Turing.Cfg.init]

/-- Phase 1: scan left over the matching bits. -/
lemma scan_left (q n : List Bool) (k : ℕ) (hk : k ≤ matchLen q n) :
    TMcompareQ.step^[k] (cmpCfg q n (some .intro) 0) =
      cmpCfg q n (some .intro) (-(k : ℤ)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    obtain ⟨b, hq, hn⟩ := bits_before_matchLen q n k (by omega)
    have h0 : cmpRead q n (-(k : ℤ)) 0 = some b := by rw [cmpRead_zero, hn]
    have h1 : cmpRead q n (-(k : ℤ)) 1 = some b := by rw [cmpRead_one, hq]
    rw [step_cmpCfg q n .intro (some .intro) (-(k : ℤ)) .neg
      (by cases b <;> simp [TMcompareQ_WorktapeTransitions, h0, h1])
      (by cases b <;> simp [TMcompareQ_StateTransitions, h0, h1])]
    congr 1
    have hd : ((SignType.neg : SignType) : ℤ) = -1 := rfl
    rw [hd]; omega

/-- Phase 2: at the first difference, or past both numbers, turn around. -/
lemma turn_step (q n : List Bool) :
    TMcompareQ.step (cmpCfg q n (some .intro) (-(matchLen q n : ℤ))) =
      cmpCfg q n (some (if q = n then .eq_right else .neq_right))
        (-(matchLen q n : ℤ) + 1) := by
  have h0 := cmpRead_zero q n (matchLen q n)
  have h1 := cmpRead_one q n (matchLen q n)
  apply step_cmpCfg q n .intro _ _ .pos
  all_goals
    by_cases e : q = n
    · subst e
      have hb := (bits_at_matchLen q q rfl).2
      rw [hb] at h0 h1
      simp [TMcompareQ_WorktapeTransitions, TMcompareQ_StateTransitions, h0, h1]
    · have hne : q[matchLen q n]? ≠ n[matchLen q n]? :=
        fun h => e (bits_at_matchLen q n h).1
      revert hne h0 h1
      generalize q[matchLen q n]? = x
      generalize n[matchLen q n]? = y
      intro h0 h1 hne
      rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;>
        simp [TMcompareQ_WorktapeTransitions, TMcompareQ_StateTransitions,
          h0, h1, e] at hne ⊢

/-- Phase 3: scan right over the matching bits, keeping the verdict. -/
lemma scan_right (q n : List Bool) (s : TMcompareQ_States)
    (hs : s = .eq_right ∨ s = .neq_right)
    (j : ℕ) (hj : j ≤ matchLen q n) :
    TMcompareQ.step^[j] (cmpCfg q n (some s) (-(matchLen q n : ℤ) + 1)) =
      cmpCfg q n (some s) (-(matchLen q n : ℤ) + 1 + (j : ℤ)) := by
  induction j with
  | zero =>
    rw [Int.natCast_zero, Int.add_zero]
    rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    obtain ⟨b, hq, hn⟩ :=
      bits_before_matchLen q n (matchLen q n - 1 - j) (by omega)
    have hp : -(matchLen q n : ℤ) + 1 + (j : ℤ) =
        -((matchLen q n - 1 - j : ℕ) : ℤ) := by omega
    have h0 : cmpRead q n (-(matchLen q n : ℤ) + 1 + (j : ℤ)) 0 = some b := by
      rw [hp, cmpRead_zero, hn]
    have h1 : cmpRead q n (-(matchLen q n : ℤ) + 1 + (j : ℤ)) 1 = some b := by
      rw [hp, cmpRead_one, hq]
    rw [step_cmpCfg q n s (some s) _ .pos
      (by rcases hs with rfl | rfl <;>
            simp [TMcompareQ_WorktapeTransitions, h0, h1])
      (by rcases hs with rfl | rfl <;>
            simp [TMcompareQ_StateTransitions, h0, h1])]
    congr 1
    have hd : ((SignType.pos : SignType) : ℤ) = 1 := rfl
    rw [hd]; omega

/-- Phase 4: on the blank cell right of the LSB, emit the verdict. -/
lemma finish_step (q n : List Bool) :
    (TMcompareQ.step
      (cmpCfg q n (some (if q = n then .eq_right else .neq_right)) 1)).state =
      some (if q = n then .is_eq else .not_eq) := by
  have h0 : cmpRead q n 1 0 = none := by simp [cmpRead, bitTape]
  have h1 : cmpRead q n 1 1 = none := by simp [cmpRead, bitTape]
  rw [step_cmpCfg q n _ (some (if q = n then .is_eq else .not_eq)) 1 .neg
    (by split <;> simp [TMcompareQ_WorktapeTransitions, h0, h1])
    (by split <;> simp [TMcompareQ_StateTransitions, h0, h1])]
  rfl

/-- Exact running time until the verdict state is reached. -/
lemma runFrom_matchLen (q n : List Bool) :
    (TMcompareQ.runFrom (compareQCfg q n) (2 + 2 * matchLen q n)).state =
      some (if q = n then .is_eq else .not_eq) := by
  have ht : 2 + 2 * matchLen q n =
      1 + (matchLen q n + (1 + matchLen q n)) := by omega
  have hsplit : ∀ c : Turing.Cfg 2 Bool TMcompareQ_States [],
      TMcompareQ.step^[2 + 2 * matchLen q n] c =
        TMcompareQ.step^[1] (TMcompareQ.step^[matchLen q n]
          (TMcompareQ.step^[1] (TMcompareQ.step^[matchLen q n] c))) := by
    intro c
    rw [ht, Function.iterate_add_apply, Function.iterate_add_apply,
      Function.iterate_add_apply]
  have one : ∀ c : Turing.Cfg 2 Bool TMcompareQ_States [],
      TMcompareQ.step^[1] c = TMcompareQ.step c := fun _ => rfl
  unfold Turing.MultiTapeTM.runFrom
  rw [compareQCfg_eq, hsplit, scan_left q n _ (Nat.le_refl _), one (cmpCfg _ _ _ _), turn_step,
    scan_right q n _ (by by_cases e : q = n <;> simp [e]) _ (Nat.le_refl _), one (cmpCfg _ _ _ _)]
  have hpos : -(matchLen q n : ℤ) + 1 + (matchLen q n : ℤ) = 1 := by omega
  rw [hpos]
  exact finish_step q n
-- ↑ MADE BY AI ↑ --


/-
Termination and final state output proof
-/
theorem TMcompareQ_Correct
  (q_bits n_bits : List Bool) :
    -- because for strings that differ in a bit before
    -- the end, it will take less than the bound, because
    -- otherwise the state slips to none and it is not
    -- is_eq nor not_eq
    ∃ t ≤ 2 + 2 * min q_bits.length n_bits.length,
    (TMcompareQ.runFrom
      (compareQCfg q_bits n_bits)
      -- as we assume we are LSB for both
      -- we will move left at max the smallest one
      -- then go back, add one for one step left outside
      -- their length, one right for setting back heads to LSB
      t).state =
      if q_bits == n_bits then
        -- then it terminates in is_eq
        some TMcompareQ_States.is_eq
      else
        -- then it terminates in not_eq
        some TMcompareQ_States.not_eq := by
    -- ↓ MADE BY AI ↓ --
  refine ⟨2 + 2 * matchLen q_bits n_bits, ?_, ?_⟩
  · have := matchLen_le_min q_bits n_bits
    omega
  · rw [runFrom_matchLen]
    by_cases e : q_bits = n_bits <;> simp [e]
    -- ↑ MADE BY AI ↑ --

-- same as before, we cant use min othwerise we end up with state none
def compareQSteps (q_bits n_bits : List Bool) : ℕ :=
  2 + 2 * matchLen q_bits n_bits

-- to make sure we get the right number of steps
#eval compareQSteps [true, false, true] [true, false, true]
#eval compareQSteps [true, true, true] [true, false, true]
#eval compareQSteps [true, true, true, true, true] [true, true, true]
#eval compareQSteps [] []

-- run TMcompareQ with configuration of equal strings and for
--  enough, fixed steps
example : (TMcompareQ.runFrom equalCfg 8).state = some TMcompareQ_States.is_eq := by
  -- ↓ MADE BY AI ↓ --
  have h := runFrom_matchLen [true, false, true] [true, false, true]
  have hm : matchLen [true, false, true] [true, false, true] = 3 := by simp [matchLen]
  rw [hm] at h
  simpa [equalCfg] using h
  -- ↑ MADE BY AI ↑ --

-- run TMcompareQ with configuration of different strings and for
--  enough, fixed steps
example : (TMcompareQ.runFrom differentCfg 4).state = some TMcompareQ_States.not_eq := by
  -- ↓ MADE BY AI ↓ --
  have h := runFrom_matchLen [true, true, true] [true, false, true]
  have hm : matchLen [true, true, true] [true, false, true] = 1 := by simp [matchLen]
  rw [hm] at h
  simpa [differentCfg] using h
  -- ↑ MADE BY AI ↑ --

example : (TMcompareQ.runFrom differentLengthCfg 8).state = some TMcompareQ_States.not_eq := by
  -- ↓ MADE BY AI ↓ --
  have h := runFrom_matchLen [true, true, true, true, true] [true, true, true]
  have hm : matchLen [true, true, true, true, true] [true, true, true] = 3 := by simp [matchLen]
  rw [hm] at h
  simpa [differentLengthCfg] using h
  -- ↑ MADE BY AI ↑ --

example : (TMcompareQ.runFrom differentLength'Cfg 8).state = some TMcompareQ_States.not_eq := by
  -- ↓ MADE BY AI ↓ --
  have h := runFrom_matchLen [true, true, true] [true, true, true, true, true]
  have hm : matchLen [true, true, true] [true, true, true, true, true] = 3 := by simp [matchLen]
  rw [hm] at h
  simpa [differentLength'Cfg] using h
  -- ↑ MADE BY AI ↑ --

example : (TMcompareQ.runFrom emptyCfg 2).state = some TMcompareQ_States.is_eq := by
  -- ↓ MADE BY AI ↓ --
  have h := runFrom_matchLen [] []
  have hm : matchLen [] [] = 0 := by simp [matchLen]
  rw [hm] at h
  simpa [emptyCfg] using h
  -- ↑ MADE BY AI ↑ --
