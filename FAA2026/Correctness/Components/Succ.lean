import Cslib
import FAA2026.TM.Components.Succ

/-!
Correctness examples for TMsucc

We model acceptance by ensuring that the final tape result is the
  successor of the starting number
-/


/-
Utility TM configuration that prepares the working tape to make
  the TMsucc start from a proper configuration, as assumed
-/
def succCfg
  -- worktape to work on
  (t : Fin 2)
  -- bits of number to increase
  (bits : List Bool) :
    Turing.Cfg 2 Bool TMsucc_States [] :=
  { Turing.Cfg.init
      (k := 2)
      (Symbol := Bool)
      (State := TMsucc_States)
      .intro
      [] with
    workTapes := fun i =>
      if i = t then
        fun pos => if pos < 0 then none else bits[pos.toNat]?
      else
        fun _ => none
    -- we move, as assumed by the MT, the head to the LSB bit
    workTapePos := fun i => if i = t then bits.length - 1 else 0
  }


def succCfg1000 := succCfg 0 [true, false, false, false]
def succCfg0001 := succCfg 0 [false, false, false, true]
def succCfg0101 := succCfg 0 [false, true, false, true]
def succCfg111 := succCfg 0 [true, true, true]
def succCfgZero := succCfg 0 [false]
-- should write one
def succCfgEmpty := succCfg 0 []


/-
Binary successor

Then we need to reverse it based on how we lay down bits in the configuration
-/
def succReverse : List Bool → List Bool
  | [] => [true]
  | false :: r => true :: r
  | true :: r => false :: succReverse r

#eval succReverse [false]
#eval succReverse [true, false, false, false]

/-
Given the bits as we represent them [true, false, ..] it returns
  each bit as is, or none signifying that it is the empty cell.
  Emulating a complete tape
-/
def emulateTape
  (lsb : List Bool)
  (h : ℤ) :
    ℤ → Option Bool :=
  fun pos => if pos ≤ h then lsb[(h - pos).toNat]? else none

#eval emulateTape [false, true] 0 0
#eval emulateTape [false, true] 0 (-1)
#eval emulateTape [false, true] 0 (-2)

-- ↓ MADE BY AI ↓ --
-- effect of one step on the state and on worktape t
theorem TMsucc_step
    (t : Fin 2)
    (cfg : Turing.Cfg 2 Bool TMsucc_States [])
    (s : TMsucc_States)
    (hs : cfg.state = some s) :
    let next := (TMsucc t).step cfg
    let action := TMsucc_WorktapeTransitions t s cfg.workTapeSymbols t
    next.state = TMsucc_StateTransitions t s cfg.workTapeSymbols ∧
    next.workTapePos t = cfg.workTapePos t + (action.2 : ℤ) ∧
    next.workTapes t =
      match action.1 with
      | none => cfg.workTapes t
      | some x => Function.update (cfg.workTapes t) (cfg.workTapePos t) x := by
  rw [Turing.MultiTapeTM.step_of_state hs]
  simp only [TMsucc, Turing.MultiTapeTM.tr_ofTr]
  refine ⟨rfl, rfl, ?_⟩
  simp only [Turing.Action.apply, TMsucc_TransitionFunction]
  cases (TMsucc_WorktapeTransitions t s cfg.workTapeSymbols t).1 <;> rfl


-- carry phase: add one, moving from the LSB towards the MSB
theorem TMsucc_carry_phase (t : Fin 2) (r : List Bool) :
    ∀ cfg : Turing.Cfg 2 Bool TMsucc_States [],
    cfg.state = some .incr →
    (∀ i : ℕ, cfg.workTapes t (cfg.workTapePos t - i) = r[i]?) →
    ∃ c ≤ r.length,
      let next := (TMsucc t).step^[c + 1] cfg
      next.state = some .reset ∧
      next.workTapePos t = cfg.workTapePos t - c ∧
      (∀ i : ℕ, next.workTapes t (cfg.workTapePos t - i) = (succReverse r)[i]?) ∧
      (∀ p, cfg.workTapePos t < p → next.workTapes t p = cfg.workTapes t p) ∧
      (∀ i : ℕ, i ≤ c → next.workTapes t (cfg.workTapePos t - i) ≠ none) := by
  induction r with
  | nil =>
    intro cfg hs hT
    have h0 : cfg.workTapeSymbols t = none := by
      simpa [Turing.Cfg.workTapeSymbols] using hT 0
    obtain ⟨hstate, hpos, htape⟩ := TMsucc_step t cfg _ hs
    simp only [TMsucc_StateTransitions, h0, TMsucc_WorktapeTransitions, ↓reduceIte,
      SignType.zero_eq_zero, SignType.coe_zero, add_zero] at hstate hpos htape
    refine ⟨0, by simp, ?_⟩
    simp only [Nat.zero_add, Function.iterate_one, Nat.cast_zero, sub_zero]
    refine ⟨hstate, hpos, ?_, ?_, ?_⟩
    · intro i
      rw [htape]
      cases i with
      | zero => simp [succReverse]
      | succ i =>
        rw [Function.update_of_ne (by omega), hT]
        simp [succReverse]
    · intro p hp
      rw [htape, Function.update_of_ne (by omega)]
    · intro i hi
      obtain rfl : i = 0 := by omega
      simp [htape]
  | cons b r ih =>
    intro cfg hs hT
    have h0 : cfg.workTapeSymbols t = some b := by
      simpa [Turing.Cfg.workTapeSymbols] using hT 0
    obtain ⟨hstate, hpos, htape⟩ := TMsucc_step t cfg _ hs
    cases b with
    | false =>
      simp only [TMsucc_StateTransitions, h0, TMsucc_WorktapeTransitions, ↓reduceIte,
        SignType.zero_eq_zero, SignType.coe_zero, add_zero] at hstate hpos htape
      refine ⟨0, by simp, ?_⟩
      simp only [Nat.zero_add, Function.iterate_one, Nat.cast_zero, sub_zero]
      refine ⟨hstate, hpos, ?_, ?_, ?_⟩
      · intro i
        rw [htape]
        cases i with
        | zero => simp [succReverse]
        | succ i =>
          rw [Function.update_of_ne (by omega), hT]
          simp [succReverse]
      · intro p hp
        rw [htape, Function.update_of_ne (by omega)]
      · intro i hi
        obtain rfl : i = 0 := by omega
        simp [htape]
    | true =>
      simp only [TMsucc_StateTransitions, h0, TMsucc_WorktapeTransitions, ↓reduceIte,
        SignType.neg_eq_neg_one, SignType.coe_neg, SignType.coe_one,
        Int.reduceNeg] at hstate hpos htape
      rw [← sub_eq_add_neg] at hpos
      have hT1 : ∀ i : ℕ, ((TMsucc t).step cfg).workTapes t
          (((TMsucc t).step cfg).workTapePos t - i) = r[i]? := by
        intro i
        rw [htape, hpos, Function.update_of_ne (by omega),
          show cfg.workTapePos t - 1 - (i : ℤ)
            = cfg.workTapePos t - ((i + 1 : ℕ) : ℤ) by omega, hT]
        simp
      obtain ⟨c, hc, hstate', hpos', hbits, hkeep, hne⟩ := ih _ hstate hT1
      rw [hpos] at hpos' hbits hkeep hne
      refine ⟨c + 1, by simpa using hc, ?_⟩
      simp only [Function.iterate_succ_apply _ (c + 1)]
      have hh : ((TMsucc t).step^[c + 1] ((TMsucc t).step cfg)).workTapes t
          (cfg.workTapePos t) = some false := by
        rw [hkeep _ (by omega), htape]
        simp
      refine ⟨hstate', by omega, ?_, ?_, ?_⟩
      · intro i
        cases i with
        | zero => simpa [succReverse] using hh
        | succ i =>
          rw [show cfg.workTapePos t - ((i + 1 : ℕ) : ℤ)
              = cfg.workTapePos t - 1 - (i : ℤ) by omega, hbits]
          simp [succReverse]
      · intro p hp
        rw [hkeep p (by omega), htape, Function.update_of_ne (by omega)]
      · intro i hi
        cases i with
        | zero => simp only [Nat.cast_zero, sub_zero, hh, ne_eq, reduceCtorEq,
            not_false_eq_true]
        | succ i =>
          rw [show cfg.workTapePos t - ((i + 1 : ℕ) : ℤ)
              = cfg.workTapePos t - 1 - (i : ℤ) by omega]
          exact hne i (by omega)


-- reset phase: move the head back to the LSB and halt
theorem TMsucc_reset_phase (t : Fin 2) (h : ℤ) (c : ℕ) :
    ∀ cfg : Turing.Cfg 2 Bool TMsucc_States [],
    cfg.state = some .reset →
    cfg.workTapePos t = h - c →
    cfg.workTapes t (h + 1) = none →
    (∀ i : ℕ, i ≤ c → cfg.workTapes t (h - i) ≠ none) →
    let final := (TMsucc t).step^[c + 3] cfg
    final.state = none ∧
    final.workTapePos t = h ∧
    final.workTapes t = cfg.workTapes t := by
  -- on a non blank cell, move right
  have right : ∀ cfg : Turing.Cfg 2 Bool TMsucc_States [],
      cfg.state = some .reset →
      cfg.workTapes t (cfg.workTapePos t) ≠ none →
      let next := (TMsucc t).step cfg
      next.state = some .reset ∧
      next.workTapePos t = cfg.workTapePos t + 1 ∧
      next.workTapes t = cfg.workTapes t := by
    intro cfg hs hne
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
    replace hb : cfg.workTapeSymbols t = some b := hb
    have step := TMsucc_step t cfg _ hs
    simpa [TMsucc_StateTransitions, TMsucc_WorktapeTransitions, hb] using step
  induction c with
  | zero =>
    intro cfg hs hpos hblank hne
    simp only [Nat.cast_zero, sub_zero] at hpos
    -- right, onto the blank cell
    obtain ⟨s1, p1, w1⟩ := right cfg hs (by simpa [hpos] using hne 0 le_rfl)
    rw [hpos] at p1
    -- left, back onto the LSB
    have h1 : ((TMsucc t).step cfg).workTapeSymbols t = none := by
      simp [Turing.Cfg.workTapeSymbols, p1, w1, hblank]
    obtain ⟨s2, p2, w2⟩ := TMsucc_step t _ _ s1
    simp only [TMsucc_StateTransitions, h1, TMsucc_WorktapeTransitions, ↓reduceIte,
      SignType.neg_eq_neg_one, SignType.coe_neg, SignType.coe_one, Int.reduceNeg] at s2 p2 w2
    -- halt
    obtain ⟨s3, p3, w3⟩ := TMsucc_step t _ _ s2
    simp only [TMsucc_StateTransitions, TMsucc_WorktapeTransitions, SignType.zero_eq_zero,
      SignType.coe_zero, add_zero] at s3 p3 w3
    simp only [Nat.zero_add, Function.iterate_succ_apply, Function.iterate_zero_apply]
    refine ⟨s3, ?_, ?_⟩
    · rw [p3, p2, p1]
      omega
    · rw [w3, w2, w1]
  | succ c ih =>
    intro cfg hs hpos hblank hne
    obtain ⟨s1, p1, w1⟩ := right cfg hs (by rw [hpos]; exact hne _ le_rfl)
    have result := ih _ s1 (by omega) (by rwa [w1])
      (fun i hi => by rw [w1]; exact hne i (by omega))
    rw [w1] at result
    rw [show c + 1 + 3 = (c + 3) + 1 by omega]
    simpa only [Function.iterate_succ_apply] using result
-- ↑ MADE BY AI ↑ --


/-
TMsucc halts within the time bound defined in Succ.lean, leaving
  with its LSB (and the head) where the old LSB was.
-/
theorem TMsucc_correct
  (t : Fin 2)
  (bits : List Bool) :
    ∃ n ≤ TMsucc_TimeBound bits.length,
      let final := (TMsucc t).runFrom (succCfg t bits) n
      -- left at none because we concatenate with .seq to the
      final.state = none ∧
      -- then the final wroktape, holds successor of bits in reverse
      --  it is comparing final working tape: ℤ → Option Symbol
      --  and emulated tape of emulateTape
      final.workTapes t = emulateTape (succReverse bits.reverse) (bits.length - 1) ∧
      -- additionally head should be at LSB
      final.workTapePos t = bits.length - 1 := by
  -- ↓ MADE BY AI ↓ --
  set h : ℤ := bits.length - 1 with hh
  have hpos : (succCfg t bits).workTapePos t = h := by
    simp [succCfg, hh]
  -- the initial tape, read starting from the LSB
  have htape : (succCfg t bits).workTapes t = emulateTape bits.reverse h := by
    funext p
    simp only [succCfg, ↓reduceIte, emulateTape]
    by_cases h0 : p < 0
    · rw [ite_eq_left h0]
      split
      · rw [eq_comm, List.getElem?_eq_none_iff, List.length_reverse]
        omega
      · rfl
    · rw [ite_eq_right h0]
      split
      · rw [List.getElem?_reverse (by omega)]
        congr 1
        omega
      · rw [List.getElem?_eq_none_iff]
        omega
  -- intro step
  obtain ⟨s1, p1, w1⟩ := TMsucc_step t (succCfg t bits) .intro rfl
  simp only [TMsucc_StateTransitions, TMsucc_WorktapeTransitions, SignType.zero_eq_zero,
    SignType.coe_zero, add_zero] at s1 p1 w1
  rw [hpos] at p1
  rw [htape] at w1
  -- carry phase
  obtain ⟨c, hc, s2, p2, hbits, hkeep, hne⟩ :=
    TMsucc_carry_phase t bits.reverse _ s1 (fun i => by simp [w1, p1, emulateTape])
  rw [p1] at p2 hbits hkeep hne
  -- reset phase
  obtain ⟨s3, p3, w3⟩ := TMsucc_reset_phase t h c _ s2 p2
    (by rw [hkeep _ (by omega), w1]; simp [emulateTape]) hne
  have run : (TMsucc t).runFrom (succCfg t bits) ((c + 3) + (c + 1) + 1)
      = (TMsucc t).step^[c + 3]
          ((TMsucc t).step^[c + 1] ((TMsucc t).step (succCfg t bits))) := by
    unfold Turing.MultiTapeTM.runFrom
    rw [Function.iterate_succ_apply, Function.iterate_add_apply]
  refine ⟨(c + 3) + (c + 1) + 1, ?_, ?_⟩
  · rw [List.length_reverse] at hc
    unfold TMsucc_TimeBound
    omega
  · simp only [run]
    refine ⟨s3, ?_, p3⟩
    rw [w3]
    funext p
    unfold emulateTape
    split
    · rw [← hbits]
      congr 1
      omega
    · rw [hkeep p (by omega), w1]
      simp only [emulateTape]
      rw [ite_eq_right (by omega)]
  -- ↑ MADE BY AI ↑ --



example :
  -- at least 13 steps
  ∃ n ≤ 13,
    -- running with 1000
    ((TMsucc 0).runFrom succCfg1000 n).state = none ∧
    -- that the tape at each psotion
    ∀ pos : ℤ,
      ((TMsucc 0).runFrom succCfg1000 n).workTapes 0 pos =
        -- holds 1001 on tape
        -- first true is at h position of 0, so head is at 3
        emulateTape [true, false, false, true] 3 pos := by
  -- ↓ MADE BY AI ↓ --
  unfold succCfg1000
  obtain ⟨n, hn, hstate, htape, -⟩ := TMsucc_correct 0 [true, false, false, false]
  exact ⟨n, hn, hstate, fun pos => congrFun htape pos⟩
  -- ↑ MADE BY AI ↑ --

example :
  ∃ n ≤ 13,
    ((TMsucc 0).runFrom succCfg0001 n).state = none ∧
    ∀ pos : ℤ,
      ((TMsucc 0).runFrom succCfg0001 n).workTapes 0 pos =
        emulateTape [false, true, false, false] 3 pos := by
  -- ↓ MADE BY AI ↓ --
  unfold succCfg0001
  obtain ⟨n, hn, hstate, htape, -⟩ := TMsucc_correct 0 [false, false, false, true]
  exact ⟨n, hn, hstate, fun pos => congrFun htape pos⟩
  -- ↑ MADE BY AI ↑ --

example :
  ∃ n ≤ 13,
    ((TMsucc 0).runFrom succCfg0101 n).state = none ∧
    ∀ pos : ℤ,
      ((TMsucc 0).runFrom succCfg0101 n).workTapes 0 pos =
        emulateTape [false, true, true, false] 3 pos := by
  -- ↓ MADE BY AI ↓ --
  unfold succCfg0101
  obtain ⟨n, hn, hstate, htape, -⟩ := TMsucc_correct 0 [false, true, false, true]
  exact ⟨n, hn, hstate, fun pos => congrFun htape pos⟩
  -- ↑ MADE BY AI ↑ --

example :
  ∃ n ≤ 11,
    ((TMsucc 0).runFrom succCfg111 n).state = none ∧
    ∀ pos : ℤ,
      ((TMsucc 0).runFrom succCfg111 n).workTapes 0 pos =
        emulateTape [false, false, false, true] 2 pos := by
  -- ↓ MADE BY AI ↓ --
  unfold succCfg111
  obtain ⟨n, hn, hstate, htape, -⟩ := TMsucc_correct 0 [true, true, true]
  exact ⟨n, hn, hstate, fun pos => congrFun htape pos⟩
  -- ↑ MADE BY AI ↑ --

example :
  ∃ n ≤ 7,
    ((TMsucc 0).runFrom succCfgZero n).state = none ∧
    ∀ pos : ℤ,
      ((TMsucc 0).runFrom succCfgZero n).workTapes 0 pos =
        emulateTape [true] 0 pos := by
  -- ↓ MADE BY AI ↓ --
  unfold succCfgZero
  obtain ⟨n, hn, hstate, htape, -⟩ := TMsucc_correct 0 [false]
  exact ⟨n, hn, hstate, fun pos => congrFun htape pos⟩
  -- ↑ MADE BY AI ↑ --

example :
  ∃ n ≤ 5,
    ((TMsucc 0).runFrom succCfgEmpty n).state = none ∧
    ∀ pos : ℤ,
      ((TMsucc 0).runFrom succCfgEmpty n).workTapes 0 pos =
        emulateTape [true] (-1) pos := by
  -- ↓ MADE BY AI ↓ --
  unfold succCfgEmpty
  obtain ⟨n, hn, hstate, htape, -⟩ := TMsucc_correct 0 []
  exact ⟨n, hn, hstate, fun pos => congrFun htape pos⟩
  -- ↑ MADE BY AI ↑ --
