import Cslib

/-!
This TM increments Worktape 0 by one and moves the input head one to the right.
When the TM reaches halt state, the head of worktape 0 is on the LSB. i.e. on the right.
-/

inductive TMStates_succ where
| intro
| incr
| reset
| halt
deriving DecidableEq

def work_succ
  (s : TMStates_succ)
  (work : Fin 2 → Option Bool) :
    Fin 2 → (Option (Option Bool)) × SignType :=
  match s, work 0 with
  | .intro, _ =>
    fun _ => (none, SignType.zero)
  | .incr, some true =>
    fun k =>
      if k = 0 then
        (some (some false), SignType.neg)
      else
        (none, SignType.zero)
  | .incr, _ =>
    fun k =>
      if k = 0 then
        (some (some true), SignType.zero)
      else
        (none, SignType.zero)
  | .reset, none =>
    fun k => (
      none,
      if k = 0 then
        SignType.neg
      else
        SignType.zero
    )
  | .reset, _ => fun k => (
      none,
      if k = 0 then
        SignType.pos
      else
        SignType.zero
    )
  | .halt, _ => fun _ =>(
      none,
      SignType.zero
    )

def determine_next_move_succ
  (s : TMStates_succ)
  (work : Fin 2 → Option Bool) :
    Option TMStates_succ :=
  match s, work 0 with
  | .intro, _ => TMStates_succ.incr
  | .incr, some true => TMStates_succ.incr
  | .incr, _ => TMStates_succ.reset
  | .reset, none => TMStates_succ.halt
  | .reset, _ => TMStates_succ.reset
  | .halt, _ => none

def trans_fun_succ
  (s : TMStates_succ)
  (_input : Option Bool)
  (work : Fin 2 → Option Bool) :
    Turing.Action 2 Bool TMStates_succ :=
  {
    inputTape := if s = TMStates_succ.intro then SignType.pos else SignType.zero
    workTapes := work_succ s work
    output := none
    state := determine_next_move_succ s work
  }

def TMsucc : Turing.MultiTapeTM 2 Bool TMStates_succ :=
  Turing.MultiTapeTM.ofTr .intro trans_fun_succ


def cfg0
  (n : List Bool)
  (tape0 : ℤ → Option Bool) :
    Turing.Cfg 2 Bool TMStates_succ n where
  state       := some TMStates_succ.intro
  inputPos    := 1
  workTapes   := ![tape0, fun _ => none]
  workTapePos := ![1, 1]
  output      := []

def cfgH
  (n : List Bool)
  (tape0 : ℤ → Option Bool) :
    Turing.Cfg 2 Bool TMStates_succ n where
  state       := none
  inputPos    := 1
  workTapes   := ![tape0, fun _ => none]
  workTapePos := ![1, 1]
  output      := []

-- trivial proof
theorem succ_correct_zero_steps (n : List Bool) (q : ℤ → Option Bool) :
    Relation.RelatesInSteps (fun c c' => (c, c') ∈ TMsucc.stepRel n) (cfg0 n q) (cfg0 n q) 0 := by
  constructor

-- The following is done AI slop:

open Relation

abbrev SuccCfg (n : List Bool) := Turing.Cfg 2 Bool TMStates_succ n

/-- binary digits of `q`, least significant first -/
def toBits : ℕ → List Bool
  | 0 => []
  | q + 1 => ((q + 1) % 2 == 1) :: toBits ((q + 1) / 2)
decreasing_by omega

/-- LSB at cell 1 (under the start head), higher bits at cells 0, -1, … -/
def natToTape (q : ℕ) : ℤ → Option Bool :=
  fun i => if i ≤ 1 then (toBits q)[(1 - i).toNat]? else none

lemma natToTape_head {q : ℕ} (hq : q ≠ 0) : natToTape q 1 ≠ none := by
  cases q with
  | zero => contradiction
  | succ p => simp [natToTape, toBits]

/-- Partial correctness of the increment routine. -/
theorem succ_correct (n : List Bool) (q : ℕ) :
    ∀ (t : ℕ) (d : SuccCfg n),
      RelatesInSteps (fun c c' => (c, c') ∈ TMsucc.stepRel n) (cfg0 n (natToTape q)) d t →
      d.state = none →
      d.workTapes 0 = natToTape (q + 1) := by
  -- The carry phase produces the successor tape. The reset phase only moves the head.
  sorry
