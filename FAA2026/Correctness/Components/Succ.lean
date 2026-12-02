import Cslib
import FAA2026.TM.Components.Succ

/-!
TMsucc correctness theorems and proofs
-/

def cfg0
  (n : List Bool)
  (tape0 : ℤ → Option Bool) :
    Turing.Cfg 2 Bool TMsucc_States n where
  state       := some TMsucc_States.intro
  inputPos    := 1
  workTapes   := ![tape0, fun _ => none]
  workTapePos := ![1, 1]
  output      := []

def cfgH
  (n : List Bool)
  (tape0 : ℤ → Option Bool) :
    Turing.Cfg 2 Bool TMsucc_States n where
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

abbrev SuccCfg (n : List Bool) := Turing.Cfg 2 Bool TMsucc_States n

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
