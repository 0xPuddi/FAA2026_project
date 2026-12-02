import Cslib
import FAA2026.TM.Components.Succ
import FAA2026.Encoding.Binary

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

-- ↓ MADE BY AI ↓ --

open Relation

abbrev SuccCfg (n : List Bool) := Turing.Cfg 2 Bool TMsucc_States n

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

-- ↑ MADE BY AI ↑ --
