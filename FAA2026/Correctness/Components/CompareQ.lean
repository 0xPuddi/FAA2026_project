import Cslib
import FAA2026.TM.Components.CompareQ

/-!
Correctness examples for TMcompareQ

We model acceptance based on the halting state
-/


/-
utility TM configuration that prepares the working tape to make
the TMcompareQ start from a proper, as assumed, configuration
-/
def compareQNCfg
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
          if pos < 0 then none else q_bits[pos.toNat]?
      else
        fun pos =>
          -- n, each list element at its position, LSB first
          if pos < 0 then none else n_bits[pos.toNat]?
    -- all tapes start at position 0, first symbol cell
    workTapePos := fun _ => 0
  }


def equalCfg := compareQNCfg [true, false, true] [true, false, true]
def differentCfg := compareQNCfg [true, true, true] [true, false, true]


-- ↓ MADE BY AI ↓ --
/-
Termination and final state output proof
-/
theorem TMcompareQ_steps
  (q_bits n_bits : List Bool) :
    (TMcompareQ.runFrom
      (compareQNCfg q_bits n_bits)
      (1 + 2 * max q_bits.length n_bits.length)).state =
      if q_bits == n_bits then
        some TMcompareQ_States.is_eq
      else
        some TMcompareQ_States.not_eq := by
    unfold Turing.MultiTapeTM.runFrom
    unfold compareQNCfg
    sorry
-- ↑ MADE BY AI ↑ --


-- run TMcompareQ with configuration of equal strings and for
--  enough, fixed steps
example : (TMcompareQ.runFrom equalCfg 4).state = some TMcompareQ_States.is_eq := by
  -- ↓ MADE BY AI ↓ --
  simp [Turing.MultiTapeTM.runFrom,
    Function.iterate_succ_apply,
    TMcompareQ]
  sorry
  -- ↑ MADE BY AI ↑ --

-- run TMcompareQ with configuration of different strings and for
--  enough, fixed steps
example : (TMcompareQ.runFrom differentCfg 4).state = some TMcompareQ_States.not_eq := by
  -- ↓ MADE BY AI ↓ --
  sorry
  -- ↑ MADE BY AI ↑ --
