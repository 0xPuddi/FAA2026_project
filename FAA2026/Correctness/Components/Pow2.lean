import Cslib
import FAA2026.TM.Components.Pow2

/-!
Correctness examples for TMpow2

We model acceptance following standard Cslib definition,
  by the output Bool of the TM
-/


/-
utility TM configuration that prepares the working tape to make
the TMpow2 star from a proper LSB configuration, as assumed
-/
def pow2Cfg
  -- given a bit configures tapes
  (bit : Option Bool) :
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
      if i = 0 then
        fun pos =>
          -- position at position 0 on tape bit, rest leave empty
          if pos = 0 then bit else none
      else
        fun _ => none
    -- all tapes start at position 0
    workTapePos := fun _ => 0
  }


def cfgZero := pow2Cfg (some false)
def cfgOne := pow2Cfg (some true)
def cfgEmpty := pow2Cfg none


-- ↓ MADE BY AI ↓ --
/-
Utility theorem to prove examples, runs one step of the TMpow2
-/
theorem pow2Cfg_output
  (bit : Option Bool) :
    (TMpow2.runFrom (pow2Cfg bit) 1).output =
      (if bit = some false then
        [true]
      else
        [false]) := by
  change (Turing.MultiTapeTM.step (pow2Cfg bit)).output =
    if bit = some false then [true] else [false]
  rw [Turing.MultiTapeTM.step_of_state (cfg := pow2Cfg bit)
    (q := .intro) rfl]
  simp only [TMpow2, pow2Cfg, Turing.Cfg.init, Fin.isValue, Turing.MultiTapeTM.tr_ofTr,
    TMpow2_TransitionFunction, SignType.zero_eq_zero, TMpow2_Output, Turing.Cfg.workTapeSymbols,
    ↓reduceIte, TMpow2_StateTransitions, Turing.Action.apply_output, List.nil_append]
  -- bit holds output cases given the intro state
  cases bit with
  | none =>
      simp
  | some b =>
      cases b <;> simp
-- ↑ MADE BY AI ↑ --


-- run TMpow2 with configuration zero for a single step
--  should accept the language, i.e. output true
example : (TMpow2.runFrom cfgZero 1).output = [true] := by
  -- ↓ MADE BY AI ↓ --
  change (TMpow2.runFrom (pow2Cfg (some false)) 1).output = [true]
  rw [pow2Cfg_output]
  rfl
  -- ↑ MADE BY AI ↑ --


-- run TMpow2 with cfgOne for a single step
--  should reject the language, i.e. output false
example : (TMpow2.runFrom cfgOne 1).output = [false] := by
  -- ↓ MADE BY AI ↓ --
  change (TMpow2.runFrom (pow2Cfg (some true)) 1).output = [false]
  rw [pow2Cfg_output]
  rfl
  -- ↑ MADE BY AI ↑ --


-- run TMpow2 with cfgEmpty for a single step
--  should reject the language, i.e. output false
example : (TMpow2.runFrom cfgEmpty 1).output = [false] := by
  -- ↓ MADE BY AI ↓ --
  change (TMpow2.runFrom (pow2Cfg none) 1).output = [false]
  rw [pow2Cfg_output]
  rfl
  -- ↑ MADE BY AI ↑ --
