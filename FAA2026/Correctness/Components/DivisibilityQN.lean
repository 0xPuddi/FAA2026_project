import Cslib
import FAA2026.TM.Components.DivisibilityQN
import FAA2026.TM.Components.CheckInput

/-!
Correctness examples for TMdivisibilityQN

We model acceptance based on the halting state,
  which within the CheckInput TM they are does_divide
  and does_not_divide
-/


noncomputable
def divisibilityQNCfg
  -- size of input n
  (n : ℕ)
  -- current q value
  (q : ℕ) :
    Turing.Cfg 2 Bool TMdivisibilityQN_States (List.replicate n true) :=
  { Turing.Cfg.init
      (k := 2)
      (Symbol := Bool)
      (State := TMdivisibilityQN_States)
      TMdivisibilityQN.q₀
      -- list of (Boolean but treated as unary) true symbols
      (List.replicate n true) with
    workTapes := fun i =>
      if i = 1 then
        fun pos => if pos < 0 then none else q.bits.reverse[pos.toNat]?
      else
        fun _ => none
    workTapePos := fun _ => q.bits.length - 1
  }


noncomputable
def divisibleQNCfg := divisibilityQNCfg 9 3
noncomputable
def divisiblePow2QNCfg := divisibilityQNCfg 18 2
noncomputable
def nonDivisibleQNCfg := divisibilityQNCfg 18 7
