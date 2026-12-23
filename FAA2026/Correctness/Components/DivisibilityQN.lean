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
    Turing.Cfg 2 Bool TMdivisibilityQN_States [] :=
  { Turing.Cfg.init
      (k := 2)
      (Symbol := Bool)
      (State := TMdivisibilityQN_States)
      TMdivisibilityQN.q₀
      [] with
    workTapes := fun _ => fun _ => true
    workTapePos := fun _ => 0
  }


noncomputable
def divisibleQNCfg := divisibilityQNCfg 9 3
noncomputable
def nonDivisibleQNCfg := divisibilityQNCfg 18 2
