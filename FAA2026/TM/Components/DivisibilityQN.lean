import Cslib
import FAA2026.TM.Components.Succ
import FAA2026.TM.Components.CheckInput
import FAA2026.TM.Components.ClearWorktape0
import FAA2026.TM.Components.CompareQ
import FAA2026.Encoding.Binary

/-!
TMdivisibilityQN composition
-/


/-
Disjoint sets of components TMs to produce States
-/
abbrev TMsuccThenComp_States := TMsucc_States ⊕ TMcompareQ_States

abbrev TMsuccToClear_States := TMsuccThenComp_States ⊕ TMclearWorktape0_States

abbrev TMdivisibilityQN_States := TMsuccToClear_States ⊕ TMcheckInput_States


/-
Concatentaion of succ and clear
-/
noncomputable def TMsuccThenComp : Turing.MultiTapeTM 2 Bool TMsuccThenComp_States :=
  (TMsucc 0).seq TMcompareQ

/-
Concatentaion of succ and clear
-/
noncomputable def TMsuccToClear : Turing.MultiTapeTM 2 Bool TMsuccToClear_States :=
  TMsuccThenComp.combine TMclearWorktape0
    (fun k =>
      match k with
      | some (.inr .not_eq) => none
      | some (.inr .is_eq)  => some (.inr TMclearWorktape0_States.intro)
      | x                   => x.map .inl
    )
    (fun k =>
      match k with
      | some .halt  => none
      | x           => x.map .inr
    )
  (.inl TMsuccThenComp.q₀)


/-
TMdivisibilityQN definition
-/
noncomputable def TMdivisibilityQN : Turing.MultiTapeTM 2 Bool TMdivisibilityQN_States :=
  TMsuccToClear.combine TMcheckInput
  (fun k =>
    match k with
    | none  => some (.inr TMcheckInput.q₀)
    | x     => x.map .inl
  )
  (fun k =>
    match k with
    | some (.not_none)  => some (.inl TMsuccToClear.q₀)
    | x                 => x.map .inr
  )
  (.inr TMcheckInput.q₀)


/-
TMdivisibilityQN with defined initial state, where q is on tape?
-/
noncomputable def TMdivisibilityQN_InitCfg (input : List Bool) (q : ℕ) :
    Turing.Cfg 2 Bool TMdivisibilityQN_States input :=
  {
    TMdivisibilityQN.initCfg input with
      workTapes   := fun i => if i = 1 then natToTape q else fun _ => none
      workTapePos := fun _ => 1
  }
