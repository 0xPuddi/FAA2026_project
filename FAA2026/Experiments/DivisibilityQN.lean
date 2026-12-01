import Experiments.CheckInput
import Experiments.ClearWorkTape0
import Experiments.Cmp_q
import Experiments.ExtendMultiTapeTM
import Experiments.Succ


abbrev SuccThenCompStates := TMStates_succ ⊕ TMStates_cmp_Q

abbrev FromSuccToClearStates := SuccThenCompStates ⊕ TMStatesClearWorkTape0

abbrev DivisibilityStates := FromSuccToClearStates ⊕ TMStates_check_input

def SuccThenComp : Turing.MultiTapeTM 2 Bool SuccThenCompStates :=
  TMsucc.seq TMcmp_Q

def FromSuccToClear : Turing.MultiTapeTM 2 Bool FromSuccToClearStates:=
  SuccThenComp.combine TMclearWorkTape0
    (fun k =>
      match k with
      | some (.inr .not_eq) => none
      | some (.inr .is_eq)=> some (.inr TMStatesClearWorkTape0.intro)
      | x => x.map .inl
    )
    (fun k =>
      match k with
      | some .halt => none
      | x => x.map .inr
    )
  (.inl SuccThenComp.q₀)

def DecideDivisibility : Turing.MultiTapeTM 2 Bool DivisibilityStates :=
  FromSuccToClear.combine TMcheckInput
  (fun k =>
    match k with
    | none => some (.inr TMcheckInput.q₀)
    | x => x.map .inl
  )
  (fun k =>
    match k with
    | some (.not_none) => some (.inl FromSuccToClear.q₀)
    | x => x.map .inr
  )
  (.inr TMcheckInput.q₀)


def divisibilityInitCfg (input : List Bool) (q : ℕ) :
    Turing.MultiTapeTM.Cfg 2 Bool DivisibilityStates input :=
  { DecideDivisibility.initCfg input with
    workTapes := fun i => if i = 1 then natToTape q else fun _ => none
    workTapePos := fun _ => 1 }
