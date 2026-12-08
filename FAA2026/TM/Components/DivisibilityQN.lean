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


/-!
## Time complexity of TMdivisibilityQN

Let n be the length of the unary input and k the
length of the binary representation of the divisor q.

For each input symbol, the machine increments the
remainder, compares it with q and clears it if equal.

Each iteration takes O(k) transitions.
Since there are n iterations, the total time
complexity is O(n * log q).
-/

-- upper bound on the number of transitions
-- performed by the divisibility machine
def divisibilityTimeBound (n q : ℕ) : ℕ :=
  let k := (toBits q).length
  n * (TMcheckInput_TimeBound +
       TMsucc_TimeBound k +
       TMcompareQ_TimeBound k +
       (2 * k + 3) + -- ClearWorktape0
       7) +
  TMcheckInput_TimeBound


-- configuration after processing i input symbols
-- work tape 0 stores the remainder i % q,
-- while work tape 1 still stores q
noncomputable def divisibilityLoopCfg
    (input : List Bool) (q i : ℕ) :
    Turing.Cfg 2 Bool TMdivisibilityQN_States input :=
  {
    TMdivisibilityQN_InitCfg input q with
      inputPos :=
        ⟨min
          ((TMdivisibilityQN.initCfg input).inputPos.val + i)
          (input.length + 1),
          by omega⟩
      workTapes := fun j =>
        if j = 1 then natToTape q
        else natToTape (i % q)
  }

-- processing one input symbol takes at most
-- 6 * k + 20 transitions, where k is the
-- binary len of q
theorem divisibility_iteration_time
    (input : List Bool) (q i : ℕ)
    (hq : 0 < q)
    (hi : i < input.length) :
    ∃ t : ℕ,
      t ≤ 6 * (toBits q).length + 20 ∧
      Relation.RelatesInSteps
        (fun c c' =>
          (c, c') ∈ TMdivisibilityQN.stepRel input)
        (divisibilityLoopCfg input q i)
        (divisibilityLoopCfg input q (i + 1))
        t := by
  sorry

-- the divisibility machine terminates within
-- O(n * log q) transitions
theorem divisibilityQN_time
    (input : List Bool) (q : ℕ)
    (hq : 0 < q) :
    ∃ (t : ℕ)
      (c : Turing.Cfg 2 Bool
        TMdivisibilityQN_States input),
      t ≤ divisibilityTimeBound input.length q ∧
      Relation.RelatesInSteps
        (fun a b =>
          (a, b) ∈ TMdivisibilityQN.stepRel input)
        (TMdivisibilityQN_InitCfg input q)
        c t ∧
      c.state = none := by
  -- onduction over the no. of processed input symbols
  -- apply divisibility_iteration_time for each symbol,
  -- and append the final input check
  sorry
