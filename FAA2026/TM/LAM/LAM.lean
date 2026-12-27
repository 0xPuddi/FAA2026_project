import Cslib
import FAA2026.TM.Components.Succ
import FAA2026.TM.Components.Pow2
import FAA2026.TM.Components.DivisibilityQN
import FAA2026.TM.Components.GoToInputStart
import FAA2026.TM.Components.InitQ

/-!
TMlam is the turnig machine responsible for deciding the
  Alt and Mehlhorn unary non regular language in O(log log n)
  space

The TM runs the following algorithm:

input: n ∈ N;
  q ← 1;
  repeat:
    q ← q + 1;
    p ← n mod q
      until p ≠ 0;
  if q is a power of two, accept, else reject;

The TM is built via components machines like,
  TMsucc
  TMdivisibilityQN
  TMpow2

See report for a diagram on how TMs are concatenated.

The TMlam on start writes 1 on tape 1, which is the first value of q
  then calls TNdivisibilityQN to check whether q divides n or not.
  If it does not divide it, it adds one to q with TMsucc, else it calls
  TMpow2 to check whether q is a power of 2 or not, and, respectively,
  accept or rejects
-/


/-
Disjoint sets of components TMs to produce States
-/
abbrev TMsuccThenGoToInputStart_States := TMsucc_States ⊕ TMgoToInputStart_States

abbrev TMloopDivisbilityQN_States := TMsuccThenGoToInputStart_States ⊕ TMdivisibilityQN_States

abbrev TMinitThenLoop_States := TMinitQ_States ⊕ TMloopDivisbilityQN_States

abbrev TMlam_States := TMinitThenLoop_States ⊕ TMpow2_States

/-
TMloopDivisbilityQN is the concatentaion TMdivisibilityQN, TMgoToInputLSB and TMsucc for q
  that provides the inner execution, which is responsible to find the first divisor of n

At first, TMlam enters directly to TMdivisibilityQN
Then as soon as TMdivisibility completes, if q divides n transition will be handled by TMlam
  else if q does not divide n we have to traverse towards TMsucc that increments q, and redirect
  once halted, to the TM resetting the input tape head, to prepare for the next TMdvisibilityQN
  execution

The TMsuccThenGoToInputStart combines the TMsucc for q and TMgoToInputStart
-/
noncomputable def TMsuccThenGoToInputStart :
  Turing.MultiTapeTM 2 Bool TMsuccThenGoToInputStart_States :=
    (TMsucc 1).seq TMgoToInputStart

noncomputable def TMloopDivisbilityQN :
  Turing.MultiTapeTM 2 Bool TMloopDivisbilityQN_States :=
    TMsuccThenGoToInputStart.combine TMdivisibilityQN
      -- after the TMsuccThenGoToInputStart machine
      (fun k =>
        match k with
        -- when we halt we move to the beginning of TMdivisibilityQN
        | none => some (.inr TMdivisibilityQN.q₀)
        -- preserves the states as TM continues
        | x => x.map .inl
      )
      -- after the TMdivisibilityQN machine
      (fun k =>
        match k with
        -- if q doesnt divide n we increment q, reset input and loop again
        | some (.inr .does_not_divide) => some (.inl TMsuccThenGoToInputStart.q₀)
        -- if q divides n we halt and let TMlam handle it
        | some (.inr .does_divide) => none
        -- preserves the states as TM continues
        | x => x.map .inr
      )
      -- the start of the machine is by checking input,
      -- then moves to increment, compare and the loop goes on
      (.inr (.inr TMcheckInput.q₀))


/-
TMinitThenLoop is composed by the initialization function, then
  immediately starts the loop computation
-/
noncomputable def TMinitThenLoop :
  Turing.MultiTapeTM 2 Bool TMinitThenLoop_States :=
    TMinitQ.seq TMloopDivisbilityQN


/-
TMlam definition
-/
noncomputable def TMlam : Turing.MultiTapeTM 2 Bool TMlam_States :=
  TMinitThenLoop.combine TMpow2
    (fun k =>
      match k with
      -- when q divides n we check whether q is a power of 2
      | some (.inr (.inr (.inr .does_divide))) => some (.inr TMpow2.q₀)
      | x => x.map .inl
    )
  -- we always give back the state as when the TMpow2 concludes,
  --  the execution terminates with either acceptance or rejection
    (fun k =>
      match k with
      | x => x.map .inr
    )
    (.inl TMinitThenLoop.q₀)

/-!
## Time complexity

Let `n` be the input length, `r` the number of values of `q` we check,
and `k` the most bits any of those values needs.

The algorithm sets up once, checks divisibility `r` times, and tests
for a power of two once at the end. Between checks it increases `q`
and moves the input head back to the start. Switching between
components takes no extra step.

The time bound is O(r * n * k) for positive `n`, `r`, and `k`.
The intended search checks O(log n) values of `q`, each with
O(log log n) bits, so its time bound is O(n * log n * log log n).

The bound assumes each part runs within its own step limit and the
parts run in this order. A proof that `TMlam` halts is still needed.
Currently `TMinitQ` writes both bits to the same cell, and the loop
tries the next value when `q` does not divide the input length. The
intended loop tries the next value when `q` divides it.
-/

-- budget for `rounds` checks, with `qMax` providing the maximum bit length
def TMlam_TimeBound (n rounds qMax : ℕ) : ℕ :=
  let k := (toBits qMax).length
  TMinitQ_TimeBound +
    rounds * divisibilityTimeBound n qMax +
    (rounds - 1) * (TMsucc_TimeBound k + TMgoToInputStart_TimeBound n) +
    TMpow2_TimeBound k

theorem TMlam_time
    (n rounds qMax initSteps checkSteps retrySteps powSteps : ℕ)
    (hInit : initSteps ≤ TMinitQ_TimeBound)
    (hCheck : checkSteps ≤ rounds * divisibilityTimeBound n qMax)
    (hRetry : retrySteps ≤
      (rounds - 1) * (TMsucc_TimeBound (toBits qMax).length +
        TMgoToInputStart_TimeBound n))
    (hPow : powSteps ≤ TMpow2_TimeBound (toBits qMax).length) :
    initSteps + checkSteps + retrySteps + powSteps ≤ TMlam_TimeBound n rounds qMax := by
  -- unfold the total bound to see the budget for each part
  unfold TMlam_TimeBound
  -- add the bounds for setup, divisibility checks, retries, and the final test
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hInit hCheck) hRetry) hPow
