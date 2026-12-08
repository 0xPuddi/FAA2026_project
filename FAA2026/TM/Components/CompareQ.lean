import Cslib

/-!
TMcompareQ assumes that q is on worktape 1 and the counter up to q is on worktape 0.

TMcompareQ compares whether q on worktape 1 and the counter on worktape 0 are equal.
-/


/-
States
-/
inductive TMcompareQ_States where
  | intro
  | neq_right
  | eq_right
  | not_eq
  | is_eq
deriving DecidableEq


/-
Worktape transitions
-/
def TMcompareQ_WorktapeTransitions
  (s : TMcompareQ_States)
  (work : Fin 2 → Option Bool) :
    Fin 2 → (Option (Option Bool)) × SignType :=
  match s, (work 0), (work 1) with
  -- both q and n end together, move right as we go to LSB
  | .intro, none, none  =>  fun _ => (none, SignType.pos)
  -- both q and n yet to end, continue left
  | .intro, some true,  some true   =>  fun _ => (none, SignType.neg)
  | .intro, some false, some false  =>  fun _ => (none, SignType.neg)
  -- either one of q and n differ, move right as we go to LSB
  | .intro, _,  _ =>  fun _ => (none, SignType.pos)
  -- we continue to move until we reach LSB for both, holding not equality
  | .neq_right, none, none  =>  fun _ => (none, SignType.neg)
  | .neq_right, _,    _     =>  fun _ => (none, SignType.pos)
  -- we continue to move until we reach LSB for both, holding equality
  | .eq_right,  none, none  =>  fun _ => (none, SignType.neg)
  | .eq_right,  _,    _     =>  fun _ => (none, SignType.pos)
  -- not hanlded cases
  | _, _, _ =>  fun _ => (none, SignType.zero)


/-
State transitions
-/
def TMcompareQ_StateTransitions
  (s : TMcompareQ_States)
  (work : Fin 2 → Option Bool) :
   Option TMcompareQ_States :=
  match s, (work 0), (work 1) with
  -- both q and n end together, move to LSB and reqturn equality
  | .intro, none, none  =>  TMcompareQ_States.eq_right
  -- both q and n yet to end, continue left
  | .intro, some true,  some true   =>  TMcompareQ_States.intro
  | .intro, some false, some false  =>  TMcompareQ_States.intro
  -- either one of q and n differ, move to LSB and reqturn inequality
  | .intro, _,  _ =>  TMcompareQ_States.neq_right
  -- we continue to move until we reach LSB for both, holding not equality
  | .neq_right, none, none  =>  TMcompareQ_States.not_eq
  | .neq_right, _,    _     =>  TMcompareQ_States.neq_right
  -- we continue to move until we reach LSB for both, holding equality
  | .eq_right,  none, none  =>  TMcompareQ_States.is_eq
  | .eq_right,  _,    _     =>  TMcompareQ_States.eq_right
  -- not equal and equal halt
  | .not_eq,  _,  _ =>  none
  | .is_eq,   _,  _ =>  none


/-
Transition Function
-/
def TMcompareQ_TransitionFunction
  (s : TMcompareQ_States)
  (_input : Option Bool)
  (work : Fin 2 → Option Bool) :
    Turing.Action 2 Bool TMcompareQ_States :=
  {
    inputTape := SignType.zero
    workTapes := TMcompareQ_WorktapeTransitions s work
    output    := none
    state     := TMcompareQ_StateTransitions s work
  }


/-
TMcompareQ definition
-/
def TMcompareQ : Turing.MultiTapeTM 2 Bool TMcompareQ_States :=
  Turing.MultiTapeTM.ofTr .intro TMcompareQ_TransitionFunction


/-!
## Time complexity

Let k be the max binary length of the two numbers.

The machine scans at most k digits to the left
and at most k digits back to the right.

Including the transitions between phases and halting,
the time complexity is O(k), with a bound of 2 * k + 3.
-/

-- upper bound on the no. of transitions
def TMcompareQ_TimeBound (k : ℕ) : ℕ :=
  2 * k + 3


-- when both tapes contain matching binary digits,
-- the machine remains in the comparison phase
theorem TMcompareQ_matching_step
    (work : Fin 2 → Option Bool)
    (b : Bool)
    (h₀ : work 0 = some b)
    (h₁ : work 1 = some b) :
    TMcompareQ_StateTransitions .intro work =
      some .intro := by
  cases b <;>
    simp [TMcompareQ_StateTransitions, h₀, h₁]


-- when both tapes reach a blank cell during comparison,
-- the machine enters the equality return phase
theorem TMcompareQ_equal_step
    (work : Fin 2 → Option Bool)
    (h₀ : work 0 = none)
    (h₁ : work 1 = none) :
    TMcompareQ_StateTransitions .intro work =
      some .eq_right := by
  simp [TMcompareQ_StateTransitions, h₀, h₁]


-- once the equality return phase reaches the blank
-- cell after the LSB, the machine enters is_eq
theorem TMcompareQ_equal_finish
    (work : Fin 2 → Option Bool)
    (h₀ : work 0 = none)
    (h₁ : work 1 = none) :
    TMcompareQ_StateTransitions .eq_right work =
      some .is_eq := by
  simp [TMcompareQ_StateTransitions, h₀, h₁]


-- similarly, the inequality return phase ends
-- when both tape heads reach the blank cell
theorem TMcompareQ_unequal_finish
    (work : Fin 2 → Option Bool)
    (h₀ : work 0 = none)
    (h₁ : work 1 = none) :
    TMcompareQ_StateTransitions .neq_right work =
      some .not_eq := by
  simp [TMcompareQ_StateTransitions, h₀, h₁]


-- both final states halt immediately
theorem TMcompareQ_halt
    (work : Fin 2 → Option Bool) :
    TMcompareQ_StateTransitions .is_eq work = none ∧
    TMcompareQ_StateTransitions .not_eq work = none := by
  simp [TMcompareQ_StateTransitions]


-- if each scan takes at most k transitions,
-- the total execution satisfies the time bound
theorem TMcompareQ_time
    (k leftSteps rightSteps : ℕ)
    (hl : leftSteps ≤ k)
    (hr : rightSteps ≤ k) :
    leftSteps + rightSteps + 3 ≤
      TMcompareQ_TimeBound k := by
  unfold TMcompareQ_TimeBound
  omega
