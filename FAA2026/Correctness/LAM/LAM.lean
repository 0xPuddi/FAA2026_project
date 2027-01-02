import Cslib
import FAA2026.Correctness.Components.InitQ
import FAA2026.Correctness.Components.Succ
import FAA2026.Correctness.Components.GoToInputStart
import FAA2026.Correctness.Components.DivisibilityQN
import FAA2026.Correctness.Components.Pow2

import FAA2026.Encoding.Binary

import FAA2026.TM.LAM.LAM

/-!
Correctness examples for TMlam

Correct, if the machine halts within its time bounds
and accepts a unary string iff the first divisor of
its length n is a power of two
-/

/-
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


/-
Utility TM configuration that initializes TMlam with the
unary (only trues) input tape and two working tapes, all
starting at cell 0
-/
noncomputable def lamCfg (n : ℕ) :
    Turing.Cfg 2 Bool TMlam_States (List.replicate n true) :=
  Turing.Cfg.init
    (k := 2)
    (Symbol := Bool)
    (State := TMlam_States)
    TMlam.q₀
    (List.replicate n true)


noncomputable def lamCfg1 := lamCfg 1
noncomputable def lamCfg2 := lamCfg 2
noncomputable def lamCfg12 := lamCfg 12
noncomputable def lamCfg15 := lamCfg 15
noncomputable def lamCfg18 := lamCfg 18
noncomputable def lamCfg60 := lamCfg 60


/-
q, (greater or equalt o 2) is the smallest number that does not divide n
-/
def SmallestNonDivisor (n q : ℕ) : Prop :=
  2 ≤ q ∧ ¬ q ∣ n ∧ ∀ p, 2 ≤ p → p < q → p ∣ n

/-
AltMehlhorn says, there exists q, that is SmallestNonDivisor of n and
that is a power of two
-/
def AltMehlhorn (n : ℕ) : Prop :=
  ∃ q, SmallestNonDivisor n q ∧ ∃ k, q = 2 ^ k


-- ↓ MADE BY AI ↓ --
/-
## Where each component lives inside TMlam
-/

def wrapDiv (s : TMdivisibilityQN_States) : TMlam_States := .inl (.inr (.inr s))

def ψInit : Option TMinitQ_States → Option TMlam_States
  | some s => some (.inl (.inl s))
  | none => some (wrapDiv (.inr .intro))

def ψSucc : Option TMsucc_States → Option TMlam_States
  | some s => some (.inl (.inr (.inl (.inl s))))
  | none => some (.inl (.inr (.inl (.inr .start))))

def ψGoto : Option TMgoToInputStart_States → Option TMlam_States
  | some s => some (.inl (.inr (.inl (.inr s))))
  | none => some (wrapDiv (.inr .intro))

def ψDiv : Option TMdivisibilityQN_States → Option TMlam_States
  | some (.inr .does_divide) => ψSucc (some .intro)
  | some (.inr .does_not_divide) => some (.inr .intro)
  | some s => some (wrapDiv s)
  | none => none

def ψPow : Option TMpow2_States → Option TMlam_States
  | x => x.map .inr


/-
## One step of a component is one step of TMlam
-/

theorem sim_init {input : List Bool} (c : Turing.Cfg 2 Bool TMinitQ_States input)
    (s : TMinitQ_States) (hc : c.state = some s) :
    TMlam.step (c.mapState ψInit) = (TMinitQ.step c).mapState ψInit := by
  refine step_of_tr ψInit c s _ hc rfl (fun i w => ?_)
  simp only [TMlam, TMinitThenLoop, Turing.MultiTapeTM.seq, Turing.MultiTapeTM.combine,
    Turing.MultiTapeTM.tr_ofTr, Sum.elim_inl, adaptedTr_mapState]
  rcases h : (TMinitQ.tr s i w).state with _ | s'
  · rfl
  · rfl

theorem sim_succ {input : List Bool} (c : Turing.Cfg 2 Bool TMsucc_States input)
    (s : TMsucc_States) (hc : c.state = some s) :
    TMlam.step (c.mapState ψSucc) = ((TMsucc 1).step c).mapState ψSucc := by
  refine step_of_tr ψSucc c s _ hc rfl (fun i w => ?_)
  simp only [TMlam, TMinitThenLoop, TMloopDivisbilityQN, TMsuccThenGoToInputStart,
    Turing.MultiTapeTM.seq, Turing.MultiTapeTM.combine, Turing.MultiTapeTM.tr_ofTr,
    Sum.elim_inl, Sum.elim_inr, adaptedTr_mapState]
  rcases h : ((TMsucc 1).tr s i w).state with _ | s'
  · rfl
  · rfl

theorem sim_goto {input : List Bool}
    (c : Turing.Cfg 2 Bool TMgoToInputStart_States input)
    (s : TMgoToInputStart_States) (hc : c.state = some s) :
    TMlam.step (c.mapState ψGoto) = (TMgoToInputStart.step c).mapState ψGoto := by
  refine step_of_tr ψGoto c s _ hc rfl (fun i w => ?_)
  simp only [TMlam, TMinitThenLoop, TMloopDivisbilityQN, TMsuccThenGoToInputStart,
    Turing.MultiTapeTM.seq, Turing.MultiTapeTM.combine, Turing.MultiTapeTM.tr_ofTr,
    Sum.elim_inl, Sum.elim_inr, adaptedTr_mapState]
  rcases h : (TMgoToInputStart.tr s i w).state with _ | s'
  · rfl
  · rfl

def DivLive (s : TMdivisibilityQN_States) : Prop :=
  s ≠ .inr .does_divide ∧ s ≠ .inr .does_not_divide

theorem sim_div {input : List Bool}
    (c : Turing.Cfg 2 Bool TMdivisibilityQN_States input)
    (s : TMdivisibilityQN_States) (hc : c.state = some s) (hl : DivLive s) :
    TMlam.step (c.mapState ψDiv) = (TMdivisibilityQN.step c).mapState ψDiv := by
  have hs : ψDiv (some s) = some (wrapDiv s) := by
    rcases s with s | s
    · rfl
    · cases s <;> first | rfl | exact absurd rfl hl.1 | exact absurd rfl hl.2
  refine step_of_tr ψDiv c s _ hc hs (fun i w => ?_)
  simp only [TMlam, TMinitThenLoop, TMloopDivisbilityQN, wrapDiv,
    Turing.MultiTapeTM.seq, Turing.MultiTapeTM.combine, Turing.MultiTapeTM.tr_ofTr,
    Sum.elim_inl, Sum.elim_inr, adaptedTr_mapState]
  rcases h : (TMdivisibilityQN.tr s i w).state with _ | s'
  · rfl
  · rcases s' with s' | s'
    · rfl
    · cases s' <;> rfl

theorem sim_pow {input : List Bool} (c : Turing.Cfg 2 Bool TMpow2_States input)
    (s : TMpow2_States) (hc : c.state = some s) :
    TMlam.step (c.mapState ψPow) = (TMpow2.step c).mapState ψPow := by
  refine step_of_tr ψPow c s _ hc rfl (fun i w => ?_)
  simp only [TMlam, Turing.MultiTapeTM.combine, Turing.MultiTapeTM.tr_ofTr,
    Sum.elim_inr, adaptedTr_mapState]
  rfl


/-
## Lifting whole runs
-/

section Lift

variable {S : Type*} {input : List Bool}

theorem runFrom_succ' (M : Turing.MultiTapeTM 2 Bool S)
    (c : Turing.Cfg 2 Bool S input) (t : ℕ) :
    M.runFrom c (t + 1) = M.step (M.runFrom c t) :=
  Function.iterate_succ_apply' _ _ _

theorem runFrom_add' (M : Turing.MultiTapeTM 2 Bool S)
    (c : Turing.Cfg 2 Bool S input) (a b : ℕ) :
    M.runFrom c (a + b) = M.runFrom (M.runFrom c a) b := by
  unfold Turing.MultiTapeTM.runFrom
  rw [Nat.add_comm, Function.iterate_add_apply]

theorem runFrom_stays (M : Turing.MultiTapeTM 2 Bool S)
    (c : Turing.Cfg 2 Bool S input) {a b : ℕ} (h : a ≤ b)
    (ha : (M.runFrom c a).state = none) : M.runFrom c b = M.runFrom c a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [runFrom_add']
  exact Function.iterate_fixed (Turing.MultiTapeTM.step_of_halt ha) d

/-- a run whose states are all simulated is a run of TMlam -/
theorem lift_steps (M : Turing.MultiTapeTM 2 Bool S)
    (φ : Option S → Option TMlam_States) (live : S → Prop)
    (sim : ∀ (c : Turing.Cfg 2 Bool S input) s, c.state = some s → live s →
      TMlam.step (c.mapState φ) = (M.step c).mapState φ)
    (c : Turing.Cfg 2 Bool S input) (t : ℕ)
    (h : ∀ i < t, ∃ s, (M.runFrom c i).state = some s ∧ live s) :
    TMlam.runFrom (c.mapState φ) t = (M.runFrom c t).mapState φ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨s, hs, hl⟩ := h t (Nat.lt_succ_self t)
    rw [runFrom_succ', runFrom_succ', ih (fun i hi => h i (by omega))]
    exact sim _ s hs hl

/-- the same for a component that halts: we stop at its first halting time -/
theorem lift_halting (M : Turing.MultiTapeTM 2 Bool S)
    (φ : Option S → Option TMlam_States)
    (sim : ∀ (c : Turing.Cfg 2 Bool S input) s, c.state = some s →
      TMlam.step (c.mapState φ) = (M.step c).mapState φ)
    (c : Turing.Cfg 2 Bool S input) (t : ℕ) (h : (M.runFrom c t).state = none) :
    ∃ u ≤ t, TMlam.runFrom (c.mapState φ) u = (M.runFrom c t).mapState φ := by
  classical
  have ex : ∃ u, (M.runFrom c u).state = none := ⟨t, h⟩
  have hu : Nat.find ex ≤ t := Nat.find_min' ex h
  refine ⟨Nat.find ex, hu, ?_⟩
  rw [runFrom_stays M c hu (Nat.find_spec ex)]
  refine lift_steps M φ (fun _ => True) (fun c s hc _ => sim c s hc) c _ (fun i hi => ?_)
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp (Nat.find_min ex hi)
  exact ⟨s, hs, trivial⟩

end Lift


/-
## Running a component on our input instead of the empty one

InitQ, Succ and Pow2 never look at or move the input head, so their
theorems (stated on input `[]`) hold on any input
-/

structure Same {S : Type*} {input : List Bool} (c : Turing.Cfg 2 Bool S input)
    (d : Turing.Cfg 2 Bool S []) : Prop where
  state : c.state = d.state
  tapes : c.workTapes = d.workTapes
  pos : c.workTapePos = d.workTapePos
  out : c.output = d.output

theorem same_run {S : Type*} {input : List Bool} (M : Turing.MultiTapeTM 2 Bool S)
    (blind : ∀ q i i' w, M.tr q i w = M.tr q i' w)
    (still : ∀ q i w, (M.tr q i w).inputTape = 0)
    (c : Turing.Cfg 2 Bool S input) (d : Turing.Cfg 2 Bool S [])
    (m : Same c d) (t : ℕ) :
    Same (M.runFrom c t) (M.runFrom d t) ∧ (M.runFrom c t).inputPos = c.inputPos := by
  induction t with
  | zero => exact ⟨m, rfl⟩
  | succ t ih =>
    obtain ⟨m', hi⟩ := ih
    rw [runFrom_succ', runFrom_succ']
    generalize M.runFrom c t = a at m' hi ⊢
    generalize M.runFrom d t = b at m' ⊢
    rcases ha : a.state with _ | q
    · have hb : b.state = none := by rw [← m'.state, ha]
      rw [Turing.MultiTapeTM.step_of_halt ha, Turing.MultiTapeTM.step_of_halt hb]
      exact ⟨m', hi⟩
    have hb : b.state = some q := by rw [← m'.state, ha]
    have hw : a.workTapeSymbols = b.workTapeSymbols := by
      funext j
      simp only [Turing.Cfg.workTapeSymbols, m'.tapes, m'.pos]
    rw [Turing.MultiTapeTM.step_of_state ha, Turing.MultiTapeTM.step_of_state hb, hw,
      blind q a.inputSymbol b.inputSymbol]
    have q1 := still q b.inputSymbol b.workTapeSymbols
    generalize M.tr q b.inputSymbol b.workTapeSymbols = act at q1 ⊢
    refine ⟨⟨rfl, ?_, ?_, ?_⟩, ?_⟩
    · simp only [Turing.Action.apply, m'.tapes, m'.pos]
    · simp only [Turing.Action.apply, m'.pos]
    · simp only [Turing.Action.apply, m'.out]
    · simp [Turing.Action.apply, q1, hi]


/-
## Configurations of TMlam between two components
-/

/-- q on work tape 1, r on work tape 0, LSBs under the heads at cell 0 -/
def lamAt (n : ℕ) (state : Option TMlam_States)
    (p : Fin ((List.replicate n true).length + 2)) (r q : ℕ) :
    Turing.Cfg 2 Bool TMlam_States (List.replicate n true) :=
  { state := state
    inputPos := p
    workTapes := fun i => if i = 1 then emulateTape (toBits q) 0 else emulateTape (toBits r) 0
    workTapePos := fun _ => 0
    output := [] }

def firstPos (n : ℕ) : Fin ((List.replicate n true).length + 2) := ⟨1, by omega⟩
def lastPos (n : ℕ) : Fin ((List.replicate n true).length + 2) := ⟨n, by simp⟩

theorem emulate_zero_nil : emulateTape [] 0 = fun _ => none := by
  funext p
  simp [emulateTape]

/-- the tape layout used by the component configurations is `emulateTape` -/
theorem emulate_eq (b : List Bool) :
    (fun pos : ℤ => if 0 < pos then none else b[(-pos).toNat]?) = emulateTape b 0 := by
  funext p
  unfold emulateTape
  rw [zero_sub]
  split_ifs <;> first | rfl | (exfalso; omega)


/-
## Phase 1: initialization (uses TMinitQ_Correct)
-/

theorem lam_init (n : ℕ) :
    ∃ t ≤ TMinitQ_TimeBound,
      TMlam.runFrom (lamCfg n) t =
        lamAt n (some (wrapDiv (.inr .intro))) (firstPos n) 0 2 := by
  let c : Turing.Cfg 2 Bool TMinitQ_States (List.replicate n true) :=
    { state := some .intro
      inputPos := firstPos n
      workTapes := fun _ _ => none
      workTapePos := fun _ => 0
      output := [] }
  have start : c.mapState ψInit = lamCfg n := by
    refine Turing.Cfg.ext rfl ?_ rfl rfl rfl
    apply Fin.ext
    simp [c, firstPos, lamCfg, Turing.Cfg.mapState, Turing.Cfg.init]
  obtain ⟨m, hpos⟩ := same_run TMinitQ
    (fun _ _ _ _ => by simp only [TMinitQ, Turing.MultiTapeTM.tr_ofTr]; rfl)
    (fun _ _ _ => by
      simp [TMinitQ, Turing.MultiTapeTM.tr_ofTr, TMinitQ_TransitionFunction])
    c initQCfg ⟨rfl, rfl, rfl, rfl⟩ TMinitQ_TimeBound
  obtain ⟨h1, h2, h3, h4, h5, -, h7⟩ := TMinitQ_Correct
  obtain ⟨u, hu, run⟩ := lift_halting TMinitQ ψInit sim_init c TMinitQ_TimeBound
    (m.state.trans h1)
  refine ⟨u, hu, ?_⟩
  rw [← start, run]
  refine Turing.Cfg.ext ?_ hpos ?_ ?_ (m.out.trans h7)
  · change ψInit (TMinitQ.runFrom c TMinitQ_TimeBound).state = _
    rw [m.state, h1]
    rfl
  · change (TMinitQ.runFrom c TMinitQ_TimeBound).workTapes = _
    rw [m.tapes]
    funext j
    revert j
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [h4]
      change (fun _ => none) = emulateTape (toBits 0) 0
      rw [toBits_zero, emulate_zero_nil]
    · rw [h2]
      change _ = emulateTape (toBits 2) 0
      rw [show toBits 2 = two by simp [toBits, two]]
      exact emulate_eq two
  · change (TMinitQ.runFrom c TMinitQ_TimeBound).workTapePos = _
    rw [m.pos]
    funext j
    revert j
    exact Fin.forall_fin_two.mpr ⟨h5, h3⟩


/-
## Phase 2: one divisibility check (uses divisibility_iteration_time)
-/

/-- processing the whole input, by repeating the one-symbol theorem -/
theorem div_whole_input (input : List Bool) (q : ℕ) (hq : 0 < q) :
    ∃ t ≤ input.length * (6 * (toBits q).length + 20),
      TMdivisibilityQN.runFrom (TMdivisibilityQN_InitCfg input q) t =
        divisibilityLoopCfg input q input.length := by
  have prefixRun (i : ℕ) (hi : i ≤ input.length) :
      ∃ t ≤ i * (6 * (toBits q).length + 20),
        Relation.RelatesInSteps (fun a b => (a, b) ∈ TMdivisibilityQN.stepRel input)
          (TMdivisibilityQN_InitCfg input q) (divisibilityLoopCfg input q i) t := by
    induction i with
    | zero =>
      refine ⟨0, by simp, ?_⟩
      have hzero : divisibilityLoopCfg input q 0 = TMdivisibilityQN_InitCfg input q := by
        have emptyTape : natToTape 0 = fun _ => none := by
          funext pos
          simp [natToTape, toBits]
        simp [divisibilityLoopCfg, TMdivisibilityQN_InitCfg, Turing.MultiTapeNTM.initCfg,
          Turing.Cfg.init, emptyTape]
      rw [hzero]
      exact .refl _
    | succ i ih =>
      obtain ⟨t, ht, run⟩ := ih (by omega)
      obtain ⟨u, hu, next⟩ := divisibility_iteration_time input q i hq (by omega)
      refine ⟨t + u, ?_, run.trans next⟩
      rw [Nat.succ_mul]
      exact Nat.add_le_add ht hu
  obtain ⟨t, ht, run⟩ := prefixRun input.length le_rfl
  exact ⟨t, ht, runFrom_of_relates run⟩

theorem lam_check (n q : ℕ) (hq : 0 < q) :
    ∃ t ≤ divisibilityTimeBound n q,
      TMlam.runFrom (lamAt n (some (wrapDiv (.inr .intro))) (firstPos n) 0 q) t =
        lamAt n (if q ∣ n then ψSucc (some .intro) else some (.inr .intro))
          (lastPos n) (n % q) q := by
  let input := List.replicate n true
  have hlen : input.length = n := List.length_replicate
  obtain ⟨t, ht, run⟩ := div_whole_input input q hq
  let last := divisibilityLoopCfg input q input.length
  have hblank : last.inputSymbol = none := by
    apply Turing.inputSymbol_eq_none_of_boundary
    right
    simp [last, divisibilityLoopCfg, Turing.MultiTapeNTM.initCfg, Turing.Cfg.init,
      Nat.add_comm]
  have hstate : last.state = some (.inr .intro) := rfl
  have hread : last.workTapeSymbols 0 = (toBits (n % q))[0]? := by
    change natToTape (input.length % q) 1 = _
    rw [hlen]
    simp [natToTape]
  -- the last step of the check: CheckInput reads the blank after the input
  let verdict := TMdivisibilityQN.step last
  have vstate : verdict.state =
      some (.inr (if q ∣ n then .does_divide else .does_not_divide)) := by
    have h1 : verdict.state = some (.inr
        (if last.workTapeSymbols 0 = none then .does_divide else .does_not_divide)) := by
      unfold verdict
      rw [Turing.MultiTapeTM.step_of_state hstate]
      simp only [TMdivisibilityQN, Turing.MultiTapeTM.combine, Turing.MultiTapeTM.tr_ofTr,
        Sum.elim_inr, Turing.MultiTapeTM.adaptedTr, TMcheckInput,
        TMcheckInput_TransitionFunction, Turing.Action.apply, hblank]
      change (match TMchceckInput_StateTransitions .intro none last.workTapeSymbols with
        | some .not_none => some (Sum.inl TMsuccToClear.q₀)
        | x => x.map Sum.inr) = some (Sum.inr
          (if last.workTapeSymbols 0 = none then .does_divide else .does_not_divide))
      cases h : last.workTapeSymbols 0 <;> simp [TMchceckInput_StateTransitions, h]
    rw [h1, hread]
    simp only [Nat.dvd_iff_mod_eq_zero]
    rcases h : n % q with _ | r
    · simp [toBits]
    · simp [toBits_cons]
  have vrest : verdict.inputPos.val = n ∧ verdict.workTapes = last.workTapes ∧
      verdict.workTapePos = last.workTapePos ∧ verdict.output = [] := by
    unfold verdict
    rw [Turing.MultiTapeTM.step_of_state hstate]
    simp only [TMdivisibilityQN, Turing.MultiTapeTM.combine, Turing.MultiTapeTM.tr_ofTr,
      Sum.elim_inr, adaptedTr_mapState, TMcheckInput,
      TMcheckInput_TransitionFunction, hblank]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (Turing.moveInputPos last.inputPos SignType.neg).val = n
      have hm := Turing.val_moveInputPos_eq last.inputPos SignType.neg
      simp only [SignType.neg_eq_neg_one, SignType.coe_neg_one] at hm
      have h0 : last.inputPos.val = n + 1 := by
        change min (1 + input.length) (input.length + 1) = n + 1
        omega
      simp only [SignType.neg_eq_neg_one]
      omega
    · funext j
      simp [Turing.Action.apply, TMcheckInput_WorktapeTransitions]
    · funext j
      simp [Turing.Action.apply, TMcheckInput_WorktapeTransitions]
    · simp [Turing.Action.apply, last, divisibilityLoopCfg, TMdivisibilityQN_InitCfg,
        Turing.MultiTapeNTM.initCfg, Turing.Cfg.init]
  obtain ⟨vpos, vtapes, vheads, vout⟩ := vrest
  -- the same run with the work heads at cell 0 instead of cell 1
  let c := shiftCfg (-1) (TMdivisibilityQN_InitCfg input q)
  have crun : TMdivisibilityQN.runFrom c (t + 1) = shiftCfg (-1) verdict := by
    rw [runFrom_shift, runFrom_succ', run]
  have start : c.mapState ψDiv =
      lamAt n (some (wrapDiv (.inr .intro))) (firstPos n) 0 q := by
    refine Turing.Cfg.ext rfl ?_ ?_ rfl rfl
    · apply Fin.ext
      simp [c, shiftCfg, firstPos, TMdivisibilityQN_InitCfg, Turing.MultiTapeNTM.initCfg,
        Turing.Cfg.mapState, Turing.Cfg.init]
      rfl
    · funext j z
      revert j
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · change none = emulateTape (toBits 0) 0 z
        rw [toBits_zero, emulate_zero_nil]
      · change natToTape q (z - -1) = emulateTape (toBits q) 0 z
        rw [natToTape_eq, sub_neg_eq_add]
        unfold emulateTape
        rw [show (1 : ℤ) - (z + 1) = 0 - z by omega]
        split_ifs <;> first | rfl | (exfalso; omega)
  -- before the verdict, no state is a verdict state
  have live : ∀ i < t + 1, ∃ s, (TMdivisibilityQN.runFrom c i).state = some s ∧ DivLive s := by
    intro i hi
    have final : (TMdivisibilityQN.runFrom c (t + 1)).state =
        some (.inr (if q ∣ n then .does_divide else .does_not_divide)) := by
      rw [crun]
      exact vstate
    have notHalted : ∀ j ≤ t + 1, (TMdivisibilityQN.runFrom c j).state ≠ none := by
      intro j hj h
      rw [runFrom_stays _ _ hj h, h] at final
      cases final
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp (notHalted i (by omega))
    refine ⟨s, hs, ?_⟩
    have next : ∀ v : TMcheckInput_States, v = .does_divide ∨ v = .does_not_divide →
        s ≠ .inr v := by
      intro v hv h
      apply notHalted (i + 1) (by omega)
      rw [runFrom_succ', Turing.MultiTapeTM.step_of_state (h ▸ hs)]
      rcases hv with rfl | rfl <;>
        simp [TMdivisibilityQN, Turing.MultiTapeTM.combine, Turing.MultiTapeTM.tr_ofTr,
          Turing.MultiTapeTM.adaptedTr, TMcheckInput, TMcheckInput_TransitionFunction,
          TMchceckInput_StateTransitions, Turing.Action.apply]
    exact ⟨next _ (.inl rfl), next _ (.inr rfl)⟩
  have lifted := lift_steps TMdivisibilityQN ψDiv DivLive sim_div c (t + 1) live
  rw [start, crun] at lifted
  refine ⟨t + 1, ?_, ?_⟩
  · have h2 : TMcheckInput_TimeBound = 2 := rfl
    have hcost : TMcheckInput_TimeBound + TMsucc_TimeBound (toBits q).length +
        TMcompareQ_TimeBound (toBits q).length + (2 * (toBits q).length + 3) + 7 =
        6 * (toBits q).length + 20 := by
      simp only [TMcheckInput_TimeBound, TMsucc_TimeBound, TMcompareQ_TimeBound]
      omega
    simp only [divisibilityTimeBound]
    rw [hcost, h2]
    rw [hlen] at ht
    omega
  · rw [lifted]
    refine Turing.Cfg.ext ?_ ?_ ?_ ?_ vout
    · change ψDiv verdict.state = _
      rw [vstate]
      by_cases h : q ∣ n
      · rw [ite_eq_left h, ite_eq_left h]
        rfl
      · rw [ite_eq_right h, ite_eq_right h]
        rfl
    · apply Fin.ext
      exact vpos
    · funext j z
      change verdict.workTapes j (z - -1) = _
      rw [vtapes]
      have e : ∀ m, natToTape m (z - -1) = emulateTape (toBits m) 0 z := by
        intro m
        rw [natToTape_eq, sub_neg_eq_add]
        unfold emulateTape
        rw [show (1 : ℤ) - (z + 1) = 0 - z by omega]
        split_ifs <;> first | rfl | (exfalso; omega)
      revert j
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · change natToTape (input.length % q) (z - -1) = emulateTape (toBits (n % q)) 0 z
        rw [hlen, e]
      · change natToTape q (z - -1) = emulateTape (toBits q) 0 z
        exact e q
    · funext j
      change verdict.workTapePos j + -1 = 0
      rw [vheads]
      change (1 : ℤ) + -1 = 0
      omega


/-
## Phase 3: retry, q ← q + 1 and rewind (uses TMsucc_Correct)
-/

theorem lam_succ (n q : ℕ) :
    ∃ t ≤ TMsucc_TimeBound (toBits q).length,
      TMlam.runFrom (lamAt n (ψSucc (some .intro)) (lastPos n) 0 q) t =
        lamAt n (ψGoto (some .start)) (lastPos n) 0 (q + 1) := by
  let c : Turing.Cfg 2 Bool TMsucc_States (List.replicate n true) :=
    { state := some .intro
      inputPos := lastPos n
      workTapes := (lamAt n none (lastPos n) 0 q).workTapes
      workTapePos := fun _ => 0
      output := [] }
  have same0 : Same c (succCfg 1 (toBits q)) := by
    refine ⟨rfl, ?_, rfl, rfl⟩
    funext j
    revert j
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · change emulateTape (toBits 0) 0 = fun _ => none
      rw [toBits_zero, emulate_zero_nil]
    · exact (emulate_eq _).symm
  obtain ⟨t, ht, hs, htape, hpos⟩ := TMsucc_Correct 1 (toBits q)
  obtain ⟨m, hin⟩ := same_run (TMsucc 1)
    (fun _ _ _ _ => by simp only [TMsucc, Turing.MultiTapeTM.tr_ofTr]; rfl)
    (fun _ _ _ => by
      simp [TMsucc, Turing.MultiTapeTM.tr_ofTr, TMsucc_TransitionFunction])
    c _ same0 t
  -- work tape 0 is not touched
  obtain ⟨-, -, f0, p0⟩ := frame (TMsucc 1) 0
    (by
      intro s inp w
      simp only [TMsucc, Turing.MultiTapeTM.tr_ofTr]
      refine ⟨rfl, rfl, ?_⟩
      cases s <;> rcases h : w 1 with _ | _ | _ <;>
        simp [TMsucc_TransitionFunction, TMsucc_WorktapeTransitions, h])
    c t
  obtain ⟨u, hu, run⟩ := lift_halting (TMsucc 1) ψSucc sim_succ c t (m.state.trans hs)
  refine ⟨u, le_trans hu ht, ?_⟩
  change TMlam.runFrom (c.mapState ψSucc) u = _
  rw [run]
  refine Turing.Cfg.ext ?_ hin ?_ ?_ ?_
  · change ψSucc ((TMsucc 1).runFrom c t).state = _
    rw [m.state, hs]
    rfl
  · funext j
    revert j
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · exact f0
    · change ((TMsucc 1).runFrom c t).workTapes 1 = emulateTape (toBits (q + 1)) 0
      rw [m.tapes, htape, toBits_succ]
  · funext j
    revert j
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · exact p0
    · change ((TMsucc 1).runFrom c t).workTapePos 1 = 0
      rw [m.pos, hpos]
  · change ((TMsucc 1).runFrom c t).output = []
    rw [m.out]
    exact (same_run (input := []) (TMsucc 1)
      (fun _ _ _ _ => by simp only [TMsucc, Turing.MultiTapeTM.tr_ofTr]; rfl)
      (fun _ _ _ => by
        simp [TMsucc, Turing.MultiTapeTM.tr_ofTr, TMsucc_TransitionFunction])
      (succCfg 1 (toBits q)) _ ⟨rfl, rfl, rfl, rfl⟩ t).1.out.symm.trans (by
        exact (frame (TMsucc 1) 0 (by
          intro s inp w
          simp only [TMsucc, Turing.MultiTapeTM.tr_ofTr]
          refine ⟨rfl, rfl, ?_⟩
          cases s <;> rcases h : w 1 with _ | _ | _ <;>
            simp [TMsucc_TransitionFunction, TMsucc_WorktapeTransitions, h])
          (succCfg 1 (toBits q)) t).2.1)

/-- uses goToInputStart_step and goToInputStart_scan: `TMgoToInputStart_Correct`
  needs blank work tapes, while ours hold q -/
theorem lam_rewind (n q : ℕ) (hn : 0 < n) :
    ∃ t ≤ TMgoToInputStart_TimeBound n,
      TMlam.runFrom (lamAt n (ψGoto (some .start)) (lastPos n) 0 q) t =
        lamAt n (some (wrapDiv (.inr .intro))) (firstPos n) 0 q := by
  let c : Turing.Cfg 2 Bool TMgoToInputStart_States (List.replicate n true) :=
    { state := some .start
      inputPos := lastPos n
      workTapes := (lamAt n none (lastPos n) 0 q).workTapes
      workTapePos := fun _ => 0
      output := [] }
  obtain ⟨a1, a2, a3, a4, a5⟩ := goToInputStart_step c .start rfl
  have s1 : (TMgoToInputStart.step c).state = some .intro := by
    rw [a1]
    cases c.inputSymbol <;> rfl
  have p1 : (TMgoToInputStart.step c).inputPos.val = n - 1 := by
    have hd : TMgoToInputStart_InputtapeTransitions .start c.inputSymbol = SignType.neg := by
      cases c.inputSymbol <;> rfl
    rw [a2, hd]
    have hm := Turing.val_moveInputPos_eq c.inputPos SignType.neg
    simp only [SignType.neg_eq_neg_one, SignType.coe_neg_one] at hm
    have h0 : c.inputPos.val = n := rfl
    simp only [SignType.neg_eq_neg_one]
    omega
  obtain ⟨r1, r2, r3, r4, r5⟩ :=
    goToInputStart_scan (n - 1) (TMgoToInputStart.step c) s1 p1 (by simp)
  have run : TMgoToInputStart.runFrom c (n - 1 + 2 + 1) =
      TMgoToInputStart.runFrom (TMgoToInputStart.step c) (n - 1 + 2) :=
    Function.iterate_succ_apply _ _ _
  obtain ⟨u, hu, lifted⟩ := lift_halting TMgoToInputStart ψGoto sim_goto c
    (n - 1 + 2 + 1) (by rw [run]; exact r1)
  refine ⟨u, le_trans hu (by unfold TMgoToInputStart_TimeBound; omega), ?_⟩
  change TMlam.runFrom (c.mapState ψGoto) u = _
  rw [lifted, run]
  refine Turing.Cfg.ext ?_ ?_ (r3.trans a3) (r4.trans a4) (r5.trans a5)
  · change ψGoto _ = _
    rw [r1]
    rfl
  · apply Fin.ext
    exact r2


/-
## Phase 4: power of two test (uses TMpow2_Correct)
-/

/-- TMpow2_Correct gives the output; we also need that it has halted -/
theorem pow2_halted (b : Bool) (bs : List Bool) :
    (TMpow2.runFrom (pow2Cfg (b :: bs)) ((b :: bs).length + 1 + 3)).state = none := by
  have hI0 : Pow2Inv (b :: bs) (pow2Cfg (b :: bs)) .intro 0 := ⟨rfl, rfl, rfl, rfl⟩
  have h1 := pow2_intro_some _ _ b hI0 (by simp)
  have h2 := pow2_to_lsb_some _ _ b h1 (by simp)
  have h3 : Pow2Inv (b :: bs) (TMpow2.runFrom (pow2Cfg (b :: bs)) 3) .scan_zero 0 :=
    pow2_to_lsb_none _ _ h2
  obtain ⟨e1, -⟩ := pow2_phase2 (b :: bs) (b :: bs) 0 (by simp) rfl
    (TMpow2.runFrom (pow2Cfg (b :: bs)) 3) (by simp) (by simpa using h3)
  rw [pow2_runFrom_add]
  exact e1

/-- TMpow2 only reads and moves work tape 1, so work tape 0 and the input may be anything -/
theorem pow2_reads_tape1 {input : List Bool}
    (c : Turing.Cfg 2 Bool TMpow2_States input) (d : Turing.Cfg 2 Bool TMpow2_States [])
    (hs : c.state = d.state) (ht : c.workTapes 1 = d.workTapes 1)
    (hp : c.workTapePos 1 = d.workTapePos 1) (ho : c.output = d.output) (t : ℕ) :
    ((TMpow2.runFrom c t).state = (TMpow2.runFrom d t).state ∧
      (TMpow2.runFrom c t).output = (TMpow2.runFrom d t).output) ∧
    (TMpow2.runFrom c t).workTapes 1 = (TMpow2.runFrom d t).workTapes 1 ∧
    (TMpow2.runFrom c t).workTapePos 1 = (TMpow2.runFrom d t).workTapePos 1 := by
  induction t with
  | zero => exact ⟨⟨hs, ho⟩, ht, hp⟩
  | succ t ih =>
    obtain ⟨⟨s', o'⟩, t', p'⟩ := ih
    rw [runFrom_succ', runFrom_succ']
    generalize TMpow2.runFrom c t = a at s' o' t' p' ⊢
    generalize TMpow2.runFrom d t = b at s' o' t' p' ⊢
    rcases ha : a.state with _ | q
    · have hb : b.state = none := by rw [← s', ha]
      rw [Turing.MultiTapeTM.step_of_halt ha, Turing.MultiTapeTM.step_of_halt hb]
      exact ⟨⟨s', o'⟩, t', p'⟩
    have hb : b.state = some q := by rw [← s', ha]
    have hw : a.workTapeSymbols 1 = b.workTapeSymbols 1 := by
      simp only [Turing.Cfg.workTapeSymbols, t', p']
    have eq : ∀ i, TMpow2.tr q i a.workTapeSymbols = TMpow2.tr q i b.workTapeSymbols := by
      intro i
      have e1 : TMpow2_WorktapeTransitions q a.workTapeSymbols =
          TMpow2_WorktapeTransitions q b.workTapeSymbols := by
        unfold TMpow2_WorktapeTransitions; rw [hw]
      have e2 : TMpow2_StateTransitions q a.workTapeSymbols =
          TMpow2_StateTransitions q b.workTapeSymbols := by
        unfold TMpow2_StateTransitions; rw [hw]
      have e3 : TMpow2_Output q a.workTapeSymbols = TMpow2_Output q b.workTapeSymbols := by
        unfold TMpow2_Output; rw [hw]
      simp only [TMpow2, Turing.MultiTapeTM.tr_ofTr, TMpow2_TransitionFunction, e1, e2, e3]
    have blind : TMpow2.tr q a.inputSymbol b.workTapeSymbols =
        TMpow2.tr q b.inputSymbol b.workTapeSymbols := by
      simp only [TMpow2, Turing.MultiTapeTM.tr_ofTr]; rfl
    rw [Turing.MultiTapeTM.step_of_state ha, Turing.MultiTapeTM.step_of_state hb, eq, blind]
    generalize TMpow2.tr q b.inputSymbol b.workTapeSymbols = act
    refine ⟨⟨rfl, ?_⟩, ?_, ?_⟩
    · simp only [Turing.Action.apply, o']
    · simp only [Turing.Action.apply, t', p']
    · simp only [Turing.Action.apply, p']

theorem lam_pow_rem (n q r : ℕ) (hq : 0 < q) (p : Fin ((List.replicate n true).length + 2)) :
    ∃ t ≤ TMpow2_TimeBound (toBits q).length,
      (TMlam.runFrom (lamAt n (some (.inr .intro)) p r q) t).state = none ∧
      (TMlam.runFrom (lamAt n (some (.inr .intro)) p r q) t).output =
        if (toBits q).count true = 1 then [true] else [false] := by
  obtain ⟨b, bs, hb⟩ : ∃ b bs, toBits q = b :: bs := by
    cases q with
    | zero => omega
    | succ m => exact ⟨_, _, toBits_cons m⟩
  let c : Turing.Cfg 2 Bool TMpow2_States (List.replicate n true) :=
    { state := some .intro
      inputPos := p
      workTapes := (lamAt n none p r q).workTapes
      workTapePos := fun _ => 0
      output := [] }
  let T := (toBits q).length + 1 + 3
  have hT : T ≤ TMpow2_TimeBound (toBits q).length := by
    unfold TMpow2_TimeBound T
    rw [hb, List.length_cons]
    omega
  have halted : (TMpow2.runFrom (pow2Cfg (toBits q)) T).state = none := by
    unfold T
    rw [hb]
    exact pow2_halted b bs
  have out : (TMpow2.runFrom (pow2Cfg (toBits q)) T).output =
      if (toBits q).count true = 1 then [true] else [false] := by
    rw [← runFrom_stays _ _ hT halted, TMpow2_Correct]
    simp [hb]
  obtain ⟨m, -⟩ := pow2_reads_tape1 c (pow2Cfg (toBits q)) rfl (by
      change emulateTape (toBits q) 0 = _
      exact (emulate_eq _).symm) rfl rfl T
  obtain ⟨u, hu, run⟩ := lift_halting TMpow2 ψPow sim_pow c T (m.1.trans halted)
  have start : c.mapState ψPow = lamAt n (some (.inr .intro)) p r q := rfl
  rw [start] at run
  refine ⟨u, le_trans hu hT, ?_, ?_⟩
  · rw [run]
    change ψPow (TMpow2.runFrom c T).state = none
    rw [m.1, halted]
    rfl
  · rw [run]
    exact m.2.trans out


/-
## The search loop, by induction on the number of values of q still to try
-/

theorem lam_loop (n d : ℕ) (hn : 0 < n) (hd : SmallestNonDivisor n d) :
    ∀ (j q : ℕ), 2 ≤ q → q + j = d →
      ∃ checks retries,
        checks ≤ (j + 1) * divisibilityTimeBound n d ∧
        retries ≤ j * (TMsucc_TimeBound (toBits d).length + TMgoToInputStart_TimeBound n) ∧
        TMlam.runFrom (lamAt n (some (wrapDiv (.inr .intro))) (firstPos n) 0 q)
            (checks + retries) =
          lamAt n (some (.inr .intro)) (lastPos n) (n % d) d := by
  obtain ⟨_, hnd, hmin⟩ := hd
  -- a smaller q needs at most as much time
  have mono : ∀ q ≤ d, divisibilityTimeBound n q ≤ divisibilityTimeBound n d ∧
      TMsucc_TimeBound (toBits q).length ≤ TMsucc_TimeBound (toBits d).length := by
    intro q h
    have := toBits_length_mono h
    constructor
    · unfold divisibilityTimeBound TMsucc_TimeBound TMcompareQ_TimeBound
      dsimp only
      gcongr
    · unfold TMsucc_TimeBound
      omega
  intro j
  induction j with
  | zero =>
    intro q hq hqd
    obtain rfl : q = d := by omega
    obtain ⟨t, ht, run⟩ := lam_check n q (by omega)
    rw [ite_eq_right hnd] at run
    exact ⟨t, 0, by simpa using ht, by simp, by simpa using run⟩
  | succ j ih =>
    intro q hq hqd
    have hdvd : q ∣ n := hmin q hq (by omega)
    obtain ⟨t1, ht1, r1⟩ := lam_check n q (by omega)
    rw [ite_eq_left hdvd, Nat.mod_eq_zero_of_dvd hdvd] at r1
    obtain ⟨t2, ht2, r2⟩ := lam_succ n q
    obtain ⟨t3, ht3, r3⟩ := lam_rewind n (q + 1) hn
    obtain ⟨checks, retries, hc, hr, r4⟩ := ih (q + 1) (by omega) (by omega)
    obtain ⟨m1, m2⟩ := mono q (by omega)
    refine ⟨t1 + checks, t2 + t3 + retries, ?_, ?_, ?_⟩
    · rw [Nat.succ_mul (j + 1)]
      omega
    · rw [Nat.succ_mul j]
      omega
    · rw [show t1 + checks + (t2 + t3 + retries) = t1 + (t2 + (t3 + (checks + retries)))
          by omega,
        runFrom_add', r1, runFrom_add', r2, runFrom_add', r3, r4]


/-
## Powers of two have exactly one asserted bit
-/

theorem toBits_even (m : ℕ) (h : 0 < m) : toBits (2 * m) = false :: toBits m := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * m = k + 1 := ⟨2 * m - 1, by omega⟩
  rw [hk, toBits_cons, ← hk]
  simp

theorem toBits_odd (m : ℕ) : toBits (2 * m + 1) = true :: toBits m := by
  rw [toBits_cons, show (2 * m + 1) / 2 = m by omega]
  simp

theorem count_toBits_eq_zero (q : ℕ) : (toBits q).count true = 0 ↔ q = 0 := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp [toBits_zero]
    rcases Nat.even_or_odd' q with ⟨m, rfl | rfl⟩
    · rw [toBits_even m (by omega)]
      simp [ih m (by omega)]
    · rw [toBits_odd]
      simp

theorem count_toBits_eq_one (q : ℕ) : (toBits q).count true = 1 ↔ ∃ k, q = 2 ^ k := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp only [toBits_zero, List.count_nil]
      refine ⟨fun h => absurd h (by omega), fun ⟨k, h⟩ => ?_⟩
      have := Nat.two_pow_pos k
      omega
    rcases Nat.even_or_odd' q with ⟨m, rfl | rfl⟩
    · have hm : 0 < m := by omega
      rw [toBits_even m hm, List.count_cons_of_ne (by simp), ih m (by omega)]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k + 1, by rw [pow_succ]; omega⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk
        | succ k => exact ⟨k, by rw [pow_succ] at hk; omega⟩
    · rw [toBits_odd, List.count_cons_self, Nat.add_eq_right, count_toBits_eq_zero]
      constructor
      · rintro rfl
        exact ⟨0, rfl⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk; omega
        | succ k => rw [pow_succ] at hk; omega


/-
## Correctness
-/

/-- within the time bound TMlam halts, and it answers whether d is a power of two -/
theorem TMlam_Correct_at (n d : ℕ) (hn : 0 < n) (hd : SmallestNonDivisor n d) :
    let final := TMlam.runFrom (lamCfg n) (TMlam_TimeBound n (d - 1) d)
    final.state = none ∧
    final.output = if (toBits d).count true = 1 then [true] else [false] := by
  intro final
  have hd2 : 2 ≤ d := hd.1
  obtain ⟨t0, ht0, r0⟩ := lam_init n
  obtain ⟨checks, retries, hc, hr, r1⟩ := lam_loop n d hn hd (d - 2) 2 le_rfl (by omega)
  -- on the last round the remainder is not 0, but Pow2 only needs tape 1:
  -- we run it with that remainder left on tape 0
  obtain ⟨t2, ht2, hs, ho⟩ := lam_pow_rem n d (n % d) (by omega) (lastPos n)
  have run : TMlam.runFrom (lamCfg n) (t0 + checks + retries + t2) =
      TMlam.runFrom (lamAt n (some (.inr .intro)) (lastPos n) (n % d) d) t2 := by
    rw [show t0 + checks + retries + t2 = t0 + ((checks + retries) + t2) by omega,
      runFrom_add', r0, runFrom_add', r1]
  have le : t0 + checks + retries + t2 ≤ TMlam_TimeBound n (d - 1) d := by
    refine TMlam_time n (d - 1) d t0 checks retries t2 ht0 ?_ ?_ ht2
    · rwa [show d - 2 + 1 = d - 1 by omega] at hc
    · rwa [show d - 1 - 1 = d - 2 by omega]
  have halted : (TMlam.runFrom (lamCfg n) (t0 + checks + retries + t2)).state = none := by
    rw [run]
    exact hs
  have e : final = TMlam.runFrom (lamCfg n) (t0 + checks + retries + t2) :=
    runFrom_stays _ _ le halted
  rw [e]
  exact ⟨halted, by rw [run]; exact ho⟩

theorem exists_smallestNonDivisor (n : ℕ) (hn : 0 < n) : ∃ d, SmallestNonDivisor n d := by
  classical
  have ex : ∃ d, 2 ≤ d ∧ ¬ d ∣ n :=
    ⟨n + 1, by omega, fun h => by have := Nat.le_of_dvd hn h; omega⟩
  refine ⟨Nat.find ex, (Nat.find_spec ex).1, (Nat.find_spec ex).2, fun p hp hlt => ?_⟩
  by_contra h
  exact Nat.find_min ex hlt ⟨hp, h⟩

theorem smallestNonDivisor_unique {n a b : ℕ} (ha : SmallestNonDivisor n a)
    (hb : SmallestNonDivisor n b) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact absurd (hb.2.2 a ha.1 h) ha.2.1
  · exact h
  · exact absurd (ha.2.2 b hb.1 h) hb.2.1
-- ↑ MADE BY AI ↑ --


/--
TMlam decides the AltMehlhorn language, outputs true if n is accepted
false otherwise
-/
theorem TMlam_Correct
  -- n greater than 0
  (n : ℕ)
  (hn : 0 < n) :
    -- exists time steps t and output bool b
    ∃ (t : ℕ) (b : Bool),
      -- that halt the machine
      (TMlam.runFrom (lamCfg n) t).state = none ∧
      -- output a bool
      (TMlam.runFrom (lamCfg n) t).output = [b] ∧
      -- that bool is true, if n is accepted by the AltMehlhorn language
      -- false otherwise
      (b = true ↔ AltMehlhorn n) := by
  -- ↓ MADE BY AI ↓ --
  obtain ⟨d, hd⟩ := exists_smallestNonDivisor n hn
  obtain ⟨hs, ho⟩ := TMlam_Correct_at n d hn hd
  refine ⟨_, decide ((toBits d).count true = 1), hs, ?_, ?_⟩
  · rw [ho]
    by_cases h : (toBits d).count true = 1 <;> simp [h]
  · rw [decide_eq_true_iff, count_toBits_eq_one]
    constructor
    · exact fun h => ⟨d, hd, h⟩
    · rintro ⟨q, hq, h⟩
      rwa [smallestNonDivisor_unique hd hq]
  -- ↑ MADE BY AI ↑ --


-- ↓ MADE BY AI ↓ --
/-- `d` is the smallest non divisor of `n`; used to evaluate the examples -/
theorem TMlam_example
  (n d : ℕ)
  (b : Bool)
  (hn : 0 < n)
  (hd2 : 2 ≤ d)
  (hnd : ¬ d ∣ n)
  (hmin : ∀ p < d, 2 ≤ p → p ∣ n)
  (hb : decide ((toBits d).count true = 1) = b) :
    (TMlam.runFrom (lamCfg n) (TMlam_TimeBound n (d - 1) d)).output = [b] := by
  rw [(TMlam_Correct_at n d hn ⟨hd2, hnd, fun p h1 h2 => hmin p h2 h1⟩).2, ← hb]
  by_cases h : (toBits d).count true = 1 <;> simp [h]
-- ↑ MADE BY AI ↑ --

-- n = 1, Maxq is 2 (it is smallest non divisor and a power of two) then only one
-- round is needed as we initialze Q to 2
example : (TMlam.runFrom lamCfg1 (TMlam_TimeBound 1 1 2)).output = [true] :=
  -- ↓ MADE BY AI ↓ --
  TMlam_example 1 2 true (by decide) (by decide) (by decide) (by decide)
    (by simp [toBits])
  -- ↑ MADE BY AI ↑ --

-- n = 2, Maxq 3, two rounds: 2 and 3
example : (TMlam.runFrom lamCfg2 (TMlam_TimeBound 2 2 3)).output = [false] :=
  -- ↓ MADE BY AI ↓ --
  TMlam_example 2 3 false (by decide) (by decide) (by decide) (by decide)
    (by simp [toBits])
  -- ↑ MADE BY AI ↑ --

-- n = 12, Maxq 5, four rounds: 2, 3, 4, 5
example : (TMlam.runFrom lamCfg12 (TMlam_TimeBound 12 4 5)).output = [false] :=
  -- ↓ MADE BY AI ↓ --
  TMlam_example 12 5 false (by decide) (by decide) (by decide) (by decide)
    (by simp [toBits])
  -- ↑ MADE BY AI ↑ --

-- n = 15, Maxq 2, single round: 2
example : (TMlam.runFrom lamCfg15 (TMlam_TimeBound 15 1 2)).output = [true] :=
  -- ↓ MADE BY AI ↓ --
  TMlam_example 15 2 true (by decide) (by decide) (by decide) (by decide)
    (by simp [toBits])
  -- ↑ MADE BY AI ↑ --

-- n = 18, Maxq 4, rounds 2-4
example : (TMlam.runFrom lamCfg18 (TMlam_TimeBound 18 3 4)).output = [true] :=
  -- ↓ MADE BY AI ↓ --
  TMlam_example 18 4 true (by decide) (by decide) (by decide) (by decide)
    (by simp [toBits])

-- n = 60, Maxq 7, rounds 2-7
example : (TMlam.runFrom lamCfg60 (TMlam_TimeBound 60 6 7)).output = [false] :=
  -- ↓ MADE BY AI ↓ --
  TMlam_example 60 7 false (by decide) (by decide) (by decide) (by decide)
    (by simp [toBits])
  -- ↑ MADE BY AI ↑ --
