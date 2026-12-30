import FAA2026.TM.Components.DivisibilityQN

import FAA2026.Correctness.Components.Succ
import FAA2026.Correctness.Components.CheckInput
import FAA2026.Correctness.Components.ClearWorktape0
import FAA2026.Correctness.Components.CompareQ

import FAA2026.Encoding.Binary

-- ↓ MADE BY AI ↓ --
/-!
Helper lemmas for TMdivisibilityQN's `divisibility_iteration_time` proof.

Needs imports of DivisibilityQN, the files holding your component proofs
(TMsucc_correct, cmpCfg/scan_left/..., clearWorktape0Cfg_correct)
and FAA2026.Encoding.Tape.
-/

variable {input : List Bool}

/-! ## 1. Lift a component run into a bigger machine (used 3 times) -/

theorem lift_run {S S' : Type*}
    {tm : Turing.MultiTapeTM 2 Bool S} {tm' : Turing.MultiTapeTM 2 Bool S'}
    (φ : Option S → Option S') (live : S → Prop)
    (hsim : ∀ (c : Turing.Cfg 2 Bool S input) q, c.state = some q → live q →
      tm'.step (c.mapState φ) = (tm.step c).mapState φ)
    (hdead : ∀ (c : Turing.Cfg 2 Bool S input) q, c.state = some q → ¬ live q →
      tm.step c = { c with state := none })
    (c : Turing.Cfg 2 Bool S input) (t : ℕ)
    (hend : (∀ q, ¬ live q → φ (some q) = φ none) ∨ (tm.runFrom c t).state ≠ none) :
    ∃ u ≤ t, Relation.RelatesInSteps (fun a b => (a, b) ∈ tm'.stepRel input)
      (c.mapState φ) ((tm.runFrom c t).mapState φ) u := by
  have stay : ∀ (d : Turing.Cfg 2 Bool S input) n, d.state = none → tm.runFrom d n = d :=
    fun d n hd => Function.iterate_fixed (Turing.MultiTapeTM.step_of_halt hd) n
  induction t generalizing c with
  | zero => exact ⟨0, le_rfl, .refl _⟩
  | succ t ih =>
    have e : tm.runFrom c (t + 1) = tm.runFrom (tm.step c) t :=
      Function.iterate_succ_apply _ _ _
    rcases hc : c.state with _ | q
    · rw [stay c _ hc]
      exact ⟨0, Nat.zero_le _, .refl _⟩
    by_cases hl : live q
    · rw [e] at hend ⊢
      obtain ⟨u, hu, run⟩ := ih _ hend
      exact ⟨u + 1, by omega,
        run.head _ _ _ _ (tm'.step_iff.mpr (hsim c q hc hl))⟩
    · have hn := hdead c q hc hl
      have hs : (tm.step c).state = none := by rw [hn]
      rw [e, stay _ _ hs] at hend ⊢
      rcases hend with h | h
      · have same : (tm.step c).mapState φ = c.mapState φ := by
          rw [hn]
          simp only [Turing.Cfg.mapState, hc, h q hl]
        rw [same]
        exact ⟨0, Nat.zero_le _, .refl _⟩
      · exact absurd hs h

/-! ## 2. Run at head position `h` = run at head position 0 on input `[]`
This reuses the compare and clear proofs without editing them. -/

structure Moved {S : Type*} (h : ℤ) (c : Turing.Cfg 2 Bool S input)
    (d : Turing.Cfg 2 Bool S []) : Prop where
  state : c.state = d.state
  tapes : ∀ i z, c.workTapes i (z + h) = d.workTapes i z
  pos : ∀ i, c.workTapePos i = d.workTapePos i + h

theorem moved_runFrom {S : Type*} (tm : Turing.MultiTapeTM 2 Bool S)
    (blind : ∀ q i i' w, tm.tr q i w = tm.tr q i' w)
    (quiet : ∀ q i w, (tm.tr q i w).inputTape = 0 ∧ (tm.tr q i w).output = none)
    (h : ℤ) (c : Turing.Cfg 2 Bool S input) (d : Turing.Cfg 2 Bool S [])
    (m : Moved h c d) (n : ℕ) :
    Moved h (tm.runFrom c n) (tm.runFrom d n) ∧
      (tm.runFrom c n).inputPos = c.inputPos ∧
      (tm.runFrom c n).output = c.output := by
  unfold Turing.MultiTapeTM.runFrom
  induction n with
  | zero => exact ⟨m, rfl, rfl⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    obtain ⟨m', hi, ho⟩ := ih
    generalize tm.step^[n] c = a at m' hi ho ⊢
    generalize tm.step^[n] d = b at m' ⊢
    rcases ha : a.state with _ | q
    · have hb : b.state = none := by rw [← m'.state, ha]
      rw [Turing.MultiTapeTM.step_of_halt ha, Turing.MultiTapeTM.step_of_halt hb]
      exact ⟨m', hi, ho⟩
    have hb : b.state = some q := by rw [← m'.state, ha]
    have hw : a.workTapeSymbols = b.workTapeSymbols := by
      funext i
      change a.workTapes i (a.workTapePos i) = b.workTapes i (b.workTapePos i)
      rw [m'.pos, m'.tapes]
    rw [Turing.MultiTapeTM.step_of_state ha, Turing.MultiTapeTM.step_of_state hb, hw,
      blind q a.inputSymbol b.inputSymbol]
    obtain ⟨q1, q2⟩ := quiet q b.inputSymbol b.workTapeSymbols
    generalize tm.tr q b.inputSymbol b.workTapeSymbols = act at q1 q2 ⊢
    refine ⟨⟨rfl, ?_, ?_⟩, ?_, ?_⟩
    · intro i z
      simp only [Turing.Action.apply]
      cases (act.workTapes i).1 with
      | none => exact m'.tapes i z
      | some s => simp [Function.update_apply, m'.pos, m'.tapes]
    · intro i
      simp only [Turing.Action.apply, m'.pos]
      omega
    · simp [Turing.Action.apply, q1, hi]
    · simp [Turing.Action.apply, q2, ho]

theorem emulate_shift (b : List Bool) (h z : ℤ) :
    emulateTape b h (z + h) = if 0 < z then none else b[(-z).toNat]? := by
  unfold emulateTape
  rw [show h - (z + h) = -z by omega]
  split_ifs <;> first | rfl | (exfalso; omega)

/-! ## 3. Exact final configuration of compare (put next to `finish_step`) -/

theorem compare_exact (q n : List Bool) :
    TMcompareQ.runFrom (cmpCfg q n (some .intro) 0) (2 + 2 * matchLen q n) =
      cmpCfg q n (some (if q = n then .is_eq else .not_eq)) 0 := by
  have ht : 2 + 2 * matchLen q n =
      1 + (matchLen q n + (1 + matchLen q n)) := by omega
  unfold Turing.MultiTapeTM.runFrom
  rw [ht, Function.iterate_add_apply, Function.iterate_add_apply,
    Function.iterate_add_apply, scan_left q n _ le_rfl, Function.iterate_one, turn_step,
    scan_right q n _ (by by_cases e : q = n <;> simp [e]) _ le_rfl,
    show -(matchLen q n : ℤ) + 1 + (matchLen q n : ℤ) = 1 by omega]
  have h0 : cmpRead q n 1 0 = none := by simp [cmpRead, bitTape]
  have h1 : cmpRead q n 1 1 = none := by simp [cmpRead, bitTape]
  rw [step_cmpCfg q n _ (some (if q = n then .is_eq else .not_eq)) 1 .neg
    (by split <;> simp [TMcompareQ_WorktapeTransitions, h0, h1])
    (by split <;> simp [TMcompareQ_StateTransitions, h0, h1])]
  rfl

/-! ## 4. Frame: succ leaves tape 1, the input head and the output alone -/

theorem frame {S : Type*} (tm : Turing.MultiTapeTM 2 Bool S) (j : Fin 2)
    (H : ∀ q i w, (tm.tr q i w).inputTape = 0 ∧ (tm.tr q i w).output = none ∧
      (tm.tr q i w).workTapes j = (none, 0))
    (c : Turing.Cfg 2 Bool S input) (n : ℕ) :
    (tm.runFrom c n).inputPos = c.inputPos ∧ (tm.runFrom c n).output = c.output ∧
      (tm.runFrom c n).workTapes j = c.workTapes j ∧
      (tm.runFrom c n).workTapePos j = c.workTapePos j := by
  unfold Turing.MultiTapeTM.runFrom
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    generalize tm.step^[n] c = a at ih ⊢
    rcases ha : a.state with _ | q
    · rwa [Turing.MultiTapeTM.step_of_halt ha]
    rw [Turing.MultiTapeTM.step_of_state ha]
    obtain ⟨h1, h2, h3⟩ := H q a.inputSymbol a.workTapeSymbols
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Turing.Action.apply, h1, h2, h3, ih]

/-! ## 5. State maps of the three components inside the full machine -/

def gOut : Option TMsuccToClear_States → Option TMdivisibilityQN_States
  | none => some (.inr .intro)
  | some x => some (.inl x)

def gMid : Option TMsuccThenComp_States → Option TMsuccToClear_States
  | some (.inr .not_eq) => none
  | some (.inr .is_eq) => some (.inr .intro)
  | x => x.map .inl

def φSucc (o : Option TMsucc_States) :=
  gOut (gMid (Turing.MultiTapeTM.handOver (.intro : TMcompareQ_States) o))

def φCmp (o : Option TMcompareQ_States) := gOut (gMid (o.map .inr))

def φClear : Option TMclearWorktape0_States → Option TMdivisibilityQN_States
  | some .halt => gOut none
  | x => gOut (x.map .inr)

/-
`divisibility_iteration_time`, assembled from the helper lemmas.
Put this after the helpers and after `divisibilityLoopCfg`,
replacing the old theorem.
-/

/-! ## Facts about the encoding (depend on FAA2026.Encoding.Binary) -/

/-! ## Facts about the encoding (depend on FAA2026.Encoding.Binary) -/

theorem natToTape_eq (n : ℕ) : natToTape n = emulateTape (toBits n) 1 := by
  unfold natToTape emulateTape
  rfl

theorem toBits_zero : toBits 0 = [] := by
  simp [toBits]

theorem toBits_cons (n : ℕ) :
    toBits (n + 1) = ((n + 1) % 2 == 1) :: toBits ((n + 1) / 2) := by
  rw [toBits]

theorem toBits_succ (n : ℕ) : toBits (n + 1) = succReverse (toBits n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [toBits, succReverse]
    | succ m =>
      rw [toBits_cons (m + 1), toBits_cons m]
      rcases Nat.mod_two_eq_zero_or_one (m + 1) with h | h
      · have h1 : (m + 1 + 1) % 2 = 1 := by omega
        have h2 : (m + 1 + 1) / 2 = (m + 1) / 2 := by omega
        rw [h, h1, h2]
        rfl
      · have h1 : (m + 1 + 1) % 2 = 0 := by omega
        have h2 : (m + 1 + 1) / 2 = (m + 1) / 2 + 1 := by omega
        rw [h, h1, h2, ih ((m + 1) / 2) (by omega)]
        rfl

/-- number represented by a list of bits, least significant first -/
def bitsValue : List Bool → ℕ
  | [] => 0
  | b :: r => (if b then 1 else 0) + 2 * bitsValue r

theorem bitsValue_succReverse (l : List Bool) :
    bitsValue (succReverse l) = bitsValue l + 1 := by
  induction l with
  | nil => rfl
  | cons b r ih => cases b <;> simp [succReverse, bitsValue, ih] <;> omega

theorem bitsValue_toBits (n : ℕ) : bitsValue (toBits n) = n := by
  induction n with
  | zero => simp [toBits, bitsValue]
  | succ n ih => rw [toBits_succ, bitsValue_succReverse, ih]

theorem toBits_inj {a b : ℕ} (h : toBits a = toBits b) : a = b := by
  have := congrArg bitsValue h
  rwa [bitsValue_toBits, bitsValue_toBits] at this

theorem toBits_length_mono {a b : ℕ} (h : a ≤ b) :
    (toBits a).length ≤ (toBits b).length := by
  have step : ∀ l : List Bool, l.length ≤ (succReverse l).length := by
    intro l
    induction l with
    | nil => simp [succReverse]
    | cons c r ih => cases c <;> simp [succReverse, ih]
  refine monotone_nat_of_le_succ (f := fun n => (toBits n).length) (fun n => ?_) h
  change (toBits n).length ≤ (toBits (n + 1)).length
  rw [toBits_succ]
  exact step _

theorem emulate_pred (b : List Bool) (p : ℤ) :
    emulateTape b 0 (p - 1) = emulateTape b 1 p := by
  unfold emulateTape
  rw [show (0 : ℤ) - (p - 1) = 1 - p by omega]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- A relabelled adapter only changes the next state. -/
theorem adaptedTr_mapState {S S' : Type*} (tm : Turing.MultiTapeTM 2 Bool S)
    (φ : Option S → Option S') (s : S) (i : Option Bool) (w : Fin 2 → Option Bool) :
    tm.adaptedTr (Turing.MultiTapeNTM.Adapter.mapState φ) s i w =
      { tm.tr s i w with state := φ (tm.tr s i w).state } :=
  rfl

/-- To simulate a step it is enough to compare the transition functions. -/
theorem step_of_tr {S S' : Type*} {input : List Bool}
    {tm : Turing.MultiTapeTM 2 Bool S} {tm' : Turing.MultiTapeTM 2 Bool S'}
    (φ : Option S → Option S') (c : Turing.Cfg 2 Bool S input) (s : S) (s' : S')
    (hc : c.state = some s) (hs : φ (some s) = some s')
    (htr : ∀ i w, tm'.tr s' i w =
      { tm.tr s i w with state := φ (tm.tr s i w).state }) :
    tm'.step (c.mapState φ) = (tm.step c).mapState φ := by
  have hm : (c.mapState φ).state = some s' := by
    change φ c.state = _
    rw [hc, hs]
  have hi : (c.mapState φ).inputSymbol = c.inputSymbol := rfl
  have hw : (c.mapState φ).workTapeSymbols = c.workTapeSymbols := rfl
  rw [Turing.MultiTapeTM.step_of_state hm, Turing.MultiTapeTM.step_of_state hc, hi, hw, htr]
  rfl
-- ↑ MADE BY AI ↑ --
