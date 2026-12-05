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
  (bits : List Bool) :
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
      if i = 1 then
        fun pos =>
        -- each list element at its position, MSB first
          if pos < 0 then none else bits[pos.toNat]?
      else
        fun _ => none
    -- all tapes start at position 0, MSB symbol of the string
    workTapePos := fun _ => 0
  }


-- output, true
def cfg1000 := pow2Cfg [true, false, false, false]
-- output, false
def cfg0001 := pow2Cfg [false, false, false, true]
-- output, false
def cfg0101 := pow2Cfg [false, true, false, true]
-- output, true
def cfgZero := pow2Cfg [false]
-- output, false
def cfgOne := pow2Cfg [true]
-- output, false
def cfgEmpty := pow2Cfg []


-- ↓ MADE BY AI ↓ --
/-! ## Proof of `pow2Cfg_output` -/

/-! ### API shim (the only part that touches Cslib) -/

theorem pow2_step_eq (c : Turing.Cfg 2 Bool TMpow2_States []) (q : TMpow2_States)
    (h : c.state = some q) :
    TMpow2.step c = (TMpow2_TransitionFunction q c.inputSymbol c.workTapeSymbols).apply c := by
  rw [Turing.MultiTapeTM.step_of_state h]
  simp only [TMpow2, Turing.MultiTapeTM.tr_ofTr]

theorem pow2_step_halt (c : Turing.Cfg 2 Bool TMpow2_States []) (h : c.state = none) :
    TMpow2.step c = c :=
  Turing.MultiTapeTM.step_of_halt h

theorem pow2_runFrom_zero (c : Turing.Cfg 2 Bool TMpow2_States []) :
    TMpow2.runFrom c 0 = c := rfl

theorem pow2_runFrom_succ_right (c : Turing.Cfg 2 Bool TMpow2_States []) (t : Nat) :
    TMpow2.runFrom c (t+1) = TMpow2.step (TMpow2.runFrom c t) := by
  first
    | (unfold Turing.MultiTapeTM.runFrom; exact Function.iterate_succ_apply' _ _ _)

/-! ### derived run lemmas (pure Lean) -/

theorem pow2_runFrom_one (c : Turing.Cfg 2 Bool TMpow2_States []) :
    TMpow2.runFrom c 1 = TMpow2.step c := by
  rw [pow2_runFrom_succ_right, pow2_runFrom_zero]

theorem pow2_runFrom_succ (c : Turing.Cfg 2 Bool TMpow2_States []) (t : Nat) :
    TMpow2.runFrom c (t+1) = TMpow2.runFrom (TMpow2.step c) t := by
  induction t generalizing c with
  | zero => rw [pow2_runFrom_one, pow2_runFrom_zero]
  | succ t ih => rw [pow2_runFrom_succ_right, ih, pow2_runFrom_succ_right]

theorem pow2_runFrom_add (c : Turing.Cfg 2 Bool TMpow2_States []) (a b : Nat) :
    TMpow2.runFrom c (a+b) = TMpow2.runFrom (TMpow2.runFrom c b) a := by
  induction b generalizing c with
  | zero => rw [Nat.add_zero, pow2_runFrom_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, pow2_runFrom_succ, ih, pow2_runFrom_succ]

theorem pow2_runFrom_halt (c : Turing.Cfg 2 Bool TMpow2_States []) (h : c.state = none)
    (t : Nat) : TMpow2.runFrom c t = c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [pow2_runFrom_succ_right, ih, pow2_step_halt c h]

/-! ### one-step lemmas and the two phases -/

/-! ===== shared proof body ===== -/

theorem pow2_wt_fst (q : TMpow2_States) (w : Fin 2 → Option Bool) (i : Fin 2) :
    (TMpow2_WorktapeTransitions q w i).1 = none := by
  unfold TMpow2_WorktapeTransitions
  cases q <;> cases h : w 1 <;> simp (config := { failIfUnchanged := false }) only [Fin.isValue,
    SignType.neg_eq_neg_one, SignType.zero_eq_zero] <;> (split) <;> (rfl)

theorem pow2_step_fields (c : Turing.Cfg 2 Bool TMpow2_States []) (q : TMpow2_States)
    (h : c.state = some q) :
    (TMpow2.step c).state = TMpow2_StateTransitions q c.workTapeSymbols ∧
    (TMpow2.step c).workTapes = c.workTapes ∧
    (TMpow2.step c).workTapePos 1 =
      c.workTapePos 1 + ((TMpow2_WorktapeTransitions q c.workTapeSymbols 1).2 : Int) ∧
    (TMpow2.step c).output = c.output ++ (TMpow2_Output q c.workTapeSymbols).toList := by
  rw [pow2_step_eq c q h]
  refine ⟨rfl, ?_, rfl, rfl⟩
  funext i
  simp [Turing.Action.apply, TMpow2_TransitionFunction, pow2_wt_fst]

def Pow2Inv (bits : List Bool) (c : Turing.Cfg 2 Bool TMpow2_States [])
    (q : TMpow2_States) (p : Int) : Prop :=
  c.state = some q ∧ c.workTapePos 1 = p ∧
    c.workTapes = (pow2Cfg bits).workTapes ∧ c.output = []

theorem pow2_sym_at (bits : List Bool) (c : Turing.Cfg 2 Bool TMpow2_States [])
    (q : TMpow2_States) (p : Int) (hI : Pow2Inv bits c q p) :
    c.workTapeSymbols 1 = if p < 0 then none else bits[p.toNat]? := by
  obtain ⟨_, h2, h3, _⟩ := hI
  simp [Turing.Cfg.workTapeSymbols, h3, h2, pow2Cfg]

theorem pow2_move (bits : List Bool) (c : Turing.Cfg 2 Bool TMpow2_States [])
    (q : TMpow2_States) (q' : Option TMpow2_States) (p d : Int) (o : Option Bool)
    (hI : Pow2Inv bits c q p)
    (hs : TMpow2_StateTransitions q c.workTapeSymbols = q')
    (hd : ((TMpow2_WorktapeTransitions q c.workTapeSymbols 1).2 : Int) = d)
    (ho : TMpow2_Output q c.workTapeSymbols = o) :
    (TMpow2.step c).state = q' ∧ (TMpow2.step c).workTapePos 1 = p + d ∧
    (TMpow2.step c).workTapes = (pow2Cfg bits).workTapes ∧
    (TMpow2.step c).output = o.toList := by
  obtain ⟨h1, h2, h3, h4⟩ := hI
  obtain ⟨f1, f2, f3, f4⟩ := pow2_step_fields c q h1
  refine ⟨by rw [f1, hs], by rw [f3, hd, h2], by rw [f2, h3], by rw [f4, h4, ho]; simp⟩

-- intro on a nonempty cell
theorem pow2_intro_some (bits : List Bool) (c) (b : Bool)
    (hI : Pow2Inv bits c .intro 0) (hb : bits[0]? = some b) :
    Pow2Inv bits (TMpow2.step c) .to_lsb 0 := by
  have hsym : c.workTapeSymbols 1 = some b := by
    rw [pow2_sym_at bits c _ 0 hI]; simpa using hb
  obtain ⟨a1, a2, a3, a4⟩ := pow2_move bits c .intro (some .to_lsb) 0 0 none hI
    (by simp [TMpow2_StateTransitions, hsym])
    (by simp [TMpow2_WorktapeTransitions, SignType.cast])
    (by simp [TMpow2_Output, hsym])
  exact ⟨a1, by simpa using a2, a3, by simpa using a4⟩

-- intro on an empty cell: reject
theorem pow2_intro_none (bits : List Bool) (c)
    (hI : Pow2Inv bits c .intro 0) (hb : bits[0]? = none) :
    (TMpow2.step c).state = none ∧ (TMpow2.step c).output = [false] := by
  have hsym : c.workTapeSymbols 1 = none := by
    rw [pow2_sym_at bits c _ 0 hI]; simpa using hb
  obtain ⟨a1, a2, a3, a4⟩ := pow2_move bits c .intro none 0 0 (some false) hI
    (by simp [TMpow2_StateTransitions, hsym])
    (by simp [TMpow2_WorktapeTransitions, SignType.cast])
    (by simp [TMpow2_Output, hsym])
  exact ⟨a1, by simpa using a4⟩

theorem pow2_to_lsb_some (bits : List Bool) (c) (p : Int) (b : Bool)
    (hI : Pow2Inv bits c .to_lsb p) (hp : 0 ≤ p) (hb : bits[p.toNat]? = some b) :
    Pow2Inv bits (TMpow2.step c) .to_lsb (p+1) := by
  have hsym : c.workTapeSymbols 1 = some b := by
    rw [pow2_sym_at bits c _ p hI, ite_eq_right (by omega)]; exact hb
  obtain ⟨a1, a2, a3, a4⟩ := pow2_move bits c .to_lsb (some .to_lsb) p 1 none hI
    (by simp [TMpow2_StateTransitions, hsym])
    (by simp [TMpow2_WorktapeTransitions, hsym, SignType.cast])
    (by simp [TMpow2_Output])
  exact ⟨a1, a2, a3, by simpa using a4⟩

theorem pow2_to_lsb_none (bits : List Bool) (c) (p : Int)
    (hI : Pow2Inv bits c .to_lsb p) (hp : 0 ≤ p) (hb : bits[p.toNat]? = none) :
    Pow2Inv bits (TMpow2.step c) .scan_zero (p-1) := by
  have hsym : c.workTapeSymbols 1 = none := by
    rw [pow2_sym_at bits c _ p hI, ite_eq_right (by omega)]; exact hb
  obtain ⟨a1, a2, a3, a4⟩ := pow2_move bits c .to_lsb (some .scan_zero) p (-1) none hI
    (by simp [TMpow2_StateTransitions, hsym])
    (by simp [TMpow2_WorktapeTransitions, hsym, SignType.cast])
    (by simp [TMpow2_Output])
  exact ⟨a1, by rw [a2]; omega, a3, by simpa using a4⟩

theorem pow2_scan_zero_false (bits : List Bool) (c) (p : Int)
    (hI : Pow2Inv bits c .scan_zero p) (hp : 0 ≤ p) (hb : bits[p.toNat]? = some false) :
    Pow2Inv bits (TMpow2.step c) .scan_zero (p-1) := by
  have hsym : c.workTapeSymbols 1 = some false := by
    rw [pow2_sym_at bits c _ p hI, ite_eq_right (by omega)]; exact hb
  obtain ⟨a1, a2, a3, a4⟩ := pow2_move bits c .scan_zero (some .scan_zero) p (-1) none hI
    (by simp [TMpow2_StateTransitions, hsym])
    (by simp [TMpow2_WorktapeTransitions, hsym, SignType.cast])
    (by simp [TMpow2_Output, hsym])
  exact ⟨a1, by rw [a2]; omega, a3, by simpa using a4⟩

theorem pow2_scan_zero_true (bits : List Bool) (c) (p : Int)
    (hI : Pow2Inv bits c .scan_zero p) (hp : 0 ≤ p) (hb : bits[p.toNat]? = some true) :
    Pow2Inv bits (TMpow2.step c) .scan_one (p-1) := by
  have hsym : c.workTapeSymbols 1 = some true := by
    rw [pow2_sym_at bits c _ p hI, ite_eq_right (by omega)]; exact hb
  obtain ⟨a1, a2, a3, a4⟩ := pow2_move bits c .scan_zero (some .scan_one) p (-1) none hI
    (by simp [TMpow2_StateTransitions, hsym])
    (by simp [TMpow2_WorktapeTransitions, hsym, SignType.cast])
    (by simp [TMpow2_Output, hsym])
  exact ⟨a1, by rw [a2]; omega, a3, by simpa using a4⟩

theorem pow2_scan_one_false (bits : List Bool) (c) (p : Int)
    (hI : Pow2Inv bits c .scan_one p) (hp : 0 ≤ p) (hb : bits[p.toNat]? = some false) :
    Pow2Inv bits (TMpow2.step c) .scan_one (p-1) := by
  have hsym : c.workTapeSymbols 1 = some false := by
    rw [pow2_sym_at bits c _ p hI, ite_eq_right (by omega)]; exact hb
  obtain ⟨a1, a2, a3, a4⟩ := pow2_move bits c .scan_one (some .scan_one) p (-1) none hI
    (by simp [TMpow2_StateTransitions, hsym])
    (by simp [TMpow2_WorktapeTransitions, hsym, SignType.cast])
    (by simp [TMpow2_Output, hsym])
  exact ⟨a1, by rw [a2]; omega, a3, by simpa using a4⟩

theorem pow2_scan_one_true (bits : List Bool) (c) (p : Int)
    (hI : Pow2Inv bits c .scan_one p) (hp : 0 ≤ p) (hb : bits[p.toNat]? = some true) :
    (TMpow2.step c).state = none ∧ (TMpow2.step c).output = [false] := by
  have hsym : c.workTapeSymbols 1 = some true := by
    rw [pow2_sym_at bits c _ p hI, ite_eq_right (by omega)]; exact hb
  obtain ⟨a1, a2, a3, a4⟩ := pow2_move bits c .scan_one none p (-1) (some false) hI
    (by simp [TMpow2_StateTransitions, hsym])
    (by simp [TMpow2_WorktapeTransitions, hsym, SignType.cast])
    (by simp [TMpow2_Output, hsym])
  exact ⟨a1, by simpa using a4⟩

theorem pow2_scan_end (bits : List Bool) (c) (q : TMpow2_States)
    (hq : q = .scan_zero ∨ q = .scan_one) (hI : Pow2Inv bits c q (-1)) :
    (TMpow2.step c).output = [true] := by
  have hsym : c.workTapeSymbols 1 = none := by
    rw [pow2_sym_at bits c _ _ hI]; simp
  rcases hq with rfl | rfl
  · obtain ⟨a1, a2, a3, a4⟩ := pow2_move bits c .scan_zero none (-1) 0 (some true) hI
      (by simp [TMpow2_StateTransitions, hsym])
      (by simp [TMpow2_WorktapeTransitions, hsym, SignType.cast])
      (by simp [TMpow2_Output, hsym])
    simpa using a4
  · obtain ⟨a1, a2, a3, a4⟩ := pow2_move bits c .scan_one none (-1) 0 (some true) hI
      (by simp [TMpow2_StateTransitions, hsym])
      (by simp [TMpow2_WorktapeTransitions, hsym, SignType.cast])
      (by simp [TMpow2_Output, hsym])
    simpa using a4

/-- scanning phase: `m` cells (positions `m-1, …, 0`) are still to be read -/
theorem pow2_phase2 (bits : List Bool) :
    ∀ (m : Nat), m ≤ bits.length → ∀ (c : Turing.Cfg 2 Bool TMpow2_States []),
      (bits.drop m).count true ≤ 1 →
      Pow2Inv bits c (if (bits.drop m).count true = 0 then .scan_zero else .scan_one)
        ((m : Int) - 1) →
      (TMpow2.runFrom c (m+1)).output = if bits.count true ≤ 1 then [true] else [false] := by
  intro m
  induction m with
  | zero =>
    intro _ c hs hI
    rw [pow2_runFrom_one]
    have hout : (TMpow2.step c).output = [true] := by
      by_cases h0 : (bits.drop 0).count true = 0
      · rw [ite_eq_left h0] at hI
        exact pow2_scan_end bits c .scan_zero (Or.inl rfl) (by simpa using hI)
      · rw [ite_eq_right h0] at hI
        exact pow2_scan_end bits c .scan_one (Or.inr rfl) (by simpa using hI)
    rw [hout, ite_eq_left (by simpa using hs)]
  | succ m ih =>
    intro hm c hs hI
    have hK : (bits.take (m+1)).count true + (bits.drop (m+1)).count true = bits.count true := by
      rw [← List.count_append, List.take_append_drop]
    have hK' : (bits.drop (m+1)).count true ≤ bits.count true := by omega
    have hdrop : bits.drop m = bits[m] :: bits.drop (m+1) := List.drop_eq_getElem_cons (by omega)
    have hget : bits[m]? = some bits[m] := by simp [show m < bits.length by omega]
    have hpos : ((m + 1 : Nat) : Int) - 1 = (m : Int) := by omega
    have hpos' : (((m + 1 : Nat) : Int) - 1).toNat = m := by omega
    rw [hpos] at hI
    generalize hbdef : bits[m] = b at hdrop hget
    rw [pow2_runFrom_succ]
    have hgetp : bits[((m : Int)).toNat]? = some b := by simpa using hget
    have hm0 : (0 : Int) ≤ (m : Int) := by omega
    have hdc : (bits.drop m).count true = (bits.drop (m+1)).count true + (if b = true then 1 else 0)
      := by rw [hdrop, List.count_cons]; cases b <;> simp
    by_cases h0 : (bits.drop (m+1)).count true = 0
    · rw [ite_eq_left h0] at hI
      cases b
      · have hI' := pow2_scan_zero_false bits c _ hI hm0 hgetp
        refine ih (by omega) _ (by simp [hdc, h0]) ?_
        rw [ite_eq_left (by simp [hdc, h0])]; exact hI'
      · have hI' := pow2_scan_zero_true bits c _ hI hm0 hgetp
        refine ih (by omega) _ (by simp [hdc, h0]) ?_
        rw [ite_eq_right (by simp [hdc, h0])]; exact hI'
    · rw [ite_eq_right h0] at hI
      cases b
      · have hI' := pow2_scan_one_false bits c _ hI hm0 hgetp
        refine ih (by omega) _ (by simp [hdc]; omega) ?_
        rw [ite_eq_right (by simp [hdc]; omega)]; simpa [hdc] using hI'
      · obtain ⟨e1, e2⟩ := pow2_scan_one_true bits c _ hI hm0 hgetp
        have hKm : (bits.take m).count true + (bits.drop m).count true = bits.count true := by
          rw [← List.count_append, List.take_append_drop]
        have hdc1 : (bits.drop m).count true = (bits.drop (m+1)).count true + 1 := by
          simpa using hdc
        rw [pow2_runFrom_halt _ e1, e2, ite_eq_right]
        omega
-- ↑ MADE BY AI ↑ --

/-
Utility theorem to prove examples, runs bits length plus two
  to make the TM terminate step of the TMpow2
-/
theorem pow2Cfg_output
    (bits : List Bool) :
    -- bounded by going all the way to LSB, to MSB and accepting
    (TMpow2.runFrom (pow2Cfg bits) (2 * bits.length + 3)).output =
      if bits.isEmpty then [false]
      else if bits.count true ≤ 1 then [true]
      else [false] := by
  -- ↓ MADE BY AI ↓ --
  have hI0 : Pow2Inv bits (pow2Cfg bits) .intro 0 := ⟨rfl, rfl, rfl, rfl⟩
  rcases hl : bits with _ | ⟨b, bs⟩
  · -- empty input: reject immediately
    subst hl
    obtain ⟨e1, e2⟩ := pow2_intro_none [] _ hI0 rfl
    rw [show 2 * ([] : List Bool).length + 3 = 2 + 1 from rfl, pow2_runFrom_add,
      pow2_runFrom_one, pow2_runFrom_halt _ e1, e2]
    rfl
  · subst hl
    have hn : 1 ≤ (b :: bs).length := by simp
    -- phase 1: walk right over the whole word
    have P1 : ∀ j : Nat, j ≤ (b :: bs).length →
        Pow2Inv (b :: bs) (TMpow2.runFrom (pow2Cfg (b :: bs)) (j+1)) .to_lsb (j : Int) := by
      intro j
      induction j with
      | zero =>
        intro _
        rw [pow2_runFrom_one]
        exact pow2_intro_some _ _ b hI0 (by simp)
      | succ j ih =>
        intro hj
        rw [pow2_runFrom_succ_right]
        have := pow2_to_lsb_some (b :: bs) _ (j : Int) ((b :: bs)[j]) (ih (by omega)) (by omega)
          (by simp)
        simpa using this
    have h1 := P1 _ (Nat.le_refl _)
    have h2 := pow2_to_lsb_none (b :: bs) _ _ h1 (by omega) (by simp)
    rw [← pow2_runFrom_succ_right] at h2
    have h2' : Pow2Inv (b :: bs)
        (TMpow2.runFrom (pow2Cfg (b :: bs)) ((b :: bs).length + 2)) .scan_zero
        (((b :: bs).length : Int) - 1) := h2
    have h3 := pow2_phase2 (b :: bs) (b :: bs).length (Nat.le_refl _)
      (TMpow2.runFrom (pow2Cfg (b :: bs)) ((b :: bs).length + 2)) (by simp)
      (by simpa using h2')
    rw [show 2 * (b :: bs).length + 3 = ((b :: bs).length + 1) + ((b :: bs).length + 2) by omega,
      pow2_runFrom_add, h3]
    simp
  -- ↑ MADE BY AI ↑ --


-- run TMpow2 with configuration zero for a single step
--  should accept the language, i.e. output true
example : (TMpow2.runFrom cfg1000 11).output = [true] := by
  -- ↓ MADE BY AI ↓ --
  unfold cfg1000
  convert pow2Cfg_output [true, false, false, false] using 1 ; norm_num
  -- ↑ MADE BY AI ↑ --

example : (TMpow2.runFrom cfg0001 11).output = [false] := by
  -- ↓ MADE BY AI ↓ --
  unfold cfg0001
  convert pow2Cfg_output [false, false, false, true] using 1 ; norm_num
  -- ↑ MADE BY AI ↑ --

example : (TMpow2.runFrom cfg0101 11).output = [false] := by
  -- ↓ MADE BY AI ↓ --
  unfold cfg0101
  convert pow2Cfg_output [false, true, false, true] using 1 ; norm_num
  -- ↑ MADE BY AI ↑ --

example : (TMpow2.runFrom cfgZero 5).output = [true] := by
  -- ↓ MADE BY AI ↓ --
  unfold cfgZero
  convert pow2Cfg_output [false] using 1 ; norm_num
  -- ↑ MADE BY AI ↑ --

-- a single one is returned as true since the tm looks whether the
-- string has only a single asserted bit, we can reject immediately
-- if the first bit is one, since it will always not be a power of 2
example : (TMpow2.runFrom cfgOne 5).output = [false] := by
  -- ↓ MADE BY AI ↓ --
  unfold cfgOne
  convert pow2Cfg_output [true] using 1 ; norm_num
  -- ↑ MADE BY AI ↑ --


-- run TMpow2 with cfgEmpty for a single step
--  should reject the language, i.e. output false
example : (TMpow2.runFrom cfgEmpty 3).output = [false] := by
  -- ↓ MADE BY AI ↓ --
  unfold cfgEmpty
  convert pow2Cfg_output [] using 1 ; norm_num
  -- ↑ MADE BY AI ↑ --
