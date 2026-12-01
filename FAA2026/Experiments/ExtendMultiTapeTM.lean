/-This basically the combine function from the newest CSlib version
  adapted to the old formalization of MultiTape Turing machines.
  This adaptation was done by AI and then slightly modified by me.-/

import Cslib.Computability.Machines.Turing.MultiTape.Deterministic


namespace Turing.MultiTapeTM

/-
Combine gets two tms as input: `tm₀` and `tm₁`.
`next₀` and `next₁` receive the successor proposed by `tm₀` and `tm₁` respectively.
They determine whether to stay in the same machine, switch to a state in the other machine, or halt.
`start` defines the starting state.
-/
def combine {k : ℕ} {Symbol State₀ State₁ : Type*}
    (tm₀ : MultiTapeTM k Symbol State₀)
    (tm₁ : MultiTapeTM k Symbol State₁)
    (next₀ : Option State₀ → Option (State₀ ⊕ State₁))
    (next₁ : Option State₁ → Option (State₀ ⊕ State₁))
    (start : State₀ ⊕ State₁) : MultiTapeTM k Symbol (State₀ ⊕ State₁) where
  q₀ := start
  tr q input work :=
    match q with
    | .inl q =>
      let a := tm₀.tr q input work
      { a with q' := next₀ a.q' }
    | .inr q =>
      let a := tm₁.tr q input work
      { a with q' := next₁ a.q' }

/-
Seq is a special case of combine, where we switch from `tm₀` to `tm₁`
exactly when `tm₀` would halt.
It then continues from the start position of `tm₁`.
-/

def seq {k : ℕ} {Symbol State₀ State₁ : Type*}
    (tm₀ : MultiTapeTM k Symbol State₀)
    (tm₁ : MultiTapeTM k Symbol State₁) : MultiTapeTM k Symbol (State₀ ⊕ State₁) :=
  tm₀.combine tm₁
    (fun q => some (q.elim (.inr tm₁.q₀) .inl))
    (Option.map .inr) (.inl tm₀.q₀)

end Turing.MultiTapeTM
