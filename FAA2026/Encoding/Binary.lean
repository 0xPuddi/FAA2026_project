import Cslib

/-!
Binary encoding utilities
-/

-- ↓ MADE BY AI ↓ --

/-- binary digits of `q`, least significant first -/
def toBits : ℕ → List Bool
  | 0 => []
  | q + 1 => ((q + 1) % 2 == 1) :: toBits ((q + 1) / 2)
decreasing_by omega

/-- LSB at cell 1 (under the start head), higher bits at cells 0, -1, … -/
def natToTape (q : ℕ) : ℤ → Option Bool :=
  fun i => if i ≤ 1 then (toBits q)[(1 - i).toNat]? else none

-- ↑ MADE BY AI ↑ --
