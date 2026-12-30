import Cslib

/-!
Utilities for Tape modeling
-/

/-
Given the bits as we represent them [true, false, ..] it returns
  each bit as is, or none signifying that it is the empty cell.
  Emulating a complete tape
-/
def emulateTape
  (lsb : List Bool)
  (h : ℤ) :
    ℤ → Option Bool :=
  fun pos => if pos ≤ h then lsb[(h - pos).toNat]? else none

#eval emulateTape [false, true] 0 0
#eval emulateTape [false, true] 0 (-1)
#eval emulateTape [false, true] 0 (-2)
