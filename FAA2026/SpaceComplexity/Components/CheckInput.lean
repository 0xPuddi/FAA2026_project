import Cslib
import FAA2026.TM.Components.CheckInput
import FAA2026.SpaceComplexity.Helpers

/-!
# Space usage of `TMcheckInput`

Each work tape head visits only its starting cell.
-/

theorem TMCheckInput_space {w : List Bool} {p : TMcheckInput.RunPath w} :
    StillPath p := by
  intro i
  unfold StillTape
  induction p using RelSeries.inductionOn' with
  | singleton c =>
    ext z
    simp [RelSeries.mem_def, RelSeries.singleton, RelSeries.head, eq_comm]
  | snoc p c h ih =>
    have stationary : c.workTapePos i = p.last.workTapePos i := by
      change TMcheckInput.Step p.last c at h
      unfold Turing.MultiTapeNTM.Step at h
      split at h
      · rw [h]
      · obtain ⟨action, ha, rfl⟩ := h
        change TMcheckInput_TransitionFunction _ _ _ = action at ha
        rw [← ha]
        exact Int.add_zero _
    rw [Turing.MultiTapeNTM.RunPath.visitedByTapeHead_snoc, RelSeries.head_snoc, stationary]
    rw [Finset.insert_eq_of_mem _, ih]
    exact (Turing.MultiTapeNTM.RunPath.mem_visitedByTapeHead p).mpr ⟨p.last, p.last_mem, rfl⟩
