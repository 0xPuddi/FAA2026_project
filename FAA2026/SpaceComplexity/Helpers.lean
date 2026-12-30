import Cslib.Computability.Machines.Turing.MultiTape.Deterministic

/-!
# Fundamental helper functions

This file contains reusable definitions and lemmas to prove the space complexity

-/

variable {k : ℕ} {Q : Type} {M : Turing.MultiTapeTM k Bool Q}
  {w : List Bool}

def StillTape (i : Fin k) (p : M.RunPath w) : Prop :=
  p.visitedByTapeHead i = {p.head.workTapePos i}

def StillPath (p : M.RunPath w) : Prop :=
  ∀ i: Fin k, StillTape i p

lemma constantSpaceStillPath (p : M.RunPath w) : StillPath p ↔ p.space = k := by
  constructor
  · simp_all only [StillPath, StillTape, Turing.MultiTapeNTM.RunPath.space,
    Turing.MultiTapeNTM.RunPath.spaceUsedByTape, Finset.card_singleton, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, mul_one, implies_true]
  · intro h i
    by_contra moved
    have start (j : Fin k) : {p.head.workTapePos j} ⊆ p.visitedByTapeHead j :=
      Finset.singleton_subset_iff.mpr (p.mem_visitedByTapeHead.mpr ⟨p.head, p.head_mem, rfl⟩)
    refine (ne_of_gt ?_) h
    calc
      k = ∑ j : Fin k, ({p.head.workTapePos j} : Finset ℤ).card := by simp
      _ < ∑ j : Fin k, (p.visitedByTapeHead j).card := by
        apply Finset.sum_lt_sum
        · exact fun j _ => Finset.card_le_card (start j)
        · refine ⟨i, Finset.mem_univ i, Finset.card_lt_card ?_⟩
          exact Finset.ssubset_iff_subset_ne.mpr ⟨start i, Ne.symm moved⟩
      _ = p.space := rfl
