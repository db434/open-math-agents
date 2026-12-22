import OMAReductions.R_VizingConjecture_vizing_conjecture_R1

-- Credit: @ivillar

open Finset SimpleGraph VizingConjecture

theorem OMA.solution : OMA.R_VizingConjecture_vizing_conjecture_R1.H1 := by
  intro α β _ _ _ _ G H h
  wlog i : H.dominationNumber ≤ 1 generalizing α β
  · obtain ⟨D, d, e⟩ := (G □ H).exists_isNDominatingSet_dominationNumber
    rw [mul_comm, ← e]
    exact (this H G h.symm (by tauto)).trans <|
      (dominationNumber_le_of_isDominating _ (D.image .swap) fun v =>
        (d v.swap).imp (mem_image_of_mem _) fun ⟨_, m, n⟩ =>
          ⟨_, mem_image_of_mem _ m, Or.symm n⟩).trans card_image_le
  cases i.eq_or_lt
  · exact vizing_conjecture.variants.dominationNumber_eq_one G H ‹_›
  · simp_all
