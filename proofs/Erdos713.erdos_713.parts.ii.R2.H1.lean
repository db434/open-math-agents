import OMAReductions.R_Erdos713_erdos_713_parts_ii_R2

-- Credit: @ppleskov

open Filter Asymptotics SimpleGraph Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_ii_R2.H1 := by
  rintro (_ | m) F ⟨v, hv⟩ α hα hF hJ
  · exact v.elim0
  let c : Copy (F.comap v.succAbove) F := (Embedding.comap v.succAboveEmb F).toCopy
  refine hF (isLittleO_iff.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (isLittleO_iff.1 (hJ m _ ⟨c⟩
    (Nat.add_lt_add_of_lt_of_le m.lt_succ_self (by
      simpa only [edgeFinset_card, ← Nat.card_eq_fintype_card] using
        Nat.card_le_card_of_injective _ c.mapEdgeSet.injective))) (half_pos hε))
  simp only [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) α)] at *
  have key : ∀ n ≥ N, (extremalNumber n F : ℝ) ≤
      ε / 2 * n ^ α + (m * n + extremalNumber N F) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [← add_assoc]; exact le_add_of_nonneg_left (by positivity)
    | succ n hn ih =>
      rw [← Fintype.card_fin (n + 1), extremalNumber_le_iff_of_nonneg _ (by positivity)]
      intro H _ hH
      by_cases hc : F.comap v.succAbove ⊑ H
      · obtain ⟨c⟩ := hc
        obtain ⟨w, hw⟩ : ∃ w, H.degree w ≤ m := by
          by_contra! h
          obtain ⟨w, hw⟩ : ∃ w, ∀ i, F.Adj v (v.succAbove i) → c i = w := by
            by_cases h : ∃ i, F.Adj v (v.succAbove i)
            · obtain ⟨i, hi⟩ := h
              refine ⟨c i, fun j hj => congrArg c (v.succAbove_right_injective
                (card_le_one.1 (Nat.le_of_lt_succ hv) _ ?_ _ ?_))⟩ <;> simpa
            · exact ⟨0, fun i hi => (h ⟨i, hi⟩).elim⟩
          obtain ⟨x, hx, hxc⟩ := exists_mem_notMem_of_card_lt_card
            ((card_image_le (s := univ) (f := c)).trans_lt ((Fintype.card_fin m).trans_lt (h w)))
          simp at hx hxc
          refine hH ⟨⟨⟨v.insertNth x c, fun {a b} => ?_⟩, fun a b => ?_⟩⟩ <;>
            cases a using v.succAboveCases <;> cases b using v.succAboveCases <;>
            simp [hxc, Ne.symm (hxc _)]
          · intro h; simpa [hw _ h] using hx.symm
          · intro h; simpa [hw _ h.symm] using hx
          · exact c.toHom.map_adj
          · exact fun h => c.injective h
        have h1 := card_edgeFinset_deleteIncidenceSet_le_extremalNumber hH w
        rw [card_edgeFinset_deleteIncidenceSet, Fintype.card_fin, Nat.sub_le_iff_le_add] at h1
        have h2 : (#H.edgeFinset : ℝ) ≤ extremalNumber n F + m := mod_cast h1.trans (by gcongr; simp)
        have : (n : ℝ) ^ α ≤ (n + 1) ^ α := by gcongr; simp
        simp
        nlinarith
      · refine (Nat.cast_le.2 (card_edgeFinset_le_extremalNumber hc)).trans ?_
        rw [Fintype.card_fin]
        exact (hN _ (by omega)).trans (le_add_of_nonneg_right (by positivity))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (sub_pos.2 hα)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      ((m + extremalNumber N F) / (ε / 2))] with n h1 h2 h3
  have h4 : (1 : ℝ) ≤ n := mod_cast h2
  have := key n h1
  rw [div_le_iff₀ (half_pos hε), Function.comp, Real.rpow_sub_one (by positivity),
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h3
  nlinarith [(extremalNumber N F).cast_nonneg (α := ℝ)]
