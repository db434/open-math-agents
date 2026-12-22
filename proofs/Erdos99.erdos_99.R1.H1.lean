import OMAReductions.R_Erdos99_erdos_99_R1

-- Credit: @ppleskov

theorem OMA.solution : OMA.R_Erdos99_erdos_99_R1.H1 := by
  intro n hn
  let f (i : ℕ) : EuclideanSpace ℝ (Fin 2) := !₂[(i.unpair.1 : ℝ), (i.unpair.2 : ℝ)]
  have d i j : dist (f i) (f j) = √((i.unpair.1 - j.unpair.1 : ℝ) ^ 2 +
      (i.unpair.2 - j.unpair.2 : ℝ) ^ 2) := by
    simp [f, EuclideanSpace.dist_eq, Real.dist_eq]
  have s i j (h : i ≠ j) : 1 ≤ dist (f i) (f j) := by
    rw [d, Real.one_le_sqrt]
    by_contra! c
    have c : (i.unpair.1 - j.unpair.1 : ℤ) ^ 2 + (i.unpair.2 - j.unpair.2 : ℤ) ^ 2 < 1 := mod_cast c
    apply h
    rw [← i.pair_unpair, ← j.pair_unpair, Nat.pair_eq_pair]
    constructor <;> nlinarith
  have b i (h : i < n) : (i.unpair.1 : ℝ) ^ 2 ≤ n ∧ (i.unpair.2 : ℝ) ^ 2 ≤ n := by
    have := i.unpair.1.max_sq_add_min_le_pair i.unpair.2
    rw [i.pair_unpair] at this
    norm_cast
    constructor <;> grw [← h, ← this, ← Nat.le_add_right] <;> gcongr <;> simp
  classical
  refine ⟨(Finset.range n).image f, ?_, ?_, ?_,
    Metric.diam_le_of_forall_dist_le (by simp) ?_⟩
  · rw [Finset.card_image_of_injective, Finset.card_range]
    intro i j h
    by_contra c
    linarith [s i j c, dist_eq_zero.2 h]
  all_goals simp only [Finset.mem_coe, Finset.forall_mem_image, Finset.exists_mem_image, Finset.mem_range]
  · exact fun i _ j _ h ↦ s i j (h <| · ▸ rfl)
  · exact ⟨0, by omega, 1, hn, by simp [d, show Nat.unpair 1 = (0, 1) by decide]⟩
  · intro i hi j hj
    rw [d, Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by simp)]
    exact ⟨by simp, by nlinarith [b i hi, b j hj, (by positivity : (0 : ℝ) ≤ i.unpair.1 * j.unpair.1 + i.unpair.2 * j.unpair.2)]⟩
