import OMAReductions.R_Erdos1183_erdos_1183_parts_iii_R1

theorem OMA.solution : OMA.R_Erdos1183_erdos_1183_parts_iii_R1.H1 := by
  classical
  intro c
  obtain ⟨d, hd⟩ := exists_nat_ge c
  obtain ⟨ι, _, H⟩ :=
    Combinatorics.Subspace.exists_mono_in_high_dimension Bool Bool (Fin (d + 1))
  let k := Fintype.card ι + 1
  let Q := Fintype.card ((ι → Bool ⊕ Fin (d + 1)) × Bool)
  filter_upwards [Filter.eventually_ge_atTop ((Q * (2 * (2 * k) ^ d) + 1) * k)] with n hn
  have hk : 0 < k := Nat.succ_pos _
  have hm := (Nat.le_div_iff_mul_le hk).2 hn
  have hn0 : 0 < n := (Nat.mul_pos (Nat.succ_pos _) hk).trans_le hn
  have hkm := Nat.mul_div_le n k
  have hnk := Nat.lt_mul_div_succ n hk
  generalize n / k = m at *
  have h0 : 0 < m := by omega
  have : NeZero m := ⟨h0.ne'⟩
  suffices h : n ^ d + 1 ≤ Erdos1183.F n from
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn0) hd).trans_lt
      (by rw [Real.rpow_natCast]; exact_mod_cast h)
  refine le_csSup ⟨_, fun m hm => (hm fun _ => true).elim fun A h => h.1.trans A.card_le_univ⟩
    fun C => ?_
  obtain ⟨φ⟩ : Nonempty (ι × ZMod m ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
    exact (Nat.mul_le_mul_right m (Nat.le_succ _)).trans hkm)
  let T (x : ι → ZMod m) (w : ι → Bool) :=
    (Finset.univ.filter fun p : ι × ZMod m => p.2 = x p.1 → w p.1).map φ
  choose l b hl using fun x => H fun w => C (T x w)
  let r (g : ι → Bool ⊕ Fin (d + 1)) a j : ZMod m := (g j).elim 0 a
  obtain ⟨⟨s, g, β⟩, hy⟩ := Fintype.exists_le_card_fiber_of_mul_le_card
    (fun p : (ι → ZMod m) × (Fin (d + 1) → ZMod m) =>
      (p.1 - r (l p.1).idxFun p.2, (l p.1).idxFun, b p.1)) (n := n ^ d + 1) (by
      rw [Fintype.card_prod, Fintype.card_prod (ι → ZMod m) (_ → ZMod m), mul_assoc]
      gcongr
      simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      calc Q * (n ^ d + 1) ≤ Q * (2 * ((2 * k) ^ d * m ^ d)) := by
            have := mul_pow _ m d ▸ Nat.pow_le_pow_left (show n ≤ 2 * k * m by nlinarith) d
            have := Nat.pow_pos (n := d) hn0
            gcongr
            omega
        _ = Q * (2 * (2 * k) ^ d) * m ^ d := by ring
        _ ≤ m ^ (d + 1) := by rw [pow_succ']; gcongr; omega)
  let V u (j : ι) := (g j).elim id u
  obtain ⟨Φ, hy, hΦ⟩ : ∃ Φ : Finset ((ι → ZMod m) × (Fin (d + 1) → ZMod m)), n ^ d + 1 ≤ Φ.card ∧
      ∀ p ∈ Φ, p.1 = s + r g p.2 ∧ (∀ u, C (T p.1 (V u)) = β) ∧ ∀ e, ∃ i, g i = .inr e := by
    refine ⟨_, hy, fun p hp => ?_⟩
    simp only [Finset.mem_filter, Prod.mk.injEq] at hp
    obtain ⟨-, rfl, rfl, rfl⟩ := hp
    exact ⟨by simp, hl p.1, (l p.1).proper⟩
  refine ⟨(Φ ×ˢ .univ).image fun q => T q.1.1 (V q.2), hy.trans ?_, ⟨β, ?_⟩, ?_⟩
  · refine Finset.card_le_card_of_injOn (fun p => T p.1 (V fun _ => false))
      (fun p hp => Finset.mem_image.2 ⟨(p, _), by simpa using hp, rfl⟩) fun p hp q hq h => ?_
    have h1 := hΦ p hp
    have h2 := hΦ q hq
    have : p.2 = q.2 := by
      funext e
      obtain ⟨i, hi⟩ := h1.2.2 e
      by_contra h3
      have := Finset.ext_iff.1 (Finset.map_injective φ h) (i, p.1 i)
      simp [V, r, hi, h1.1, h2.1, h3] at this
    exact Prod.ext (by rw [h1.1, h2.1, this]) this
  · simp only [Finset.mem_image, Finset.mem_product]
    rintro _ ⟨q, hq, rfl⟩
    exact (hΦ _ hq.1).2.1 _
  · simp only [SupClosed, Finset.mem_coe, Finset.mem_image, Finset.mem_product]
    rintro _ ⟨⟨p, u⟩, ⟨hp, _⟩, rfl⟩ _ ⟨⟨q, v⟩, ⟨hq, _⟩, rfl⟩
    refine ⟨(p, fun e => u e || v e || p.2 e != q.2 e), by simpa using hp, ?_⟩
    simp only [T, Finset.sup_eq_union, ← Finset.map_union]
    congr 1
    ext ⟨j, t⟩
    rcases h : g j <;> simp [V, r, h, (hΦ p hp).1, (hΦ q hq).1] <;> grind
