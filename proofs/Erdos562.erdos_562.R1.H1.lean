import OMAReductions.R_Erdos562_erdos_562_R1
import Mathlib

open Finset Filter

def Q (r n m : ℕ) : Prop := ∀ N, ∀ c : Finset (Fin N) → Bool, ∀ W : Finset (Fin N), m ≤ #W →
  ∃ S ⊆ W, #S = n ∧ ∃ b, ∀ e ⊆ S, #e = r → c e = b

/-- greedy construction of an end-homogeneous set -/
theorem greedy {N : ℕ} (k M : ℕ) (c : Finset (Fin N) → Bool) (W : Finset (Fin N))
    (h : 2 ^ ((M ^ k + 1) * M) ≤ #W) : ∀ t ≤ M, ∃ A ⊆ W, ∃ V ⊆ W, #A = t ∧
      2 ^ ((M ^ k + 1) * (M - t)) ≤ #V ∧ (∀ a ∈ A, ∀ v ∈ V, a < v) ∧
      ∀ e ⊆ A, #e = k + 1 → ∀ u ∈ A ∪ V, ∀ v ∈ V, (∀ a ∈ e, a < u) →
        c (insert u e) = c (insert v e) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨∅, by simp, W, subset_rfl, rfl, h, by simp, by simp⟩
  | succ t ih =>
    intro ht
    obtain ⟨A, hA, V, hV, hc, hs, hl, hh⟩ := ih (by omega)
    have hne : V.Nonempty := card_pos.1 (lt_of_lt_of_le (by positivity) hs)
    obtain ⟨x, hxV, hx⟩ := V.exists_min_image id hne
    obtain ⟨y, -, hy⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (s := V.erase x)
      (t := (powersetCard k A).powerset) (n := 2 ^ ((M ^ k + 1) * (M - (t + 1))))
      (f := fun v ↦ (powersetCard k A).filter fun e ↦ c (insert v (insert x e)) = true)
      (fun v _ ↦ mem_powerset.2 (filter_subset _ _)) ⟨∅, by simp⟩ (by
        rw [card_powerset, card_powersetCard, card_erase_of_mem hxV, hc]
        have h1 : t.choose k ≤ M ^ k :=
          (Nat.choose_le_pow t k).trans (Nat.pow_le_pow_left (by omega) k)
        have h3 : M - t = M - (t + 1) + 1 := by omega
        rw [h3, mul_add, pow_add, mul_one, pow_succ 2 (M ^ k)] at hs
        have h6 := Nat.mul_le_mul_right (2 ^ ((M ^ k + 1) * (M - (t + 1))))
          (Nat.pow_le_pow_right two_pos h1)
        have h7 := Nat.mul_pos (Nat.two_pow_pos (M ^ k)) (Nat.two_pow_pos ((M ^ k + 1) * (M - (t + 1))))
        exact h6.trans (Nat.le_sub_one_of_lt (by nlinarith)))
    have hlt : ∀ v ∈ V, v ≠ x → x < v := by grind
    refine ⟨insert x A, by grind, _, ((filter_subset _ _).trans (erase_subset _ _)).trans hV,
      by grind, hy, by grind, ?_⟩
    intro e he h1 u hu v hv hl'
    by_cases hxe : x ∈ e
    · have hm : e.erase x ∈ powersetCard k A := by grind
      have huV := hl' x hxe
      have hu : u ∈ (V.erase x).filter _ := (mem_union.1 hu).resolve_left (by grind)
      have := Finset.ext_iff.1 ((mem_filter.1 hu).2.trans (mem_filter.1 hv).2.symm) (e.erase x)
      simp only [mem_filter, hm, true_and, insert_erase hxe] at this
      exact Bool.eq_iff_iff.2 this
    · exact hh e (by grind) h1 u (by grind) v (by grind) hl'

theorem step {k n M : ℕ} (h : Q (k + 1) n M) : Q (k + 2) n (2 ^ ((M ^ k + 1) * M)) := by
  intro N c W hW
  obtain ⟨A, hA, V, hV, hc, hs, hl, hh⟩ := greedy k M c W hW M le_rfl
  obtain ⟨z, hz⟩ : V.Nonempty := card_pos.1 (lt_of_lt_of_le (by positivity) hs)
  obtain ⟨S, hS, hn, b, hb⟩ := h N (fun e ↦ c (insert z e)) A hc.ge
  refine ⟨S, hS.trans hA, hn, b, fun e he h1 ↦ ?_⟩
  have hne : e.Nonempty := card_pos.1 (by omega)
  have hm := e.max'_mem hne
  have h2 : #(e.erase (e.max' hne)) = k + 1 := by grind
  have h3 := (erase_subset (e.max' hne) e).trans he
  rw [← hb _ h3 h2, ← hh _ (h3.trans hS) h2 _ (mem_union_left _ (hS (he hm))) z hz
    fun a ha ↦ e.lt_max'_of_mem_erase_max' hne ha, insert_erase hm]

theorem base (n : ℕ) : Q 1 n (2 * n) := by
  intro N c W hW
  obtain ⟨b, -, hb⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (t := univ)
    (f := fun a ↦ c {a}) (fun _ _ ↦ mem_univ _) ⟨true, mem_univ _⟩ hW
  obtain ⟨S, hS, hn⟩ := exists_subset_card_eq hb
  refine ⟨S, hS.trans (filter_subset _ _), hn, b, fun e he h1 ↦ ?_⟩
  obtain ⟨a, rfl⟩ := card_eq_one.1 h1
  grind

theorem one_le_it (k : ℕ) {x : ℝ} (hx : 1 ≤ x) : 1 ≤ Real.exp^[k] x := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Real.one_le_exp (by linarith)

theorem mul_it (k : ℕ) {d x : ℝ} (hd : 1 ≤ d) (hx : 1 ≤ x) :
    d * Real.exp^[k] x ≤ Real.exp^[k] (d * x) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 := one_le_it k hx
    calc d * Real.exp (Real.exp^[k] x) ≤ Real.exp (d - 1) * Real.exp (Real.exp^[k] x) := by
          gcongr; linarith [Real.add_one_le_exp (d - 1)]
      _ = Real.exp (d - 1 + Real.exp^[k] x) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

theorem pow_it (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    2 * (Real.exp^[k] x) ^ (k + 1) ≤ Real.exp^[k] ((k + 3) * x) := by
  cases k with
  | zero => simp; linarith
  | succ k =>
    refine le_trans ?_ ((Function.iterate_succ_apply' Real.exp k _).symm ▸
      Real.exp_le_exp.2 (mul_it k (by push_cast; linarith [k.cast_nonneg (α := ℝ)]) hx))
    rw [Function.iterate_succ_apply', ← Real.exp_nat_mul]
    have h1 := one_le_it k hx
    have h2 := Real.add_one_le_exp 1
    calc _ ≤ Real.exp 1 * _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by push_cast; nlinarith)

theorem bound (k : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ M : ℕ, Q (k + 1) n M ∧ (M : ℝ) ≤ Real.exp^[k] (C * n) := by
  induction k with
  | zero => exact ⟨2, by norm_num, fun n _ ↦ ⟨2 * n, base n, by simp⟩⟩
  | succ k ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨(k + 3) * C, by nlinarith [k.cast_nonneg (α := ℝ)], fun n hn ↦ ?_⟩
    obtain ⟨M, hM, hb⟩ := h n hn
    refine ⟨_, step hM, ?_⟩
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : ((M : ℝ) ^ k + 1) * M ≤ 2 * M ^ (k + 1) := by
      have := Nat.le_self_pow k.succ_ne_zero M
      norm_cast
      grind
    rw [Function.iterate_succ_apply', mul_assoc]
    push_cast
    calc (2 : ℝ) ^ ((M ^ k + 1) * M) ≤ Real.exp 1 ^ ((M ^ k + 1) * M) := by
          gcongr; linarith [Real.add_one_le_exp 1]
      _ = Real.exp (((M : ℝ) ^ k + 1) * M) := by rw [← Real.exp_nat_mul]; simp
      _ ≤ _ := Real.exp_le_exp.2 (h2.trans (le_trans (by gcongr) (pow_it k (by nlinarith))))

theorem logs (k : ℕ) : ∀ f g : ℕ → ℝ, Tendsto f atTop atTop → (∀ᶠ n in atTop, f n ≤ Real.exp^[k] (g n)) →
    ∀ᶠ n in atTop, 0 ≤ Real.log^[k] (f n) ∧ Real.log^[k] (f n) ≤ g n := by
  induction k with
  | zero => exact fun f g hf h ↦ (hf.eventually_ge_atTop 0).and h
  | succ k ih =>
    intro f g hf h
    refine ih (fun n ↦ Real.log (f n)) g (Real.tendsto_log_atTop.comp hf) ?_
    filter_upwards [h, hf.eventually_gt_atTop 0] with n h1 h2
    rw [Function.iterate_succ_apply'] at h1
    exact (Real.log_le_iff_le_exp h2).2 h1

theorem OMA.solution : OMA.R_Erdos562_erdos_562_R1.H1 := by
  intro r hr
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  obtain ⟨C, hC, h⟩ := bound k
  have key : ∀ n : ℕ, 1 ≤ n → n ≤ Combinatorics.hypergraphRamsey (k + 1) n ∧
      (Combinatorics.hypergraphRamsey (k + 1) n : ℝ) ≤ Real.exp^[k] (C * n) := by
    intro n hn
    obtain ⟨M, hM, hb⟩ := h n hn
    have hmem := fun c ↦ (hM M c univ (by simp)).imp fun _ h ↦ h.2
    exact ⟨Combinatorics.le_hypergraphRamsey _ _ ⟨M, hmem⟩,
      (Nat.cast_le.2 (by exact Nat.sInf_le hmem)).trans hb⟩
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [logs k _ (fun n ↦ C * n) (tendsto_atTop_mono' _ ((eventually_ge_atTop 1).mono
    fun n hn ↦ Nat.cast_le.2 (key n hn).1) tendsto_natCast_atTop_atTop)
    ((eventually_ge_atTop 1).mono fun n hn ↦ (key n hn).2)] with n hn
  rw [Nat.add_sub_cancel, Real.norm_of_nonneg hn.1, Real.norm_of_nonneg n.cast_nonneg]
  exact hn.2
