import OMAReductions.R_Green75_green_75_variants_pinchasi_R1_H2_R1
import Mathlib

/-! Sweep `t` upwards, keeping the list sorted by the order in which exactly the pairs of label
below `t` are reversed. Labels are first refined so that each belongs to one block. -/

open Finset
open scoped Classical

/-- Order at time `t`. -/
def R {n : ℕ} (w : Fin n → Fin n → ℕ) (t : ℕ) (a b : Fin n) : Prop :=
  a < b ∧ t ≤ w a b ∨ b < a ∧ w a b < t

lemma eqR {n : ℕ} {w : Fin n → Fin n → ℕ} (s : ∀ i j, w i j = w j i) {t : ℕ}
    {L M : List (Fin n)} (l : L.Pairwise (R w t)) (m : M.Pairwise (R w t))
    (h : ∀ a, a ∈ L ↔ a ∈ M) : L = M := by
  have nd {K : List (Fin n)} (k : K.Pairwise (R w t)) : K.Nodup :=
    k.imp (by rintro a _ h rfl; simp [R] at h)
  refine ((List.perm_ext_iff_of_nodup (nd l) (nd m)).2 h).eq_of_pairwise ?_ l m
  intro a b _ _ x y
  have := s a b
  unfold R at x y
  omega

lemma sweep {n d : ℕ} (w : Fin n → Fin n → ℕ) (s : ∀ i j, w i j = w j i)
    (m : ∀ i j k, i < j → j < k →
      (w i j < w i k ∧ w i k < w j k) ∨ (w j k < w i k ∧ w i k < w i j) ∨
      (w i j = w i k ∧ w i k = w j k))
    (u : ∀ i j k l, i ≠ j → k ≠ l → w i j = w k l → k = i ∨ w i k = w i j)
    (c : ∀ i j, i < j → d ≤ (((univ.filter fun k : Fin n =>
        (i < k ∧ w i j < w i k) ∨ (k < i ∧ w i k < w i j)).card : ℤ) - ((univ.filter fun k : Fin n =>
        (i < k ∧ w i k < w i j) ∨ (k < i ∧ w i j < w i k)).card : ℤ)).natAbs) (t : ℕ) :
    ∃ L : List (Fin n), L.Pairwise (R w t) ∧ (∀ a, a ∈ L) ∧
    Relation.ReflTransGen (fun u v : List (Fin n) =>
      ∃ pre block post : List (Fin n), 2 ≤ block.length ∧ block.Pairwise (· < ·) ∧
        d ≤ ((pre.length : ℤ) - (post.length : ℤ)).natAbs ∧
        u = pre ++ block ++ post ∧ v = pre ++ block.reverse ++ post)
      (List.finRange n) L := by
  induction t with
  | zero => exact ⟨_, (List.pairwise_lt_finRange n).imp (by simp +contextual [R]),
      List.mem_finRange, .refl⟩
  | succ t ih =>
    obtain ⟨L, p, q, g⟩ := ih
    by_cases e : ∃ i j, i < j ∧ w i j = t
    · obtain ⟨i, j, ij, rfl⟩ := e
      have nd : L.Nodup := p.imp (by rintro a _ h rfl; simp [R] at h)
      let P (k : Fin n) := (i < k ∧ w i k < w i j) ∨ (k < i ∧ w i j < w i k)
      let Q (k : Fin n) := (i < k ∧ w i j < w i k) ∨ (k < i ∧ w i k < w i j)
      let B (k : Fin n) := k = i ∨ w i k = w i j
      have len (F : Fin n → Prop) [DecidablePred F] : (L.filter F).length = (univ.filter F).card := by
        rw [← List.toFinset_card_of_nodup (nd.filter _)]
        congr 1
        ext a
        simp [q]
      have bb : ((List.finRange n).filter B).Pairwise (· < ·) :=
        (List.pairwise_lt_finRange n).filter _
      have key e (_ : e < 2) a b : (B a → B b → a < b → w a b = w i j) ∧
          (P a → B b ∨ Q b → R w (w i j + e) a b) ∧ (B a → Q b → R w (w i j + e) a b) ∧
          (R w (w i j) a b → ¬ B a → R w (w i j + e) a b) := by
        have := u i j a b ij.ne
        have := m a b i
        have := m a i b
        have := m b a i
        have := m b i a
        have := m i a b
        have := m i b a
        have := s a b
        have := s a i
        have := s b i
        by_cases a = i <;> by_cases b = i <;> by_cases a = b <;> subst_vars <;>
          simp [P, Q, B, R] <;> omega
      have all X (h : ∀ a, a ∈ X ↔ B a) a : a ∈ L.filter P ++ X ++ L.filter Q := by
        simp only [List.mem_append, List.mem_filter, q, h, P, Q, B, decide_eq_true_eq, true_and]
        omega
      have join e (he : e < 2) X (h : ∀ a, a ∈ X ↔ B a) (x : X.Pairwise (R w (w i j + e))) :
          (L.filter P ++ X ++ L.filter Q).Pairwise (R w (w i j + e)) := by
        have o (F : Fin n → Prop) [DecidablePred F] (hF : ∀ a, F a → ¬ B a) :
            (L.filter F).Pairwise (R w (w i j + e)) :=
          (p.filter _).imp_of_mem fun {a b} ha _ r =>
            (key e he a b).2.2.2 r (hF a (by simpa [q] using ha))
        simp only [List.pairwise_append, List.mem_append, List.mem_filter, decide_eq_true_eq, h]
        refine ⟨⟨o P ?_, x, fun a ha b hb => (key e he a b).2.1 ha.2 (.inl hb)⟩, o Q ?_, ?_⟩
        · simp only [P, B]
          omega
        · simp only [Q, B]
          omega
        · rintro a (ha | ha) b hb
          · exact (key e he a b).2.1 ha.2 (.inr hb.2)
          · exact (key e he a b).2.2.1 ha hb.2
      have mb a : a ∈ (List.finRange n).filter B ↔ B a := by simp
      have eq {a b} (ha : a ∈ (List.finRange n).filter B) (hb : b ∈ (List.finRange n).filter B) :=
        (key 0 two_pos a b).1 ((mb a).1 ha) ((mb b).1 hb)
      have mr a := List.mem_reverse.trans (mb a)
      refine ⟨_, join 1 one_lt_two _ mr (List.pairwise_reverse.2 (bb.imp_of_mem fun ha hb h =>
          .inr ⟨h, by rw [s, eq ha hb h]; omega⟩)), all _ mr, g.tail ⟨_, _, _, ?_, bb, ?_,
        eqR s p (join 0 two_pos _ mb (bb.imp_of_mem fun ha hb h => .inl ⟨h, (eq ha hb h).ge⟩))
          fun a => by simp only [q, all _ mb a], rfl⟩⟩
      · rw [← List.toFinset_card_of_nodup (bb.imp ne_of_lt)]
        exact one_lt_card.2 ⟨i, by simp [B], j, by simp [B], ij.ne⟩
      · rw [len, len, ← Int.natAbs_neg, neg_sub]
        convert c i j ij
    · refine ⟨L, p.imp fun {a b} h => ?_, q, g⟩
      push Not at e
      have := e a b
      have := e b a
      have := s a b
      unfold R at *
      omega

theorem OMA.solution : OMA.R_Green75_green_75_variants_pinchasi_R1_H2_R1.H1 := by
  intro n d _ w s m c
  let C (i j : Fin n) : Finset (Fin n) := univ.filter fun k => k = i ∨ w i k = w i j
  let f := Fintype.equivFin (Finset (Fin n))
  let N := Fintype.card (Finset (Fin n))
  let v (i j : Fin n) := w i j * N + f (C i j)
  have lt i j k l (h : w i j < w k l) : v i j < v k l := by
    have := (f (C i j)).2
    have := Nat.mul_le_mul_right N h
    simp only [v, Nat.succ_mul] at *
    omega
  have inj i j k l (h : v i j = v k l) : w i j = w k l ∧ C i j = C k l := by
    have e : w i j = w k l := le_antisymm (le_of_not_gt fun k => (lt _ _ _ _ k).ne' h)
      (le_of_not_gt fun k => (lt _ _ _ _ k).ne h)
    refine ⟨e, f.injective (Fin.ext ?_)⟩
    simp only [v, e] at h
    omega
  have eqv i j k (h : w i j = w i k) : v i j = v i k := by simp only [v, C, h]
  have iff i j k : v i j < v i k ↔ w i j < w i k := by
    refine ⟨fun h => lt_of_not_ge fun k => ?_, lt _ _ _ _⟩
    rcases k.lt_or_eq with k | k
    exacts [h.not_gt (lt _ _ _ _ k), h.ne (eqv _ _ _ k.symm)]
  have sv i j : v i j = v j i := by
    have : C i j = C j i := by
      ext k
      simp only [C, mem_filter, mem_univ, true_and]
      have := m i j k
      have := m i k j
      have := m j i k
      have := m j k i
      have := m k i j
      have := m k j i
      have := s i j
      have := s i k
      have := s j k
      by_cases i = j <;> by_cases k = i <;> by_cases k = j <;> subst_vars <;> omega
    simp only [v, this, s i j]
  obtain ⟨L, p, q, g⟩ := sweep (d := d) v sv (by
    intro i j k ij jk
    rcases m i j k ij jk with h | h | h
    · exact .inl ⟨lt _ _ _ _ h.1, lt _ _ _ _ h.2⟩
    · exact .inr (.inl ⟨lt _ _ _ _ h.1, lt _ _ _ _ h.2⟩)
    · refine .inr (.inr ⟨eqv _ _ _ h.1, ?_⟩)
      rw [sv i k, sv j k]
      exact eqv _ _ _ (by rw [s k i, s k j, h.2])) (by
    intro i j k l _ _ h
    have : k ∈ C i j := by simp [(inj _ _ _ _ h).2, C]
    simp only [C, mem_filter, mem_univ, true_and] at this
    exact this.imp_right (eqv _ _ _)) (by simpa only [iff] using c)
    ((univ.sup fun p : Fin n × Fin n => v p.1 p.2) + 1)
  convert g
  refine eqR sv (List.pairwise_reverse.2 ((List.pairwise_lt_finRange n).imp ?_)) p (by simp [q])
  intro a b h
  exact .inr ⟨h, Nat.lt_succ_of_le (le_sup (f := fun p : Fin n × Fin n => v p.1 p.2)
    (mem_univ (b, a)))⟩
