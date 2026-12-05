module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li, "Probability of Consensus of
   Hegselmann-Krause Dynamics", arXiv:2103.02756, https://arxiv.org/abs/2103.02756. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02756.Defs

/-!
# Connected-Preserving Hegselmann-Krause Profiles

Formalizes Section 3 (`pL1`–`pL5`) of Hsin-Lun Li, "Probability of Consensus of
Hegselmann-Krause Dynamics" (`arXiv:2103.02756`): positive-negative term matching, the
inter-agent distance bound along edges, edge preservation, connected-preservation for `n ≤ 4`,
and the counterexample for `n ≥ 5`.

## Main declarations

- `Papers.arxiv_2103_02756.pos_neg_matching` (`pL1`): matches positive-coefficient terms
  with negative-coefficient terms in a zero-sum linear combination.
- `Papers.arxiv_2103_02756.dist_hkStep_le_of_adj` (`pL2`): upper bound on `dist (x' i) (x' j)`
  along an edge `(i, j)`.
- `Papers.arxiv_2103_02756.adj_hkStep_of_card_inter` (`pL3`): sufficient condition for an edge
  to persist after one synchronous update.
- `Papers.arxiv_2103_02756.connected_hkStep_of_le_four`,
  `Papers.arxiv_2103_02756.isConnectedPreserving_of_le_four`,
  `Papers.arxiv_2103_02756.connected_hkTrajectory_of_le_four` (`pL4`): every profile with at
  most four agents is connected-preserving.
- `Papers.arxiv_2103_02756.not_isConnectedPreserving_of_ge_five` (`pL5`): for `n ≥ 5` and
  `ε > 0`, nontrivial real normed spaces fail to be connected-preserving.

## Source correspondence

- `main.tex`, Section 3 (`pL1`–`pL5`, L143–226).

## Formalization notes

None in Section 3 (`pL1`–`pL5`).
-/

public section

noncomputable section

open Finset

namespace Papers.arxiv_2103_02756

section PositiveNegativeMatching

/-- Lemma `pL1` (`main.tex:143-148`): any zero-sum linear combination `∑ i, l i • x i` of
vectors in a real vector space can be rewritten by matching positive-coefficient terms with
negative-coefficient terms via nonnegative weights `c i j` whose total weight equals
`∑ i with 0 ≤ l i, l i`. -/
theorem pos_neg_matching {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (l : Fin n → ℝ) (hl : ∑ i : Fin n, l i = 0) (x : Fin n → E) :
    ∃ c : Fin n → Fin n → ℝ,
      (∀ i j, 0 ≤ c i j) ∧
      (∀ i j, c i j ≠ 0 → 0 < l i ∧ l j < 0) ∧
      (∑ i : Fin n, ∑ j : Fin n, c i j • (x i - x j) = ∑ i : Fin n, l i • x i) ∧
      (∑ i : Fin n, ∑ j : Fin n, c i j = ∑ i ∈ Finset.univ.filter (fun i ↦ 0 ≤ l i), l i) := by
  classical
  let p : Fin n → ℝ := fun i ↦ max (l i) 0
  let q : Fin n → ℝ := fun i ↦ max (-l i) 0
  have hpq : ∀ i, p i - q i = l i := fun i ↦ by
    dsimp [p, q]
    rcases le_total (l i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  have hS : ∑ i : Fin n, p i = ∑ i : Fin n, q i := by
    have hdiff : ∑ i : Fin n, p i - ∑ i : Fin n, q i = 0 := by
      rw [← Finset.sum_sub_distrib]
      simpa only [hpq] using hl
    exact sub_eq_zero.mp hdiff
  let S : ℝ := ∑ i : Fin n, p i
  let c : Fin n → Fin n → ℝ := fun i j ↦ if S = 0 then 0 else (p i * q j) / S
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · intro i j
    dsimp [c]
    split_ifs
    · exact le_rfl
    · have hp : 0 ≤ p i := le_max_right _ _
      have hq : 0 ≤ q j := le_max_right _ _
      have hSn : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ le_max_right _ _
      positivity
  · intro i j hc
    dsimp [c] at hc
    split_ifs at hc with hS0
    · exact False.elim (hc rfl)
    · have hp0 : p i ≠ 0 := fun h ↦ hc (by simp [h])
      have hq0 : q j ≠ 0 := fun h ↦ hc (by simp [h])
      have hp_pos : 0 < p i := lt_of_le_of_ne (le_max_right _ _) hp0.symm
      have hq_pos : 0 < q j := lt_of_le_of_ne (le_max_right _ _) hq0.symm
      constructor
      · by_contra hle
        rw [not_lt] at hle
        have : p i = 0 := max_eq_right hle
        linarith
      · by_contra hge
        rw [not_lt] at hge
        have : q j = 0 := max_eq_right (neg_nonpos.mpr hge)
        linarith
  · by_cases hS0 : S = 0
    · have hp_zero : ∀ i, p i = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ le_max_right _ _)).mp hS0 i
          (Finset.mem_univ i)
      have hq_zero : ∀ i, q i = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ le_max_right _ _)).mp (hS.symm.trans hS0) i
          (Finset.mem_univ i)
      have hl_zero : ∀ i, l i = 0 := fun i ↦ by rw [← hpq i, hp_zero i, hq_zero i, sub_zero]
      simp [c, hS0, hl_zero]
    · have hSpos : ∀ i j, c i j = (p i * q j) / S := fun i j ↦ by simp [c, hS0]
      simp_rw [hSpos, sub_eq_add_neg, smul_add, smul_neg, Finset.sum_add_distrib,
        Finset.sum_neg_distrib]
      have hfirst : (∑ i : Fin n, ∑ j : Fin n, (p i * q j / S) • x i) =
          ∑ i : Fin n, p i • x i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_smul]
        have hsum : (∑ j : Fin n, p i * q j / S) = p i := by
          simp_rw [div_eq_mul_inv, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
          rw [← hS]
          have hSS : (∑ j : Fin n, p j) * S⁻¹ = 1 := mul_inv_cancel₀ hS0
          rw [hSS, mul_one]
        rw [hsum]
      have hsecond : (∑ i : Fin n, ∑ j : Fin n, (p i * q j / S) • x j) =
          ∑ j : Fin n, q j • x j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_smul]
        have hsum : (∑ i : Fin n, p i * q j / S) = q j := by
          simp_rw [div_eq_mul_inv, mul_right_comm _ (q j), ← Finset.sum_mul]
          have hSp : ∑ i : Fin n, p i = S := rfl
          rw [hSp]
          field_simp [hS0]
        rw [hsum]
      rw [hfirst, hsecond, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← sub_smul, hpq i]
  · have hsum_c : ∑ i : Fin n, ∑ j : Fin n, c i j = S := by
      by_cases hS0 : S = 0
      · simp [c, hS0]
      · have hSpos : ∀ i j, c i j = (p i * q j) / S := fun i j ↦ by simp [c, hS0]
        have hq : ∑ j : Fin n, q j * S⁻¹ = 1 := by
          rw [← Finset.sum_mul, ← hS]
          exact mul_inv_cancel₀ hS0
        have hrow : ∀ i : Fin n, (∑ j : Fin n, p i * (q j * S⁻¹)) = p i := fun i ↦ by
          rw [← Finset.mul_sum, hq, mul_one]
        simp_rw [hSpos, div_eq_mul_inv, mul_assoc, hrow]
        rfl
    rw [hsum_c, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [p]
    split_ifs with hi
    · exact max_eq_left hi
    · exact max_eq_right (le_of_not_ge hi)

end PositiveNegativeMatching

section EdgePreservation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lemma `pL2` (`main.tex:151-173`): upper bound on `dist (hkStep ε x i) (hkStep ε x j)` for
an edge `(i, j)` of `hkGraph ε x` when `|N_i(x)| ≤ |N_j(x)|`. -/
theorem dist_hkStep_le_of_adj {n : ℕ} {ε : ℝ} {x : Fin n → E} {i j : Fin n}
    (hadj : (hkGraph ε x).Adj i j)
    (hcard : (hkNeighbors ε x i).card ≤ (hkNeighbors ε x j).card) :
    dist (hkStep ε x i) (hkStep ε x j) ≤
      ε * (3 - ((hkNeighbors ε x i ∩ hkNeighbors ε x j).card : ℝ) *
        (2 / (hkNeighbors ε x j).card + 1 / (hkNeighbors ε x i).card)) := by
  classical
  have hε : 0 ≤ ε := dist_nonneg.trans ((hkGraph_adj ε x i j).mp hadj).2
  set Ni := hkNeighbors ε x i
  set Nj := hkNeighbors ε x j
  have hNi_pos : (0 : ℝ) < Ni.card := Nat.cast_pos.mpr (card_hkNeighbors_pos hε x i)
  have hNj_pos : (0 : ℝ) < Nj.card := Nat.cast_pos.mpr (card_hkNeighbors_pos hε x j)
  have hNi_le_Nj : (Ni.card : ℝ) ≤ Nj.card := Nat.cast_le.mpr hcard
  have hinv_le : (Nj.card : ℝ)⁻¹ ≤ (Ni.card : ℝ)⁻¹ := inv_anti₀ hNi_pos hNi_le_Nj
  have hdiff_id : hkStep ε x i - hkStep ε x j =
      ((Ni.card : ℝ)⁻¹ • ∑ k ∈ Ni ∩ Nj, x k - (Nj.card : ℝ)⁻¹ • ∑ k ∈ Ni ∩ Nj, x k) +
        (Ni.card : ℝ)⁻¹ • ∑ k ∈ Ni \ Nj, x k - (Nj.card : ℝ)⁻¹ • ∑ k ∈ Nj \ Ni, x k := by
    rw [hkStep_apply, hkStep_apply]
    have hsplit_i : ∑ k ∈ Ni, x k = ∑ k ∈ Ni ∩ Nj, x k + ∑ k ∈ Ni \ Nj, x k := by
      have hsub : Ni \ (Ni ∩ Nj) = Ni \ Nj := by ext k; simp
      rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := Ni) (s₂ := Nj)), add_comm, hsub]
    have hsplit_j : ∑ k ∈ Nj, x k = ∑ k ∈ Ni ∩ Nj, x k + ∑ k ∈ Nj \ Ni, x k := by
      have hsub : Nj \ (Ni ∩ Nj) = Nj \ Ni := by ext k; simp
      rw [← Finset.sum_sdiff (Finset.inter_subset_right (s₁ := Ni) (s₂ := Nj)), add_comm, hsub]
    rw [hsplit_i, hsplit_j, smul_add, smul_add]
    abel
  have hcard_bal : ((Ni.card : ℝ)⁻¹ - (Nj.card : ℝ)⁻¹) * (Ni ∩ Nj).card +
      (Ni \ Nj).card / Ni.card = (Nj \ Ni).card / Nj.card := by
    have h1 : (Ni.card : ℝ) = (Ni ∩ Nj).card + (Ni \ Nj).card := by
      exact_mod_cast (Finset.card_inter_add_card_sdiff Ni Nj).symm
    have h2 : (Nj.card : ℝ) = (Ni ∩ Nj).card + (Nj \ Ni).card := by
      exact_mod_cast (Finset.card_inter_add_card_sdiff Nj Ni).symm.trans
        (by rw [Finset.inter_comm])
    have hi0 : (Ni.card : ℝ) ≠ 0 := hNi_pos.ne'
    have hj0 : (Nj.card : ℝ) ≠ 0 := hNj_pos.ne'
    field_simp
    linear_combination (Ni.card : ℝ) * h2 - (Nj.card : ℝ) * h1
  by_cases hNj_diff : (Nj \ Ni).card = 0
  · have hNi_sub : Ni \ Nj = ∅ := by
      have hc0 : ((Ni.card : ℝ)⁻¹ - (Nj.card : ℝ)⁻¹) * (Ni ∩ Nj).card +
          (Ni \ Nj).card / Ni.card = 0 := by
        rw [hcard_bal, hNj_diff]; simp
      have h1 : 0 ≤ ((Ni.card : ℝ)⁻¹ - (Nj.card : ℝ)⁻¹) * (Ni ∩ Nj).card :=
        mul_nonneg (sub_nonneg.mpr hinv_le) (Nat.cast_nonneg _)
      have h2 : (Ni \ Nj).card / (Ni.card : ℝ) = 0 := by
        have := le_of_add_le_of_nonneg_right hc0.le h1
        have : 0 ≤ (Ni \ Nj).card / (Ni.card : ℝ) := by positivity
        linarith
      rw [div_eq_zero_iff] at h2
      rcases h2 with h2 | h2
      · exact Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp h2)
      · exact False.elim (hNi_pos.ne' h2)
    have hNj_empty : Nj \ Ni = ∅ := Finset.card_eq_zero.mp hNj_diff
    have hNi_eq : Ni = Nj := by
      ext k
      have hk1 : k ∈ Ni \ Nj ↔ False := by rw [hNi_sub]; simp
      have hk2 : k ∈ Nj \ Ni ↔ False := by rw [hNj_empty]; simp
      simp only [Finset.mem_sdiff, iff_false, not_and, not_not] at hk1 hk2
      exact ⟨hk1, hk2⟩
    have hzero : dist (hkStep ε x i) (hkStep ε x j) = 0 := by
      rw [dist_eq_zero, hkStep_apply, hkStep_apply]
      change ((Ni.card : ℝ)⁻¹ • ∑ k ∈ Ni, x k) = (Nj.card : ℝ)⁻¹ • ∑ k ∈ Nj, x k
      rw [hNi_eq]
    rw [hzero]
    have hinter_eq : ((Ni ∩ Nj).card : ℝ) = Ni.card := by rw [hNi_eq, Finset.inter_self]
    have heq_card : (Nj.card : ℝ) = Ni.card := by rw [hNi_eq]
    rw [hinter_eq, heq_card]
    have h3 : (3 : ℝ) - (Ni.card : ℝ) * (2 / Ni.card + 1 / Ni.card) = 0 := by
      field_simp [hNi_pos.ne']; ring
    rw [h3, mul_zero]
  · have hNj_diff_pos : (0 : ℝ) < (Nj \ Ni).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNj_diff)
    set s1 : ℝ := ((Ni.card : ℝ)⁻¹ - (Nj.card : ℝ)⁻¹) * (Ni ∩ Nj).card
    set s2 : ℝ := (Ni \ Nj).card / Ni.card
    set s : ℝ := (Nj \ Ni).card / Nj.card
    have hs_pos : 0 < s := div_pos hNj_diff_pos hNj_pos
    have hs1_nonneg : 0 ≤ s1 := mul_nonneg (sub_nonneg.mpr hinv_le) (Nat.cast_nonneg _)
    have hs2_nonneg : 0 ≤ s2 := div_nonneg (Nat.cast_nonneg _) hNi_pos.le
    have hs_eq : s1 + s2 = s := hcard_bal
    have hinv_i_nn : 0 ≤ (Ni.card : ℝ)⁻¹ := inv_nonneg.mpr hNi_pos.le
    have hinv_j_nn : 0 ≤ (Nj.card : ℝ)⁻¹ := inv_nonneg.mpr hNj_pos.le
    have h1j_nn : 0 ≤ (s1 / s) * (Nj.card : ℝ)⁻¹ :=
      mul_nonneg (div_nonneg hs1_nonneg hs_pos.le) hinv_j_nn
    have h2j_nn : 0 ≤ (s2 / s) * (Nj.card : ℝ)⁻¹ :=
      mul_nonneg (div_nonneg hs2_nonneg hs_pos.le) hinv_j_nn
    let l1 : Fin n → ℝ := fun k ↦
      (if k ∈ Ni ∩ Nj then (Ni.card : ℝ)⁻¹ - (Nj.card : ℝ)⁻¹ else 0) -
        (if k ∈ Nj \ Ni then (s1 / s) * (Nj.card : ℝ)⁻¹ else 0)
    let l2 : Fin n → ℝ := fun k ↦
      (if k ∈ Ni \ Nj then (Ni.card : ℝ)⁻¹ else 0) -
        (if k ∈ Nj \ Ni then (s2 / s) * (Nj.card : ℝ)⁻¹ else 0)
    have hl1_sum : ∑ k : Fin n, l1 k = 0 := by
      simp only [l1, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      have : (s1 / s) * (Nj.card : ℝ)⁻¹ * (Nj \ Ni).card = s1 := by
        dsimp [s]
        field_simp [hs_pos.ne', hNj_pos.ne', hNj_diff_pos.ne']
      linarith [mul_comm s1 ((Ni ∩ Nj).card : ℝ)]
    have hl2_sum : ∑ k : Fin n, l2 k = 0 := by
      simp only [l2, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hA : (Ni \ Nj).card * (Ni.card : ℝ)⁻¹ = s2 := by dsimp [s2]; ring
      have hB : (Nj \ Ni).card * ((s2 / s) * (Nj.card : ℝ)⁻¹) = s2 := by
        dsimp [s]
        field_simp [hs_pos.ne', hNj_pos.ne', hNj_diff_pos.ne']
      linarith
    obtain ⟨c1, hc1_nn, hc1_nz, hc1_eq, hc1_sum⟩ := pos_neg_matching l1 hl1_sum x
    obtain ⟨c2, hc2_nn, hc2_nz, hc2_eq, hc2_sum⟩ := pos_neg_matching l2 hl2_sum x
    have hcomb1 : ∑ k : Fin n, l1 k • x k + ∑ k : Fin n, l2 k • x k =
        hkStep ε x i - hkStep ε x j := by
      rw [hdiff_id, ← Finset.sum_add_distrib]
      have hcomb_sum : ∑ k : Fin n, (l1 k • x k + l2 k • x k) =
          ∑ k : Fin n, (l1 k + l2 k) • x k :=
        Finset.sum_congr rfl fun k _ ↦ (add_smul _ _ _).symm
      rw [hcomb_sum]
      have hl12 (k : Fin n) : l1 k + l2 k =
          (if k ∈ Ni ∩ Nj then (Ni.card : ℝ)⁻¹ - (Nj.card : ℝ)⁻¹ else 0) +
            (if k ∈ Ni \ Nj then (Ni.card : ℝ)⁻¹ else 0) -
            (if k ∈ Nj \ Ni then (Nj.card : ℝ)⁻¹ else 0) := by
        dsimp [l1, l2]
        have : (s1 / s) * (Nj.card : ℝ)⁻¹ + (s2 / s) * (Nj.card : ℝ)⁻¹ = (Nj.card : ℝ)⁻¹ := by
          rw [← add_mul, ← add_div, hs_eq, div_self hs_pos.ne', one_mul]
        split_ifs <;> linarith
      simp_rw [hl12, sub_smul, add_smul, ite_smul, zero_smul, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.smul_sum]
      rw [sub_smul]
    have hnorm_le : dist (hkStep ε x i) (hkStep ε x j) ≤
        (∑ p : Fin n, ∑ q : Fin n, c1 p q * dist (x p) (x q)) +
          (∑ p : Fin n, ∑ q : Fin n, c2 p q * dist (x p) (x q)) := by
      rw [dist_eq_norm, ← hcomb1, ← hc1_eq, ← hc2_eq]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (hc1_nn p q), ← dist_eq_norm]
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (hc2_nn p q), ← dist_eq_norm]
    have hc1_bound : ∑ p : Fin n, ∑ q : Fin n, c1 p q * dist (x p) (x q) ≤
        (∑ p : Fin n, ∑ q : Fin n, c1 p q) * (2 * ε) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      by_cases h0 : c1 p q = 0
      · simp [h0]
      · obtain ⟨hp_pos, hq_neg⟩ := hc1_nz p q h0
        have hp_mem : p ∈ Ni ∩ Nj := by
          by_contra hp
          have hle : l1 p ≤ 0 := by dsimp [l1]; split_ifs <;> linarith
          linarith
        have hq_mem : q ∈ Nj \ Ni := by
          by_contra hq
          have hge : 0 ≤ l1 q := by dsimp [l1]; split_ifs <;> linarith
          linarith
        have hpx : dist (x p) (x j) ≤ ε := (mem_hkNeighbors_iff ε x j p).mp
          (Finset.mem_inter.mp hp_mem).2
        have hqx : dist (x j) (x q) ≤ ε := by
          rw [dist_comm]
          exact (mem_hkNeighbors_iff ε x j q).mp (Finset.mem_sdiff.mp hq_mem).1
        have hdist : dist (x p) (x q) ≤ 2 * ε := by linarith [dist_triangle (x p) (x j) (x q)]
        exact mul_le_mul_of_nonneg_left hdist (hc1_nn p q)
    have hc2_bound : ∑ p : Fin n, ∑ q : Fin n, c2 p q * dist (x p) (x q) ≤
        (∑ p : Fin n, ∑ q : Fin n, c2 p q) * (3 * ε) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      by_cases h0 : c2 p q = 0
      · simp [h0]
      · obtain ⟨hp_pos, hq_neg⟩ := hc2_nz p q h0
        have hp_mem : p ∈ Ni \ Nj := by
          by_contra hp
          have hle : l2 p ≤ 0 := by dsimp [l2]; split_ifs <;> linarith
          linarith
        have hq_mem : q ∈ Nj \ Ni := by
          by_contra hq
          have hge : 0 ≤ l2 q := by dsimp [l2]; split_ifs <;> linarith
          linarith
        have hpi : dist (x p) (x i) ≤ ε := (mem_hkNeighbors_iff ε x i p).mp
          (Finset.mem_sdiff.mp hp_mem).1
        have hij : dist (x i) (x j) ≤ ε := ((hkGraph_adj ε x i j).mp hadj).2
        have hjq : dist (x j) (x q) ≤ ε := by
          rw [dist_comm]
          exact (mem_hkNeighbors_iff ε x j q).mp (Finset.mem_sdiff.mp hq_mem).1
        have hdist : dist (x p) (x q) ≤ 3 * ε := by
          linarith [dist_triangle (x p) (x i) (x q), dist_triangle (x i) (x j) (x q)]
        exact mul_le_mul_of_nonneg_left hdist (hc2_nn p q)
    have hs1_eq : ∑ p : Fin n, ∑ q : Fin n, c1 p q = s1 := by
      rw [hc1_sum, Finset.sum_filter]
      have hterm : ∀ k, (if 0 ≤ l1 k then l1 k else 0) =
          if k ∈ Ni ∩ Nj then (Ni.card : ℝ)⁻¹ - (Nj.card : ℝ)⁻¹ else 0 := by
        intro k
        by_cases hk1 : k ∈ Ni ∩ Nj
        · have hk2 : k ∉ Nj \ Ni := fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hk1).1
          have hl1k : l1 k = (Ni.card : ℝ)⁻¹ - (Nj.card : ℝ)⁻¹ := by
            dsimp [l1]; split_ifs; linarith
          split_ifs <;> linarith
        · have hl1k : l1 k ≤ 0 := by dsimp [l1]; split_ifs <;> linarith
          split_ifs <;> linarith
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      dsimp [s1]; ring
    have hs2_eq : ∑ p : Fin n, ∑ q : Fin n, c2 p q = s2 := by
      rw [hc2_sum, Finset.sum_filter]
      have hterm : ∀ k, (if 0 ≤ l2 k then l2 k else 0) =
          if k ∈ Ni \ Nj then (Ni.card : ℝ)⁻¹ else 0 := by
        intro k
        by_cases hk1 : k ∈ Ni \ Nj
        · have hk2 : k ∉ Nj \ Ni := fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp hk1).1
          have hl2k : l2 k = (Ni.card : ℝ)⁻¹ := by dsimp [l2]; split_ifs; linarith
          split_ifs <;> linarith
        · have hl2k : l2 k ≤ 0 := by dsimp [l2]; split_ifs <;> linarith
          split_ifs <;> linarith
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      dsimp [s2]; ring
    have hfinal : s1 * (2 * ε) + s2 * (3 * ε) =
        ε * (3 - ((Ni ∩ Nj).card : ℝ) * (2 / Nj.card + 1 / Ni.card)) := by
      have h1 : (Ni.card : ℝ) = (Ni ∩ Nj).card + (Ni \ Nj).card := by
        exact_mod_cast (Finset.card_inter_add_card_sdiff Ni Nj).symm
      dsimp [s1, s2]
      have hi0 : (Ni.card : ℝ) ≠ 0 := hNi_pos.ne'
      have hj0 : (Nj.card : ℝ) ≠ 0 := hNj_pos.ne'
      field_simp
      rw [h1]
      ring
    calc dist (hkStep ε x i) (hkStep ε x j)
        ≤ (∑ p, ∑ q, c1 p q * dist (x p) (x q)) +
            (∑ p, ∑ q, c2 p q * dist (x p) (x q)) := hnorm_le
      _ ≤ (∑ p, ∑ q, c1 p q) * (2 * ε) + (∑ p, ∑ q, c2 p q) * (3 * ε) :=
          add_le_add hc1_bound hc2_bound
      _ = s1 * (2 * ε) + s2 * (3 * ε) := by rw [hs1_eq, hs2_eq]
      _ = ε * (3 - ((Ni ∩ Nj).card : ℝ) * (2 / Nj.card + 1 / Ni.card)) := hfinal

/-- Lemma `pL3` (`main.tex:175-184`): an edge `(i, j)` of `hkGraph ε x` persists in
`hkGraph ε (hkStep ε x)` whenever `|N_i(x)| ≤ |N_j(x)|` and
`|N_i(x) ∩ N_j(x)| * (2 / |N_j(x)| + 1 / |N_i(x)|) ≥ 2`. -/
theorem adj_hkStep_of_card_inter {n : ℕ} {ε : ℝ} {x : Fin n → E} {i j : Fin n}
    (hadj : (hkGraph ε x).Adj i j)
    (hcard : (hkNeighbors ε x i).card ≤ (hkNeighbors ε x j).card)
    (hineq : 2 ≤ ((hkNeighbors ε x i ∩ hkNeighbors ε x j).card : ℝ) *
      (2 / (hkNeighbors ε x j).card + 1 / (hkNeighbors ε x i).card)) :
    (hkGraph ε (hkStep ε x)).Adj i j := by
  have hε : 0 ≤ ε := dist_nonneg.trans ((hkGraph_adj ε x i j).mp hadj).2
  rw [hkGraph_adj]
  refine ⟨((hkGraph_adj ε x i j).mp hadj).1, ?_⟩
  have hle := dist_hkStep_le_of_adj hadj hcard
  have h3 : 3 - ((hkNeighbors ε x i ∩ hkNeighbors ε x j).card : ℝ) *
      (2 / (hkNeighbors ε x j).card + 1 / (hkNeighbors ε x i).card) ≤ 1 := by linarith
  exact hle.trans (by nlinarith)

end EdgePreservation

section ConnectedPreservingSmallN

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A walk starting outside a finset `S` and ending inside `S` crosses an edge into `S`. -/
private theorem walk_exit_finset {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {a b : V} (ha : a ∉ S) (hb : b ∈ S) (w : G.Walk a b) :
    ∃ u v, u ∉ S ∧ v ∈ S ∧ G.Adj u v := by
  induction w with
  | nil => exact False.elim (ha hb)
  | @cons x y z hxy _ ih =>
    by_cases hy : y ∈ S
    · exact ⟨x, y, ha, hy, hxy⟩
    · exact ih hy hb

/-- Helper for `pL4`: for `n ≤ 4`, every edge of a connected profile `hkGraph ε x` persists in
`hkGraph ε (hkStep ε x)`. -/
private theorem adj_hkStep_of_connected_le_four {n : ℕ} (hn : n ≤ 4) {ε : ℝ} {x : Fin n → E}
    (hconn : (hkGraph ε x).Connected) {i j : Fin n} (hadj : (hkGraph ε x).Adj i j) :
    (hkGraph ε (hkStep ε x)).Adj i j := by
  wlog hcard : (hkNeighbors ε x i).card ≤ (hkNeighbors ε x j).card generalizing i j
  · exact (this hadj.symm (le_of_not_ge hcard)).symm
  have hε : 0 ≤ ε := dist_nonneg.trans ((hkGraph_adj ε x i j).mp hadj).2
  have hne : i ≠ j := ((hkGraph_adj ε x i j).mp hadj).1
  have hsub_ij : {i, j} ⊆ hkNeighbors ε x i ∩ hkNeighbors ε x j := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with hki | hkj
    · rw [hki]
      exact Finset.mem_inter.mpr ⟨self_mem_hkNeighbors hε x i,
        (mem_hkNeighbors_iff ε x j i).mpr ((hkGraph_adj ε x i j).mp hadj).2⟩
    · rw [hkj]
      exact Finset.mem_inter.mpr ⟨(mem_hkNeighbors_iff ε x i j).mpr
        (by rw [dist_comm]; exact ((hkGraph_adj ε x i j).mp hadj).2), self_mem_hkNeighbors hε x j⟩
  have hinter_ge_two : 2 ≤ (hkNeighbors ε x i ∩ hkNeighbors ε x j).card := by
    have := Finset.card_le_card hsub_ij
    rwa [Finset.card_pair hne] at this
  have hNi_ge_two : 2 ≤ (hkNeighbors ε x i).card :=
    hinter_ge_two.trans (Finset.card_le_card Finset.inter_subset_left)
  have hNj_le_n : (hkNeighbors ε x j).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (hkNeighbors ε x j)
  refine adj_hkStep_of_card_inter hadj hcard ?_
  by_cases hn3 : n ≤ 3
  · have hNi_le3 : ((hkNeighbors ε x i).card : ℝ) ≤ 3 := by
      exact_mod_cast hcard.trans (hNj_le_n.trans hn3)
    have hNj_le3 : ((hkNeighbors ε x j).card : ℝ) ≤ 3 := by exact_mod_cast hNj_le_n.trans hn3
    have hNi_pos : (0 : ℝ) < (hkNeighbors ε x i).card := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num) hNi_ge_two)
    have hNj_pos : (0 : ℝ) < (hkNeighbors ε x j).card := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num) (hNi_ge_two.trans hcard))
    have h2 : (2 : ℝ) ≤ (hkNeighbors ε x i ∩ hkNeighbors ε x j).card := by
      exact_mod_cast hinter_ge_two
    have hsum1 : (1 : ℝ) ≤ 2 / (hkNeighbors ε x j).card + 1 / (hkNeighbors ε x i).card := by
      have ha : (2 / 3 : ℝ) ≤ 2 / (hkNeighbors ε x j).card :=
        div_le_div_of_nonneg_left (by norm_num) hNj_pos hNj_le3
      have hb : (1 / 3 : ℝ) ≤ 1 / (hkNeighbors ε x i).card :=
        div_le_div_of_nonneg_left (by norm_num) hNi_pos hNi_le3
      linarith
    nlinarith
  · have hn4 : n = 4 := by omega
    subst hn4
    have hnot22 : ¬ ((hkNeighbors ε x i).card = 2 ∧ (hkNeighbors ε x j).card = 2) := by
      rintro ⟨hi2, hj2⟩
      have hij_i : {i, j} ⊆ hkNeighbors ε x i :=
        fun k hk ↦ (Finset.mem_inter.mp (hsub_ij hk)).1
      have hij_j : {i, j} ⊆ hkNeighbors ε x j :=
        fun k hk ↦ (Finset.mem_inter.mp (hsub_ij hk)).2
      have hNi_eq : hkNeighbors ε x i = {i, j} :=
        (Finset.eq_of_subset_of_card_le hij_i (by rw [Finset.card_pair hne, hi2])).symm
      have hNj_eq : hkNeighbors ε x j = {i, j} :=
        (Finset.eq_of_subset_of_card_le hij_j (by rw [Finset.card_pair hne, hj2])).symm
      have hex_k : ∃ k : Fin 4, k ∉ ({i, j} : Finset (Fin 4)) := by
        by_contra hnone
        push Not at hnone
        have hsub : (Finset.univ : Finset (Fin 4)) ⊆ {i, j} := fun k _ ↦ hnone k
        have hcard4 : (4 : ℕ) ≤ ({i, j} : Finset (Fin 4)).card := by
          simpa using Finset.card_le_card hsub
        have := Finset.card_pair hne
        omega
      obtain ⟨k, hk_not⟩ := hex_k
      obtain ⟨w⟩ := hconn.preconnected k i
      obtain ⟨u, v, hu_not, hv, huv⟩ :=
        walk_exit_finset hk_not (Finset.mem_insert_self i {j}) w
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hvi | hvj
      · rw [hvi] at huv
        have hu_mem : u ∈ hkNeighbors ε x i := (mem_hkNeighbors_iff ε x i u).mpr
          ((hkGraph_adj ε x u i).mp huv).2
        rw [hNi_eq] at hu_mem
        exact hu_not hu_mem
      · rw [hvj] at huv
        have hu_mem : u ∈ hkNeighbors ε x j := (mem_hkNeighbors_iff ε x j u).mpr
          ((hkGraph_adj ε x u j).mp huv).2
        rw [hNj_eq] at hu_mem
        exact hu_not hu_mem
    have ha_le4 : (hkNeighbors ε x i).card ≤ 4 := hcard.trans hNj_le_n
    have hb_le4 : (hkNeighbors ε x j).card ≤ 4 := hNj_le_n
    have hinter_ge_union :
        (hkNeighbors ε x i).card + (hkNeighbors ε x j).card ≤
          (hkNeighbors ε x i ∩ hkNeighbors ε x j).card + 4 := by
      have := Finset.card_inter_add_card_union (hkNeighbors ε x i) (hkNeighbors ε x j)
      have hu : (hkNeighbors ε x i ∪ hkNeighbors ε x j).card ≤ 4 := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (hkNeighbors ε x i ∪ hkNeighbors ε x j)
      omega
    rcases lt_or_eq_of_le (show 2 ≤ (hkNeighbors ε x i).card from hNi_ge_two) with hi_gt | hi_eq
    · rcases lt_or_eq_of_le (show 3 ≤ (hkNeighbors ε x i).card by omega) with hi4 | hi3
      · have hj4 : (hkNeighbors ε x j).card = 4 := by omega
        have hi4' : (hkNeighbors ε x i).card = 4 := by omega
        have hint4 : (4 : ℝ) ≤ (hkNeighbors ε x i ∩ hkNeighbors ε x j).card := by
          exact_mod_cast (by omega : 4 ≤ (hkNeighbors ε x i ∩ hkNeighbors ε x j).card)
        rw [hi4', hj4]
        norm_num
        linarith
      · rcases lt_or_eq_of_le (show 3 ≤ (hkNeighbors ε x j).card by omega) with hj4 | hj3
        · have hj4' : (hkNeighbors ε x j).card = 4 := by omega
          have hint3 : (3 : ℝ) ≤ (hkNeighbors ε x i ∩ hkNeighbors ε x j).card := by
            exact_mod_cast (by omega : 3 ≤ (hkNeighbors ε x i ∩ hkNeighbors ε x j).card)
          rw [← hi3, hj4']
          norm_num
          linarith
        · have hint2 : (2 : ℝ) ≤ (hkNeighbors ε x i ∩ hkNeighbors ε x j).card := by
            exact_mod_cast hinter_ge_two
          rw [← hi3, ← hj3]
          norm_num
          linarith
    · have hj_ge3 : 3 ≤ (hkNeighbors ε x j).card := by
        by_contra hle
        exact hnot22 ⟨hi_eq.symm, by omega⟩
      have hint2 : (2 : ℝ) ≤ (hkNeighbors ε x i ∩ hkNeighbors ε x j).card := by
        exact_mod_cast hinter_ge_two
      rcases lt_or_eq_of_le hj_ge3 with hj4 | hj3
      · have hj4' : (hkNeighbors ε x j).card = 4 := by omega
        rw [← hi_eq, hj4']
        norm_num
        linarith
      · rw [← hi_eq, ← hj3]
        norm_num
        linarith

/-- Lemma `pL4` (`main.tex:186-211`), single-step form: for `n ≤ 4`, if `hkGraph ε x` is
connected then `hkGraph ε (hkStep ε x)` is connected. -/
theorem connected_hkStep_of_le_four {n : ℕ} (hn : n ≤ 4) {ε : ℝ} {x : Fin n → E}
    (hconn : (hkGraph ε x).Connected) : (hkGraph ε (hkStep ε x)).Connected :=
  hconn.mono fun _ _ hadj ↦ adj_hkStep_of_connected_le_four hn hconn hadj

/-- Lemma `pL4` (`main.tex:186-211`): for `n ≤ 4` (in particular `1 ≤ n ≤ 4`), every profile
of `n` agents in `E` is connected-preserving. -/
theorem isConnectedPreserving_of_le_four (ε : ℝ) {n : ℕ} (hn : n ≤ 4) :
    IsConnectedPreserving ε n E := by
  rw [isConnectedPreserving_iff]
  exact fun _ hconn ↦ connected_hkStep_of_le_four hn hconn

/-- Iterated Lemma `pL4`: for `n ≤ 4`, if `hkGraph ε x₀` is connected then `hkGraph ε (x(t))`
remains connected at every time step `t`. -/
theorem connected_hkTrajectory_of_le_four {n : ℕ} (hn : n ≤ 4) {ε : ℝ} {x₀ : Fin n → E}
    (hconn : (hkGraph ε x₀).Connected) (t : ℕ) :
    (hkGraph ε (hkTrajectory ε x₀ t)).Connected := by
  induction t with
  | zero => simpa using hconn
  | succ t ih =>
    rw [hkTrajectory_succ]
    exact connected_hkStep_of_le_four hn ih

end ConnectedPreservingSmallN

section CounterexampleLargeN

/-- Explicit `1`-dimensional counterexample configuration for `pL5` (`main.tex:225`):
`x_0 = -ε`, `x_1 = 0`, `x_2 = ε`, and `x_k = 2 * ε` for `k ≥ 3`. -/
private def pL5Profile {n : ℕ} (ε : ℝ) (i : Fin n) : ℝ :=
  if i.val = 0 then -ε else if i.val = 1 then 0 else if i.val = 2 then ε else 2 * ε

private theorem connected_pL5Profile {n : ℕ} (hn : 5 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (hkGraph ε (pL5Profile ε : Fin n → ℝ)).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  suffices h0 : ∀ w : Fin n, (hkGraph ε (pL5Profile ε : Fin n → ℝ)).Reachable ⟨0, by omega⟩ w by
    exact (h0 u).symm.trans (h0 v)
  intro w
  have hadj01 : (hkGraph ε (pL5Profile ε : Fin n → ℝ)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    rw [hkGraph_adj]
    refine ⟨by simp [Fin.ext_iff], ?_⟩
    rw [Real.dist_eq, abs_le]
    simp [pL5Profile, hε.le]
  have hadj12 : (hkGraph ε (pL5Profile ε : Fin n → ℝ)).Adj ⟨1, by omega⟩ ⟨2, by omega⟩ := by
    rw [hkGraph_adj]
    refine ⟨by simp [Fin.ext_iff], ?_⟩
    rw [Real.dist_eq, abs_le]
    simp [pL5Profile, hε.le]
  by_cases hw0 : w.val = 0
  · rw [show w = ⟨0, by omega⟩ from Fin.ext hw0]
  · by_cases hw1 : w.val = 1
    · rw [show w = ⟨1, by omega⟩ from Fin.ext hw1]
      exact hadj01.reachable
    · by_cases hw2 : w.val = 2
      · rw [show w = ⟨2, by omega⟩ from Fin.ext hw2]
        exact hadj01.reachable.trans hadj12.reachable
      · have hadj2w : (hkGraph ε (pL5Profile ε : Fin n → ℝ)).Adj ⟨2, by omega⟩ w := by
          rw [hkGraph_adj]
          refine ⟨fun h ↦ hw2 (congrArg Fin.val h).symm, ?_⟩
          rw [Real.dist_eq, abs_le]
          simp [pL5Profile, hw0, hw1, hw2]
          constructor <;> linarith
        exact (hadj01.reachable.trans hadj12.reachable).trans hadj2w.reachable

private theorem not_connected_hkStep_pL5Profile {n : ℕ} (hn : 5 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ¬ (hkGraph ε (hkStep ε (pL5Profile ε : Fin n → ℝ))).Connected := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let i3 : Fin n := ⟨3, by omega⟩
  let i4 : Fin n := ⟨4, by omega⟩
  have hbound_left : ∀ i : Fin n, i.val < 2 → hkStep ε (pL5Profile ε) i ≤ 0 := by
    intro i hi
    by_cases hi0 : i.val = 0
    · have hnonpos : ∀ j ∈ hkNeighbors ε (pL5Profile ε) i, pL5Profile ε j ≤ 0 := by
        intro j hj
        rw [mem_hkNeighbors_iff, Real.dist_eq, abs_le] at hj
        by_cases hj0 : j.val = 0
        · simp [pL5Profile, hj0, hε.le]
        · by_cases hj1 : j.val = 1
          · simp [pL5Profile, hj1]
          · by_cases hj2 : j.val = 2
            · exfalso; simp [pL5Profile, hi0, hj2] at hj; linarith
            · exfalso; simp [pL5Profile, hi0, hj0, hj1, hj2] at hj; linarith
      rw [hkStep_apply, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (Finset.sum_nonpos fun j hj ↦ hnonpos j hj)
    · have hi1 : i.val = 1 := by omega
      have hN1 : hkNeighbors ε (pL5Profile ε) i = {i0, i1, i2} := by
        ext j
        rw [mem_hkNeighbors_iff, Real.dist_eq, abs_le]
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i0, i1, i2]
        constructor
        · intro hj
          by_cases hj0 : j.val = 0
          · exact Or.inl hj0
          · by_cases hj1 : j.val = 1
            · exact Or.inr (Or.inl hj1)
            · by_cases hj2 : j.val = 2
              · exact Or.inr (Or.inr hj2)
              · exfalso; simp [pL5Profile, hi1, hj0, hj1, hj2] at hj; linarith
        · rintro (hj0 | hj1 | hj2)
          · simp [pL5Profile, hi1, hj0, hε.le]
          · simp [pL5Profile, hi1, hj1, hε.le]
          · simp [pL5Profile, hi1, hj2, hε.le]
      have hsum0 : ∑ j ∈ ({i0, i1, i2} : Finset (Fin n)), pL5Profile ε j = 0 := by
        have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
        have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
        have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
        rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
          Finset.sum_singleton]
        simp [pL5Profile, i0, i1, i2]
      rw [hkStep_apply, smul_eq_mul, hN1, hsum0, mul_zero]
  have hbound_right : ∀ j : Fin n, 2 ≤ j.val → ε < hkStep ε (pL5Profile ε) j := by
    intro j hj
    have hcard_pos : (0 : ℝ) < (hkNeighbors ε (pL5Profile ε) j).card :=
      Nat.cast_pos.mpr (card_hkNeighbors_pos hε.le _ j)
    rw [hkStep_apply, smul_eq_mul, inv_mul_eq_div, lt_div_iff₀ hcard_pos]
    by_cases hj2 : j.val = 2
    · have hN2 : hkNeighbors ε (pL5Profile ε) j = Finset.univ.erase i0 := by
        ext k
        rw [mem_hkNeighbors_iff, Finset.mem_erase, Real.dist_eq, abs_le]
        simp only [Finset.mem_univ, and_true, i0]
        constructor
        · intro hk hk0
          have hk0v : k.val = 0 := congrArg Fin.val hk0
          simp [pL5Profile, hj2, hk0v] at hk; linarith
        · intro hk0
          have hk0' : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
          by_cases hk1 : k.val = 1
          · simp [pL5Profile, hj2, hk1, hε.le]
          · by_cases hk2 : k.val = 2
            · simp [pL5Profile, hj2, hk2, hε.le]
            · simp [pL5Profile, hj2, hk0', hk1, hk2]; constructor <;> linarith
      rw [hN2]
      let S0 : Finset (Fin n) := Finset.univ.erase i0
      let T : Finset (Fin n) := {i1, i3, i4}
      have hTsub : T ⊆ S0 := fun k hk ↦ by
        simp only [T, S0, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
          Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, i0, i1, i3, i4] at hk ⊢
        omega
      have hT_pos : ∑ k ∈ T, (pL5Profile ε k - ε) = ε := by
        have h13 : i1 ≠ i3 := by simp [i1, i3, Fin.ext_iff]
        have h14 : i1 ≠ i4 := by simp [i1, i4, Fin.ext_iff]
        have h34 : i3 ≠ i4 := by simp [i3, i4, Fin.ext_iff]
        dsimp [T]
        rw [Finset.sum_insert (by simp [h13, h14]), Finset.sum_insert (by simp [h34]),
          Finset.sum_singleton]
        simp [pL5Profile, i1, i3, i4]; ring
      have hrest_nn : 0 ≤ ∑ k ∈ S0 \ T, (pL5Profile ε k - ε) := by
        refine Finset.sum_nonneg fun k hk ↦ ?_
        have hk0 : k.val ≠ 0 := by
          have := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hk).1).1
          simpa [i0, Fin.ext_iff] using this
        have hk1 : k.val ≠ 1 := by
          have := (Finset.mem_sdiff.mp hk).2
          simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or, i1, Fin.ext_iff] at this
          exact this.1
        by_cases hk2 : k.val = 2
        · simp [pL5Profile, hk2]
        · simp [pL5Profile, hk0, hk1, hk2]; linarith
      have hsplit := (Finset.sum_sdiff hTsub (f := fun k ↦ pL5Profile ε k - ε)).symm
      have hdiff_pos : 0 < ∑ k ∈ S0, (pL5Profile ε k - ε) := by linarith
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hdiff_pos
      change 0 < ∑ k ∈ S0, pL5Profile ε k - (S0.card : ℝ) * ε at hdiff_pos
      linarith
    · have hj_ge3 : 3 ≤ j.val := by omega
      have hge_all : ∀ k ∈ hkNeighbors ε (pL5Profile ε) j, ε ≤ pL5Profile ε k := by
        intro k hk
        rw [mem_hkNeighbors_iff, Real.dist_eq, abs_le] at hk
        by_cases hk0 : k.val = 0
        · exfalso; simp [pL5Profile, hk0, show j.val ≠ 0 by omega,
            show j.val ≠ 1 by omega, hj2] at hk; linarith
        · by_cases hk1 : k.val = 1
          · exfalso; simp [pL5Profile, hk1, show j.val ≠ 0 by omega,
              show j.val ≠ 1 by omega, hj2] at hk; linarith
          · by_cases hk2 : k.val = 2
            · simp [pL5Profile, hk2]
            · simp [pL5Profile, hk0, hk1, hk2]; linarith
      have hpj : pL5Profile ε j = 2 * ε := by
        simp [pL5Profile, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega, hj2]
      calc ε * ((hkNeighbors ε (pL5Profile ε) j).card : ℝ)
          = ∑ _k ∈ hkNeighbors ε (pL5Profile ε) j, ε := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ < ∑ k ∈ hkNeighbors ε (pL5Profile ε) j, pL5Profile ε k :=
              Finset.sum_lt_sum hge_all ⟨j, self_mem_hkNeighbors hε.le _ j, by linarith⟩
  intro hconn
  obtain ⟨w⟩ := hconn.preconnected i0 i2
  let S : Finset (Fin n) := Finset.univ.filter (fun v : Fin n ↦ 2 ≤ v.val)
  have h0S : i0 ∉ S := by simp [S, i0]
  have h2S : i2 ∈ S := by simp [S, i2]
  obtain ⟨a, b, haS, hbS, hab⟩ := walk_exit_finset h0S h2S w
  have ha2 : a.val < 2 := by simpa [S] using haS
  have hb2 : 2 ≤ b.val := by simpa [S] using hbS
  have hdist := ((hkGraph_adj ε _ a b).mp hab).2
  rw [Real.dist_eq, abs_le] at hdist
  linarith [hbound_left a ha2, hbound_right b hb2]

/-- Lemma `pL5` (`main.tex:221-226`): for `n ≥ 5`, `ε > 0`, and any nontrivial real normed space
`E`, there exists a connected profile of `n` agents whose next synchronous step is disconnected. -/
theorem not_isConnectedPreserving_of_ge_five (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {n : ℕ} (hn : 5 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ¬ IsConnectedPreserving ε n E := by
  rw [isConnectedPreserving_iff]
  push Not
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  let v : E := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by
    simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  let x : Fin n → E := fun i ↦ (pL5Profile ε i) • v
  have hdist_eq : ∀ y : Fin n → ℝ, ∀ i j : Fin n,
      dist (y i • v) (y j • v) = dist (y i) (y j) := by
    intro y i j
    rw [dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, Real.dist_eq, Real.norm_eq_abs]
  have hgraph_eq : hkGraph ε x = hkGraph ε (pL5Profile ε : Fin n → ℝ) := by
    ext i j
    simp [hkGraph_adj, x, hdist_eq]
  have hstep_eq : hkStep ε x = fun i ↦ (hkStep ε (pL5Profile ε : Fin n → ℝ) i) • v := by
    funext i
    have hnb : hkNeighbors ε x i = hkNeighbors ε (pL5Profile ε) i := by
      ext k
      simp [mem_hkNeighbors_iff, x, hdist_eq]
    rw [hkStep_apply, hkStep_apply, hnb, ← Finset.sum_smul, smul_smul, smul_eq_mul]
  have hgraph_step_eq : hkGraph ε (hkStep ε x) =
      hkGraph ε (hkStep ε (pL5Profile ε : Fin n → ℝ)) := by
    ext i j
    rw [hkGraph_adj, hkGraph_adj, hstep_eq]
    simp only [hdist_eq]
  refine ⟨x, ?_, ?_⟩
  · rw [hgraph_eq]
    exact connected_pL5Profile hn hε
  · rw [hgraph_step_eq]
    exact not_connected_hkStep_pL5Profile hn hε

end CounterexampleLargeN

end Papers.arxiv_2103_02756
