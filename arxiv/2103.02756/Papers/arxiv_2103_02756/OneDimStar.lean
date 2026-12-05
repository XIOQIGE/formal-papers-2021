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

public import Papers.arxiv_2103_02756.OneDimOrder

/-!
# One-Dimensional Star and Double-Star Consensus Criteria

Formalizes conditions `(*)` (`SatisfiesStar`) and `(**)` (`SatisfiesStarStar`) from Section 4
(`pL12`–`pL13`) of Hsin-Lun Li, "Probability of Consensus of Hegselmann-Krause Dynamics"
(`arXiv:2103.02756`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_02756.connected_of_satisfiesStar`,
  `Papers.arxiv_2103_02756.isEpsTrivial_implies_satisfiesStar`,
  `Papers.arxiv_2103_02756.exists_satisfiesStar_not_isEpsTrivial_of_ge_four`: graph connectivity
  from `(*)` and strict inclusion of `ε`-triviality in `(*)` for `n ≥ 4`.
- `Papers.arxiv_2103_02756.pL12_false_fin_six`,
  `Papers.arxiv_2103_02756.pL12_false_fin_six_of_pos`,
  `Papers.arxiv_2103_02756.pL12_false_fin_seven`,
  `Papers.arxiv_2103_02756.pL12_false_fin_seven_of_pos`: disproofs of 1-step preservation of
  `(*)` (`pL12`) for `n = 6, 7`.
- `Papers.arxiv_2103_02756.satisfiesStar_hkStep_of_le_five`,
  `Papers.arxiv_2103_02756.isConsensus_of_satisfiesStar_le_five`: 1-step preservation of `(*)`
  and consensus convergence for `n = 4, 5`.
- `Papers.arxiv_2103_02756.connected_of_satisfiesStarStar`,
  `Papers.arxiv_2103_02756.satisfiesStarStar_step_strict`,
  `Papers.arxiv_2103_02756.satisfiesStarStar_hkStep`,
  `Papers.arxiv_2103_02756.isConsensus_of_satisfiesStarStar` (`pL13`): strict contraction and
  consensus under `(**)` for `n ≥ 4`.

## Source correspondence

- `main.tex`, Section 4 (`pL12`–`pL13`, L328–393).

## Formalization notes

- Lemma `pL12` (`main.tex:332-373`) fails in one step at `n = 6, 7` while holding for
  `n = 4, 5`; see `Papers/arxiv_2103_02756/README.md` (`## Formalization Notes`).
- The remark following `pL13` (`main.tex:393`) writes `s ≥ t` instead of `s ≥ t + 1`;
  `exists_isEpsTrivial_not_satisfiesStarStar_of_ge_four` proves `(**)` holds for all `s ≥ 1`.
-/

public section

noncomputable section

open Finset Filter

namespace Papers.arxiv_2103_02756

section StarCondition

private theorem card_fin_filter_lt {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter (fun k : Fin n ↦ k.val < m)).card = m := by
  have heq : Finset.univ.filter (fun k : Fin n ↦ k.val < m) =
      Finset.univ.image (fun j : Fin m ↦ (⟨j.val, by omega⟩ : Fin n)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
    exact ⟨fun hk ↦ ⟨⟨k.val, hk⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext (by
    simpa using congrArg Fin.val h)), Finset.card_fin]

/-- Condition `(*)` implies connectedness of the one-dimensional profile graph. -/
theorem connected_of_satisfiesStar {n : ℕ} {ε : ℝ} {x : Fin n → ℝ}
    (hstar : SatisfiesStar ε x) : (hkGraph ε x).Connected := by
  have hy : Monotone (x ∘ Tuple.sort x) := Tuple.monotone_sort x
  rw [← satisfiesStar_comp_perm ε x (Tuple.sort x), satisfiesStar_iff] at hstar
  obtain ⟨hn, hmid, hsum⟩ := hstar
  simp only [orderStatistic_eq_of_monotone hy] at hmid hsum
  have hL_nn : 0 ≤ (x ∘ Tuple.sort x) (starLeftIdx hn) - (x ∘ Tuple.sort x) ⟨0, by omega⟩ :=
    sub_nonneg.mpr (hy (Fin.mk_le_mk.mpr (by simp)))
  have hR_nn : 0 ≤ (x ∘ Tuple.sort x) ⟨n - 1, by omega⟩ -
      (x ∘ Tuple.sort x) (starRightIdx hn) :=
    sub_nonneg.mpr (hy (Fin.mk_le_mk.mpr (by simp; omega)))
  rw [← connected_hkGraph_comp_perm ε x (Tuple.sort x),
    connected_hkGraph_iff_succ_le_eps_of_monotone hy]
  refine ⟨by omega, fun k hk ↦ ?_⟩
  by_cases hkL : k + 1 ≤ (starLeftIdx hn).val
  · have := hy (Fin.le_def.mpr hkL : (⟨k + 1, hk⟩ : Fin n) ≤ starLeftIdx hn)
    have := hy (Fin.le_def.mpr (Nat.zero_le k) : (⟨0, by omega⟩ : Fin n) ≤ ⟨k, by omega⟩)
    linarith
  · by_cases hkR : (starRightIdx hn).val ≤ k
    · have := hy (show (⟨k + 1, hk⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ from by
        simp [Fin.le_def]; omega)
      have := hy (Fin.le_def.mpr hkR : starRightIdx hn ≤ ⟨k, by omega⟩)
      linarith
    · have := hy (show (⟨k + 1, hk⟩ : Fin n) ≤ starRightIdx hn from by
        simp only [Fin.le_def, starRightIdx_val] at hkR ⊢; omega)
      have := hy (show starLeftIdx hn ≤ ⟨k, by omega⟩ from by
        simp only [Fin.le_def, starLeftIdx_val] at hkL ⊢; omega)
      linarith

/-- Every `ε`-trivial profile with `n ≥ 4` satisfies condition `(*)`. -/
theorem isEpsTrivial_implies_satisfiesStar {n : ℕ} (hn : 4 ≤ n) {ε : ℝ}
    {x : Fin n → ℝ} (htriv : IsEpsTrivial ε x) : SatisfiesStar ε x := by
  rw [satisfiesStar_iff]
  have host_le : ∀ a b : Fin n, a ≤ b →
      TauCeti.orderStatistic b x - TauCeti.orderStatistic a x ≤ ε := fun a b hab ↦ by
    have hd := (isEpsTrivial_iff ε x).mp htriv (Tuple.sort x b) (Tuple.sort x a)
    have hle : TauCeti.orderStatistic a x ≤ TauCeti.orderStatistic b x := by
      simp only [TauCeti.orderStatistic_def]
      exact Tuple.monotone_sort x hab
    rwa [Real.dist_eq, ← TauCeti.orderStatistic_def a x, ← TauCeti.orderStatistic_def b x,
      abs_of_nonneg (sub_nonneg.mpr hle)] at hd
  have hmid_nn : 0 ≤ TauCeti.orderStatistic (starRightIdx hn) x -
      TauCeti.orderStatistic (starLeftIdx hn) x := by
    simp only [TauCeti.orderStatistic_def, sub_nonneg]
    exact Tuple.monotone_sort x (starLeftIdx_lt_starRightIdx hn).le
  refine ⟨hn, host_le _ _ (starLeftIdx_lt_starRightIdx hn).le, ?_⟩
  linarith [host_le ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (Fin.mk_le_mk.mpr (by omega))]

/-- Witness showing `(*)` is strictly weaker than `ε`-triviality (`n = 4, ε = 1`). -/
theorem exists_satisfiesStar_not_isEpsTrivial :
    ∃ x : Fin 4 → ℝ, SatisfiesStar 1 x ∧ ¬ IsEpsTrivial 1 x := by
  let x : Fin 4 → ℝ := ![0, 1, 2, 2]
  have hx : Monotone x := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [x]
  refine ⟨x, ?_, fun h ↦ ?_⟩
  · rw [satisfiesStar_iff]
    refine ⟨le_rfl, ?_, ?_⟩ <;>
      simp [orderStatistic_eq_of_monotone hx, starLeftIdx_eq, starRightIdx_eq, x]
    norm_num
  · have hd := (isEpsTrivial_iff 1 x).mp h 0 3
    simp [x, Real.dist_eq] at hd

/-- For every `n ≥ 4` and `ε > 0`, there exists a profile satisfying `(*)` that is not
`ε`-trivial (`main.tex:374`). -/
theorem exists_satisfiesStar_not_isEpsTrivial_of_ge_four {n : ℕ} (hn : 4 ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Fin n → ℝ, SatisfiesStar ε x ∧ ¬ IsEpsTrivial ε x := by
  let m : ℕ := (n - 4) / 3
  let x : Fin n → ℝ := fun j ↦
    if j.val ≤ m then 0 else if j.val = m + 1 then ε else 2 * ε
  have hx : Monotone x := fun a b hab ↦ by
    dsimp [x]
    by_cases ha1 : a.val ≤ m <;> by_cases hb1 : b.val ≤ m
    · simp [ha1, hb1]
    · simp only [ha1, ↓reduceIte, hb1]
      split_ifs <;> linarith
    · exfalso; exact ha1 (Nat.le_trans hab hb1)
    · simp only [ha1, ↓reduceIte, hb1]
      by_cases ha2 : a.val = m + 1 <;> by_cases hb2 : b.val = m + 1
      · simp [ha2, hb2]
      · simp [ha2, hb2]; linarith
      · exfalso; have : a.val ≤ b.val := hab; omega
      · simp [ha2, hb2]
  refine ⟨x, ?_, fun h ↦ ?_⟩
  · rw [satisfiesStar_iff]
    have h0 : x ⟨0, by omega⟩ = 0 := by simp [x]
    have hL : x (starLeftIdx hn) = ε := by
      have hv : (starLeftIdx hn).val = m + 1 := starLeftIdx_val hn
      dsimp [x]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ absurd hv h)]
    have hR : x (starRightIdx hn) = 2 * ε := by
      have hlt : m + 1 < (starRightIdx hn).val := by
        simpa [m, starLeftIdx_val] using Fin.lt_def.mp (starLeftIdx_lt_starRightIdx hn)
      dsimp [x]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
    have hN : x ⟨n - 1, by omega⟩ = 2 * ε := by
      dsimp [x, m]
      split_ifs <;> first | rfl | (exfalso; omega)
    refine ⟨hn, ?_, ?_⟩
    · simp only [orderStatistic_eq_of_monotone hx, hL, hR]; linarith
    · simp only [orderStatistic_eq_of_monotone hx, h0, hL, hR, hN]; linarith
  · have hd := (isEpsTrivial_iff ε x).mp h ⟨0, by omega⟩ ⟨n - 1, by omega⟩
    have h0 : x ⟨0, by omega⟩ = 0 := by simp [x]
    have hN : x ⟨n - 1, by omega⟩ = 2 * ε := by
      dsimp [x, m]
      split_ifs <;> first | rfl | (exfalso; omega)
    rw [h0, hN, Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by linarith)] at hd
    linarith

private theorem monotone_fin_of_le_succ {n : ℕ} {x : Fin n → ℝ}
    (h : ∀ k : ℕ, (hk : k + 1 < n) → x ⟨k, by omega⟩ ≤ x ⟨k + 1, hk⟩) : Monotone x := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ (hij : a ≤ b)
  have haux : ∀ d : ℕ, (hd : a + d ≤ b) → x ⟨a, ha⟩ ≤ x ⟨a + d, by omega⟩ := fun d ↦ by
    induction d with
    | zero => exact fun _ ↦ le_rfl
    | succ d ih => exact fun hd ↦ (ih (by omega)).trans (h (a + d) (by omega))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  simpa [← hd] using haux d (by omega)

private theorem exists_pL12_of_unit {n : ℕ}
    (hunit : ∃ x : Fin n → ℝ, SatisfiesStar 1 x ∧ ¬ SatisfiesStar 1 (hkStep 1 x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Fin n → ℝ, SatisfiesStar ε x ∧ ¬ SatisfiesStar ε (hkStep ε x) := by
  have hs : ∀ y : Fin n → ℝ, hkStep ε (fun k ↦ ε * y k) = fun i ↦ ε * hkStep 1 y i := fun y ↦ by
    have hnb : ∀ i : Fin n, hkNeighbors ε (fun k ↦ ε * y k) i = hkNeighbors 1 y i := fun i ↦ by
      ext j
      simp only [mem_hkNeighbors_iff, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hε]
      have hmul : ε * |y j - y i| ≤ ε * 1 ↔ |y j - y i| ≤ 1 := mul_le_mul_iff_right₀ hε
      simpa only [mul_one] using hmul
    funext i
    rw [hkStep_apply, hkStep_apply, hnb, ← Finset.mul_sum]
    simp only [smul_eq_mul]
    ring
  have hiff : ∀ y : Fin n → ℝ, SatisfiesStar ε (fun k ↦ ε * y k) ↔ SatisfiesStar 1 y := fun y ↦ by
    have host : ∀ k : Fin n, TauCeti.orderStatistic k (fun i ↦ ε * y i) =
        ε * TauCeti.orderStatistic k y := fun k ↦
      TauCeti.orderStatistic_comp_of_monotone (fun t ↦ ε * t)
        (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hε.le) k y
    have hmul : ∀ t : ℝ, ε * t ≤ ε ↔ t ≤ 1 := fun t ↦ by
      have h : ε * t ≤ ε * 1 ↔ t ≤ 1 := mul_le_mul_iff_right₀ hε
      simpa only [mul_one] using h
    simp only [satisfiesStar_iff, host, ← mul_sub, ← mul_add, hmul]
  obtain ⟨x, hx1, hx2⟩ := hunit
  refine ⟨fun i ↦ ε * x i, (hiff x).mpr hx1, fun h ↦ ?_⟩
  exact hx2 ((hiff (hkStep 1 x)).mp (by rwa [hs] at h))

private theorem hkStep_eq_of_mem_iff {n : ℕ} {ε : ℝ} {x : Fin n → ℝ} {i : Fin n}
    {S : Finset (Fin n)} (h : ∀ j : Fin n, j ∈ S ↔ -ε ≤ x j - x i ∧ x j - x i ≤ ε) :
    hkStep ε x i = (S.card : ℝ)⁻¹ * ∑ j ∈ S, x j := by
  have hN : hkNeighbors ε x i = S := by
    ext j
    rw [mem_hkNeighbors_iff, Real.dist_eq, abs_le]
    exact (h j).symm
  rw [hkStep_apply, hN, smul_eq_mul]

private theorem hkStep_unit_eval {n : ℕ} {x : Fin n → ℝ} {i : Fin n} (S : Finset (Fin n))
    (v : ℝ) (hS : ∀ j, j ∈ S ↔ -1 ≤ x j - x i ∧ x j - x i ≤ 1)
    (hv : (S.card : ℝ)⁻¹ * ∑ j ∈ S, x j = v) : hkStep 1 x i = v :=
  (hkStep_eq_of_mem_iff hS).trans hv

/-- Disproof of 1-step preservation of `(*)` (`pL12`) for `n = 6` and `ε = 1`. -/
theorem pL12_false_fin_six :
    ∃ x : Fin 6 → ℝ, SatisfiesStar 1 x ∧ ¬ SatisfiesStar 1 (hkStep 1 x) := by
  let x : Fin 6 → ℝ := ![0, 9 / 10, 19 / 10, 19 / 10, 19 / 10, 2]
  have hx_mono : Monotone x := monotone_fin_of_le_succ fun k hk ↦ by
    have : k < 5 := by omega
    interval_cases k <;> simp [x] <;> norm_num
  have hx0 : hkStep 1 x 0 = 9 / 20 := hkStep_unit_eval {0, 1} _ (fun j ↦ by
    fin_cases j <;> simp [Fin.ext_iff, x] <;> norm_num) (by simp [x]; norm_num)
  have hx1 : hkStep 1 x 1 = 33 / 25 := hkStep_unit_eval {0, 1, 2, 3, 4} _ (fun j ↦ by
    fin_cases j <;> simp [Fin.ext_iff, x] <;> norm_num) (by simp [x]; norm_num)
  have hx4 : hkStep 1 x 4 = 43 / 25 := hkStep_unit_eval {1, 2, 3, 4, 5} _ (fun j ↦ by
    fin_cases j <;> simp [Fin.ext_iff, x] <;> norm_num) (by simp [x]; norm_num)
  have hx5 : hkStep 1 x 5 = 77 / 40 := hkStep_unit_eval {2, 3, 4, 5} _ (fun j ↦ by
    fin_cases j <;> simp [Fin.ext_iff, x] <;> norm_num) (by simp [x]; norm_num)
  refine ⟨x, ?_, ?_⟩
  · rw [satisfiesStar_iff]
    refine ⟨by omega, ?_, ?_⟩ <;>
      simp [orderStatistic_eq_of_monotone hx_mono, starLeftIdx_eq, starRightIdx_eq, x] <;>
      norm_num
  · rw [satisfiesStar_iff]
    rintro ⟨hn, -, hsum⟩
    simp only [orderStatistic_eq_of_monotone (monotone_hkStep_of_monotone 1 hx_mono),
      starLeftIdx_eq, starRightIdx_eq] at hsum
    change (hkStep 1 x 5 - hkStep 1 x 4) + (hkStep 1 x 1 - hkStep 1 x 0) ≤ 1 at hsum
    rw [hx0, hx1, hx4, hx5] at hsum
    norm_num at hsum

/-- Scaled disproof of 1-step preservation of `(*)` (`pL12`) for `n = 6` and any `ε > 0`. -/
theorem pL12_false_fin_six_of_pos {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Fin 6 → ℝ, SatisfiesStar ε x ∧ ¬ SatisfiesStar ε (hkStep ε x) :=
  exists_pL12_of_unit pL12_false_fin_six hε

/-- Disproof of 1-step preservation of `(*)` (`pL12`) for `n = 7` and `ε = 1`. -/
theorem pL12_false_fin_seven :
    ∃ x : Fin 7 → ℝ, SatisfiesStar 1 x ∧ ¬ SatisfiesStar 1 (hkStep 1 x) := by
  let x : Fin 7 → ℝ := ![0, 0, 9 / 10, 19 / 10, 19 / 10, 19 / 10, 2]
  have hx_mono : Monotone x := monotone_fin_of_le_succ fun k hk ↦ by
    have : k < 6 := by omega
    interval_cases k <;> simp [x] <;> norm_num
  have hx0 : hkStep 1 x 0 = 3 / 10 := hkStep_unit_eval {0, 1, 2} _ (fun j ↦ by
    fin_cases j <;> simp [Fin.ext_iff, x] <;> norm_num) (by simp [x]; norm_num)
  have hx2 : hkStep 1 x 2 = 11 / 10 := hkStep_unit_eval {0, 1, 2, 3, 4, 5} _ (fun j ↦ by
    fin_cases j <;> simp [Fin.ext_iff, x] <;> norm_num) (by simp [x]; norm_num)
  have hx4 : hkStep 1 x 4 = 43 / 25 := hkStep_unit_eval {2, 3, 4, 5, 6} _ (fun j ↦ by
    fin_cases j <;> simp [Fin.ext_iff, x] <;> norm_num) (by simp [x]; norm_num)
  have hx6 : hkStep 1 x 6 = 77 / 40 := hkStep_unit_eval {3, 4, 5, 6} _ (fun j ↦ by
    fin_cases j <;> simp [Fin.ext_iff, x] <;> norm_num) (by simp [x]; norm_num)
  refine ⟨x, ?_, ?_⟩
  · rw [satisfiesStar_iff]
    refine ⟨by omega, ?_, ?_⟩ <;>
      simp [orderStatistic_eq_of_monotone hx_mono, starLeftIdx_eq, starRightIdx_eq, x] <;>
      norm_num
  · rw [satisfiesStar_iff]
    rintro ⟨hn, -, hsum⟩
    simp only [orderStatistic_eq_of_monotone (monotone_hkStep_of_monotone 1 hx_mono),
      starLeftIdx_eq, starRightIdx_eq] at hsum
    change (hkStep 1 x 6 - hkStep 1 x 4) + (hkStep 1 x 2 - hkStep 1 x 0) ≤ 1 at hsum
    rw [hx0, hx2, hx4, hx6] at hsum
    norm_num at hsum

/-- Scaled disproof of 1-step preservation of `(*)` (`pL12`) for `n = 7` and any `ε > 0`. -/
theorem pL12_false_fin_seven_of_pos {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Fin 7 → ℝ, SatisfiesStar ε x ∧ ¬ SatisfiesStar ε (hkStep ε x) :=
  exists_pL12_of_unit pL12_false_fin_seven hε

private theorem avg_le_avg_of_subset {n : ℕ} {S T : Finset (Fin n)} (hST : S ⊆ T)
    (hS : S.Nonempty) (y : Fin n → ℝ) (hdom : ∀ a ∈ S, ∀ b ∈ T \ S, y a ≤ y b) :
    (S.card : ℝ)⁻¹ * ∑ a ∈ S, y a ≤ (T.card : ℝ)⁻¹ * ∑ b ∈ T, y b := by
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hT_pos : (0 : ℝ) < T.card := Nat.cast_pos.mpr (Finset.card_pos.mpr (hS.mono hST))
  rw [inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ hS_pos hT_pos]
  have hcard : (T.card : ℝ) = S.card + (T \ S).card := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card hST).symm.trans (add_comm _ _)
  have hsum : ∑ b ∈ T, y b = ∑ a ∈ S, y a + ∑ b ∈ T \ S, y b := by
    rw [← Finset.sum_sdiff hST, add_comm]
  have hdiff : (S.card : ℝ) * ∑ b ∈ T \ S, y b - ((T \ S).card : ℝ) * ∑ a ∈ S, y a =
      ∑ a ∈ S, ∑ b ∈ T \ S, (y b - y a) := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have hnonneg : 0 ≤ ∑ a ∈ S, ∑ b ∈ T \ S, (y b - y a) :=
    Finset.sum_nonneg fun a ha ↦ Finset.sum_nonneg fun b hb ↦ sub_nonneg.mpr (hdom a ha b hb)
  linarith [show (∑ b ∈ T, y b) * S.card - (∑ a ∈ S, y a) * T.card =
    ∑ a ∈ S, ∑ b ∈ T \ S, (y b - y a) by rw [hcard, hsum, ← hdiff]; ring]

private theorem left_step_bounds {n : ℕ} (hn : 4 ≤ n) {ε : ℝ} {y : Fin n → ℝ} (hy : Monotone y)
    (hmid : y ⟨n - 2, by omega⟩ - y ⟨1, by omega⟩ ≤ ε)
    (hsum : (y ⟨n - 1, by omega⟩ - y ⟨n - 2, by omega⟩) +
      (y ⟨1, by omega⟩ - y ⟨0, by omega⟩) ≤ ε) :
    ((y ⟨0, by omega⟩ + y ⟨1, by omega⟩) / 2 ≤ hkStep ε y ⟨0, by omega⟩) ∧
    (y ⟨n - 1, by omega⟩ - y ⟨1, by omega⟩ ≤ ε →
      hkStep ε y ⟨1, by omega⟩ = (∑ k, y k) / n) ∧
    (¬ y ⟨n - 1, by omega⟩ - y ⟨1, by omega⟩ ≤ ε →
      hkStep ε y ⟨1, by omega⟩ = (∑ k, y k - y ⟨n - 1, by omega⟩) / (n - 1)) ∧
    (y ⟨n - 1, by omega⟩ - y ⟨0, by omega⟩ ≤ ε →
      hkStep ε y ⟨0, by omega⟩ = (∑ k, y k) / n) ∧
    (y ⟨n - 2, by omega⟩ - y ⟨0, by omega⟩ ≤ ε → ¬ y ⟨n - 1, by omega⟩ - y ⟨0, by omega⟩ ≤ ε →
      hkStep ε y ⟨0, by omega⟩ = (∑ k, y k - y ⟨n - 1, by omega⟩) / (n - 1)) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let ir : Fin n := ⟨n - 2, by omega⟩
  let il : Fin n := ⟨n - 1, by omega⟩
  have hy01 : y i0 ≤ y i1 := hy (Fin.mk_le_mk.mpr (by omega))
  have hyrl : y ir ≤ y il := hy (Fin.mk_le_mk.mpr (by omega))
  have h01 : y i1 - y i0 ≤ ε := by linarith
  have h0_ge : (y i0 + y i1) / 2 ≤ hkStep ε y i0 := by
    have hsub : ({i0, i1} : Finset (Fin n)) ⊆ hkNeighbors ε y i0 := fun j hj ↦ by
      rw [mem_hkNeighbors_iff, Real.dist_eq, abs_le]
      rcases Finset.mem_insert.mp hj with rfl | hj1
      · constructor <;> linarith
      · rw [Finset.mem_singleton.mp hj1]; constructor <;> linarith
    have h := avg_le_avg_of_subset hsub ⟨i0, by simp⟩ y fun a ha b hb ↦ by
      have hbn := (Finset.mem_sdiff.mp hb).2
      have hb2 : 2 ≤ b.val := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or, i0, i1] at hbn
        omega
      have h1b : y i1 ≤ y b := hy (Fin.le_def.mpr (by dsimp [i1]; omega))
      rcases Finset.mem_insert.mp ha with rfl | ha1
      · exact hy01.trans h1b
      · rw [Finset.mem_singleton.mp ha1]; exact h1b
    have h01_ne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    rw [Finset.card_pair h01_ne, Finset.sum_pair h01_ne, Nat.cast_ofNat] at h
    rw [hkStep_apply, smul_eq_mul]
    linarith
  have hU : ∀ i : Fin n, y i - y i0 ≤ ε → y il - y i ≤ ε →
      hkStep ε y i = (∑ k, y k) / n := fun i hi0 hil ↦ by
    have hN : hkNeighbors ε y i = Finset.univ := by
      ext k
      simp only [mem_hkNeighbors_iff, Finset.mem_univ, iff_true, Real.dist_eq, abs_le]
      have := hy (Fin.mk_le_mk.mpr (Nat.zero_le k.val) : i0 ≤ k)
      have := hy (Fin.mk_le_mk.mpr (by omega : k.val ≤ n - 1) : k ≤ il)
      constructor <;> linarith
    rw [hkStep_apply, hN, Finset.card_univ, Fintype.card_fin, smul_eq_mul, inv_mul_eq_div]
  have hT : ∀ i : Fin n, y i - y i0 ≤ ε → y ir - y i ≤ ε → ¬ y il - y i ≤ ε →
      hkStep ε y i = (∑ k, y k - y il) / (n - 1) := fun i hi0 hir hil ↦ by
    let S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ k.val < n - 1)
    have hN : hkNeighbors ε y i = S := by
      ext k
      simp only [mem_hkNeighbors_iff, Real.dist_eq, abs_le, S, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨fun ⟨_, hki⟩ ↦ ?_, fun hk ↦ ?_⟩
      · by_contra! hge
        rw [show k = il from Fin.ext (by dsimp [il]; omega)] at hki
        exact hil hki
      · have := hy (Fin.mk_le_mk.mpr (Nat.zero_le k.val) : i0 ≤ k)
        have := hy (Fin.mk_le_mk.mpr (by omega : k.val ≤ n - 2) : k ≤ ir)
        constructor <;> linarith
    have hcard : (S.card : ℝ) = (n : ℝ) - 1 := by
      have hc : S.card = n - 1 := card_fin_filter_lt (by omega)
      have : (S.card : ℝ) + 1 = n := by exact_mod_cast (by omega : S.card + 1 = n)
      linarith
    have hSc : Sᶜ = {il} := by
      ext k
      simp only [Finset.mem_compl, S, Finset.mem_filter, Finset.mem_univ, true_and,
        not_lt, Finset.mem_singleton, Fin.ext_iff, il]
      omega
    have hsum_S : ∑ k ∈ S, y k = ∑ k, y k - y il := by
      have h := Finset.sum_add_sum_compl S y
      rw [hSc, Finset.sum_singleton] at h
      linarith
    rw [hkStep_apply, hN, hcard, hsum_S, smul_eq_mul, inv_mul_eq_div]
  exact ⟨h0_ge, fun h ↦ hU i1 h01 h, fun h ↦ hT i1 h01 hmid h,
    fun h ↦ hU i0 (by linarith) h, fun h0r h0l ↦ hT i0 (by linarith) h0r h0l⟩

private theorem satisfiesStar_hkStep_fin_four {ε : ℝ} (hε : 0 ≤ ε) {y : Fin 4 → ℝ}
    (hy : Monotone y) (hmid : y 2 - y 1 ≤ ε) (hsum : (y 3 - y 2) + (y 1 - y 0) ≤ ε) :
    SatisfiesStar ε (hkStep ε y) := by
  have hy01 : y 0 ≤ y 1 := hy (by decide)
  have hy23 : y 2 ≤ y 3 := hy (by decide)
  have hy' : Monotone (hkStep ε y) := monotone_hkStep_of_monotone ε hy
  have fb : ∀ (u : Fin 4 → ℝ), Monotone u → u 2 - u 1 ≤ ε → (u 3 - u 2) + (u 1 - u 0) ≤ ε →
      ((u 0 + u 1) / 2 ≤ hkStep ε u 0) ∧
      (u 3 - u 1 ≤ ε → hkStep ε u 1 = (u 0 + u 1 + u 2 + u 3) / 4) ∧
      (¬ u 3 - u 1 ≤ ε → hkStep ε u 1 = (u 0 + u 1 + u 2) / 3) ∧
      (u 3 - u 0 ≤ ε → hkStep ε u 0 = (u 0 + u 1 + u 2 + u 3) / 4) ∧
      (u 2 - u 0 ≤ ε → ¬ u 3 - u 0 ≤ ε → hkStep ε u 0 = (u 0 + u 1 + u 2) / 3) := by
    intro u hu hm hs
    have hb := left_step_bounds (n := 4) le_rfl hu hm hs
    have h0' : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
    have h1' : (⟨1, by omega⟩ : Fin 4) = 1 := rfl
    have h2' : (⟨4 - 2, by omega⟩ : Fin 4) = 2 := rfl
    have h3' : (⟨4 - 1, by omega⟩ : Fin 4) = 3 := rfl
    have h41 : (4 : ℝ) - 1 = 3 := by norm_num
    simp only [Fin.sum_univ_four, Nat.cast_ofNat, h0', h1', h2', h3', h41] at hb
    refine ⟨hb.1, hb.2.1, fun h ↦ ?_, hb.2.2.2.1, fun h1 h2 ↦ ?_⟩
    · rw [hb.2.2.1 h]; ring
    · rw [hb.2.2.2.2 h1 h2]; ring
  let z : Fin 4 → ℝ := fun j ↦ -y j.rev
  have hz : Monotone z := fun _ _ h ↦ neg_le_neg (hy (Fin.rev_le_rev.mpr h))
  have hL := fb y hy hmid hsum
  have hR := fb z hz (by change -y 1 - -y 2 ≤ ε; linarith)
    (by change (-y 0 - -y 1) + (-y 2 - -y 3) ≤ ε; linarith)
  have hs0 : hkStep ε z 0 = -hkStep ε y 3 := hkStep_neg_rev ε y 0
  have hs1 : hkStep ε z 1 = -hkStep ε y 2 := hkStep_neg_rev ε y 1
  have hzeq : z 0 = -y 3 ∧ z 1 = -y 2 ∧ z 2 = -y 1 ∧ z 3 = -y 0 := ⟨rfl, rfl, rfl, rfl⟩
  simp only [hzeq.1, hzeq.2.1, hzeq.2.2.1, hzeq.2.2.2, hs0, hs1] at hR
  have hboth : hkStep ε y 2 - hkStep ε y 1 ≤ ε ∧
      (hkStep ε y 3 - hkStep ε y 2) + (hkStep ε y 1 - hkStep ε y 0) ≤ ε := by
    by_cases h02 : y 2 - y 0 ≤ ε <;> by_cases h13 : y 3 - y 1 ≤ ε
    · refine ⟨by linarith only [hL.2.1 h13, hR.2.1 (by linarith), hε], ?_⟩
      by_cases h03 : y 3 - y 0 ≤ ε
      · linarith only [hL.2.2.2.1 h03, hL.2.1 h13, hR.2.1 (by linarith),
          hR.2.2.2.1 (by linarith), hε]
      · linarith only [hL.2.2.2.2 h02 h03, hL.2.1 h13, hR.2.1 (by linarith),
          hR.2.2.2.2 (by linarith) (by linarith), hy01, hy23, hmid, hsum]
    · have h03 : ¬ y 3 - y 0 ≤ ε := fun h ↦ h13 (by linarith)
      exact ⟨by linarith only [hL.2.2.1 h13, hR.2.1 (by linarith), hy01, hy23, hmid, hsum],
        by linarith only [hL.2.2.2.2 h02 h03, hL.2.2.1 h13, hR.2.1 (by linarith), hR.1,
          hy01, hy23, h02, hsum]⟩
    · have h03 : ¬ y 3 - y 0 ≤ ε := fun h ↦ h02 (by linarith)
      exact ⟨by linarith only [hL.2.1 h13, hR.2.2.1 (by linarith), hy01, hy23, hmid, hsum],
        by linarith only [hL.1, hL.2.1 h13, hR.2.2.1 (by linarith),
          hR.2.2.2.2 (by linarith) (by linarith), hy01, hy23, h13, hsum]⟩
    · exact ⟨by linarith only [hL.2.2.1 h13, hR.2.2.1 (by linarith), hmid, hsum, hε],
        by linarith only [hL.1, hL.2.2.1 h13, hR.2.2.1 (by linarith), hR.1, hmid, hsum, hε]⟩
  rw [satisfiesStar_iff]
  refine ⟨le_rfl, ?_, ?_⟩ <;>
    simp only [orderStatistic_eq_of_monotone hy', starLeftIdx_eq, starRightIdx_eq]
  · exact hboth.1
  · exact hboth.2

private theorem satisfiesStar_hkStep_fin_five {ε : ℝ} (hε : 0 ≤ ε) {y : Fin 5 → ℝ}
    (hy : Monotone y) (hmid : y 3 - y 1 ≤ ε) (hsum : (y 4 - y 3) + (y 1 - y 0) ≤ ε) :
    SatisfiesStar ε (hkStep ε y) := by
  have hy01 : y 0 ≤ y 1 := hy (by decide)
  have hy12 : y 1 ≤ y 2 := hy (by decide)
  have hy23 : y 2 ≤ y 3 := hy (by decide)
  have hy34 : y 3 ≤ y 4 := hy (by decide)
  have hy' : Monotone (hkStep ε y) := monotone_hkStep_of_monotone ε hy
  have fb : ∀ (u : Fin 5 → ℝ), Monotone u → u 3 - u 1 ≤ ε → (u 4 - u 3) + (u 1 - u 0) ≤ ε →
      ((u 0 + u 1) / 2 ≤ hkStep ε u 0) ∧
      (u 4 - u 1 ≤ ε → hkStep ε u 1 = (u 0 + u 1 + u 2 + u 3 + u 4) / 5) ∧
      (¬ u 4 - u 1 ≤ ε → hkStep ε u 1 = (u 0 + u 1 + u 2 + u 3) / 4) ∧
      (u 4 - u 0 ≤ ε → hkStep ε u 0 = (u 0 + u 1 + u 2 + u 3 + u 4) / 5) ∧
      (u 3 - u 0 ≤ ε → ¬ u 4 - u 0 ≤ ε → hkStep ε u 0 = (u 0 + u 1 + u 2 + u 3) / 4) := by
    intro u hu hm hs
    have hb := left_step_bounds (n := 5) (by omega) hu hm hs
    have h0' : (⟨0, by omega⟩ : Fin 5) = 0 := rfl
    have h1' : (⟨1, by omega⟩ : Fin 5) = 1 := rfl
    have h3' : (⟨5 - 2, by omega⟩ : Fin 5) = 3 := rfl
    have h4' : (⟨5 - 1, by omega⟩ : Fin 5) = 4 := rfl
    have h51 : (5 : ℝ) - 1 = 4 := by norm_num
    simp only [Fin.sum_univ_five, Nat.cast_ofNat, h0', h1', h3', h4', h51] at hb
    refine ⟨hb.1, hb.2.1, fun h ↦ ?_, hb.2.2.2.1, fun h1 h2 ↦ ?_⟩
    · rw [hb.2.2.1 h]; ring
    · rw [hb.2.2.2.2 h1 h2]; ring
  let z : Fin 5 → ℝ := fun j ↦ -y j.rev
  have hz : Monotone z := fun _ _ h ↦ neg_le_neg (hy (Fin.rev_le_rev.mpr h))
  have hL := fb y hy hmid hsum
  have hR := fb z hz (by change -y 1 - -y 3 ≤ ε; linarith)
    (by change (-y 0 - -y 1) + (-y 3 - -y 4) ≤ ε; linarith)
  have hs0 : hkStep ε z 0 = -hkStep ε y 4 := hkStep_neg_rev ε y 0
  have hs1 : hkStep ε z 1 = -hkStep ε y 3 := hkStep_neg_rev ε y 1
  have hzeq : z 0 = -y 4 ∧ z 1 = -y 3 ∧ z 2 = -y 2 ∧ z 3 = -y 1 ∧ z 4 = -y 0 :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  simp only [hzeq.1, hzeq.2.1, hzeq.2.2.1, hzeq.2.2.2.1, hzeq.2.2.2.2, hs0, hs1] at hR
  have hboth : hkStep ε y 3 - hkStep ε y 1 ≤ ε ∧
      (hkStep ε y 4 - hkStep ε y 3) + (hkStep ε y 1 - hkStep ε y 0) ≤ ε := by
    by_cases h41 : y 4 - y 1 ≤ ε <;> by_cases h30 : y 3 - y 0 ≤ ε
    · refine ⟨by linarith only [hL.2.1 h41, hR.2.1 (by linarith), hε], ?_⟩
      by_cases h40 : y 4 - y 0 ≤ ε
      · linarith only [hL.2.2.2.1 h40, hL.2.1 h41, hR.2.1 (by linarith),
          hR.2.2.2.1 (by linarith), hε]
      · linarith only [hL.2.2.2.2 h30 h40, hL.2.1 h41, hR.2.1 (by linarith),
          hR.2.2.2.2 (by linarith) (by linarith), hmid, hsum, hε]
    · have h40 : ¬ y 4 - y 0 ≤ ε := fun h ↦ h30 (by linarith)
      exact ⟨by linarith only [hL.2.1 h41, hR.2.2.1 (by linarith), hy01, hy12, hy23, hy34,
          hmid, hsum],
        by linarith only [hL.1, hL.2.1 h41, hR.2.2.1 (by linarith),
          hR.2.2.2.2 (by linarith) (by linarith), hy23, hy34, hmid, hsum, hε]⟩
    · have h40 : ¬ y 4 - y 0 ≤ ε := fun h ↦ h41 (by linarith)
      exact ⟨by linarith only [hL.2.2.1 h41, hR.2.1 (by linarith), hy01, hy12, hy23, hy34,
          hmid, hsum],
        by linarith only [hL.2.2.2.2 h30 h40, hL.2.2.1 h41, hR.2.1 (by linarith), hR.1,
          hy01, hy12, hmid, hsum, hε]⟩
    · exact ⟨by linarith only [hL.2.2.1 h41, hR.2.2.1 (by linarith), hmid, hsum, hε],
        by linarith only [hL.1, hL.2.2.1 h41, hR.2.2.1 (by linarith), hR.1, hmid, hsum, hε]⟩
  rw [satisfiesStar_iff]
  refine ⟨by omega, ?_, ?_⟩ <;>
    simp only [orderStatistic_eq_of_monotone hy', starLeftIdx_eq, starRightIdx_eq]
  · exact hboth.1
  · exact hboth.2

/-- Sharp 1-step preservation repair: condition `(*)` is preserved by `hkStep` for `n = 4, 5`. -/
theorem satisfiesStar_hkStep_of_le_five {n : ℕ} (hn4 : 4 ≤ n) (hn5 : n ≤ 5)
    {ε : ℝ} (hε : 0 ≤ ε) {x : Fin n → ℝ} (hstar : SatisfiesStar ε x) :
    SatisfiesStar ε (hkStep ε x) := by
  have hy : Monotone (x ∘ Tuple.sort x) := Tuple.monotone_sort x
  rw [← satisfiesStar_comp_perm ε x (Tuple.sort x), satisfiesStar_iff] at hstar
  obtain ⟨_, hmid, hsum⟩ := hstar
  simp only [orderStatistic_eq_of_monotone hy] at hmid hsum
  rw [← satisfiesStar_comp_perm ε (hkStep ε x) (Tuple.sort x), ← hkStep_comp_perm]
  rcases Nat.eq_or_lt_of_le hn4 with rfl | hn5'
  · simp only [starLeftIdx_eq, starRightIdx_eq] at hmid hsum
    exact satisfiesStar_hkStep_fin_four hε hy hmid hsum
  · have hn5'' : n = 5 := by omega
    subst hn5''
    simp only [starLeftIdx_eq, starRightIdx_eq] at hmid hsum
    exact satisfiesStar_hkStep_fin_five hε hy hmid hsum

/-- For `n = 4, 5` and `0 ≤ ε`, condition `(*)` implies consensus. -/
theorem isConsensus_of_satisfiesStar_le_five {n : ℕ} (hn4 : 4 ≤ n) (hn5 : n ≤ 5)
    {ε : ℝ} (hε : 0 ≤ ε) {x₀ : Fin n → ℝ} (hstar : SatisfiesStar ε x₀) :
    IsConsensus ε x₀ := by
  have hstar_traj : ∀ t : ℕ, SatisfiesStar ε (hkTrajectory ε x₀ t) := fun t ↦ by
    induction t with
    | zero => simpa using hstar
    | succ t ih => rw [hkTrajectory_succ]; exact satisfiesStar_hkStep_of_le_five hn4 hn5 hε ih
  exact isConsensus_of_forall_connected fun t ↦ connected_of_satisfiesStar (hstar_traj t)

end StarCondition

section StarStarCondition

/-- Condition `(**)` implies connectedness of the one-dimensional profile graph. -/
theorem connected_of_satisfiesStarStar {n : ℕ} {ε : ℝ} {x : Fin n → ℝ}
    (hss : SatisfiesStarStar ε x) : (hkGraph ε x).Connected := by
  have hy : Monotone (x ∘ Tuple.sort x) := Tuple.monotone_sort x
  rw [← satisfiesStarStar_comp_perm ε x (Tuple.sort x), satisfiesStarStar_iff] at hss
  obtain ⟨hn, i, hi, hmax⟩ := hss
  simp only [max_le_iff, orderStatistic_eq_of_monotone hy] at hmax
  obtain ⟨hR, hM, hL⟩ := hmax
  rw [← connected_hkGraph_comp_perm ε x (Tuple.sort x),
    connected_hkGraph_iff_succ_le_eps_of_monotone hy]
  refine ⟨by omega, fun k hk ↦ ?_⟩
  have h0i := hy (Fin.mk_le_mk.mpr (Nat.zero_le (i + 1)) :
    (⟨0, by omega⟩ : Fin n) ≤ ⟨i + 1, by omega⟩)
  by_cases hk1 : k + 1 ≤ i + 1
  · have := hy (Fin.mk_le_mk.mpr hk1 : (⟨k + 1, hk⟩ : Fin n) ≤ ⟨i + 1, by omega⟩)
    have := hy (Fin.mk_le_mk.mpr (Nat.zero_le k) : (⟨0, by omega⟩ : Fin n) ≤ ⟨k, by omega⟩)
    linarith
  · by_cases hk2 : n - i - 2 ≤ k
    · have := hy (Fin.mk_le_mk.mpr (by omega : k + 1 ≤ n - 1) :
        (⟨k + 1, hk⟩ : Fin n) ≤ ⟨n - 1, by omega⟩)
      have := hy (Fin.mk_le_mk.mpr hk2 : (⟨n - i - 2, by omega⟩ : Fin n) ≤ ⟨k, by omega⟩)
      linarith
    · have := hy (Fin.mk_le_mk.mpr (by omega : k + 1 ≤ n - i - 2) :
        (⟨k + 1, hk⟩ : Fin n) ≤ ⟨n - i - 2, by omega⟩)
      have := hy (Fin.mk_le_mk.mpr (by omega : i + 1 ≤ k) :
        (⟨i + 1, by omega⟩ : Fin n) ≤ ⟨k, by omega⟩)
      linarith

private theorem starStar_left_bound {n : ℕ} (hn : 4 ≤ n) (i : ℕ) (hi : i ≤ (n - 4) / 3)
    {ε : ℝ} {y : Fin n → ℝ} (hy : Monotone y)
    (hL : y ⟨i + 1, by omega⟩ - y ⟨0, by omega⟩ ≤ ε / 2)
    (hM : y ⟨n - i - 2, by omega⟩ - y ⟨i + 1, by omega⟩ ≤ ε / 2)
    (hR : y ⟨n - 1, by omega⟩ - y ⟨n - i - 2, by omega⟩ ≤ ε / 2) :
    hkStep ε y ⟨i + 1, by omega⟩ - hkStep ε y ⟨0, by omega⟩ ≤
      (((i + 1 : ℝ) * (2 * n - i - 1)) / (2 * n * (n - i - 1))) * ε ∧
    hkNeighbors ε y ⟨i + 1, by omega⟩ = Finset.univ ∧
    hkNeighbors ε y ⟨n - i - 2, by omega⟩ = Finset.univ := by
  let ia : Fin n := ⟨i + 1, by omega⟩
  let ib : Fin n := ⟨n - i - 2, by omega⟩
  let i0 : Fin n := ⟨0, by omega⟩
  have hmid_nb : ∀ v : Fin n, i + 1 ≤ v.val → v.val ≤ n - i - 2 →
      hkNeighbors ε y v = Finset.univ := fun v hv1 hv2 ↦ by
    ext k
    simp only [mem_hkNeighbors_iff, Finset.mem_univ, iff_true, Real.dist_eq, abs_le]
    have := hy (Fin.mk_le_mk.mpr hv1 : ia ≤ v)
    have := hy (Fin.mk_le_mk.mpr hv2 : v ≤ ib)
    have := hy (Fin.mk_le_mk.mpr (Nat.zero_le k.val) : i0 ≤ k)
    have := hy (Fin.mk_le_mk.mpr (by omega : k.val ≤ n - 1) : k ≤ ⟨n - 1, by omega⟩)
    by_cases hk : k.val ≤ n - i - 2
    · have := hy (Fin.mk_le_mk.mpr hk : k ≤ ib)
      constructor <;> linarith
    · have := hy (Fin.mk_le_mk.mpr (by omega : i + 1 ≤ k.val) : ia ≤ k)
      constructor <;> linarith
  have hNa := hmid_nb ia (by dsimp [ia]; omega) (by dsimp [ia]; omega)
  have hNb := hmid_nb ib (by dsimp [ib]; omega) (by dsimp [ib]; omega)
  refine ⟨?_, hNa, hNb⟩
  let S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ k.val < n - i - 1)
  let A : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ k.val < i + 1)
  have hAS : A ⊆ S := fun k hk ↦ by
    simp only [A, S, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; omega
  have hS_sub : S ⊆ hkNeighbors ε y i0 := fun k hk ↦ by
    have hkv : k.val ≤ n - i - 2 := by have := (Finset.mem_filter.mp hk).2; omega
    rw [mem_hkNeighbors_iff, Real.dist_eq, abs_le]
    have := hy (Fin.mk_le_mk.mpr (Nat.zero_le k.val) : i0 ≤ k)
    have := hy (Fin.mk_le_mk.mpr hkv : k ≤ ib)
    constructor <;> linarith
  have h0_ge : (S.card : ℝ)⁻¹ * ∑ k ∈ S, y k ≤ hkStep ε y i0 := by
    have h := avg_le_avg_of_subset hS_sub ⟨i0, by simp [S, i0]; omega⟩ y fun a ha b hb ↦ by
      have ha' := (Finset.mem_filter.mp ha).2
      have hbn := (Finset.mem_sdiff.mp hb).2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hbn
      exact hy (Fin.mk_le_mk.mpr (by omega))
    simpa [hkStep_apply, smul_eq_mul] using h
  have hcard_S : S.card = n - i - 1 := card_fin_filter_lt (by omega)
  have hcard_A : A.card = i + 1 := card_fin_filter_lt (by omega)
  have hS_real : (S.card : ℝ) = (n : ℝ) - i - 1 := by
    have hcast : ((S.card : ℝ) + i + 1) = n := by exact_mod_cast (by omega : S.card + i + 1 = n)
    linarith
  have hsum_S : ((n : ℝ) - i - 1) * y ia - ((i : ℝ) + 1) * (y ia - y i0) ≤ ∑ k ∈ S, y k := by
    have hA : ((i : ℝ) + 1) * y i0 ≤ ∑ k ∈ A, y k := by
      have h1 : ∑ _k ∈ A, y i0 ≤ ∑ k ∈ A, y k :=
        Finset.sum_le_sum fun k _ ↦ hy (show i0 ≤ k from Fin.le_def.mpr (Nat.zero_le k.val))
      rw [Finset.sum_const, hcard_A, nsmul_eq_mul] at h1
      push_cast at h1
      linarith
    have hB : ((n : ℝ) - 2 * i - 2) * y ia ≤ ∑ k ∈ S \ A, y k := by
      have hBc : (((S \ A).card : ℝ) + 2 * i + 2) = n := by
        exact_mod_cast (by rw [Finset.card_sdiff_of_subset hAS, hcard_S, hcard_A]; omega :
          (S \ A).card + 2 * i + 2 = n)
      have h1 : ∑ _k ∈ S \ A, y ia ≤ ∑ k ∈ S \ A, y k :=
        Finset.sum_le_sum fun k hk ↦ hy (show ia ≤ k from Fin.le_def.mpr (by
          have hmem := (Finset.mem_sdiff.mp hk).2
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hmem
          exact hmem))
      rw [Finset.sum_const, nsmul_eq_mul, show ((S \ A).card : ℝ) = n - 2 * i - 2 from by
        linarith] at h1
      exact h1
    rw [← Finset.sum_sdiff hAS]
    linarith
  have hsum_Sc : ∑ k ∈ Sᶜ, y k ≤ ((i : ℝ) + 1) * (y ia + ε) := by
    have hcard_Sc : Sᶜ.card = i + 1 := by
      rw [Finset.card_compl, Fintype.card_fin, hcard_S]
      omega
    have h1 : ∑ k ∈ Sᶜ, y k ≤ ∑ _k ∈ Sᶜ, (y ia + ε) :=
      Finset.sum_le_sum fun k _ ↦ by
        have := hy (show k ≤ ⟨n - 1, by omega⟩ from Fin.le_def.mpr (Nat.le_sub_one_of_lt k.isLt))
        linarith
    rw [Finset.sum_const, hcard_Sc, nsmul_eq_mul] at h1
    push_cast at h1
    linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs_pos : (0 : ℝ) < (n : ℝ) - i - 1 := by
    have : (i : ℝ) + 1 < n := by exact_mod_cast (by omega : i + 1 < n)
    linarith
  have hnum : (n : ℝ) * ((n : ℝ) - i - 1) * (hkStep ε y ia - hkStep ε y i0) ≤
      ((n : ℝ) - i - 1) * ∑ k ∈ Sᶜ, y k - ((i : ℝ) + 1) * ∑ k ∈ S, y k := by
    have h1 : (n : ℝ) * ((n : ℝ) - i - 1) * (hkStep ε y ia - (S.card : ℝ)⁻¹ * ∑ k ∈ S, y k) =
        ((n : ℝ) - i - 1) * ∑ k ∈ Sᶜ, y k - ((i : ℝ) + 1) * ∑ k ∈ S, y k := by
      rw [hkStep_apply, hNa, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        ← Finset.sum_add_sum_compl S y, hS_real]
      field_simp [hn_pos.ne', hs_pos.ne']
      ring
    linarith [mul_le_mul_of_nonneg_left h0_ge (mul_nonneg hn_pos.le hs_pos.le)]
  have hm1 := mul_le_mul_of_nonneg_left hsum_Sc hs_pos.le
  have hm2 := mul_le_mul_of_nonneg_left hsum_S (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1)
  have hsq_L : ((i : ℝ) + 1) ^ 2 * (2 * (y ia - y i0)) ≤ ((i : ℝ) + 1) ^ 2 * ε :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have hbound : 2 * ((n : ℝ) * ((n : ℝ) - i - 1) * (hkStep ε y ia - hkStep ε y i0)) ≤
      ((i : ℝ) + 1) * (2 * n - i - 1) * ε := by
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hm1 (by norm_num : (0 : ℝ) ≤ 2))
      (add_le_add (mul_le_mul_of_nonneg_left hm2 (by norm_num : (0 : ℝ) ≤ 2)) hsq_L)
    have hid : 2 * (((n : ℝ) - i - 1) * ((i + 1) * (y ia + ε))) -
        2 * (((i : ℝ) + 1) * (((n : ℝ) - i - 1) * y ia - (i + 1) * (y ia - y i0))) -
        ((i : ℝ) + 1) ^ 2 * (2 * (y ia - y i0)) + ((i : ℝ) + 1) ^ 2 * ε =
      ((i : ℝ) + 1) * (2 * n - i - 1) * ε := by ring
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- Strict one-step contraction of the condition `(**)` bound when `0 < ε` (`pL13`). -/
theorem satisfiesStarStar_step_strict {n : ℕ} (hn : 4 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {x : Fin n → ℝ} (i : ℕ) (hi : i ≤ (n - 4) / 3)
    (hmax : max (TauCeti.orderStatistic ⟨n - 1, by omega⟩ x -
        TauCeti.orderStatistic ⟨n - i - 2, by omega⟩ x)
      (max (TauCeti.orderStatistic ⟨n - i - 2, by omega⟩ x -
          TauCeti.orderStatistic ⟨i + 1, by omega⟩ x)
        (TauCeti.orderStatistic ⟨i + 1, by omega⟩ x -
          TauCeti.orderStatistic ⟨0, by omega⟩ x)) ≤ ε / 2) :
    max (TauCeti.orderStatistic ⟨n - 1, by omega⟩ (hkStep ε x) -
        TauCeti.orderStatistic ⟨n - i - 2, by omega⟩ (hkStep ε x))
      (max (TauCeti.orderStatistic ⟨n - i - 2, by omega⟩ (hkStep ε x) -
          TauCeti.orderStatistic ⟨i + 1, by omega⟩ (hkStep ε x))
        (TauCeti.orderStatistic ⟨i + 1, by omega⟩ (hkStep ε x) -
          TauCeti.orderStatistic ⟨0, by omega⟩ (hkStep ε x))) < ε / 2 := by
  let y : Fin n → ℝ := x ∘ Tuple.sort x
  have hy : Monotone y := Tuple.monotone_sort x
  have host_x : ∀ k : Fin n, TauCeti.orderStatistic k x = y k := fun k ↦ by
    rw [← TauCeti.orderStatistic_comp_perm k x (Tuple.sort x)]
    exact orderStatistic_eq_of_monotone hy k
  simp only [host_x, max_le_iff] at hmax
  obtain ⟨hR, hM, hL⟩ := hmax
  have hy' : Monotone (hkStep ε y) := monotone_hkStep_of_monotone ε hy
  have hstep_ost : ∀ k : Fin n, TauCeti.orderStatistic k (hkStep ε x) = hkStep ε y k := fun k ↦ by
    rw [← TauCeti.orderStatistic_comp_perm k (hkStep ε x) (Tuple.sort x), ← hkStep_comp_perm]
    exact orderStatistic_eq_of_monotone hy' k
  simp only [hstep_ost]
  obtain ⟨hL_step, hNa, hNb⟩ := starStar_left_bound hn i hi hy hL hM hR
  have hmid_step : hkStep ε y ⟨n - i - 2, by omega⟩ - hkStep ε y ⟨i + 1, by omega⟩ = 0 := by
    rw [hkStep_apply, hkStep_apply, hNa, hNb]; ring
  let z : Fin n → ℝ := fun k ↦ -y k.rev
  have hz : Monotone z := fun _ _ hab ↦ neg_le_neg (hy (Fin.rev_le_rev.mpr hab))
  have hrev0 : (⟨0, by omega⟩ : Fin n).rev = ⟨n - 1, by omega⟩ := Fin.ext (by simp)
  have hreva : (⟨i + 1, by omega⟩ : Fin n).rev = ⟨n - i - 2, by omega⟩ := Fin.ext (by simp; omega)
  have hrevb : (⟨n - i - 2, by omega⟩ : Fin n).rev = ⟨i + 1, by omega⟩ := Fin.ext (by simp; omega)
  have hrevl : (⟨n - 1, by omega⟩ : Fin n).rev = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
  obtain ⟨hR_step', -, -⟩ := starStar_left_bound hn i hi (ε := ε) hz
    (by dsimp [z]; rw [hreva, hrev0]; linarith) (by dsimp [z]; rw [hrevb, hreva]; linarith)
    (by dsimp [z]; rw [hrevl, hrevb]; linarith)
  have hR_step : hkStep ε y ⟨n - 1, by omega⟩ - hkStep ε y ⟨n - i - 2, by omega⟩ ≤
      (((i + 1 : ℝ) * (2 * n - i - 1)) / (2 * n * (n - i - 1))) * ε := by
    have ha := hkStep_neg_rev ε y ⟨i + 1, by omega⟩
    have h0 := hkStep_neg_rev ε y ⟨0, by omega⟩
    change hkStep ε z ⟨i + 1, by omega⟩ = _ at ha
    change hkStep ε z ⟨0, by omega⟩ = _ at h0
    rw [hreva] at ha
    rw [hrev0] at h0
    linarith
  have hcoeff_lt : (((i + 1 : ℝ) * (2 * n - i - 1)) / (2 * n * (n - i - 1))) < 1 / 2 := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hs_pos : (0 : ℝ) < (n : ℝ) - i - 1 := by
      have : (i : ℝ) + 1 < n := by exact_mod_cast (by omega : i + 1 < n)
      linarith
    have h3i4 : 3 * (i : ℝ) + 4 ≤ n := by exact_mod_cast (by omega : 3 * i + 4 ≤ n)
    have hi_nn : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hpoly : (i + 1 : ℝ) * (2 * n - i - 1) < (n : ℝ) * (n - i - 1) := by nlinarith
    exact (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  refine max_lt (hR_step.trans_lt (by nlinarith)) (max_lt ?_ (hL_step.trans_lt (by nlinarith)))
  linarith

/-- Condition `(**)` is preserved by one synchronous HK step for `0 ≤ ε`. -/
theorem satisfiesStarStar_hkStep {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {x : Fin n → ℝ}
    (hss : SatisfiesStarStar ε x) : SatisfiesStarStar ε (hkStep ε x) := by
  rw [satisfiesStarStar_iff] at hss ⊢
  obtain ⟨hn, i, hi, hmax⟩ := hss
  refine ⟨hn, i, hi, ?_⟩
  rcases hε.eq_or_lt with rfl | hpos
  · let y : Fin n → ℝ := x ∘ Tuple.sort x
    have hy : Monotone y := Tuple.monotone_sort x
    have host_x : ∀ k : Fin n, TauCeti.orderStatistic k x = y k := fun k ↦ by
      rw [← TauCeti.orderStatistic_comp_perm k x (Tuple.sort x)]
      exact orderStatistic_eq_of_monotone hy k
    simp only [host_x, max_le_iff] at hmax
    have hconst : ∀ a : Fin n, y a = y ⟨0, by omega⟩ := fun a ↦ by
      have := hy (Fin.mk_le_mk.mpr (by omega) : (⟨0, by omega⟩ : Fin n) ≤ ⟨i + 1, by omega⟩)
      have := hy (Fin.mk_le_mk.mpr (by omega) :
        (⟨i + 1, by omega⟩ : Fin n) ≤ ⟨n - i - 2, by omega⟩)
      have := hy (Fin.mk_le_mk.mpr (by omega) :
        (⟨n - i - 2, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩)
      have := hy (Fin.mk_le_mk.mpr (Nat.zero_le a.val) : ⟨0, by omega⟩ ≤ a)
      have := hy (Fin.mk_le_mk.mpr (by omega : a.val ≤ n - 1) : a ≤ ⟨n - 1, by omega⟩)
      linarith
    have htriv : IsEpsTrivial 0 x := (isEpsTrivial_iff 0 x).mpr fun p q ↦ by
      rw [Real.dist_eq, show x p = y ((Tuple.sort x).symm p) by simp [y],
        show x q = y ((Tuple.sort x).symm q) by simp [y],
        hconst ((Tuple.sort x).symm p), hconst ((Tuple.sort x).symm q), sub_self, abs_zero]
    have h0 : ∀ p : Fin n, TauCeti.orderStatistic p (hkStep 0 x) =
        TauCeti.orderStatistic ⟨0, by omega⟩ (hkStep 0 x) := fun p ↦ by
      simp only [TauCeti.orderStatistic_def]
      exact hkStep_eq_of_isEpsTrivial htriv _ _
    simp [h0]
  · exact (satisfiesStarStar_step_strict hn hpos i hi hmax).le

/-- Condition `(**)` implies consensus for `0 ≤ ε`. -/
theorem isConsensus_of_satisfiesStarStar {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {x₀ : Fin n → ℝ}
    (hss : SatisfiesStarStar ε x₀) : IsConsensus ε x₀ := by
  have hss_traj : ∀ t : ℕ, SatisfiesStarStar ε (hkTrajectory ε x₀ t) := fun t ↦ by
    induction t with
    | zero => simpa using hss
    | succ t ih => rw [hkTrajectory_succ]; exact satisfiesStarStar_hkStep hε ih
  exact isConsensus_of_forall_connected fun t ↦ connected_of_satisfiesStarStar (hss_traj t)

private theorem satisfiesStarStar_trajectory_of_isEpsTrivial {n : ℕ} (hn : 4 ≤ n) {ε : ℝ}
    (hε : 0 ≤ ε) {x₀ : Fin n → ℝ} (htriv : IsEpsTrivial ε x₀) :
    ∀ t : ℕ, 1 ≤ t → SatisfiesStarStar ε (hkTrajectory ε x₀ t) := by
  have hconst : ∀ k : ℕ, ∀ a b : Fin n,
      hkTrajectory ε x₀ (k + 1) a = hkTrajectory ε x₀ (k + 1) b := fun k ↦ by
    induction k with
    | zero => intro a b; simpa using hkStep_eq_of_isEpsTrivial htriv a b
    | succ k ih =>
      intro a b
      have htriv_k : IsEpsTrivial ε (hkTrajectory ε x₀ (k + 1)) :=
        (isEpsTrivial_iff ε _).mpr fun p q ↦ by rw [ih p q, dist_self]; exact hε
      rw [hkTrajectory_succ]
      exact hkStep_eq_of_isEpsTrivial htriv_k a b
  intro t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [satisfiesStarStar_iff]
  refine ⟨hn, 0, Nat.zero_le _, ?_⟩
  have h0 : ∀ p : Fin n, TauCeti.orderStatistic p (hkTrajectory ε x₀ (k + 1)) =
      TauCeti.orderStatistic ⟨0, by omega⟩ (hkTrajectory ε x₀ (k + 1)) := fun p ↦ by
    simp only [TauCeti.orderStatistic_def]
    exact hconst k _ _
  simp only [h0, sub_self, max_self]
  linarith

/-- General `n ≥ 4`, `ε > 0` witness of an `ε`-trivial profile failing `(**)` at `t = 0`
while satisfying `(**)` at every `t ≥ 1`. -/
theorem exists_isEpsTrivial_not_satisfiesStarStar_of_ge_four {n : ℕ} (hn : 4 ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : Fin n → ℝ, IsEpsTrivial ε x₀ ∧ ¬ SatisfiesStarStar ε x₀ ∧
      ∀ t : ℕ, 1 ≤ t → SatisfiesStarStar ε (hkTrajectory ε x₀ t) := by
  let x₀ : Fin n → ℝ := fun k ↦ if k.val = 0 then 0 else ε
  have htriv : IsEpsTrivial ε x₀ := (isEpsTrivial_iff ε x₀).mpr fun i j ↦ by
    rw [Real.dist_eq, abs_le]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp [x₀, hi, hj, hε.le]
  have hx₀ : Monotone x₀ := fun a b hab ↦ by
    dsimp [x₀]
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;> simp [ha, hb, hε.le]
    omega
  have hnot : ¬ SatisfiesStarStar ε x₀ := by
    rw [satisfiesStarStar_iff]
    rintro ⟨_, i, hi, hmax⟩
    simp only [orderStatistic_eq_of_monotone hx₀, max_le_iff] at hmax
    have hL : x₀ ⟨i + 1, by omega⟩ - x₀ ⟨0, by omega⟩ ≤ ε / 2 := hmax.2.2
    simp [x₀] at hL
    linarith
  exact ⟨x₀, htriv, hnot, satisfiesStarStar_trajectory_of_isEpsTrivial hn hε.le htriv⟩

/-- For `n = 4`, `![0, 1, 1, 1]` is `1`-trivial, violates `(**)` at `t = 0`, and satisfies
`(**)` for all `t ≥ 1`. -/
theorem exists_isEpsTrivial_not_satisfiesStarStar_and_eventually :
    let x₀ : Fin 4 → ℝ := ![0, 1, 1, 1]
    IsEpsTrivial 1 x₀ ∧ ¬ SatisfiesStarStar 1 x₀ ∧
      ∀ t : ℕ, 1 ≤ t → SatisfiesStarStar 1 (hkTrajectory 1 x₀ t) := by
  intro x₀
  have htriv : IsEpsTrivial 1 x₀ := (isEpsTrivial_iff 1 x₀).mpr fun i j ↦ by
    rw [Real.dist_eq, abs_le]
    fin_cases i <;> fin_cases j <;> simp [x₀]
  have hx₀ : Monotone x₀ := monotone_fin_of_le_succ fun k hk ↦ by
    have : k < 3 := by omega
    interval_cases k <;> simp [x₀]
  have hnot : ¬ SatisfiesStarStar 1 x₀ := by
    rw [satisfiesStarStar_iff]
    rintro ⟨_, i, hi, hmax⟩
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [orderStatistic_eq_of_monotone hx₀, max_le_iff] at hmax
    have hL : x₀ ⟨1, by omega⟩ - x₀ ⟨0, by omega⟩ ≤ 1 / 2 := hmax.2.2
    simp [x₀] at hL
    norm_num at hL
  exact ⟨htriv, hnot, satisfiesStarStar_trajectory_of_isEpsTrivial le_rfl zero_le_one htriv⟩

end StarStarCondition

end Papers.arxiv_2103_02756
