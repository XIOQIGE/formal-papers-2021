module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James David Nixon, "A Family of Bounded and
   Analytic Hyper-Operators", arXiv:2106.03935, https://arxiv.org/abs/2106.03935. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03935.HexationCert
public import Papers.arxiv_2106_03935.HexationCoeffTable

/-!
# Taylor Coefficient Table Certificate for Base $\sqrt{2}$ Tetration (`arXiv:2106.03935v1`, §5)

This module proves 11-digit lower and upper bounds (`aLoList`, `aHiList`) for the first 29
Koenigs inverse Taylor coefficients $a_0, \dots, a_{28}$ of $\xi \mapsto (\sqrt{2})^\xi$ from the
kernel-certified power-convolution tables in `HexationCoeffTable`.

## Main results

* `tetInvSeriesCoeff_sqrt_two_mem_Icc`: rigorous bracket
  `tetInvSeriesCoeff (Real.sqrt 2) n ∈ Icc (aLo/D) (aHi/D)` for all `n ≤ 28`.

## Source correspondence

* `arXiv:2106.03935v1`, Section 5 (`main.tex` lines 647–669, `\label{ALGBND}`).
-/

public section

open Filter Function Metric Set Topology
open scoped BigOperators Real

namespace Papers.arxiv_2106_03935

/-! ### 1. Verified coefficient table `a_0, …, a_28` via `HexationCoeffTable` -/

private lemma coeffNatSum_zero (f : ℕ → ℕ) : coeffNatSum f 0 = 0 := rfl

private lemma coeffNatSum_succ (f : ℕ → ℕ) (n : ℕ) :
    coeffNatSum f (n + 1) = coeffNatSum f n + f n := rfl

private lemma coeffLamPowLo_zero : coeffLamPowLo 0 = certScale := rfl

private lemma coeffLamPowHi_zero : coeffLamPowHi 0 = certScale := rfl

private lemma coeffListRowAt_cons_zero (r : List ℕ) (rs : List (List ℕ)) :
    coeffListRowAt (r :: rs) 0 = r := rfl

private lemma coeffListRowAt_cons_succ (r : List ℕ) (rs : List (List ℕ)) (k : ℕ) :
    coeffListRowAt (r :: rs) (k + 1) = coeffListRowAt rs k := rfl

private lemma coeffCheckRowLo_zero (a prev cur : List ℕ) :
    coeffCheckRowLo a prev cur 0 = (listAt cur 0 == 0) := rfl

private lemma coeffCheckRowLo_succ (a prev cur : List ℕ) (n : ℕ) :
    coeffCheckRowLo a prev cur (n + 1) =
      ((listAt cur (n + 1) * certScale ≤
        coeffNatSum (fun i ↦ listAt a i * listAt prev (n + 1 - i)) (n + 2)) &&
      coeffCheckRowLo a prev cur n) := rfl

private lemma coeffCheckRowHi_zero (a prev cur : List ℕ) :
    coeffCheckRowHi a prev cur 0 = (listAt cur 0 == 0) := rfl

private lemma coeffCheckRowHi_succ (a prev cur : List ℕ) (n : ℕ) :
    coeffCheckRowHi a prev cur (n + 1) =
      ((coeffNatSum (fun i ↦ listAt a i * listAt prev (n + 1 - i)) (n + 2) ≤
        listAt cur (n + 1) * certScale) &&
      coeffCheckRowHi a prev cur n) := rfl

private lemma coeffCheckAdjRowsLo_cons (a prev cur : List ℕ) (rest : List (List ℕ)) :
    coeffCheckAdjRowsLo a prev (cur :: rest) =
      (coeffCheckRowLo a prev cur 28 && coeffCheckAdjRowsLo a cur rest) := rfl

private lemma coeffCheckAdjRowsHi_cons (a prev cur : List ℕ) (rest : List (List ℕ)) :
    coeffCheckAdjRowsHi a prev (cur :: rest) =
      (coeffCheckRowHi a prev cur 28 && coeffCheckAdjRowsHi a cur rest) := rfl

private lemma coeffCheckAllRowsLo_nil (a : List ℕ) :
    coeffCheckAllRowsLo a [] = false := rfl

private lemma coeffCheckAllRowsLo_cons (a r0 : List ℕ) (rs : List (List ℕ)) :
    coeffCheckAllRowsLo a (r0 :: rs) = ((r0 == a) && coeffCheckAdjRowsLo a r0 rs) := rfl

private lemma coeffCheckAllRowsHi_nil (a : List ℕ) :
    coeffCheckAllRowsHi a [] = false := rfl

private lemma coeffCheckAllRowsHi_cons (a r0 : List ℕ) (rs : List (List ℕ)) :
    coeffCheckAllRowsHi a (r0 :: rs) = ((r0 == a) && coeffCheckAdjRowsHi a r0 rs) := rfl

private lemma coeffCheckRecLoop_succ (m : ℕ) :
    coeffCheckRecLoop (m + 1) =
      (let lpLo := coeffLamPowLo (m + 1)
      let lpHi := coeffLamPowHi (m + 1)
      let sumLo := coeffNatSum (fun j ↦
        let k := j + 2
        let den := k * 2 ^ (k - 1)
        fmulLo lpLo (listAt (coeffListRowAt coeffPowRowsLoTbl (j + 1)) (m + 2)) / den) (m + 1)
      let sumHi := coeffNatSum (fun j ↦
        let k := j + 2
        let den := k * 2 ^ (k - 1)
        (fmulHi lpHi
          (listAt (coeffListRowAt coeffPowRowsHiTbl (j + 1)) (m + 2)) + den - 1) / den) (m + 1)
      (lpLo < certScale) && (lpHi < certScale) &&
        (listAt aLoList (m + 2) ≤ fdivLo sumLo (certScale - lpLo)) &&
        (fdivHi sumHi (certScale - lpHi) ≤ listAt aHiList (m + 2)) &&
        coeffCheckRecLoop m) := rfl

private lemma coeffCheckTable_eq :
    coeffCheckTable =
      ((listAt aLoList 0 == 0) && (listAt aHiList 0 == 0) &&
        (listAt aLoList 1 == certScale) && (listAt aHiList 1 == certScale) &&
        (coeffPowRowsLoTbl.length == 28) && (coeffPowRowsHiTbl.length == 28) &&
        coeffCheckAllRowsLo aLoList coeffPowRowsLoTbl &&
        coeffCheckAllRowsHi aHiList coeffPowRowsHiTbl &&
        coeffCheckRecLoop 27) := rfl

private lemma natSum_cast (f : ℕ → ℕ) (n : ℕ) :
    (coeffNatSum f n : ℝ) = ∑ i ∈ Finset.range n, (f i : ℝ) := by
  induction n with
  | zero => simp [coeffNatSum_zero]
  | succ n ih => simp [coeffNatSum_succ, Finset.sum_range_succ, ih]

private lemma lamPow_bounds :
    ∀ m : ℕ, (coeffLamPowLo m : ℝ) / certScale ≤ (Real.log 2) ^ m ∧
      (Real.log 2) ^ m ≤ (coeffLamPowHi m : ℝ) / certScale
  | 0 => by rw [coeffLamPowLo_zero, coeffLamPowHi_zero]; simp [certScale_pos.ne']
  | m + 1 => by
    have ih := lamPow_bounds m
    have hln := ln2_mem_Icc
    have hlog_nn : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
    rw [pow_succ]
    change (fmulLo (coeffLamPowLo m) ln2Lo : ℝ) / certScale ≤
        (Real.log 2) ^ m * Real.log 2 ∧
      (Real.log 2) ^ m * Real.log 2 ≤ (fmulHi (coeffLamPowHi m) ln2Hi : ℝ) / certScale
    exact ⟨(fmulLo_le _ _).trans (mul_le_mul ih.1 hln.1 (by positivity) (by positivity)),
      (mul_le_mul ih.2 hln.2 hlog_nn (by positivity)).trans (le_fmulHi _ _)⟩

private lemma checkRowLo_spec (a prev cur : List ℕ) :
    ∀ N : ℕ, coeffCheckRowLo a prev cur N = true →
      listAt cur 0 = 0 ∧ ∀ m : ℕ, 1 ≤ m → m ≤ N →
        listAt cur m * certScale ≤
          coeffNatSum (fun i ↦ listAt a i * listAt prev (m - i)) (m + 1) := by
  intro N hN
  induction N with
  | zero =>
    rw [coeffCheckRowLo_zero, beq_iff_eq] at hN
    exact ⟨hN, fun m h1 h0 ↦ by omega⟩
  | succ N ih =>
    rw [coeffCheckRowLo_succ, Bool.and_eq_true, decide_eq_true_eq] at hN
    rcases ih hN.2 with ⟨h0, hle⟩
    refine ⟨h0, fun m hm1 hmN ↦ ?_⟩
    rcases eq_or_lt_of_le hmN with rfl | hlt
    · exact hN.1
    · exact hle m hm1 (by omega)

private lemma checkRowHi_spec (a prev cur : List ℕ) :
    ∀ N : ℕ, coeffCheckRowHi a prev cur N = true →
      listAt cur 0 = 0 ∧ ∀ m : ℕ, 1 ≤ m → m ≤ N →
        coeffNatSum (fun i ↦ listAt a i * listAt prev (m - i)) (m + 1) ≤
          listAt cur m * certScale := by
  intro N hN
  induction N with
  | zero =>
    rw [coeffCheckRowHi_zero, beq_iff_eq] at hN
    exact ⟨hN, fun m h1 h0 ↦ by omega⟩
  | succ N ih =>
    rw [coeffCheckRowHi_succ, Bool.and_eq_true, decide_eq_true_eq] at hN
    rcases ih hN.2 with ⟨h0, hle⟩
    refine ⟨h0, fun m hm1 hmN ↦ ?_⟩
    rcases eq_or_lt_of_le hmN with rfl | hlt
    · exact hN.1
    · exact hle m hm1 (by omega)

private lemma checkAdjRowsLo_spec (a : List ℕ) :
    ∀ (prev : List ℕ) (rows : List (List ℕ)),
      coeffCheckAdjRowsLo a prev rows = true →
        ∀ j < rows.length,
          coeffCheckRowLo a (match j with | 0 => prev | j' + 1 => coeffListRowAt rows j')
            (coeffListRowAt rows j) 28 = true
  | _, [], _, j, hj => by simp at hj
  | prev, cur :: rest, h, j, hj => by
    rw [coeffCheckAdjRowsLo_cons, Bool.and_eq_true] at h
    rcases j with _ | j
    · exact h.1
    · have ih := checkAdjRowsLo_spec a cur rest h.2 j (by simpa using hj)
      rcases j with _ | j
      · simpa [coeffListRowAt_cons_zero, coeffListRowAt_cons_succ] using ih
      · simpa [coeffListRowAt_cons_succ] using ih

private lemma checkAdjRowsHi_spec (a : List ℕ) :
    ∀ (prev : List ℕ) (rows : List (List ℕ)),
      coeffCheckAdjRowsHi a prev rows = true →
        ∀ j < rows.length,
          coeffCheckRowHi a (match j with | 0 => prev | j' + 1 => coeffListRowAt rows j')
            (coeffListRowAt rows j) 28 = true
  | _, [], _, j, hj => by simp at hj
  | prev, cur :: rest, h, j, hj => by
    rw [coeffCheckAdjRowsHi_cons, Bool.and_eq_true] at h
    rcases j with _ | j
    · exact h.1
    · have ih := checkAdjRowsHi_spec a cur rest h.2 j (by simpa using hj)
      rcases j with _ | j
      · simpa [coeffListRowAt_cons_zero, coeffListRowAt_cons_succ] using ih
      · simpa [coeffListRowAt_cons_succ] using ih

private lemma checkAllRowsLo_spec (a : List ℕ) :
    ∀ rows : List (List ℕ), coeffCheckAllRowsLo a rows = true →
      (0 < rows.length → coeffListRowAt rows 0 = a) ∧
      ∀ k : ℕ, k + 1 < rows.length →
        coeffCheckRowLo a (coeffListRowAt rows k) (coeffListRowAt rows (k + 1)) 28 = true
  | [], h => by rw [coeffCheckAllRowsLo_nil] at h; cases h
  | r0 :: rs, h => by
    rw [coeffCheckAllRowsLo_cons, Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨fun _ ↦ h.1, fun k hk ↦ ?_⟩
    have hsp := checkAdjRowsLo_spec a r0 rs h.2 k (by simpa using hk)
    rcases k with _ | k
    · simpa [coeffListRowAt_cons_zero, coeffListRowAt_cons_succ, h.1] using hsp
    · simpa [coeffListRowAt_cons_succ] using hsp

private lemma checkAllRowsHi_spec (a : List ℕ) :
    ∀ rows : List (List ℕ), coeffCheckAllRowsHi a rows = true →
      (0 < rows.length → coeffListRowAt rows 0 = a) ∧
      ∀ k : ℕ, k + 1 < rows.length →
        coeffCheckRowHi a (coeffListRowAt rows k) (coeffListRowAt rows (k + 1)) 28 = true
  | [], h => by rw [coeffCheckAllRowsHi_nil] at h; cases h
  | r0 :: rs, h => by
    rw [coeffCheckAllRowsHi_cons, Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨fun _ ↦ h.1, fun k hk ↦ ?_⟩
    have hsp := checkAdjRowsHi_spec a r0 rs h.2 k (by simpa using hk)
    rcases k with _ | k
    · simpa [coeffListRowAt_cons_zero, coeffListRowAt_cons_succ, h.1] using hsp
    · simpa [coeffListRowAt_cons_succ] using hsp

private lemma checkRecLoop_spec :
    ∀ M : ℕ, coeffCheckRecLoop M = true →
      ∀ m : ℕ, 1 ≤ m → m ≤ M →
        let lpLo := coeffLamPowLo m
        let lpHi := coeffLamPowHi m
        let sumLo := coeffNatSum (fun j ↦
          let k := j + 2
          let den := k * 2 ^ (k - 1)
          fmulLo lpLo (listAt (coeffListRowAt coeffPowRowsLoTbl (j + 1)) (m + 1)) / den) m
        let sumHi := coeffNatSum (fun j ↦
          let k := j + 2
          let den := k * 2 ^ (k - 1)
          (fmulHi lpHi
            (listAt (coeffListRowAt coeffPowRowsHiTbl (j + 1)) (m + 1)) + den - 1) / den) m
        lpLo < certScale ∧ lpHi < certScale ∧
          listAt aLoList (m + 1) ≤ fdivLo sumLo (certScale - lpLo) ∧
          fdivHi sumHi (certScale - lpHi) ≤ listAt aHiList (m + 1)
  | 0, _, m, h1, h0 => by omega
  | M + 1, h, m, h1, hle => by
    rw [coeffCheckRecLoop_succ] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩
    · exact checkRecLoop_spec M h.2 m h1 (by omega)

private lemma coeff_pow_eq_zero_of_lt' {a : ℕ → ℝ} (ha0 : a 0 = 0) :
    ∀ {k m : ℕ}, m < k → PowerSeries.coeff m (PowerSeries.mk a ^ k) = 0
  | 0, _, hmk => by omega
  | k + 1, m, hmk => by
    rw [pow_succ', PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    rcases eq_or_ne x.1 0 with h0 | h0
    · simp [h0, ha0]
    · rw [coeff_pow_eq_zero_of_lt' ha0 (by omega : x.2 < k), mul_zero]

private lemma powRowTbl_bounds (a : ℕ → ℝ) (ha0 : a 0 = 0)
    (hLo0 : listAt aLoList 0 = 0) (hHi0 : listAt aHiList 0 = 0)
    (hLenLo : coeffPowRowsLoTbl.length = 28) (hLenHi : coeffPowRowsHiTbl.length = 28)
    (hAllLo : coeffCheckAllRowsLo aLoList coeffPowRowsLoTbl = true)
    (hAllHi : coeffCheckAllRowsHi aHiList coeffPowRowsHiTbl = true)
    {n : ℕ} (hn28 : n ≤ 28)
    (ha_nn : ∀ m < n, 0 ≤ a m)
    (ha_bd : ∀ m < n,
      (listAt aLoList m : ℝ) / certScale ≤ a m ∧ a m ≤ (listAt aHiList m : ℝ) / certScale) :
    ∀ k : ℕ, 1 ≤ k → k ≤ 28 → ∀ m ≤ n,
      (m < n ∨ (2 ≤ k ∧ m = n)) →
        (listAt (coeffListRowAt coeffPowRowsLoTbl (k - 1)) m : ℝ) / certScale ≤
          PowerSeries.coeff m (PowerSeries.mk a ^ k) ∧
        PowerSeries.coeff m (PowerSeries.mk a ^ k) ≤
          (listAt (coeffListRowAt coeffPowRowsHiTbl (k - 1)) m : ℝ) / certScale := by
  have hD : (0 : ℝ) < certScale := certScale_pos
  obtain ⟨hr0Lo, hStepLo⟩ := checkAllRowsLo_spec aLoList coeffPowRowsLoTbl hAllLo
  obtain ⟨hr0Hi, hStepHi⟩ := checkAllRowsHi_spec aHiList coeffPowRowsHiTbl hAllHi
  have hr0Lo' : coeffListRowAt coeffPowRowsLoTbl 0 = aLoList := hr0Lo (by omega)
  have hr0Hi' : coeffListRowAt coeffPowRowsHiTbl 0 = aHiList := hr0Hi (by omega)
  intro k hk hk28
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · intro m _ hm
      rcases hm with hmn | ⟨h2, _⟩
      · simpa [hr0Lo', hr0Hi'] using ha_bd m hmn
      · omega
    · have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      have hk28' : k + 1 ≤ 28 := by omega
      have hRLo := checkRowLo_spec _ _ _ 28 (hStepLo k (by omega))
      have hRHi := checkRowHi_spec _ _ _ 28 (hStepHi k (by omega))
      have hprev0Lo : listAt (coeffListRowAt coeffPowRowsLoTbl k) 0 = 0 := by
        rcases k with _ | k'
        · simpa [hr0Lo'] using hLo0
        · exact (checkRowLo_spec _ _ _ 28 (hStepLo k' (by omega))).1
      have hprev0Hi : listAt (coeffListRowAt coeffPowRowsHiTbl k) 0 = 0 := by
        rcases k with _ | k'
        · simpa [hr0Hi'] using hHi0
        · exact (checkRowHi_spec _ _ _ 28 (hStepHi k' (by omega))).1
      intro m hmn _
      rcases eq_or_lt_of_le (Nat.zero_le m) with hm0 | hm1
      · subst hm0
        simp only [Nat.add_sub_cancel]
        rw [hRLo.1, hRHi.1, coeff_pow_eq_zero_of_lt' ha0 (by omega)]
        simp
      · have hm28 : m ≤ 28 := hmn.trans hn28
        have hLoNat := hRLo.2 m hm1 hm28
        have hHiNat := hRHi.2 m hm1 hm28
        have hLoR : (listAt (coeffListRowAt coeffPowRowsLoTbl (k + 1)) m : ℝ) / certScale ≤
            ∑ i ∈ Finset.range (m + 1),
              ((listAt aLoList i : ℝ) / certScale) *
                ((listAt (coeffListRowAt coeffPowRowsLoTbl k) (m - i) : ℝ) / certScale) := by
          have h1 : (listAt (coeffListRowAt coeffPowRowsLoTbl (k + 1)) m : ℝ) * certScale ≤
              ∑ i ∈ Finset.range (m + 1),
                (listAt aLoList i : ℝ) *
                  (listAt (coeffListRowAt coeffPowRowsLoTbl k) (m - i) : ℝ) := by
            have h2 :
                ((listAt (coeffListRowAt coeffPowRowsLoTbl (k + 1)) m * certScale : ℕ) : ℝ) ≤
                ((coeffNatSum (fun i ↦ listAt aLoList i *
                  listAt (coeffListRowAt coeffPowRowsLoTbl k) (m - i)) (m + 1) : ℕ) : ℝ) := by
              exact_mod_cast hLoNat
            rw [natSum_cast] at h2
            simpa [Nat.cast_mul] using h2
          have hdiv := div_le_div_of_nonneg_right h1 (mul_pos hD hD).le
          calc (listAt (coeffListRowAt coeffPowRowsLoTbl (k + 1)) m : ℝ) / certScale
              = ((listAt (coeffListRowAt coeffPowRowsLoTbl (k + 1)) m : ℝ) * certScale) /
                  (certScale * certScale) := by field_simp [hD.ne']
            _ ≤ (∑ i ∈ Finset.range (m + 1), (listAt aLoList i : ℝ) *
                    (listAt (coeffListRowAt coeffPowRowsLoTbl k) (m - i) : ℝ)) /
                  (certScale * certScale) := hdiv
            _ = ∑ i ∈ Finset.range (m + 1),
                  ((listAt aLoList i : ℝ) *
                    (listAt (coeffListRowAt coeffPowRowsLoTbl k) (m - i) : ℝ)) /
                    (certScale * certScale) := Finset.sum_div _ _ _
            _ = ∑ i ∈ Finset.range (m + 1),
                  ((listAt aLoList i : ℝ) / certScale) *
                    ((listAt (coeffListRowAt coeffPowRowsLoTbl k) (m - i) : ℝ) / certScale) := by
                refine Finset.sum_congr rfl fun _ _ ↦ by ring
        have hHiR : ∑ i ∈ Finset.range (m + 1),
              ((listAt aHiList i : ℝ) / certScale) *
                ((listAt (coeffListRowAt coeffPowRowsHiTbl k) (m - i) : ℝ) / certScale) ≤
            (listAt (coeffListRowAt coeffPowRowsHiTbl (k + 1)) m : ℝ) / certScale := by
          have h1 : ∑ i ∈ Finset.range (m + 1),
                (listAt aHiList i : ℝ) *
                  (listAt (coeffListRowAt coeffPowRowsHiTbl k) (m - i) : ℝ) ≤
              (listAt (coeffListRowAt coeffPowRowsHiTbl (k + 1)) m : ℝ) * certScale := by
            have h2 : ((coeffNatSum (fun i ↦ listAt aHiList i *
                  listAt (coeffListRowAt coeffPowRowsHiTbl k) (m - i)) (m + 1) : ℕ) : ℝ) ≤
                ((listAt (coeffListRowAt coeffPowRowsHiTbl (k + 1)) m * certScale : ℕ) : ℝ) := by
              exact_mod_cast hHiNat
            rw [natSum_cast] at h2
            simpa [Nat.cast_mul] using h2
          have hdiv := div_le_div_of_nonneg_right h1 (mul_pos hD hD).le
          calc ∑ i ∈ Finset.range (m + 1),
                  ((listAt aHiList i : ℝ) / certScale) *
                    ((listAt (coeffListRowAt coeffPowRowsHiTbl k) (m - i) : ℝ) / certScale)
              = ∑ i ∈ Finset.range (m + 1),
                  ((listAt aHiList i : ℝ) *
                    (listAt (coeffListRowAt coeffPowRowsHiTbl k) (m - i) : ℝ)) /
                    (certScale * certScale) := by
                refine Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = (∑ i ∈ Finset.range (m + 1), (listAt aHiList i : ℝ) *
                    (listAt (coeffListRowAt coeffPowRowsHiTbl k) (m - i) : ℝ)) /
                  (certScale * certScale) := (Finset.sum_div _ _ _).symm
            _ ≤ ((listAt (coeffListRowAt coeffPowRowsHiTbl (k + 1)) m : ℝ) * certScale) /
                  (certScale * certScale) := hdiv
            _ = (listAt (coeffListRowAt coeffPowRowsHiTbl (k + 1)) m : ℝ) / certScale := by
                field_simp [hD.ne']
        have hanti : PowerSeries.coeff m (PowerSeries.mk a ^ (k + 2)) =
            ∑ i ∈ Finset.range (m + 1),
              a i * PowerSeries.coeff (m - i) (PowerSeries.mk a ^ (k + 1)) := by
          rw [pow_succ', PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun x y ↦ PowerSeries.coeff x (PowerSeries.mk a) *
                PowerSeries.coeff y (PowerSeries.mk a ^ (k + 1))) m]
          refine Finset.sum_congr rfl fun i _ ↦ by rw [PowerSeries.coeff_mk]
        have hterm : ∀ i ∈ Finset.range (m + 1),
            ((listAt aLoList i : ℝ) / certScale) *
                ((listAt (coeffListRowAt coeffPowRowsLoTbl k) (m - i) : ℝ) / certScale) ≤
              a i * PowerSeries.coeff (m - i) (PowerSeries.mk a ^ (k + 1)) ∧
            a i * PowerSeries.coeff (m - i) (PowerSeries.mk a ^ (k + 1)) ≤
              ((listAt aHiList i : ℝ) / certScale) *
                ((listAt (coeffListRowAt coeffPowRowsHiTbl k) (m - i) : ℝ) / certScale) := by
          intro i hi
          rw [Finset.mem_range] at hi
          rcases lt_or_eq_of_le hmn with hlt | rfl
          · have ha_i := ha_bd i (by omega)
            have hp_mi := ih hk1 hk28' (m - i) (by omega) (Or.inl (by omega))
            exact ⟨mul_le_mul ha_i.1 hp_mi.1 (by positivity) (ha_nn i (by omega)),
              mul_le_mul ha_i.2 hp_mi.2 (le_trans (by positivity) hp_mi.1) (by positivity)⟩
          · rcases eq_or_ne i 0 with rfl | hi0
            · simp [hLo0, hHi0, ha0]
            · rcases eq_or_ne i m with rfl | him
              · simp [hprev0Lo, hprev0Hi, coeff_pow_eq_zero_of_lt' ha0 hk1]
              · have ha_i := ha_bd i (by omega)
                have hp_mi := ih hk1 hk28' (m - i) (by omega) (Or.inl (by omega))
                exact ⟨mul_le_mul ha_i.1 hp_mi.1 (by positivity) (ha_nn i (by omega)),
                  mul_le_mul ha_i.2 hp_mi.2 (le_trans (by positivity) hp_mi.1) (by positivity)⟩
        rw [hanti]
        exact ⟨hLoR.trans (Finset.sum_le_sum fun i hi ↦ (hterm i hi).1),
          (Finset.sum_le_sum fun i hi ↦ (hterm i hi).2).trans hHiR⟩

/-- Verified 11-digit lower and upper brackets for $a_0, \dots, a_{28}$. -/
theorem tetInvSeriesCoeff_sqrt_two_mem_Icc :
    ∀ {n : ℕ}, n ≤ 28 →
      tetInvSeriesCoeff (Real.sqrt 2) n ∈
        Set.Icc ((listAt aLoList n : ℝ) / certScale) ((listAt aHiList n : ℝ) / certScale) := by
  have hchk := coeffCheckTable_eq_true
  rw [coeffCheckTable_eq] at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hLo0, hHi0⟩, hLo1⟩, hHi1⟩, hLenLo⟩, hLenHi⟩, hAllLo⟩, hAllHi⟩, hrec⟩
  have hspec := checkRecLoop_spec 27 hrec
  intro n hn28
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp [hLo0, hHi0]
    · simp [hLo1, hHi1, certScale_pos.ne']
    · have hstep := hspec (m + 1) (Nat.succ_pos m) (by omega)
      rcases hstep with ⟨hlpLo, hlpHi, hloOk, hhiOk⟩
      dsimp only at hlpLo hlpHi hloOk hhiOk
      have ha_nn : ∀ j < m + 2, 0 ≤ tetInvSeriesCoeff (Real.sqrt 2) j := fun j _ ↦
        tetInvSeriesCoeff_nonneg sqrt_two_gt_one sqrt_two_lt_etaThreshold j
      have ha_bd : ∀ j < m + 2,
          (listAt aLoList j : ℝ) / certScale ≤ tetInvSeriesCoeff (Real.sqrt 2) j ∧
          tetInvSeriesCoeff (Real.sqrt 2) j ≤ (listAt aHiList j : ℝ) / certScale :=
        fun j hj ↦ ih j hj (by omega)
      have hpow := powRowTbl_bounds (tetInvSeriesCoeff (Real.sqrt 2)) (tetInvSeriesCoeff_zero _)
        hLo0 hHi0 hLenLo hLenHi hAllLo hAllHi hn28 ha_nn ha_bd
      have hreq := tetInvSeriesCoeff_rec sqrt_two_gt_one sqrt_two_lt_etaThreshold (n := m + 2)
        (by omega)
      rw [tetFixedPt_sqrt_two, tetMultiplier_sqrt_two, show m + 2 - 1 = m + 1 by omega] at hreq
      have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hlog_lt : Real.log 2 < 1 := ln2_mem_Icc.2.trans_lt
        ((div_lt_one certScale_pos).mpr (by exact_mod_cast (by decide : ln2Hi < certScale)))
      have hlam_pow_eq : (Real.log 2)⁻¹ * (Real.log 2) ^ (m + 2) = (Real.log 2) ^ (m + 1) := by
        rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hlog_pos.ne', one_mul]
      have hrec' : (1 - Real.log 2 ^ (m + 1)) * tetInvSeriesCoeff (Real.sqrt 2) (m + 2) =
          ∑ j ∈ Finset.range (m + 1),
            ((Real.log 2) ^ (m + 1) / (((j + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (j + 1))) *
              PowerSeries.coeff (m + 2)
                (PowerSeries.mk (tetInvSeriesCoeff (Real.sqrt 2)) ^ (j + 2)) := by
        rw [hreq, Finset.mul_sum]
        refine Finset.sum_bij (fun k _ ↦ k - 2)
          (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
          (fun a ha b hb hab ↦ by rw [Finset.mem_Icc] at ha hb; omega)
          (fun j hj ↦ ⟨j + 2, Finset.mem_Icc.mpr
            ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩, by omega⟩)
          (fun k hk ↦ ?_)
        rw [Finset.mem_Icc] at hk
        rw [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega]
        calc (Real.log 2)⁻¹ * ((Real.log 2 ^ (m + 2) / ((k : ℝ) * 2 ^ (k - 1))) *
                PowerSeries.coeff (m + 2)
                  (PowerSeries.mk (tetInvSeriesCoeff (Real.sqrt 2)) ^ k))
            = (((Real.log 2)⁻¹ * Real.log 2 ^ (m + 2)) / ((k : ℝ) * 2 ^ (k - 1))) *
                PowerSeries.coeff (m + 2)
                  (PowerSeries.mk (tetInvSeriesCoeff (Real.sqrt 2)) ^ k) := by ring
          _ = (Real.log 2 ^ (m + 1) / ((k : ℝ) * 2 ^ (k - 1))) *
                PowerSeries.coeff (m + 2)
                  (PowerSeries.mk (tetInvSeriesCoeff (Real.sqrt 2)) ^ k) := by rw [hlam_pow_eq]
      have hlp := lamPow_bounds (m + 1)
      have hD : (0 : ℝ) < certScale := certScale_pos
      have hsum_bd :
          (coeffNatSum (fun j ↦ fmulLo (coeffLamPowLo (m + 1))
              (listAt (coeffListRowAt coeffPowRowsLoTbl (j + 1)) (m + 2)) /
              ((j + 2) * 2 ^ (j + 1))) (m + 1) : ℝ) / certScale ≤
            (1 - Real.log 2 ^ (m + 1)) * tetInvSeriesCoeff (Real.sqrt 2) (m + 2) ∧
          (1 - Real.log 2 ^ (m + 1)) * tetInvSeriesCoeff (Real.sqrt 2) (m + 2) ≤
            (coeffNatSum (fun j ↦ (fmulHi (coeffLamPowHi (m + 1))
              (listAt (coeffListRowAt coeffPowRowsHiTbl (j + 1)) (m + 2)) +
              (j + 2) * 2 ^ (j + 1) - 1) / ((j + 2) * 2 ^ (j + 1))) (m + 1) : ℝ) /
              certScale := by
        rw [hrec', natSum_cast, natSum_cast, Finset.sum_div, Finset.sum_div]
        refine ⟨Finset.sum_le_sum fun j hj ↦ ?_, Finset.sum_le_sum fun j hj ↦ ?_⟩
        · rw [Finset.mem_range] at hj
          have hpk := hpow (j + 2) (by omega) (by omega) (m + 2) le_rfl (Or.inr ⟨by omega, rfl⟩)
          set den : ℕ := (j + 2) * 2 ^ (j + 1)
          have hden_pos : 0 < den := mul_pos (by omega) (pow_pos (by norm_num) _)
          have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_pos
          have hdiv1 : ((fmulLo (coeffLamPowLo (m + 1))
              (listAt (coeffListRowAt coeffPowRowsLoTbl (j + 1)) (m + 2)) / den : ℕ) : ℝ) ≤
              (fmulLo (coeffLamPowLo (m + 1))
                (listAt (coeffListRowAt coeffPowRowsLoTbl (j + 1)) (m + 2)) : ℝ) / (den : ℝ) :=
            (le_div_iff₀ hdenR).mpr (by exact_mod_cast Nat.div_mul_le_self _ den)
          calc ((fmulLo (coeffLamPowLo (m + 1))
                  (listAt (coeffListRowAt coeffPowRowsLoTbl (j + 1)) (m + 2)) / den : ℕ) : ℝ) /
                  certScale
              ≤ ((fmulLo (coeffLamPowLo (m + 1))
                  (listAt (coeffListRowAt coeffPowRowsLoTbl (j + 1)) (m + 2)) : ℝ) / (den : ℝ)) /
                  certScale := div_le_div_of_nonneg_right hdiv1 hD.le
            _ = ((fmulLo (coeffLamPowLo (m + 1))
                  (listAt (coeffListRowAt coeffPowRowsLoTbl (j + 1)) (m + 2)) : ℝ) / certScale) /
                  (den : ℝ) := by ring
            _ ≤ (((coeffLamPowLo (m + 1) : ℝ) / certScale) *
                  ((listAt (coeffListRowAt coeffPowRowsLoTbl (j + 1)) (m + 2) : ℝ) / certScale)) /
                  (den : ℝ) :=
                div_le_div_of_nonneg_right (fmulLo_le _ _) hdenR.le
            _ ≤ ((Real.log 2 ^ (m + 1) *
                  PowerSeries.coeff (m + 2)
                    (PowerSeries.mk (tetInvSeriesCoeff (Real.sqrt 2)) ^ (j + 2))) /
                  (den : ℝ)) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul hlp.1 hpk.1 (by positivity) (pow_nonneg hlog_pos.le _)) hdenR.le
            _ = ((Real.log 2) ^ (m + 1) / (((j + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (j + 1))) *
                  PowerSeries.coeff (m + 2)
                    (PowerSeries.mk (tetInvSeriesCoeff (Real.sqrt 2)) ^ (j + 2)) := by
                simp only [den]; push_cast; ring
        · rw [Finset.mem_range] at hj
          have hpk := hpow (j + 2) (by omega) (by omega) (m + 2) le_rfl (Or.inr ⟨by omega, rfl⟩)
          set den : ℕ := (j + 2) * 2 ^ (j + 1)
          have hden_pos : 0 < den := mul_pos (by omega) (pow_pos (by norm_num) _)
          have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_pos
          have hc_nn : 0 ≤ PowerSeries.coeff (m + 2)
              (PowerSeries.mk (tetInvSeriesCoeff (Real.sqrt 2)) ^ (j + 2)) :=
            le_trans (by positivity) hpk.1
          have hdiv1 : (fmulHi (coeffLamPowHi (m + 1))
                (listAt (coeffListRowAt coeffPowRowsHiTbl (j + 1)) (m + 2)) : ℝ) / (den : ℝ) ≤
              (((fmulHi (coeffLamPowHi (m + 1))
                (listAt (coeffListRowAt coeffPowRowsHiTbl (j + 1)) (m + 2)) +
                den - 1) / den : ℕ) : ℝ) := by
            have hlt := Nat.lt_div_mul_add hden_pos
              (a := fmulHi (coeffLamPowHi (m + 1))
                (listAt (coeffListRowAt coeffPowRowsHiTbl (j + 1)) (m + 2)) + den - 1)
            have hnat : fmulHi (coeffLamPowHi (m + 1))
                  (listAt (coeffListRowAt coeffPowRowsHiTbl (j + 1)) (m + 2)) ≤
                ((fmulHi (coeffLamPowHi (m + 1))
                  (listAt (coeffListRowAt coeffPowRowsHiTbl (j + 1)) (m + 2)) +
                  den - 1) / den) * den := by
              omega
            exact (div_le_iff₀ hdenR).mpr (by exact_mod_cast hnat)
          calc ((Real.log 2) ^ (m + 1) / (((j + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (j + 1))) *
                  PowerSeries.coeff (m + 2)
                    (PowerSeries.mk (tetInvSeriesCoeff (Real.sqrt 2)) ^ (j + 2))
              = ((Real.log 2 ^ (m + 1) *
                  PowerSeries.coeff (m + 2)
                    (PowerSeries.mk (tetInvSeriesCoeff (Real.sqrt 2)) ^ (j + 2))) /
                  (den : ℝ)) := by simp only [den]; push_cast; ring
            _ ≤ (((coeffLamPowHi (m + 1) : ℝ) / certScale) *
                  ((listAt (coeffListRowAt coeffPowRowsHiTbl (j + 1)) (m + 2) : ℝ) / certScale)) /
                  (den : ℝ) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul hlp.2 hpk.2 hc_nn (by positivity)) hdenR.le
            _ ≤ ((fmulHi (coeffLamPowHi (m + 1))
                  (listAt (coeffListRowAt coeffPowRowsHiTbl (j + 1)) (m + 2)) : ℝ) / certScale) /
                  (den : ℝ) :=
                div_le_div_of_nonneg_right (le_fmulHi _ _) hdenR.le
            _ = ((fmulHi (coeffLamPowHi (m + 1))
                  (listAt (coeffListRowAt coeffPowRowsHiTbl (j + 1)) (m + 2)) : ℝ) / (den : ℝ)) /
                  certScale := by ring
            _ ≤ (((fmulHi (coeffLamPowHi (m + 1))
                  (listAt (coeffListRowAt coeffPowRowsHiTbl (j + 1)) (m + 2)) +
                  den - 1) / den : ℕ) : ℝ) /
                  certScale := div_le_div_of_nonneg_right hdiv1 hD.le
      have hden_ex_pos : 0 < 1 - Real.log 2 ^ (m + 1) := by
        have hp : Real.log 2 ^ (m + 1) < 1 :=
          pow_lt_one₀ hlog_pos.le hlog_lt (Nat.succ_ne_zero m)
        linarith
      have hdenLo_pos : 0 < ((certScale - coeffLamPowLo (m + 1) : ℕ) : ℝ) / certScale :=
        div_pos (by exact_mod_cast Nat.sub_pos_of_lt hlpLo) hD
      have hdenHi_pos : 0 < ((certScale - coeffLamPowHi (m + 1) : ℕ) : ℝ) / certScale :=
        div_pos (by exact_mod_cast Nat.sub_pos_of_lt hlpHi) hD
      have hdenLo_ge : 1 - Real.log 2 ^ (m + 1) ≤
          ((certScale - coeffLamPowLo (m + 1) : ℕ) : ℝ) / certScale := by
        rw [Nat.cast_sub hlpLo.le, sub_div, div_self hD.ne']; linarith [hlp.1]
      have hdenHi_le : ((certScale - coeffLamPowHi (m + 1) : ℕ) : ℝ) / certScale ≤
          1 - Real.log 2 ^ (m + 1) := by
        rw [Nat.cast_sub hlpHi.le, sub_div, div_self hD.ne']; linarith [hlp.2]
      refine ⟨?_, ?_⟩
      · have hloR : (listAt aLoList (m + 2) : ℝ) / certScale ≤
            (fdivLo _ (certScale - coeffLamPowLo (m + 1)) : ℝ) / certScale :=
          div_le_div_of_nonneg_right (by exact_mod_cast hloOk) hD.le
        have hfd := fdivLo_le (a := coeffNatSum (fun j ↦ fmulLo (coeffLamPowLo (m + 1))
            (listAt (coeffListRowAt coeffPowRowsLoTbl (j + 1)) (m + 2)) /
            ((j + 2) * 2 ^ (j + 1))) (m + 1)) (Nat.sub_pos_of_lt hlpLo)
        have hdiv_le := div_le_div₀
          (mul_nonneg hden_ex_pos.le
            (tetInvSeriesCoeff_nonneg sqrt_two_gt_one sqrt_two_lt_etaThreshold (m + 2)))
          hsum_bd.1 hden_ex_pos hdenLo_ge
        rw [mul_div_cancel_left₀ _ hden_ex_pos.ne'] at hdiv_le
        exact (hloR.trans hfd).trans hdiv_le
      · have hhiR : (fdivHi _ (certScale - coeffLamPowHi (m + 1)) : ℝ) / certScale ≤
            (listAt aHiList (m + 2) : ℝ) / certScale :=
          div_le_div_of_nonneg_right (by exact_mod_cast hhiOk) hD.le
        have hfd := le_fdivHi (a := coeffNatSum (fun j ↦ (fmulHi (coeffLamPowHi (m + 1))
            (listAt (coeffListRowAt coeffPowRowsHiTbl (j + 1)) (m + 2)) +
            (j + 2) * 2 ^ (j + 1) - 1) / ((j + 2) * 2 ^ (j + 1))) (m + 1))
          (Nat.sub_pos_of_lt hlpHi)
        have hle_div := div_le_div₀ (by positivity) hsum_bd.2 hdenHi_pos hdenHi_le
        rw [mul_div_cancel_left₀ _ hden_ex_pos.ne'] at hle_div
        exact (hle_div.trans hfd).trans hhiR

end Papers.arxiv_2106_03935
