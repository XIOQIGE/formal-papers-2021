module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Varsha S. Kulkarni, "A Theoretical Analysis
   of the Stationarity of an Unrestricted Autoregression Process", arXiv:2108.09083,
   https://arxiv.org/abs/2108.09083. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_09083.Defs

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Schur–Cohn Matrix Decomposition, Lag Truncation, and Frobenius Perturbation Radius

This module formalizes the additive perturbation decomposition of the Schur–Cohn matrix, the
geometric lag truncation property, and the Frobenius norm evaluation and bound (Lemma 1) from
Varsha S. Kulkarni, *A Theoretical Analysis of the Stationarity of an Unrestricted Autoregression
Process* (`arXiv:2108.09083`, Section 3):

- **Additive perturbation decomposition** (`schurCohnMat_eq_add`, Eq. 6):
  `A_k = β • (v_k + R_k(δ)) + (1 - β) • I_{2k}` for `2 ≤ k`.
- **Lag truncation remark** (`remark_lag_truncation`, Section 3 Remark): for `0 < β` and
  `0 < δ < 1`, the lag coefficients `arCoeff β δ n` tend to `0` as `n → ∞`.
- **Frobenius radius evaluation and bound** (`frobeniusRadius_sq_eq_sum`, `frobeniusRadius_two`,
  `frobeniusRadius_geom_closed_form`, `frobeniusRadius_sq_le_bound`, `frobeniusRadius_le_bound`,
  Lemma 1 & Eq. 7): exact diagonal-sum identity
  `K_k(δ)^2 = 2 k ∑_{s=1}^{k-2} (δ^s - 1)^2`, vanishing at `k = 2`, geometric-series closed
  form for `δ ≠ ±1`, and uniform upper bound `K_k(δ) ≤ √(2 k (k - 2))` for `0 < δ < 1`.

## Main declarations

- `Papers.arxiv_2108_09083.schurCohnMat_eq_add`
- `Papers.arxiv_2108_09083.remark_lag_truncation`
- `Papers.arxiv_2108_09083.frobeniusRadius_sq_eq_sum`
- `Papers.arxiv_2108_09083.frobeniusRadius_two`
- `Papers.arxiv_2108_09083.frobeniusRadius_geom_closed_form`
- `Papers.arxiv_2108_09083.frobeniusRadius_sq_le_bound`
- `Papers.arxiv_2108_09083.frobeniusRadius_le_bound`

## Source correspondence

- `paper.tex`, Section 3: Eq. (6) (lines 210–217), Remark
  (lines 229–232), and Lemma 1 / Eq. (7) (lines 238–274).
  See `README.md#formalization-notes` for the multiplicity repair in `K_k(δ)^2`.
-/

namespace Papers.arxiv_2108_09083

open Matrix Finset

public section

private theorem schurBlockC_eq (k : ℕ) (β δ : ℝ) :
    schurBlockC k β δ =
      β • (lowerTriOnes k + perturbationBlock1 k δ) +
        (1 - β) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  ext i j
  simp only [schurBlockC_apply, Matrix.add_apply, Matrix.smul_apply, lowerTriOnes_apply,
    perturbationBlock1_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hji : (j : ℕ) ≤ (i : ℕ)
  · by_cases hij_eq : i = j
    · subst hij_eq
      simp
    · have hij_ne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij_eq
      by_cases h3 : (j : ℕ) + 3 ≤ (i : ℕ)
      · have h3' : 3 ≤ (i : ℕ) - (j : ℕ) := by omega
        simp only [hji, ↓reduceIte, charPolyCoeff_of_three_le β δ h3', h3, hij_eq]
        ring
      · have h12 : (i : ℕ) - (j : ℕ) = 1 ∨ (i : ℕ) - (j : ℕ) = 2 := by omega
        rcases h12 with h1 | h2
        · simp [hji, h1, h3, hij_eq]
        · simp [hji, h2, h3, hij_eq]
  · have h3 : ¬ (j : ℕ) + 3 ≤ (i : ℕ) := by omega
    have hij_eq : i ≠ j := by
      intro h
      subst h
      exact hji le_rfl
    simp [hji, h3, hij_eq]

private theorem schurBlockD_eq (k : ℕ) (β δ : ℝ) :
    schurBlockD k β δ = β • (lowerTriOnes k + perturbationBlock2 k δ) := by
  ext i j
  simp only [schurBlockD_apply, Matrix.add_apply, Matrix.smul_apply, lowerTriOnes_apply,
    perturbationBlock2_apply, smul_eq_mul]
  by_cases hji : (j : ℕ) ≤ (i : ℕ)
  · by_cases h3 : (i : ℕ) - (j : ℕ) + 3 ≤ k
    · have h3' : 3 ≤ k - ((i : ℕ) - (j : ℕ)) := by omega
      have hexp : k - ((i : ℕ) - (j : ℕ)) - 2 = k - 2 - ((i : ℕ) - (j : ℕ)) := by omega
      simp only [hji, ↓reduceIte, charPolyCoeff_of_three_le β δ h3', h3, and_self, hexp]
      ring
    · have hik : (i : ℕ) < k := i.isLt
      have h12 : k - ((i : ℕ) - (j : ℕ)) = 1 ∨ k - ((i : ℕ) - (j : ℕ)) = 2 := by omega
      rcases h12 with h1 | h2
      · simp [hji, h1, h3]
      · simp [hji, h2, h3]
  · simp [hji]

/-- **Equation (6)** (`paper.tex:210-217`): for `2 ≤ k`, the `2k × 2k` Schur–Cohn matrix
decomposes as `A_k = β • (v_k + R_k(δ)) + (1 - β) • I_{2k}`. -/
theorem schurCohnMat_eq_add {k : ℕ} (_hk : 2 ≤ k) (β δ : ℝ) :
    schurCohnMat k β δ =
      β • (unperturbedBlockMat k + perturbationMat k δ) +
        (1 - β) • (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) := by
  ext a b
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      have hC := congr_fun (congr_fun (schurBlockC_eq k β δ) i) j
      simpa [Matrix.one_apply, mul_add, mul_ite] using hC
    | inr j =>
      have hD := congr_fun (congr_fun (schurBlockD_eq k β δ) j) i
      simpa [Matrix.one_apply, mul_add, mul_ite] using hD
  | inr i =>
    cases b with
    | inl j =>
      have hD := congr_fun (congr_fun (schurBlockD_eq k β δ) i) j
      simpa [Matrix.one_apply, mul_add, mul_ite] using hD
    | inr j =>
      have hC := congr_fun (congr_fun (schurBlockC_eq k β δ) j) i
      simpa [Matrix.one_apply, mul_add, mul_ite, eq_comm] using hC

/-- **Lag truncation remark** (`paper.tex:229-232`): when `0 < β` and `0 < δ < 1`, the lag
coefficients `arCoeff β δ n` become arbitrarily small for sufficiently large lags `n`. -/
theorem remark_lag_truncation {β δ ε : ℝ}
    (hβ : 0 < β) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, |arCoeff β δ n| < ε := by
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hε hβ) hδ1
  refine ⟨M + 3, fun n hn ↦ ?_⟩
  have hn3 : 3 ≤ n := by omega
  have hMn : M ≤ n - 2 := by omega
  rw [arCoeff_of_three_le β δ hn3, abs_mul, abs_neg, abs_of_pos hβ,
    abs_of_pos (pow_pos hδ0 (n - 2))]
  calc
    β * δ ^ (n - 2) ≤ β * δ ^ M :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hδ0.le hδ1.le hMn) hβ.le
    _ < β * (ε / β) := mul_lt_mul_of_pos_left hM hβ
    _ = ε := mul_div_cancel₀ ε hβ.ne'

private theorem sum_fin_offset_eq {k c : ℕ} (hc : c ≤ k) :
    (∑ i : Fin k, ∑ j : Fin k, if (i : ℕ) = (j : ℕ) + c then (1 : ℝ) else 0) =
      ((k - c : ℕ) : ℝ) := by
  rw [Finset.sum_comm]
  have hinner (j : Fin k) :
      (∑ i : Fin k, if (i : ℕ) = (j : ℕ) + c then (1 : ℝ) else 0) =
        if (j : ℕ) + c < k then (1 : ℝ) else 0 := by
    by_cases hlt : (j : ℕ) + c < k
    · simp only [hlt, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨(j : ℕ) + c, hlt⟩]
      · simp
      · intro i _ hne
        have hval : (i : ℕ) ≠ (j : ℕ) + c := fun h ↦ hne (Fin.ext h)
        simp [hval]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · simp only [hlt, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro i _
      have hval : (i : ℕ) ≠ (j : ℕ) + c := by
        have hi := i.isLt
        omega
      simp [hval]
  simp_rw [hinner]
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ if m + c < k then (1 : ℝ) else 0)]
  have hfilter :
      (∑ m ∈ Finset.range k, if m + c < k then (1 : ℝ) else 0) =
        (((Finset.range k).filter (fun m ↦ m + c < k)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> simp
  rw [hfilter]
  congr 1
  have hset : (Finset.range k).filter (fun m ↦ m + c < k) = Finset.range (k - c) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hset, Finset.card_range]

private theorem sum_perturbationBlock1_sq {k : ℕ} (hk : 2 ≤ k) (δ : ℝ) :
    (∑ i : Fin k, ∑ j : Fin k, (perturbationBlock1 k δ i j) ^ 2) =
      ∑ s ∈ Finset.Icc 1 (k - 2), ((k - (s + 2) : ℕ) : ℝ) * (δ ^ s - 1) ^ 2 := by
  have hterm (i j : Fin k) :
      (perturbationBlock1 k δ i j) ^ 2 =
        ∑ s ∈ Finset.Icc 1 (k - 2),
          if (i : ℕ) = (j : ℕ) + (s + 2) then (δ ^ s - 1) ^ 2 else 0 := by
    rw [perturbationBlock1_apply]
    by_cases h3 : (j : ℕ) + 3 ≤ (i : ℕ)
    · simp only [h3, ↓reduceIte]
      have hi := i.isLt
      have hs_mem : (i : ℕ) - (j : ℕ) - 2 ∈ Finset.Icc 1 (k - 2) := by
        rw [Finset.mem_Icc]
        omega
      rw [Finset.sum_eq_single ((i : ℕ) - (j : ℕ) - 2)]
      · have heq : (i : ℕ) = (j : ℕ) + ((i : ℕ) - (j : ℕ) - 2 + 2) := by omega
        exact (ite_eq_left_iff.mpr fun h ↦ absurd heq h).symm
      · intro s _ hne
        have hval : (i : ℕ) ≠ (j : ℕ) + (s + 2) := by omega
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hval
      · intro hmem
        exact absurd hs_mem hmem
    · simp only [h3, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      symm
      apply Finset.sum_eq_zero
      intro s hs
      rw [Finset.mem_Icc] at hs
      have hval : (i : ℕ) ≠ (j : ℕ) + (s + 2) := by omega
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hval
  simp_rw [hterm]
  have hreord :
      (∑ i : Fin k, ∑ j : Fin k, ∑ s ∈ Finset.Icc 1 (k - 2),
          if (i : ℕ) = (j : ℕ) + (s + 2) then (δ ^ s - 1) ^ 2 else 0) =
        ∑ s ∈ Finset.Icc 1 (k - 2), ∑ i : Fin k, ∑ j : Fin k,
          if (i : ℕ) = (j : ℕ) + (s + 2) then (δ ^ s - 1) ^ 2 else 0 := by
    calc
      (∑ i : Fin k, ∑ j : Fin k, ∑ s ∈ Finset.Icc 1 (k - 2),
          if (i : ℕ) = (j : ℕ) + (s + 2) then (δ ^ s - 1) ^ 2 else 0) =
          ∑ i : Fin k, ∑ s ∈ Finset.Icc 1 (k - 2), ∑ j : Fin k,
            if (i : ℕ) = (j : ℕ) + (s + 2) then (δ ^ s - 1) ^ 2 else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ s ∈ Finset.Icc 1 (k - 2), ∑ i : Fin k, ∑ j : Fin k,
            if (i : ℕ) = (j : ℕ) + (s + 2) then (δ ^ s - 1) ^ 2 else 0 :=
        Finset.sum_comm
  rw [hreord]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_le : s + 2 ≤ k := by
    rw [Finset.mem_Icc] at hs
    omega
  have hfactor :
      (∑ i : Fin k, ∑ j : Fin k,
          if (i : ℕ) = (j : ℕ) + (s + 2) then (δ ^ s - 1) ^ 2 else 0) =
        (∑ i : Fin k, ∑ j : Fin k,
          if (i : ℕ) = (j : ℕ) + (s + 2) then (1 : ℝ) else 0) * (δ ^ s - 1) ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hfactor, sum_fin_offset_eq hs_le]

private theorem sum_perturbationBlock2_sq {k : ℕ} (hk : 2 ≤ k) (δ : ℝ) :
    (∑ i : Fin k, ∑ j : Fin k, (perturbationBlock2 k δ i j) ^ 2) =
      ∑ s ∈ Finset.Icc 1 (k - 2), ((s + 2 : ℕ) : ℝ) * (δ ^ s - 1) ^ 2 := by
  have hterm (i j : Fin k) :
      (perturbationBlock2 k δ i j) ^ 2 =
        ∑ s ∈ Finset.Icc 1 (k - 2),
          if (i : ℕ) + (s + 2) = (j : ℕ) + k then (δ ^ s - 1) ^ 2 else 0 := by
    rw [perturbationBlock2_apply]
    by_cases hcond : (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) - (j : ℕ) + 3 ≤ k
    · simp only [hcond, and_self, ↓reduceIte]
      have hs_mem : k - 2 - ((i : ℕ) - (j : ℕ)) ∈ Finset.Icc 1 (k - 2) := by
        rw [Finset.mem_Icc]
        omega
      rw [Finset.sum_eq_single (k - 2 - ((i : ℕ) - (j : ℕ)))]
      · have heq : (i : ℕ) + (k - 2 - ((i : ℕ) - (j : ℕ)) + 2) = (j : ℕ) + k := by omega
        exact (ite_eq_left_iff.mpr fun h ↦ absurd heq h).symm
      · intro s hs hne
        rw [Finset.mem_Icc] at hs
        have hval : (i : ℕ) + (s + 2) ≠ (j : ℕ) + k := by omega
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hval
      · intro hmem
        exact absurd hs_mem hmem
    · simp only [hcond, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      symm
      apply Finset.sum_eq_zero
      intro s hs
      rw [Finset.mem_Icc] at hs
      have hval : (i : ℕ) + (s + 2) ≠ (j : ℕ) + k := by omega
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hval
  simp_rw [hterm]
  have hreord :
      (∑ i : Fin k, ∑ j : Fin k, ∑ s ∈ Finset.Icc 1 (k - 2),
          if (i : ℕ) + (s + 2) = (j : ℕ) + k then (δ ^ s - 1) ^ 2 else 0) =
        ∑ s ∈ Finset.Icc 1 (k - 2), ∑ i : Fin k, ∑ j : Fin k,
          if (i : ℕ) + (s + 2) = (j : ℕ) + k then (δ ^ s - 1) ^ 2 else 0 := by
    calc
      (∑ i : Fin k, ∑ j : Fin k, ∑ s ∈ Finset.Icc 1 (k - 2),
          if (i : ℕ) + (s + 2) = (j : ℕ) + k then (δ ^ s - 1) ^ 2 else 0) =
          ∑ i : Fin k, ∑ s ∈ Finset.Icc 1 (k - 2), ∑ j : Fin k,
            if (i : ℕ) + (s + 2) = (j : ℕ) + k then (δ ^ s - 1) ^ 2 else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ s ∈ Finset.Icc 1 (k - 2), ∑ i : Fin k, ∑ j : Fin k,
            if (i : ℕ) + (s + 2) = (j : ℕ) + k then (δ ^ s - 1) ^ 2 else 0 :=
        Finset.sum_comm
  rw [hreord]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_le : s + 2 ≤ k := by
    rw [Finset.mem_Icc] at hs
    omega
  have hc_le : k - (s + 2) ≤ k := Nat.sub_le k (s + 2)
  have hrew :
      (∑ i : Fin k, ∑ j : Fin k,
          if (i : ℕ) + (s + 2) = (j : ℕ) + k then (δ ^ s - 1) ^ 2 else 0) =
        (∑ i : Fin k, ∑ j : Fin k,
          if (i : ℕ) = (j : ℕ) + (k - (s + 2)) then (1 : ℝ) else 0) * (δ ^ s - 1) ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : (i : ℕ) + (s + 2) = (j : ℕ) + k ↔ (i : ℕ) = (j : ℕ) + (k - (s + 2)) := by
      constructor <;> omega
    simp only [hiff]
    split_ifs <;> ring
  rw [hrew, sum_fin_offset_eq hc_le]
  have hsub : k - (k - (s + 2)) = s + 2 := by omega
  rw [hsub]

/-- **Frobenius radius sum identity** (`paper.tex:243-247`): for `2 ≤ k`, the squared Frobenius
norm of `R_k(δ)` equals `2 k ∑_{s=1}^{k-2} (δ^s - 1)^2`. -/
theorem frobeniusRadius_sq_eq_sum {k : ℕ} (hk : 2 ≤ k) (δ : ℝ) :
    (frobeniusRadius k δ) ^ 2 =
      2 * (k : ℝ) * ∑ s ∈ Finset.Icc 1 (k - 2), (δ ^ s - 1) ^ 2 := by
  rw [frobeniusRadius_def, Real.sq_sqrt]
  · simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, perturbationMat_inl_inl,
      perturbationMat_inl_inr, perturbationMat_inr_inl, perturbationMat_inr_inr]
    have hswap1 :
        (∑ i : Fin k, ∑ j : Fin k, (perturbationBlock1 k δ j i) ^ 2) =
          ∑ i : Fin k, ∑ j : Fin k, (perturbationBlock1 k δ i j) ^ 2 :=
      Finset.sum_comm
    have hswap2 :
        (∑ i : Fin k, ∑ j : Fin k, (perturbationBlock2 k δ j i) ^ 2) =
          ∑ i : Fin k, ∑ j : Fin k, (perturbationBlock2 k δ i j) ^ 2 :=
      Finset.sum_comm
    rw [hswap1, hswap2, sum_perturbationBlock1_sq hk δ, sum_perturbationBlock2_sq hk δ]
    have hcomb :
        (∑ s ∈ Finset.Icc 1 (k - 2), ((k - (s + 2) : ℕ) : ℝ) * (δ ^ s - 1) ^ 2) +
            (∑ s ∈ Finset.Icc 1 (k - 2), ((s + 2 : ℕ) : ℝ) * (δ ^ s - 1) ^ 2) =
          (k : ℝ) * ∑ s ∈ Finset.Icc 1 (k - 2), (δ ^ s - 1) ^ 2 := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_Icc] at hs
      have hs_le : s + 2 ≤ k := by omega
      have hcast : ((k - (s + 2) : ℕ) : ℝ) + ((s + 2 : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hs_le
      calc
        ((k - (s + 2) : ℕ) : ℝ) * (δ ^ s - 1) ^ 2 + ((s + 2 : ℕ) : ℝ) * (δ ^ s - 1) ^ 2 =
            (((k - (s + 2) : ℕ) : ℝ) + ((s + 2 : ℕ) : ℝ)) * (δ ^ s - 1) ^ 2 := by ring
        _ = (k : ℝ) * (δ ^ s - 1) ^ 2 := by rw [hcast]
    linarith
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Base case `k = 2`** (`paper.tex:247`): for an AR(2) process, `R_2(δ) = 0`, so
`frobeniusRadius 2 δ = 0`. -/
theorem frobeniusRadius_two (δ : ℝ) : frobeniusRadius 2 δ = 0 := by
  have hsq := frobeniusRadius_sq_eq_sum (le_refl 2) δ
  simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty,
    mul_zero] at hsq
  exact sq_eq_zero_iff.mp hsq

private theorem sum_Icc_one_pow (r : ℝ) (hr : r ≠ 1) (m : ℕ) :
    (∑ s ∈ Finset.Icc 1 m, r ^ s) = r * (1 - r ^ m) / (1 - r) := by
  have hIcc : Finset.Icc 1 m = (Finset.range m).image (· + 1) := by
    ext s
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hs1, hsm⟩
      exact ⟨s - 1, by omega, by omega⟩
    · rintro ⟨j, hjm, rfl⟩
      omega
  rw [hIcc, Finset.sum_image (fun a _ b _ h ↦ Nat.succ.inj h)]
  have hpow : (∑ j ∈ Finset.range m, r ^ (j + 1)) = r * ∑ j ∈ Finset.range m, r ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hpow, geom_sum_eq hr m]
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  field_simp
  ring

/-- **Equation (7)** (`paper.tex:258-264`): geometric-series closed form for the squared
Frobenius radius `(frobeniusRadius k δ)^2` when `2 ≤ k` and `δ ≠ ±1`. -/
theorem frobeniusRadius_geom_closed_form {k : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hδ1 : δ ≠ 1) (hδm1 : δ ≠ -1) :
    (frobeniusRadius k δ) ^ 2 =
      2 * (k : ℝ) *
        (δ ^ 2 * (1 - δ ^ (2 * (k - 2))) / (1 - δ ^ 2) -
          2 * (δ * (1 - δ ^ (k - 2)) / (1 - δ)) + ((k : ℝ) - 2)) := by
  rw [frobeniusRadius_sq_eq_sum hk δ]
  congr 1
  have hsq_ne : δ ^ 2 ≠ 1 := by
    intro h
    rcases sq_eq_one_iff.mp h with h1 | hm1
    · exact hδ1 h1
    · exact hδm1 hm1
  have hexpand :
      (∑ s ∈ Finset.Icc 1 (k - 2), (δ ^ s - 1) ^ 2) =
        (∑ s ∈ Finset.Icc 1 (k - 2), (δ ^ 2) ^ s) -
          2 * (∑ s ∈ Finset.Icc 1 (k - 2), δ ^ s) +
          (∑ _s ∈ Finset.Icc 1 (k - 2), (1 : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← pow_mul, mul_comm 2 s, pow_mul]
    ring
  rw [hexpand, sum_Icc_one_pow (δ ^ 2) hsq_ne (k - 2), sum_Icc_one_pow δ hδ1 (k - 2)]
  rw [← pow_mul, Finset.sum_const, Nat.card_Icc]
  have hcard : k - 2 + 1 - 1 = k - 2 := by omega
  rw [hcard, nsmul_eq_mul, mul_one, Nat.cast_sub hk]
  norm_num

/-- **Lemma 1 (squared form)** (`paper.tex:238-274`): for `2 ≤ k` and `0 < δ < 1`, the squared
Frobenius radius satisfies `(frobeniusRadius k δ)^2 ≤ 2 k (k - 2)`. -/
theorem frobeniusRadius_sq_le_bound {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (frobeniusRadius k δ) ^ 2 ≤ 2 * (k : ℝ) * ((k : ℝ) - 2) := by
  rw [frobeniusRadius_sq_eq_sum hk δ]
  have hsum : (∑ s ∈ Finset.Icc 1 (k - 2), (δ ^ s - 1) ^ 2) ≤ (k : ℝ) - 2 := by
    calc
      (∑ s ∈ Finset.Icc 1 (k - 2), (δ ^ s - 1) ^ 2) ≤
          ∑ _s ∈ Finset.Icc 1 (k - 2), (1 : ℝ) := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        have hp0 : 0 ≤ δ ^ s := pow_nonneg hδ0.le s
        have hp1 : δ ^ s ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
        nlinarith
      _ = ((k - 2 : ℕ) : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc]
        have hcard : k - 2 + 1 - 1 = k - 2 := by omega
        rw [hcard, nsmul_eq_mul, mul_one]
      _ = (k : ℝ) - 2 := by
        rw [Nat.cast_sub hk]
        norm_num
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-- **Lemma 1** (`paper.tex:238-274`): for `2 ≤ k` and `0 < δ < 1`, the Frobenius perturbation
radius `K_k(δ)` is uniformly bounded by `√(2 k (k - 2))`. -/
theorem frobeniusRadius_le_bound {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    frobeniusRadius k δ ≤ Real.sqrt (2 * (k : ℝ) * ((k : ℝ) - 2)) := by
  calc
    frobeniusRadius k δ = Real.sqrt ((frobeniusRadius k δ) ^ 2) :=
      (Real.sqrt_sq (frobeniusRadius_nonneg k δ)).symm
    _ ≤ Real.sqrt (2 * (k : ℝ) * ((k : ℝ) - 2)) :=
      Real.sqrt_le_sqrt (frobeniusRadius_sq_le_bound hk hδ0 hδ1)

end

end Papers.arxiv_2108_09083
