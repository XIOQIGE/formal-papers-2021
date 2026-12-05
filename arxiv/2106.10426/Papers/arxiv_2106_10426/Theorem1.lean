module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yandong Shi, Hayoung Choi, Yuanming Shi,
   Yong Zhou, "Algorithm Unrolling for Massive Access via Deep Neural Network with Theoretical
   Guarantee", arXiv:2106.10426 (v1), https://arxiv.org/abs/2106.10426. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10426.Networks

import Mathlib.Data.Matrix.Basis

/-!
# Necessary Conditions for LISTA-GS Noiseless Recovery (Theorem 1)

Formalizes Theorem 1 (`thm:main1`) and Appendix A (`pr:th1`) of Shi, Choi, Shi, and Zhou
(`arXiv:2106.10426v1`): if a LISTA-GS network with bounded weights recovers every
group-row-sparse signal without noise, then `theta k → 0` and `W2 k - (1 - W1 k * S) → 0`.
All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_10426.norm_rowVec_msto_sub_eq_abs_of_ne_zero`: exact row perturbation
  `‖(msto θ Q).rowVec i - Q.rowVec i‖ = |θ|` whenever `msto θ Q i ≠ 0` (arbitrary `θ : ℝ`).
- `Papers.arxiv_2106_10426.norm_msto_sub_le`: uniform bound `‖msto θ X - X‖ ≤ √(card m) * |θ|`.
- `Papers.arxiv_2106_10426.thm_main1_pointwise`: strengthened pointwise Theorem 1 on
  `boundedSignalNoiseClass β (β / 10) s 0` without requiring `‖W1 k‖ ≤ CW1` or `2 ≤ s`.
- `Papers.arxiv_2106_10426.thm_main1`: faithful Theorem 1 (`thm:main1`), combining Appendix A's
  `3 |θ^k|^2` bound (using `‖W1 k‖ ≤ CW1`) with the weight coupling conclusion.
- `Papers.arxiv_2106_10426.thm_main1_nonvacuous`: nontrivial `Fin 2` witness for `thm_main1`.

## Source correspondence & errata

Corresponds to `LISTA.tex` (`arXiv:2106.10426v1`):
Theorem 1 (`\label{thm:main1}`, L530–538) and Appendix A (`\label{pr:th1}`, L1158–1370).
Appendix A (L1316) assumes `θ^k ≥ 0` and L1368 assumes `s ≥ 2`; we show signed `θ : ℝ` and
`s ≥ 1` suffice without `‖W₁^k‖_F ≤ C_{W₁}` (`thm_main1_pointwise`). Nonemptiness
(`[Nonempty q]`, `[Nonempty r]`) reflects positive dimensions `2N, M ≥ 1` and is necessary.
-/

public section

namespace Papers.arxiv_2106_10426

open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

section TestSignalsAndFrobeniusHelpers

private lemma two_smul_single {q m : Type*} [DecidableEq q] [DecidableEq m]
    (r : q) (c : m) (β : ℝ) :
    (2 : ℝ) • Matrix.single r c (β / 2) = Matrix.single r c β := by
  rw [Matrix.smul_single, smul_eq_mul]
  ring_nf

private lemma mul_single_apply_col {m q r : Type*} [Fintype q] [DecidableEq q] [DecidableEq r]
    (A : Matrix m q ℝ) (c : q) (j₀ : r) (β : ℝ) (i : m) :
    (A * Matrix.single c j₀ β) i j₀ = A i c * β := by
  rw [Matrix.mul_apply, Finset.sum_eq_single c]
  · simp [Matrix.single_apply_same]
  · intro k _ hkc
    simp [Matrix.single_apply_of_row_ne hkc.symm]
  · exact fun hc ↦ absurd (Finset.mem_univ c) hc

private lemma rowL2Norm_single_self {q m : Type*} [Fintype m] [DecidableEq q] [DecidableEq m]
    (r : q) (c : m) (val : ℝ) :
    (Matrix.single r c val).rowL2Norm r = |val| := by
  refine (sq_eq_sq₀ (Matrix.rowL2Norm_nonneg _ _) (abs_nonneg _)).mp ?_
  rw [Matrix.rowL2Norm_sq, Finset.sum_eq_single c]
  · simp [Matrix.single_apply_same, sq_abs]
  · intro j _ hjc
    simp [Matrix.single_apply_of_col_ne r r hjc.symm]
  · exact fun hc ↦ absurd (Finset.mem_univ c) hc

private lemma single_row_ne_zero {q m : Type*} [DecidableEq q] [DecidableEq m]
    {r i : q} (c : m) (val : ℝ) (hi : i ≠ r) :
    Matrix.single r c val i = 0 := by
  ext j
  exact Matrix.single_apply_of_row_ne hi.symm c j val

private lemma single_mem_boundedSignalNoiseClass {p q m : Type*}
    [Fintype p] [Fintype q] [Fintype m] [DecidableEq q] [DecidableEq m]
    {β βtilde val : ℝ} {s : ℕ} (r : q) (c : m)
    (hval_pos : 0 < val) (hval_lb : βtilde ≤ val) (hval_ub : val ≤ β) (hs : 1 ≤ s) :
    (Matrix.single r c val, (0 : Matrix p m ℝ)) ∈ boundedSignalNoiseClass β βtilde s 0 := by
  rw [mem_boundedSignalNoiseClass_iff, mem_signalNoiseClass_iff]
  have hm20 : (Matrix.single r c val).nonzeroRowFinset.card ≤ 1 := by
    refine (Finset.card_le_card (t := ({r} : Finset q)) fun i hi ↦ ?_).trans_eq
      (Finset.card_singleton r)
    rw [Matrix.mem_nonzeroRowFinset_iff_row_ne_zero] at hi
    rw [Finset.mem_singleton]
    exact by_contra fun hne ↦ hi (single_row_ne_zero c val hne)
  refine ⟨⟨fun i ↦ ?_, hm20.trans hs, by simp⟩, fun i hi ↦ ?_⟩
  · rcases eq_or_ne i r with rfl | hir
    · simpa [rowL2Norm_single_self, abs_of_pos hval_pos] using hval_ub
    · rw [(Matrix.rowL2Norm_eq_zero_iff _ _).mpr (single_row_ne_zero c val hir)]
      exact hval_pos.le.trans hval_ub
  · rw [Matrix.mem_nonzeroRowFinset_iff_row_ne_zero] at hi
    have hir : i = r := by_contra fun hne ↦ hi (single_row_ne_zero c val hne)
    simpa [hir, rowL2Norm_single_self, abs_of_pos hval_pos] using hval_lb

/-- For every `θ : ℝ`, if row `i` of `msto θ Q` is nonzero, then its Euclidean distance to
row `i` of `Q` equals `|θ|`. -/
theorem norm_rowVec_msto_sub_eq_abs_of_ne_zero {m n : Type*} [Fintype m] [Fintype n]
    (θ : ℝ) (Q : Matrix m n ℝ) {i : m} (hi : msto θ Q i ≠ 0) :
    ‖(msto θ Q).rowVec i - Q.rowVec i‖ = |θ| := by
  have hrow_ne : (msto θ Q).rowVec i ≠ 0 := (rowVec_eq_zero_iff (msto θ Q) i).not.mpr hi
  have hcoeff_pos : 0 < 1 - θ / Q.rowL2Norm i := by_contra fun hle ↦
    hrow_ne (by rw [msto_row_vec, max_eq_right (not_lt.mp hle), zero_smul])
  have hQ_ne : Q.rowVec i ≠ 0 := fun h0 ↦ hrow_ne (by rw [msto_row_vec, h0, smul_zero])
  have hpos : 0 < Q.rowL2Norm i := by rw [rowL2Norm_eq_norm_rowVec, norm_pos_iff]; exact hQ_ne
  rw [msto_row_vec, max_eq_left hcoeff_pos.le]
  have hsub : (1 - θ / Q.rowL2Norm i) • Q.rowVec i - Q.rowVec i =
      (-θ / Q.rowL2Norm i) • Q.rowVec i := by
    rw [sub_smul, one_smul, sub_sub_cancel_left, neg_div, neg_smul]
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_pos hpos, ← rowL2Norm_eq_norm_rowVec, div_mul_cancel₀ _ hpos.ne']

/-- Squared Frobenius norm of a real matrix as the double sum of squared entries. -/
lemma frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_rowL2Norm_sq]
  exact Finset.sum_congr rfl fun i _ ↦ Matrix.rowL2Norm_sq A i

/-- Frobenius norm bound from a uniform entrywise absolute bound. -/
lemma frobenius_norm_le_of_col_entry_bound {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hA : ∀ i j, |A i j| ≤ ε) :
    ‖A‖ ≤ Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) * ε := by
  refine (sq_le_sq₀ (norm_nonneg A) (mul_nonneg (Real.sqrt_nonneg _) hε)).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq, mul_pow,
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  calc ∑ i : m, ∑ j : n, A i j ^ 2 ≤ ∑ _i : m, ∑ _j : n, ε ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs (A i j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hA i j) 2
    _ = (Fintype.card m : ℝ) * (Fintype.card n : ℝ) * ε ^ 2 := by simp [mul_assoc]

/-- Uniform Frobenius norm perturbation bound `‖msto θ X - X‖ ≤ √|m| * |θ|`. -/
theorem norm_msto_sub_le {m n : Type*} [Fintype m] [Fintype n] (θ : ℝ) (X : Matrix m n ℝ) :
    ‖msto θ X - X‖ ≤ Real.sqrt (Fintype.card m : ℝ) * |θ| := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))).mp ?_
  rw [frobenius_norm_sq_eq_sum_rowL2Norm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc ∑ i : m, (msto θ X - X).rowL2Norm i ^ 2 ≤ ∑ _i : m, |θ| ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (Matrix.rowL2Norm_nonneg _ _)
          (by simpa [rowL2Norm_eq_norm_rowVec, rowVec_sub] using
            norm_rowVec_msto_sub_le θ X i) 2
    _ = (Fintype.card m : ℝ) * |θ| ^ 2 := by simp

end TestSignalsAndFrobeniusHelpers

section Theorem1

private lemma eventually_listaGSIter_row_ne_zero {p q r : Type*}
    [Fintype p] [Fintype q] [Fintype r]
    {S : Matrix p q ℝ} {W1 : ℕ → Matrix q p ℝ} {W2 : ℕ → Matrix q q ℝ}
    {theta : ℕ → ℝ} {X : Matrix q r ℝ} {i₀ : q} (hpos : 0 < X.rowL2Norm i₀)
    (hconv : Filter.Tendsto (fun k ↦ listaGSIter W1 W2 theta (S * X) 0 k)
      Filter.atTop (nhds X)) :
    ∀ᶠ k in Filter.atTop, listaGSIter W1 W2 theta (S * X) 0 (k + 1) i₀ ≠ 0 := by
  have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp (hconv.comp (Filter.tendsto_add_atTop_nat 1))
  filter_upwards [hnorm.eventually (Iio_mem_nhds hpos)] with k hk h0
  have hsub : X.rowL2Norm i₀ =
      (listaGSIter W1 W2 theta (S * X) 0 (k + 1) - X).rowL2Norm i₀ := by
    rw [rowL2Norm_eq_norm_rowVec, rowL2Norm_eq_norm_rowVec, rowVec_sub,
      (rowVec_eq_zero_iff _ _).mpr h0, zero_sub, norm_neg]
  exact (not_le_of_gt hk) (hsub ▸ rowL2Norm_le_frobenius _ i₀)

private lemma active_row_theta_eq_and_err_le {p q r : Type*}
    [Fintype p] [Fintype q] [Fintype r] [DecidableEq q]
    {S : Matrix p q ℝ} {W1 : ℕ → Matrix q p ℝ} {W2 : ℕ → Matrix q q ℝ}
    {theta : ℕ → ℝ} {CW2 : ℝ} (hW2 : ∀ k, ‖W2 k‖ ≤ CW2) (X : Matrix q r ℝ) (i₀ : q)
    (k : ℕ) (hact : listaGSIter W1 W2 theta (S * X) 0 (k + 1) i₀ ≠ 0) :
    let Xk := listaGSIter W1 W2 theta (S * X) 0
    |theta k| = ‖((W1 k * S + W2 k - 1) * X).rowVec i₀ -
        ((Xk (k + 1) - X).rowVec i₀ - (W2 k * (Xk k - X)).rowVec i₀)‖ ∧
      ‖(Xk (k + 1) - X).rowVec i₀ - (W2 k * (Xk k - X)).rowVec i₀‖ ≤
        ‖Xk (k + 1) - X‖ + CW2 * ‖Xk k - X‖ := by
  intro Xk
  let Q := W1 k * (S * X) + W2 k * Xk k
  have hQ_act : msto (theta k) Q i₀ ≠ 0 := by simpa [Xk, listaGSIter_succ, Q] using hact
  have hq : Q.rowVec i₀ - X.rowVec i₀ =
      ((W1 k * S + W2 k - 1) * X).rowVec i₀ + (W2 k * (Xk k - X)).rowVec i₀ := by
    rw [← rowVec_sub, ← rowVec_add]; congr 1; dsimp only [Q]
    rw [Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  have hdiff : Q.rowVec i₀ - (Xk (k + 1)).rowVec i₀ =
      ((W1 k * S + W2 k - 1) * X).rowVec i₀ -
        ((Xk (k + 1) - X).rowVec i₀ - (W2 k * (Xk k - X)).rowVec i₀) := by
    rw [eq_sub_iff_add_eq.mpr hq.symm, rowVec_sub]; abel
  have he1 : ‖(Xk (k + 1) - X).rowVec i₀‖ ≤ ‖Xk (k + 1) - X‖ := by
    simpa [rowL2Norm_eq_norm_rowVec] using rowL2Norm_le_frobenius (Xk (k + 1) - X) i₀
  have he2 : ‖(W2 k * (Xk k - X)).rowVec i₀‖ ≤ ‖W2 k * (Xk k - X)‖ := by
    simpa [rowL2Norm_eq_norm_rowVec] using rowL2Norm_le_frobenius (W2 k * (Xk k - X)) i₀
  refine ⟨?_, (norm_sub_le _ _).trans (add_le_add he1 (he2.trans
    ((Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right (hW2 k) (norm_nonneg _)))))⟩
  rw [← hdiff, norm_sub_rev]
  simpa [Xk, listaGSIter_succ, Q] using
    (norm_rowVec_msto_sub_eq_abs_of_ne_zero (theta k) Q hQ_act).symm

private lemma probe_active_and_err_tendsto {p q r : Type*}
    [Fintype p] [Fintype q] [Fintype r] [DecidableEq q] [DecidableEq r]
    {S : Matrix p q ℝ} {W1 : ℕ → Matrix q p ℝ} {W2 : ℕ → Matrix q q ℝ}
    {theta : ℕ → ℝ} {CW2 β val : ℝ} {s : ℕ} (i₀ : q) (j₀ : r)
    (hpos : 0 < val) (hlb : β / 10 ≤ val) (hub : val ≤ β) (hs : 1 ≤ s)
    (hconv : ∀ X : Matrix q r ℝ,
      (X, (0 : Matrix p r ℝ)) ∈ boundedSignalNoiseClass β (β / 10) s 0 →
      Filter.Tendsto (fun k ↦ listaGSIter W1 W2 theta (S * X) 0 k) Filter.atTop (nhds X)) :
    let X := Matrix.single i₀ j₀ val
    let Xk := listaGSIter W1 W2 theta (S * X) 0
    (∀ᶠ k in Filter.atTop, Xk (k + 1) i₀ ≠ 0) ∧
      Filter.Tendsto (fun k ↦ ‖Xk (k + 1) - X‖ + CW2 * ‖Xk k - X‖)
        Filter.atTop (nhds 0) := by
  intro X Xk
  have hc := hconv X (single_mem_boundedSignalNoiseClass i₀ j₀ hpos hlb hub hs)
  have hrow : 0 < X.rowL2Norm i₀ := by
    rw [rowL2Norm_single_self, abs_of_pos hpos]; exact hpos
  have ht := tendsto_iff_norm_sub_tendsto_zero.mp hc
  refine ⟨eventually_listaGSIter_row_ne_zero hrow hc, ?_⟩
  rw [show (0 : ℝ) = 0 + CW2 * 0 by ring]
  exact (ht.comp (Filter.tendsto_add_atTop_nat 1)).add (ht.const_mul CW2)

private lemma active_rows_theta_bounds {p q r : Type*}
    [Fintype p] [Fintype q] [Fintype r] [DecidableEq q] [DecidableEq r]
    {S : Matrix p q ℝ} {W1 : ℕ → Matrix q p ℝ} {W2 : ℕ → Matrix q q ℝ}
    {theta : ℕ → ℝ} {CW2 β : ℝ} (i₀ : q) (j₀ : r)
    (hW2 : ∀ k, ‖W2 k‖ ≤ CW2) (k : ℕ)
    (hact1 : listaGSIter W1 W2 theta (S * Matrix.single i₀ j₀ (β / 2)) 0 (k + 1) i₀ ≠ 0)
    (hact2 : listaGSIter W1 W2 theta (S * Matrix.single i₀ j₀ β) 0 (k + 1) i₀ ≠ 0) :
    let X₁ := Matrix.single i₀ j₀ (β / 2); let X₂ := Matrix.single i₀ j₀ β
    let X₁k := listaGSIter W1 W2 theta (S * X₁) 0
    let X₂k := listaGSIter W1 W2 theta (S * X₂) 0
    let n₁ := ‖X₁k (k + 1) - X₁‖ + CW2 * ‖X₁k k - X₁‖
    let n₂ := ‖X₂k (k + 1) - X₂‖ + CW2 * ‖X₂k k - X₂‖
    |theta k| ≤ 2 * n₁ + n₂ ∧
      ∀ {CW1 : ℝ}, ‖W1 k‖ ≤ CW1 →
        let C := (CW1 * ‖S‖ + CW2 + ‖(1 : Matrix q q ℝ)‖) * ‖X₁‖
        3 * |theta k| ^ 2 ≤ 4 * n₁ ^ 2 + 4 * C * n₂ + 8 * C * n₁ := by
  intro X₁ X₂ X₁k X₂k n₁ n₂
  obtain ⟨h1, he₁⟩ := active_row_theta_eq_and_err_le hW2 X₁ i₀ k hact1
  obtain ⟨h2, he₂⟩ := active_row_theta_eq_and_err_le hW2 X₂ i₀ k hact2
  set v := ((W1 k * S + W2 k - 1) * X₁).rowVec i₀
  set e₁ := (X₁k (k + 1) - X₁).rowVec i₀ - (W2 k * (X₁k k - X₁)).rowVec i₀
  set e₂ := (X₂k (k + 1) - X₂).rowVec i₀ - (W2 k * (X₂k k - X₂)).rowVec i₀
  have hv₂ : ((W1 k * S + W2 k - 1) * X₂).rowVec i₀ = (2 : ℝ) • v := by
    rw [show X₂ = (2 : ℝ) • X₁ from (two_smul_single i₀ j₀ β).symm,
      Matrix.mul_smul, rowVec_smul]
  rw [hv₂] at h2
  refine ⟨?_, fun {CW1} hW1k ↦ ?_⟩
  · have htri1 : |theta k| ≤ ‖v‖ + ‖e₁‖ := h1 ▸ norm_sub_le v e₁
    have htri2 : 2 * ‖v‖ ≤ |theta k| + ‖e₂‖ := by
      have h2v : ‖(2 : ℝ) • v‖ = 2 * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      calc 2 * ‖v‖ = ‖((2 : ℝ) • v - e₂) + e₂‖ := by rw [sub_add_cancel, h2v]
        _ ≤ ‖(2 : ℝ) • v - e₂‖ + ‖e₂‖ := norm_add_le _ _
        _ = |theta k| + ‖e₂‖ := by rw [← h2]
    linarith
  · set C := (CW1 * ‖S‖ + CW2 + ‖(1 : Matrix q q ℝ)‖) * ‖X₁‖
    have hsq₁ : |theta k| ^ 2 = ‖v‖ ^ 2 - 2 * ⟪v, e₁⟫ + ‖e₁‖ ^ 2 := by rw [h1, norm_sub_sq_real]
    have hsq₂ : |theta k| ^ 2 = 4 * ‖v‖ ^ 2 - 4 * ⟪v, e₂⟫ + ‖e₂‖ ^ 2 := by
      rw [h2, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num),
        real_inner_smul_left]; ring
    have hv_le : ‖v‖ ≤ C := by
      have h1v : ‖v‖ ≤ ‖(W1 k * S + W2 k - 1) * X₁‖ := by
        simpa [v, rowL2Norm_eq_norm_rowVec] using
          rowL2Norm_le_frobenius ((W1 k * S + W2 k - 1) * X₁) i₀
      have h2v : ‖W1 k * S + W2 k - 1‖ ≤ CW1 * ‖S‖ + CW2 + ‖(1 : Matrix q q ℝ)‖ := by
        have htri := (norm_sub_le (W1 k * S + W2 k) 1).trans
          (add_le_add (norm_add_le (W1 k * S) (W2 k)) le_rfl)
        have hm := (Matrix.frobenius_norm_mul (W1 k) S).trans
          (mul_le_mul_of_nonneg_right hW1k (norm_nonneg S))
        linarith [hW2 k]
      exact h1v.trans ((Matrix.frobenius_norm_mul _ _).trans
        (mul_le_mul_of_nonneg_right h2v (norm_nonneg X₁)))
    have hC : 0 ≤ C := (norm_nonneg v).trans hv_le
    have hin₁ : -⟪v, e₁⟫ ≤ C * n₁ := (neg_le_abs _).trans
      ((abs_real_inner_le_norm v e₁).trans (mul_le_mul hv_le he₁ (norm_nonneg _) hC))
    have hin₂ : ⟪v, e₂⟫ ≤ C * n₂ := (le_abs_self _).trans
      ((abs_real_inner_le_norm v e₂).trans (mul_le_mul hv_le he₂ (norm_nonneg _) hC))
    have hle_e₁ : ‖e₁‖ ^ 2 ≤ n₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) he₁ 2
    have he₂_sq : 0 ≤ ‖e₂‖ ^ 2 := sq_nonneg _
    linarith [hsq₁, hsq₂]

private lemma thm_main1_pointwise_theta {p q r : Type*}
    [Fintype p] [Fintype q] [Fintype r] [DecidableEq q] [Nonempty q] [Nonempty r]
    {S : Matrix p q ℝ} {W1 : ℕ → Matrix q p ℝ} {W2 : ℕ → Matrix q q ℝ}
    {theta : ℕ → ℝ} {CW2 β : ℝ} {s : ℕ}
    (hβ : 0 < β) (hs : 1 ≤ s) (hW2 : ∀ k, ‖W2 k‖ ≤ CW2)
    (hconv : ∀ X : Matrix q r ℝ,
      (X, (0 : Matrix p r ℝ)) ∈ boundedSignalNoiseClass β (β / 10) s 0 →
      Filter.Tendsto (fun k ↦ listaGSIter W1 W2 theta (S * X) 0 k) Filter.atTop (nhds X)) :
    Filter.Tendsto theta Filter.atTop (nhds 0) := by
  let _ := Classical.decEq r
  let i₀ : q := Classical.arbitrary q; let j₀ : r := Classical.arbitrary r
  let X₁ := Matrix.single i₀ j₀ (β / 2); let X₂ := Matrix.single i₀ j₀ β
  let X₁k := listaGSIter W1 W2 theta (S * X₁) 0
  let X₂k := listaGSIter W1 W2 theta (S * X₂) 0
  obtain ⟨hev₁, hn₁⟩ := probe_active_and_err_tendsto (CW2 := CW2) i₀ j₀
    (half_pos hβ) (by linarith) (by linarith) hs hconv
  obtain ⟨hev₂, hn₂⟩ := probe_active_and_err_tendsto (CW2 := CW2) i₀ j₀
    hβ (by linarith) le_rfl hs hconv
  have hle_ev : ∀ᶠ k in Filter.atTop,
      |theta k| ≤ 2 * (‖X₁k (k + 1) - X₁‖ + CW2 * ‖X₁k k - X₁‖) +
        (‖X₂k (k + 1) - X₂‖ + CW2 * ‖X₂k k - X₂‖) := by
    filter_upwards [hev₁, hev₂] with k hk₁ hk₂
    exact (active_rows_theta_bounds i₀ j₀ hW2 k hk₁ hk₂).1
  have hrhs := (hn₁.const_mul 2).add hn₂
  rw [mul_zero, add_zero] at hrhs
  have habs :=
    squeeze_zero' (Filter.Eventually.of_forall fun k ↦ abs_nonneg (theta k)) hle_ev hrhs
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)

private lemma tendsto_sum_zero {α : Type*} (s : Finset α) (f : α → ℕ → ℝ)
    (hf : ∀ a ∈ s, Filter.Tendsto (f a) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ ∑ a ∈ s, f a k) Filter.atTop (nhds 0) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma thm_main1_pointwise_coupling {p q r : Type*}
    [Fintype p] [Fintype q] [Fintype r] [DecidableEq q] [Nonempty r]
    {S : Matrix p q ℝ} {W1 : ℕ → Matrix q p ℝ} {W2 : ℕ → Matrix q q ℝ}
    {theta : ℕ → ℝ} {CW2 β : ℝ} {s : ℕ}
    (hβ : 0 < β) (hs : 1 ≤ s) (hW2 : ∀ k, ‖W2 k‖ ≤ CW2)
    (htheta : Filter.Tendsto theta Filter.atTop (nhds 0))
    (hconv : ∀ X : Matrix q r ℝ,
      (X, (0 : Matrix p r ℝ)) ∈ boundedSignalNoiseClass β (β / 10) s 0 →
      Filter.Tendsto (fun k ↦ listaGSIter W1 W2 theta (S * X) 0 k) Filter.atTop (nhds X)) :
    Filter.Tendsto (fun k ↦ W2 k - (1 - W1 k * S)) Filter.atTop (nhds 0) := by
  let _ := Classical.decEq r
  let j₀ : r := Classical.arbitrary r
  let D : ℕ → Matrix q q ℝ := fun k ↦ W2 k - (1 - W1 k * S)
  have htheta_abs : Filter.Tendsto (fun k ↦ |theta k|) Filter.atTop (nhds 0) := by
    simpa [Real.norm_eq_abs] using tendsto_zero_iff_norm_tendsto_zero.mp htheta
  have hentry : ∀ i c : q, Filter.Tendsto (fun k ↦ D k i c) Filter.atTop (nhds 0) := by
    intro i c
    let Xc := Matrix.single c j₀ β; let Xck := listaGSIter W1 W2 theta (S * Xc) 0
    obtain ⟨_, hnc⟩ := probe_active_and_err_tendsto (CW2 := CW2) c j₀
      hβ (by linarith) le_rfl hs hconv
    have hbound : ∀ k, |D k i c| ≤ (‖Xck (k + 1) - Xc‖ + CW2 * ‖Xck k - Xc‖ + |theta k|) / β := by
      intro k
      let Qck := W1 k * (S * Xc) + W2 k * Xck k
      have hid : -D k * Xc = (Xc - Xck (k + 1)) + (Xck (k + 1) - Qck) + W2 k * (Xck k - Xc) := by
        have hD : -D k = 1 - W1 k * S - W2 k := by simp only [D]; abel
        rw [hD, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
        simp only [Qck]; rw [Matrix.mul_sub]; abel
      have h1 : |(Xc - Xck (k + 1)) i j₀| ≤ ‖Xck (k + 1) - Xc‖ :=
        (Matrix.abs_entry_le_rowL2Norm _ i j₀).trans
          ((rowL2Norm_le_frobenius _ i).trans_eq (norm_sub_rev _ _))
      have h2 : |(Xck (k + 1) - Qck) i j₀| ≤ |theta k| :=
        (Matrix.abs_entry_le_rowL2Norm _ i j₀).trans (by
          simpa [Xck, listaGSIter_succ, Qck, rowL2Norm_eq_norm_rowVec, rowVec_sub] using
            norm_rowVec_msto_sub_le (theta k) Qck i)
      have h3 : |(W2 k * (Xck k - Xc)) i j₀| ≤ CW2 * ‖Xck k - Xc‖ :=
        (Matrix.abs_entry_le_rowL2Norm _ i j₀).trans ((rowL2Norm_le_frobenius _ i).trans
          ((Matrix.frobenius_norm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (hW2 k) (norm_nonneg _))))
      refine (le_div_iff₀ hβ).mpr ?_
      calc |D k i c| * β = |(-D k) i c * β| := by simp [abs_mul, abs_of_pos hβ]
        _ = |((Xc - Xck (k + 1)) + (Xck (k + 1) - Qck) + W2 k * (Xck k - Xc)) i j₀| := by
          rw [← mul_single_apply_col (-D k) c j₀ β i, hid]
        _ ≤ |(Xc - Xck (k + 1)) i j₀| + |(Xck (k + 1) - Qck) i j₀| +
              |(W2 k * (Xck k - Xc)) i j₀| := by
          simp only [Matrix.add_apply]
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ ‖Xck (k + 1) - Xc‖ + CW2 * ‖Xck k - Xc‖ + |theta k| := by linarith
    have hrhs := (hnc.add htheta_abs).div_const β
    rw [zero_add, zero_div] at hrhs
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (by simpa [Real.norm_eq_abs] using squeeze_zero (fun k ↦ abs_nonneg _) hbound hrhs)
  have hsq : Filter.Tendsto (fun k ↦ ‖D k‖ ^ 2) Filter.atTop (nhds 0) := by
    simpa [frobenius_norm_sq_eq_sum_sq] using tendsto_sum_zero Finset.univ _ fun i _ ↦
      tendsto_sum_zero Finset.univ _ fun c _ ↦ by simpa using (hentry i c).pow 2
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq)

/-- **Strengthened pointwise necessary conditions for LISTA-GS noiseless recovery**:
Assuming only `0 < β`, `1 ≤ s`, bounded recurrent weights `‖W2 k‖ ≤ CW2`, and pointwise
noiseless recovery for every `(X, 0) ∈ boundedSignalNoiseClass β (β / 10) s 0`, the LISTA-GS
parameters must satisfy `theta k → 0` and `W2 k - (1 - W1 k * S) → 0` as `k → ∞`. -/
theorem thm_main1_pointwise {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    [DecidableEq q] [Nonempty q] [Nonempty r]
    {S : Matrix p q ℝ} {W1 : ℕ → Matrix q p ℝ} {W2 : ℕ → Matrix q q ℝ}
    {theta : ℕ → ℝ} {CW2 β : ℝ} {s : ℕ}
    (hβ : 0 < β) (hs : 1 ≤ s) (hW2 : ∀ k, ‖W2 k‖ ≤ CW2)
    (hconv : ∀ X : Matrix q r ℝ,
      (X, (0 : Matrix p r ℝ)) ∈ boundedSignalNoiseClass β (β / 10) s 0 →
      Filter.Tendsto (fun k ↦ listaGSIter W1 W2 theta (S * X) 0 k) Filter.atTop (nhds X)) :
    Filter.Tendsto theta Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ W2 k - (1 - W1 k * S)) Filter.atTop (nhds 0) := by
  have htheta := thm_main1_pointwise_theta hβ hs hW2 hconv
  exact ⟨htheta, thm_main1_pointwise_coupling hβ hs hW2 htheta hconv⟩

private lemma thm_main1_theta_appendixA {p q r : Type*}
    [Fintype p] [Fintype q] [Fintype r] [DecidableEq q] [Nonempty q] [Nonempty r]
    {S : Matrix p q ℝ} {W1 : ℕ → Matrix q p ℝ} {W2 : ℕ → Matrix q q ℝ}
    {theta : ℕ → ℝ} {CW1 CW2 β : ℝ} {s : ℕ}
    (hβ : 0 < β) (hs : 1 ≤ s) (hW1 : ∀ k, ‖W1 k‖ ≤ CW1) (hW2 : ∀ k, ‖W2 k‖ ≤ CW2)
    (hconv : ∀ X : Matrix q r ℝ,
      (X, (0 : Matrix p r ℝ)) ∈ boundedSignalNoiseClass β (β / 10) s 0 →
      Filter.Tendsto (fun k ↦ listaGSIter W1 W2 theta (S * X) 0 k) Filter.atTop (nhds X)) :
    Filter.Tendsto theta Filter.atTop (nhds 0) := by
  let _ := Classical.decEq r
  let i₀ : q := Classical.arbitrary q; let j₀ : r := Classical.arbitrary r
  let X₁ := Matrix.single i₀ j₀ (β / 2); let X₂ := Matrix.single i₀ j₀ β
  let n₁ : ℕ → ℝ := fun k ↦ ‖listaGSIter W1 W2 theta (S * X₁) 0 (k + 1) - X₁‖ +
    CW2 * ‖listaGSIter W1 W2 theta (S * X₁) 0 k - X₁‖
  let n₂ : ℕ → ℝ := fun k ↦ ‖listaGSIter W1 W2 theta (S * X₂) 0 (k + 1) - X₂‖ +
    CW2 * ‖listaGSIter W1 W2 theta (S * X₂) 0 k - X₂‖
  let C := (CW1 * ‖S‖ + CW2 + ‖(1 : Matrix q q ℝ)‖) * ‖X₁‖
  obtain ⟨hev₁, hn1_0⟩ := probe_active_and_err_tendsto (CW2 := CW2) i₀ j₀
    (half_pos hβ) (by linarith) (by linarith) hs hconv
  obtain ⟨hev₂, hn2_0⟩ := probe_active_and_err_tendsto (CW2 := CW2) i₀ j₀
    hβ (by linarith) le_rfl hs hconv
  have hle_ev : ∀ᶠ k in Filter.atTop,
      |theta k| ^ 2 ≤ (4 * n₁ k ^ 2 + 4 * C * n₂ k + 8 * C * n₁ k) / 3 := by
    filter_upwards [hev₁, hev₂] with k hk₁ hk₂
    linarith [(active_rows_theta_bounds i₀ j₀ hW2 k hk₁ hk₂).2 (hW1 k)]
  have hrhs := ((((hn1_0.pow 2).const_mul 4).add (hn2_0.const_mul (4 * C))).add
    (hn1_0.const_mul (8 * C))).div_const 3
  rw [show (4 * (0 : ℝ) ^ 2 + 4 * C * 0 + 8 * C * 0) / 3 = 0 by ring] at hrhs
  have hsq : Filter.Tendsto (fun k ↦ |theta k| ^ 2) Filter.atTop (nhds 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun k ↦ sq_nonneg _) hle_ev hrhs
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using
      (Real.continuous_sqrt.tendsto 0).comp hsq)

/-- **Necessary conditions for LISTA-GS noiseless recovery**:
If a LISTA-GS network with bounded weights `‖W1 k‖ ≤ CW1` and `‖W2 k‖ ≤ CW2` starting from `0`
uniformly recovers every noiseless signal in `signalNoiseClass β s 0` (`0 < β`, `1 ≤ s`),
then `theta k → 0` and `W2 k - (1 - W1 k * S) → 0` as `k → ∞`. -/
theorem thm_main1 {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    [DecidableEq q] [Nonempty q] [Nonempty r]
    {S : Matrix p q ℝ} {W1 : ℕ → Matrix q p ℝ} {W2 : ℕ → Matrix q q ℝ}
    {theta : ℕ → ℝ} {CW1 CW2 β : ℝ} {s : ℕ}
    (hβ : 0 < β) (hs : 1 ≤ s)
    (hW1 : ∀ k, ‖W1 k‖ ≤ CW1) (hW2 : ∀ k, ‖W2 k‖ ≤ CW2)
    (hconv : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K,
      ∀ pair ∈ signalNoiseClass (p := p) (q := q) (r := r) β s 0,
        ‖listaGSIter W1 W2 theta (S * pair.1 + pair.2) 0 k - pair.1‖ < ε) :
    Filter.Tendsto theta Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ W2 k - (1 - W1 k * S)) Filter.atTop (nhds 0) := by
  have hconv_pt : ∀ X : Matrix q r ℝ,
      (X, (0 : Matrix p r ℝ)) ∈ boundedSignalNoiseClass β (β / 10) s 0 →
      Filter.Tendsto (fun k ↦ listaGSIter W1 W2 theta (S * X) 0 k) Filter.atTop (nhds X) := by
    intro X hX
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
    obtain ⟨K, hK⟩ := hconv ε hε
    exact ⟨K, fun k hk ↦ by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), add_zero] using
        hK k hk (X, 0) (boundedSignalNoiseClass_subset hX)⟩
  exact ⟨thm_main1_theta_appendixA hβ hs hW1 hW2 hconv_pt,
    (thm_main1_pointwise (p := p) (q := q) (r := r) hβ hs hW2 hconv_pt).2⟩

/-- Intended-domain non-vacuity witness for `thm_main1` on nontrivial dimension `Fin 2`:
exhibits `S = 1`, `W1 k = 1`, `W2 k = 0`, `theta k = 1 / (k + 1)`, `β = 2`, `s = 1`,
verifying every hypothesis of `thm_main1`, the existence of a nonzero active signal in
`signalNoiseClass 2 1 0`, and both asymptotic conclusions. -/
theorem thm_main1_nonvacuous :
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W1 : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let W2 : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let theta : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    (0 : ℝ) < 2 ∧ 1 ≤ (1 : ℕ) ∧
      (∀ k, ‖W1 k‖ ≤ Real.sqrt 2) ∧ (∀ k, ‖W2 k‖ ≤ (0 : ℝ)) ∧
      (∃ pair ∈ signalNoiseClass (p := Fin 2) (q := Fin 2) (r := Fin 2) 2 1 0, pair.1 ≠ 0) ∧
      (∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K,
        ∀ pair ∈ signalNoiseClass (p := Fin 2) (q := Fin 2) (r := Fin 2) 2 1 0,
          ‖listaGSIter W1 W2 theta (S * pair.1 + pair.2) 0 k - pair.1‖ < ε) ∧
      (Filter.Tendsto theta Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun k ↦ W2 k - (1 - W1 k * S)) Filter.atTop (nhds 0)) := by
  intro S W1 W2 theta
  have hβ : (0 : ℝ) < 2 := by norm_num
  have hs : 1 ≤ (1 : ℕ) := le_rfl
  have hW1 : ∀ k, ‖W1 k‖ ≤ Real.sqrt 2 := fun k ↦ by
    have hsq : ‖W1 k‖ ^ 2 = (Real.sqrt 2) ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq, Real.sq_sqrt (by norm_num)]; simp [W1, Matrix.one_apply]
    exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hsq)
  have hW2 : ∀ k, ‖W2 k‖ ≤ (0 : ℝ) := fun k ↦ by simp [W2]
  have hwit :
      ∃ pair ∈ signalNoiseClass (p := Fin 2) (q := Fin 2) (r := Fin 2) 2 1 0, pair.1 ≠ 0 := by
    refine ⟨(Matrix.single (0 : Fin 2) (0 : Fin 2) (2 : ℝ), 0),
      boundedSignalNoiseClass_subset (single_mem_boundedSignalNoiseClass
        (0 : Fin 2) (0 : Fin 2) (by norm_num) le_rfl le_rfl hs), fun h0 ↦ ?_⟩
    simpa [Matrix.single_apply_same] using congrFun (congrFun h0 0) 0
  have hconv : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K,
      ∀ pair ∈ signalNoiseClass (p := Fin 2) (q := Fin 2) (r := Fin 2) 2 1 0,
        ‖listaGSIter W1 W2 theta (S * pair.1 + pair.2) 0 k - pair.1‖ < ε := by
    intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt 2 / ε)
    refine ⟨N + 1, fun k hk pair hp ↦ ?_⟩
    rw [mem_signalNoiseClass_iff] at hp
    have hz : pair.2 = 0 := norm_eq_zero.mp (le_antisymm hp.2.2 (norm_nonneg _))
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.ne_of_gt (Nat.le_trans (Nat.le_add_left 1 N) hk))
    have hiter : listaGSIter W1 W2 theta (S * pair.1 + pair.2) 0 (m + 1) =
        msto (theta m) pair.1 := by rw [listaGSIter_succ]; simp [S, W1, W2, hz]
    have hnorm : ‖msto (theta m) pair.1 - pair.1‖ ≤ Real.sqrt 2 * theta m := by
      have hpos : 0 ≤ theta m := by dsimp only [theta]; positivity
      simpa [Fintype.card_fin, abs_of_nonneg hpos] using norm_msto_sub_le (theta m) pair.1
    have hlt : Real.sqrt 2 * theta m < ε := by
      have hcast : Real.sqrt 2 / ε < (m : ℝ) + 1 := by
        have hNm : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_succ_le_succ hk
        linarith
      rw [show theta m = 1 / ((m : ℝ) + 1) by rfl, mul_one_div, div_lt_iff₀ (by positivity)]
      simpa [mul_comm] using (div_lt_iff₀ hε).mp hcast
    exact hiter ▸ hnorm.trans_lt hlt
  exact ⟨hβ, hs, hW1, hW2, hwit, hconv, thm_main1 hβ hs hW1 hW2 hconv⟩

end Theorem1

end Papers.arxiv_2106_10426
