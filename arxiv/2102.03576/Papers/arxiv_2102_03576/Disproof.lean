module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cui Chen, Ya Wang, and Yu-Xia Liang, "On
   quasi-similarity of multiplication operator on the weighted Bergman space in the unit ball",
   arXiv:2102.03576, https://arxiv.org/abs/2102.03576. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03576.Defs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Disproof of Theorem 1 on Weighted Bergman Spaces of the Unit Ball

This module proves, under standard Lean axioms, that Theorem 1 of `arXiv:2102.03576` is false
whenever `N ≥ 2` and `n = (n_1, ..., n_N)` satisfies `n_i ≥ 1` for all `i` with `n_{i₀} ≥ 2` for
at least one coordinate `i₀`.

Specifically, the sharp supremum of `|z^n|` on the Euclidean unit ball `𝔹_N` is strictly smaller
than the sharp supremum `N^{-N/2}` of `|z_1 ⋯ z_N|` on `𝔹_N`, so `‖M_{z^n}‖ ≤ R_n < R_1`, while
point-evaluation functionals `φ_w(u) = u(w)` (`w ∈ 𝔹_N`) satisfy `φ_w ∘ M_z = (w_1 ⋯ w_N) • φ_w`
with `|w_1 ⋯ w_N|` arbitrarily close to `R_1`. Consequently, no bounded operator `X` with dense
range can satisfy `X M_{z^n} = (⨁_1^{∏ n_i} M_z) X`, and hence `M_{z^n}` is not quasi-similar to
`⨁_1^{∏ n_i} M_z`.

## Main declarations

- `Papers.arxiv_2102_03576.monomialBallSupSq_oneMultiIndex`,
  `Papers.arxiv_2102_03576.monomialBallSupSq_lt_oneMultiIndex`,
  `Papers.arxiv_2102_03576.monomialBallSup_lt_oneMultiIndex`:
  strict gap `R_n < R_1 = N^{-N/2}` on the unit ball `𝔹_N` for `N ≥ 2`.
- `Papers.arxiv_2102_03576.exists_eval_functional_mulZOp_eigenvalue_gt_sup`:
  existence of a nonzero continuous linear functional intertwining `M_z` with scalar multiplication
  by `lam` satisfying `monomialBallSup n < ‖lam‖`.
- `Papers.arxiv_2102_03576.no_denseRange_intertwiner_mulMonomialOp_to_directSumMulZOp`:
  nonexistence of any bounded dense-range intertwiner from `M_{z^n}` to `⨁_1^{∏ n_i} M_z`.
- `Papers.arxiv_2102_03576.not_quasiSimilar_mulMonomialOp_directSumMulZOp`:
  refutation of Theorem 1 under all standing hypotheses.
- `Papers.arxiv_2102_03576.standing_hypotheses_nonvacuous`:
  concrete non-vacuity witness on `Complex.WeightedBallBergmanSpace 2 0` with `n = ![2, 1]`.

## Source correspondence

- `similarity.tex:92-94` (`arXiv:2102.03576`): Theorem 1 (refuted for `N ≥ 2` and `∃ i, 2 ≤ n i`).
- `similarity.tex:135-145` (`arXiv:2102.03576`): operators `M_{z^n}` and `M_z`.

## Formalization Notes

Theorem 1 (`similarity.tex:92-94`, `arXiv:2102.03576`) is refuted by
`not_quasiSimilar_mulMonomialOp_directSumMulZOp` and the stronger obstruction
`no_denseRange_intertwiner_mulMonomialOp_to_directSumMulZOp`.
-/

public section

namespace Papers.arxiv_2102_03576

open Complex Filter
open PaperLib
open scoped BigOperators InnerProductSpace

/-! ### Strict Ball-Supremum Gap `R_n < R_1 = N^{-N/2}` -/

section BallSupGap

/-- For `N ≥ 1`, the squared supremum of `|z_1 ⋯ z_N|` on `𝔹_N` is `(N⁻¹)^N`. -/
theorem monomialBallSupSq_oneMultiIndex {N : ℕ} (hN : 1 ≤ N) :
    monomialBallSupSq (oneMultiIndex N) = ((N : ℝ)⁻¹) ^ N := by
  rw [monomialBallSupSq_def, multiAbs_oneMultiIndex]
  have hN0 : N ≠ 0 := by omega
  simp [hN0, oneMultiIndex_apply, one_div]

/-- For `N ≥ 2` and a multi-index `n` with `1 ≤ n i` for all `i` and `2 ≤ n i₀` for some `i₀`,
the squared supremum of `|z^n|` on `𝔹_N` is strictly smaller than that of `|z_1 ⋯ z_N|`. -/
theorem monomialBallSupSq_lt_oneMultiIndex {N : ℕ} (hN : 2 ≤ N) {n : Fin N → ℕ}
    (hn_pos : ∀ i, 1 ≤ n i) (hn_two : ∃ i, 2 ≤ n i) :
    monomialBallSupSq n < monomialBallSupSq (oneMultiIndex N) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_ge_N : N ≤ multiAbs n := by
    rw [multiAbs_def]
    calc
      N = ∑ _i : Fin N, 1 := by simp
      _ ≤ ∑ i : Fin N, n i := Finset.sum_le_sum fun i _ ↦ hn_pos i
  have hS0 : multiAbs n ≠ 0 := by omega
  have hS_pos : (0 : ℝ) < (multiAbs n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [monomialBallSupSq_def, monomialBallSupSq_oneMultiIndex (by omega)]
  simp only [hS0, ↓reduceIte]
  have hsplit : ∏ i : Fin N, ((n i : ℝ) / (multiAbs n : ℝ)) ^ n i =
      (∏ i : Fin N, ((n i : ℝ) / (multiAbs n : ℝ))) *
      (∏ i : Fin N, ((n i : ℝ) / (multiAbs n : ℝ)) ^ (n i - 1)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    symm
    rw [← pow_succ', Nat.sub_add_cancel (hn_pos i)]
  rw [hsplit]
  have hA_pos : 0 < ∏ i : Fin N, ((n i : ℝ) / (multiAbs n : ℝ)) :=
    Finset.prod_pos fun i _ ↦ div_pos (Nat.cast_pos.mpr (hn_pos i)) hS_pos
  have hA_le : ∏ i : Fin N, ((n i : ℝ) / (multiAbs n : ℝ)) ≤ ((N : ℝ)⁻¹) ^ N := by
    have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin N)), 0 ≤ (N : ℝ)⁻¹ :=
      fun _ _ ↦ by positivity
    have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin N)), (N : ℝ)⁻¹ = 1 := by
      simp [hN_pos.ne']
    have hval_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        0 ≤ (n i : ℝ) / (multiAbs n : ℝ) := fun _ _ ↦ by positivity
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin N ↦ (N : ℝ)⁻¹)
      (fun i : Fin N ↦ (n i : ℝ) / (multiAbs n : ℝ))
      hw_nonneg hw_sum hval_nonneg
    have harith : ∑ i : Fin N, (N : ℝ)⁻¹ * ((n i : ℝ) / (multiAbs n : ℝ)) = (N : ℝ)⁻¹ := by
      rw [← Finset.mul_sum, ← Finset.sum_div, ← Nat.cast_sum, ← multiAbs_def,
        div_self hS_pos.ne', mul_one]
    rw [harith] at hamgm
    have hgeom_nonneg :
        0 ≤ ∏ i : Fin N, ((n i : ℝ) / (multiAbs n : ℝ)) ^ (N : ℝ)⁻¹ :=
      Finset.prod_nonneg fun i hi ↦ Real.rpow_nonneg (hval_nonneg i hi) _
    have hpow := pow_le_pow_left₀ hgeom_nonneg hamgm N
    rw [← Finset.prod_pow] at hpow
    have hprod_eq : ∏ i : Fin N, (((n i : ℝ) / (multiAbs n : ℝ)) ^ (N : ℝ)⁻¹) ^ N =
        ∏ i : Fin N, ((n i : ℝ) / (multiAbs n : ℝ)) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hval_nonneg i hi),
        inv_mul_cancel₀ hN_pos.ne', Real.rpow_one]
    rwa [hprod_eq] at hpow
  have hlt_one : ∀ i : Fin N, (n i : ℝ) / (multiAbs n : ℝ) < 1 := by
    intro i
    rw [div_lt_one hS_pos]
    have hex_ne : ∃ j : Fin N, j ≠ i := by
      by_cases hi0 : i.1 = 0
      · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
        have h1 : (1 : ℕ) = i.1 := congr_arg Fin.val h
        omega
      · refine ⟨⟨0, by omega⟩, fun h ↦ ?_⟩
        have h0 : (0 : ℕ) = i.1 := congr_arg Fin.val h
        omega
    rcases hex_ne with ⟨j, hji⟩
    have hsum_ge : n i + n j ≤ multiAbs n := by
      rw [multiAbs_def]
      have hsub : ({i, j} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset (f := n) hsub
      rwa [Finset.sum_pair hji.symm] at hle
    have hlt_nat : n i < multiAbs n := by
      have hj := hn_pos j
      omega
    exact_mod_cast hlt_nat
  have hB_lt : ∏ i : Fin N, ((n i : ℝ) / (multiAbs n : ℝ)) ^ (n i - 1) < 1 := by
    rcases hn_two with ⟨i₀, hi₀⟩
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i ↦ ((n i : ℝ) / (multiAbs n : ℝ)) ^ (n i - 1)) (Finset.mem_univ i₀)]
    have hfactor_pos : 0 < ((n i₀ : ℝ) / (multiAbs n : ℝ)) ^ (n i₀ - 1) :=
      pow_pos (div_pos (Nat.cast_pos.mpr (hn_pos i₀)) hS_pos) _
    have hfactor_lt : ((n i₀ : ℝ) / (multiAbs n : ℝ)) ^ (n i₀ - 1) < 1 :=
      pow_lt_one₀ (by positivity) (hlt_one i₀) (by omega)
    have hrest_le :
        ∏ i ∈ Finset.univ.erase i₀, ((n i : ℝ) / (multiAbs n : ℝ)) ^ (n i - 1) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ ↦ pow_nonneg (by positivity) _)
        (fun i _ ↦ pow_le_one₀ (by positivity) (hlt_one i).le)
    calc
      ((n i₀ : ℝ) / (multiAbs n : ℝ)) ^ (n i₀ - 1) *
          ∏ i ∈ Finset.univ.erase i₀, ((n i : ℝ) / (multiAbs n : ℝ)) ^ (n i - 1)
        ≤ ((n i₀ : ℝ) / (multiAbs n : ℝ)) ^ (n i₀ - 1) * 1 :=
          mul_le_mul_of_nonneg_left hrest_le hfactor_pos.le
      _ < 1 := by simpa using hfactor_lt
  calc
    (∏ i : Fin N, ((n i : ℝ) / (multiAbs n : ℝ))) *
        (∏ i : Fin N, ((n i : ℝ) / (multiAbs n : ℝ)) ^ (n i - 1))
      < (∏ i : Fin N, ((n i : ℝ) / (multiAbs n : ℝ))) * 1 :=
        mul_lt_mul_of_pos_left hB_lt hA_pos
    _ = ∏ i : Fin N, ((n i : ℝ) / (multiAbs n : ℝ)) := mul_one _
    _ ≤ ((N : ℝ)⁻¹) ^ N := hA_le

/-- Strict supremum gap `monomialBallSup n < monomialBallSup (oneMultiIndex N)` for `N ≥ 2` and
any multi-index `n` with `1 ≤ n i` for all `i` and `2 ≤ n i₀` for some `i₀`. -/
theorem monomialBallSup_lt_oneMultiIndex {N : ℕ} (hN : 2 ≤ N) {n : Fin N → ℕ}
    (hn_pos : ∀ i, 1 ≤ n i) (hn_two : ∃ i, 2 ≤ n i) :
    monomialBallSup n < monomialBallSup (oneMultiIndex N) := by
  rw [monomialBallSup_def, monomialBallSup_def]
  exact Real.sqrt_lt_sqrt (monomialBallSupSq_nonneg n)
    (monomialBallSupSq_lt_oneMultiIndex hN hn_pos hn_two)

end BallSupGap

/-! ### Evaluation Functional Intertwining `M_z` Beyond `monomialBallSup n` -/

section EvaluationFunctional

/-- For `N ≥ 2`, `α > -1`, and a multi-index `n` with `1 ≤ n i` for all `i` and `2 ≤ n i₀` for
some `i₀`, there exist a scalar `lam` with `monomialBallSup n < ‖lam‖` and a nonzero continuous
linear functional `φ` on `Complex.WeightedBallBergmanSpace N α` satisfying
`φ (mulZOp N α u) = lam * φ u` for all `u`. -/
theorem exists_eval_functional_mulZOp_eigenvalue_gt_sup {N : ℕ} (hN : 2 ≤ N) {α : ℝ}
    (hα : -1 < α) {n : Fin N → ℕ} (hn_pos : ∀ i, 1 ≤ n i) (hn_two : ∃ i, 2 ≤ n i) :
    ∃ (lam : ℂ) (φ : Complex.WeightedBallBergmanSpace N α →L[ℂ] ℂ),
      φ ≠ 0 ∧ monomialBallSup n < ‖lam‖ ∧ ∀ u, φ (mulZOp N α u) = lam * φ u := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgap : monomialBallSup n < monomialBallSup (oneMultiIndex N) :=
    monomialBallSup_lt_oneMultiIndex hN hn_pos hn_two
  have hRn_nonneg : 0 ≤ monomialBallSup n := monomialBallSup_nonneg n
  have hR1_pos : 0 < monomialBallSup (oneMultiIndex N) := lt_of_le_of_lt hRn_nonneg hgap
  set q : ℝ := monomialBallSup n / monomialBallSup (oneMultiIndex N)
  have hq_nonneg : 0 ≤ q := div_nonneg hRn_nonneg hR1_pos.le
  have hq_lt_one : q < 1 := (div_lt_one hR1_pos).mpr hgap
  have hinv_pos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr hN_pos
  have hqroot_nonneg : 0 ≤ q ^ (N : ℝ)⁻¹ := Real.rpow_nonneg hq_nonneg _
  have hqroot_lt_one : q ^ (N : ℝ)⁻¹ < 1 := Real.rpow_lt_one hq_nonneg hq_lt_one hinv_pos
  set r : ℝ := (q ^ (N : ℝ)⁻¹ + 1) / 2 with hr_def
  have hr_pos : 0 < r := by linarith only [hqroot_nonneg, hr_def]
  have hr_lt_one : r < 1 := by linarith only [hqroot_lt_one, hr_def]
  have hqroot_lt_r : q ^ (N : ℝ)⁻¹ < r := by linarith only [hqroot_lt_one, hr_def]
  have hq_lt_rpow : q < r ^ N := by
    have hpow := pow_lt_pow_left₀ hqroot_lt_r hqroot_nonneg (by omega : N ≠ 0)
    have hqpow : (q ^ (N : ℝ)⁻¹) ^ N = q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_nonneg, inv_mul_cancel₀ hN_pos.ne',
        Real.rpow_one]
    rwa [hqpow] at hpow
  have hRn_lt : monomialBallSup n < r ^ N * monomialBallSup (oneMultiIndex N) := by
    have hmul := mul_lt_mul_of_pos_right hq_lt_rpow hR1_pos
    rwa [div_mul_cancel₀ _ hR1_pos.ne'] at hmul
  set w : EuclideanSpace ℂ (Fin N) :=
    WithLp.toLp 2 (fun _ : Fin N ↦ (((r / Real.sqrt (N : ℝ)) : ℝ) : ℂ))
  have hwi_norm : ∀ i : Fin N, ‖w i‖ = r / Real.sqrt (N : ℝ) := fun i ↦ by
    have hnonneg : 0 ≤ r / Real.sqrt (N : ℝ) := div_nonneg hr_pos.le (Real.sqrt_nonneg _)
    change ‖(((r / Real.sqrt (N : ℝ)) : ℝ) : ℂ)‖ = r / Real.sqrt (N : ℝ)
    rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
  have hw_ball : w ∈ Complex.unitBall N := by
    rw [Complex.unitBall_def, Metric.mem_ball, dist_zero_right]
    have hsq : ‖w‖ ^ 2 = r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp_rw [hwi_norm, div_pow, Real.sq_sqrt hN_pos.le, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN_pos.ne']
    have hnorm : ‖w‖ = r := (sq_eq_sq₀ (norm_nonneg w) hr_pos.le).mp hsq
    exact hnorm.trans_lt hr_lt_one
  have hprod_norm : ‖∏ i : Fin N, w i‖ = r ^ N * monomialBallSup (oneMultiIndex N) := by
    have hsq : ‖∏ i : Fin N, w i‖ ^ 2 = (r ^ N * monomialBallSup (oneMultiIndex N)) ^ 2 := by
      calc
        ‖∏ i : Fin N, w i‖ ^ 2 = ∏ i : Fin N, ‖w i‖ ^ 2 := by
          rw [norm_prod, ← Finset.prod_pow]
        _ = ∏ _i : Fin N, (r ^ 2 / (N : ℝ)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [hwi_norm, div_pow, Real.sq_sqrt hN_pos.le]
        _ = (r ^ 2 / (N : ℝ)) ^ N := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = (r ^ N) ^ 2 * ((N : ℝ)⁻¹) ^ N := by
          rw [div_eq_mul_inv, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 N]
        _ = (r ^ N) ^ 2 * monomialBallSupSq (oneMultiIndex N) := by
          rw [monomialBallSupSq_oneMultiIndex hN1]
        _ = (r ^ N * monomialBallSup (oneMultiIndex N)) ^ 2 := by
          rw [mul_pow, monomialBallSup_def, Real.sq_sqrt (monomialBallSupSq_nonneg _)]
    have hrhs_nonneg : 0 ≤ r ^ N * monomialBallSup (oneMultiIndex N) :=
      mul_nonneg (pow_nonneg hr_pos.le N) hR1_pos.le
    exact (sq_eq_sq₀ (norm_nonneg _) hrhs_nonneg).mp hsq
  refine ⟨∏ i : Fin N, w i, Complex.WeightedBallBergmanSpace.evalCLM hα ⟨w, hw_ball⟩, ?_, ?_, ?_⟩
  · intro hφ0
    have h1 := congr_arg (fun T : Complex.WeightedBallBergmanSpace N α →L[ℂ] ℂ ↦
      T (monomialElement hα 0)) hφ0
    rw [Complex.WeightedBallBergmanSpace.evalCLM_apply,
      representative_monomialElement hα 0 hw_ball] at h1
    simp at h1
  · rw [hprod_norm]
    exact hRn_lt
  · intro u
    rw [Complex.WeightedBallBergmanSpace.evalCLM_apply,
      Complex.WeightedBallBergmanSpace.evalCLM_apply,
      representative_mulZOp u hw_ball]

end EvaluationFunctional

/-! ### Strong Intertwining Obstruction -/

section IntertwiningObstruction

/-- Strong intertwining obstruction: for `N ≥ 2`, `α > -1`, and `n` with `1 ≤ n i` for all `i`
and `2 ≤ n i₀` for some `i₀`, no bounded operator `X` with dense range can intertwine
`mulMonomialOp n` with `directSumMulZOp α n`. -/
theorem no_denseRange_intertwiner_mulMonomialOp_to_directSumMulZOp {N : ℕ} (hN : 2 ≤ N)
    {α : ℝ} (hα : -1 < α) {n : Fin N → ℕ} (hn_pos : ∀ i, 1 ≤ n i) (hn_two : ∃ i, 2 ≤ n i)
    (X : Complex.WeightedBallBergmanSpace N α →L[ℂ] DirectSumBergmanSpace α n)
    (hX : DenseRange X) :
    X.comp (mulMonomialOp n) ≠ (directSumMulZOp α n).comp X := by
  intro hcomp
  rcases exists_eval_functional_mulZOp_eigenvalue_gt_sup hN hα hn_pos hn_two with
    ⟨lam, φ, hφ_ne, hlam_gt, hφ_mul⟩
  have hprod_pos : 0 < ∏ i : Fin N, n i := Finset.prod_pos fun i _ ↦ hn_pos i
  let r₀ : Fin (∏ i : Fin N, n i) := ⟨0, hprod_pos⟩
  let proj : DirectSumBergmanSpace α n →L[ℂ] Complex.WeightedBallBergmanSpace N α :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ WithLp.ofLp v r₀
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      (fun v ↦ by
        rw [one_mul]
        exact PiLp.norm_apply_le v r₀)
  let ψ : DirectSumBergmanSpace α n →L[ℂ] ℂ := φ.comp proj
  let L : Complex.WeightedBallBergmanSpace N α →L[ℂ] ℂ := ψ.comp X
  have hψ_ne : ψ ≠ 0 := by
    intro hψ0
    apply hφ_ne
    ext u
    have h1 := congr_arg (fun T : DirectSumBergmanSpace α n →L[ℂ] ℂ ↦
      T (WithLp.toLp 2 (fun _ ↦ u))) hψ0
    exact h1
  have hL_ne : L ≠ 0 := by
    intro hL0
    apply hψ_ne
    ext v
    have hEq : (ψ : DirectSumBergmanSpace α n → ℂ) = fun _ ↦ 0 :=
      hX.equalizer ψ.continuous continuous_const (funext fun u ↦ by
        have h1 := congr_arg (fun T : Complex.WeightedBallBergmanSpace N α →L[ℂ] ℂ ↦ T u) hL0
        simpa [L] using h1)
    exact congr_fun hEq v
  have hL_comp : L.comp (mulMonomialOp n) = lam • L := by
    ext u
    have hXu := congr_arg
      (fun T : Complex.WeightedBallBergmanSpace N α →L[ℂ] DirectSumBergmanSpace α n ↦ T u) hcomp
    dsimp only [ContinuousLinearMap.comp_apply] at hXu
    change φ (WithLp.ofLp (X (mulMonomialOp n u)) r₀) = lam * φ (WithLp.ofLp (X u) r₀)
    rw [hXu, directSumMulZOp_apply, hφ_mul]
  have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL_ne
  have hnorm_le : ‖lam‖ * ‖L‖ ≤ monomialBallSup n * ‖L‖ := by
    calc
      ‖lam‖ * ‖L‖ = ‖lam • L‖ := (norm_smul lam L).symm
      _ = ‖L.comp (mulMonomialOp n)‖ := by rw [← hL_comp]
      _ ≤ ‖L‖ * ‖mulMonomialOp (N := N) (α := α) n‖ :=
        ContinuousLinearMap.opNorm_comp_le L (mulMonomialOp n)
      _ ≤ ‖L‖ * monomialBallSup n :=
        mul_le_mul_of_nonneg_left (norm_mulMonomialOp_le n) (norm_nonneg L)
      _ = monomialBallSup n * ‖L‖ := mul_comm _ _
  have hlam_le : ‖lam‖ ≤ monomialBallSup n := le_of_mul_le_mul_right hnorm_le hL_pos
  exact not_le_of_gt hlam_gt hlam_le

end IntertwiningObstruction

/-! ### Main Refutation of Theorem 1 and Non-Vacuity Witness -/

section MainRefutation

/-- Refutation of Theorem 1 (`similarity.tex:92-94`, `arXiv:2102.03576`): for `N ≥ 2`, `α > -1`,
and any multi-index `n` with `1 ≤ n i` for all `i` and `2 ≤ n i₀` for some `i₀`, the operator
`M_{z^n}` on `Complex.WeightedBallBergmanSpace N α` is not quasi-similar to
`⨁_1^{∏ n_i} M_z`. -/
theorem not_quasiSimilar_mulMonomialOp_directSumMulZOp {N : ℕ} (hN : 2 ≤ N)
    {α : ℝ} (hα : -1 < α) {n : Fin N → ℕ} (hn_pos : ∀ i, 1 ≤ n i) (hn_two : ∃ i, 2 ≤ n i) :
    ¬ QuasiSimilar (mulMonomialOp (N := N) (α := α) n) (directSumMulZOp α n) := by
  intro hqs
  rw [quasiSimilar_iff] at hqs
  rcases hqs with ⟨X, _Y, hX, _hY, hXS, _hSY⟩
  rw [quasiInvertible_iff] at hX
  exact no_denseRange_intertwiner_mulMonomialOp_to_directSumMulZOp hN hα hn_pos hn_two X hX.2 hXS

/-- Non-vacuity witness showing that the standing hypotheses of the disproof hold jointly on the
genuine nontrivial Hilbert space `Complex.WeightedBallBergmanSpace 2 0` with `n = ![2, 1]`. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (N : ℕ) (α : ℝ) (n : Fin N → ℕ),
      2 ≤ N ∧ -1 < α ∧ (∀ i, 1 ≤ n i) ∧ (∃ i, 2 ≤ n i) ∧
      Nontrivial (Complex.WeightedBallBergmanSpace N α) ∧
      ¬ QuasiSimilar (mulMonomialOp (N := N) (α := α) n) (directSumMulZOp α n) := by
  have hα : (-1 : ℝ) < 0 := by norm_num
  let n : Fin 2 → ℕ := ![2, 1]
  have hn_pos : ∀ i : Fin 2, 1 ≤ n i := Fin.forall_fin_two.mpr ⟨by norm_num [n], by norm_num [n]⟩
  have hn_two : ∃ i : Fin 2, 2 ≤ n i := ⟨0, by norm_num [n]⟩
  have hnt : Nontrivial (Complex.WeightedBallBergmanSpace 2 0) := by
    refine ⟨⟨monomialElement hα 0, 0, fun h ↦ ?_⟩⟩
    have h0mem : (0 : EuclideanSpace ℂ (Fin 2)) ∈ Complex.unitBall 2 := by
      rw [Complex.unitBall_def, Metric.mem_ball, dist_self]
      exact zero_lt_one
    have hrep := congr_arg
      (fun u : Complex.WeightedBallBergmanSpace 2 0 ↦
        Complex.WeightedBallBergmanSpace.representative u 0) h
    rw [representative_monomialElement hα 0 h0mem,
      Complex.WeightedBallBergmanSpace.representative_zero h0mem] at hrep
    simp at hrep
  exact ⟨2, 0, n, le_rfl, hα, hn_pos, hn_two, hnt,
    not_quasiSimilar_mulMonomialOp_directSumMulZOp le_rfl hα hn_pos hn_two⟩

end MainRefutation

end Papers.arxiv_2102_03576
