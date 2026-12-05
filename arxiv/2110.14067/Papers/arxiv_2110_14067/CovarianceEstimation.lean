/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyi Zhang, Efstathios Paparoditis,
   Dimitris N. Politis, "Simultaneous statistical inference for second order parameters of time
   series under weak conditions", arXiv:2110.14067, https://arxiv.org/abs/2110.14067, DOI:
   https://doi.org/10.1214/24-aos2439. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_14067.ExponentConditions
public import Papers.arxiv_2110_14067.LagWindowKernel
public import Papers.arxiv_2110_14067.MediumRangeDependence
public import Papers.arxiv_2110_14067.OrderInProbability

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Lag-Window Covariance Matrix Estimation for Medium Range Dependent Processes

Formalizes `lagWindowCovMatrix` (symmetry, positive semidefiniteness, pathwise measurability), Schur
lag-window bilinear bounds over `Finset ℤ` and `Finset ℕ`, uniform max-entry stochastic convergence
rates between `lagWindowCovMatrix` and `normalizedSumCovMatrix` for medium range dependent arrays
and centered quadratic linear combinations of short-range dependent sequences, and $o_p(1)$
consistency under polynomial bandwidth $k_T = T^{4 \alpha \mathcal{B}}$ when $\alpha > 9 / 4$.

## Main declarations

* `Papers.«arxiv-2110.14067».lagWindowCovMatrix`, `measurable_lagWindowCovMatrix_apply`,
  `IsLagWindowKernel.isHermitian_lagWindowCovMatrix`,
  `IsLagWindowKernel.posSemidef_lagWindowCovMatrix`
* `Papers.«arxiv-2110.14067».abs_sum_kernel_mul_le`, `abs_sum_nat_kernel_mul_le`
* `Papers.«arxiv-2110.14067».lagWindowCovMatrix_sub_normalizedSumCovMatrix_isBigOProb_of_mrd`,
  `lagWindowCovMatrix_sub_normalizedSumCovMatrix_isBigOProb`
* `Papers.«arxiv-2110.14067».tendsto_covEstRate_zero`,
  `lagWindowCovMatrix_sub_normalizedSumCovMatrix_isLittleOProb`

## Source correspondence

Corresponds to `Arxiv.tex` (`arXiv:2110.14067`): Lemma 3
(`\label{lemma.covariance}`, `\label{eq.cov_converge}`, `Arxiv.tex:418-438`, proof `1507-1598`),
bandwidth consistency (`Arxiv.tex:439-443`), and kernel bilinear bounds (`Arxiv.tex:1836`,
`1905-1907`, `1955-1956`, `2300-2310`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_14067

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal Matrix NNReal ProbabilityTheory Topology

/-! ### Lag-Window Sample Covariance Matrix -/

/-- Lag-window sample covariance matrix $\widehat{S}_{j_1, j_2} = T^{-1} \sum_{i_1, i_2 = 1}^T
Z_{i_1, j_1} Z_{i_2, j_2} K((i_1 - i_2) / k)$. -/
noncomputable def lagWindowCovMatrix {ι : Type*} (K : ℝ → ℝ) (k : ℝ) (Z : ℤ → ι → ℝ)
    (T : ℕ) : Matrix ι ι ℝ :=
  Matrix.of fun j₁ j₂ ↦ (T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (1 : ℤ) (T : ℤ),
    ∑ i₂ ∈ Finset.Icc (1 : ℤ) (T : ℤ), Z i₁ j₁ * Z i₂ j₂ * K (((i₁ : ℝ) - (i₂ : ℝ)) / k)

lemma lagWindowCovMatrix_def {ι : Type*} (K : ℝ → ℝ) (k : ℝ) (Z : ℤ → ι → ℝ) (T : ℕ) :
    lagWindowCovMatrix K k Z T = Matrix.of fun j₁ j₂ ↦ (T : ℝ)⁻¹ *
      ∑ i₁ ∈ Finset.Icc (1 : ℤ) (T : ℤ), ∑ i₂ ∈ Finset.Icc (1 : ℤ) (T : ℤ),
        Z i₁ j₁ * Z i₂ j₂ * K (((i₁ : ℝ) - (i₂ : ℝ)) / k) := by rfl

@[simp, grind =]
lemma lagWindowCovMatrix_apply {ι : Type*} (K : ℝ → ℝ) (k : ℝ) (Z : ℤ → ι → ℝ) (T : ℕ)
    (j₁ j₂ : ι) : lagWindowCovMatrix K k Z T j₁ j₂ = (T : ℝ)⁻¹ *
      ∑ i₁ ∈ Finset.Icc (1 : ℤ) (T : ℤ), ∑ i₂ ∈ Finset.Icc (1 : ℤ) (T : ℤ),
        Z i₁ j₁ * Z i₂ j₂ * K (((i₁ : ℝ) - (i₂ : ℝ)) / k) := by rfl

/-- Entrywise measurability of `ω ↦ lagWindowCovMatrix K k (fun i r ↦ Z i r ω) T j₁ j₂` whenever
`Z i j₁` and `Z i j₂` are measurable for `1 ≤ i ≤ T`. -/
theorem measurable_lagWindowCovMatrix_apply {Ω ι : Type*} [MeasurableSpace Ω]
    (K : ℝ → ℝ) (k : ℝ) {Z : ℤ → ι → Ω → ℝ} (T : ℕ) (j₁ j₂ : ι)
    (hZ₁ : ∀ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), Measurable (Z i j₁))
    (hZ₂ : ∀ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), Measurable (Z i j₂)) :
    Measurable (fun ω ↦ lagWindowCovMatrix K k (fun i r ↦ Z i r ω) T j₁ j₂) := by
  simp only [lagWindowCovMatrix_apply]
  exact measurable_const.mul (Finset.measurable_sum _ fun i₁ hi₁ ↦
    Finset.measurable_sum _ fun i₂ hi₂ ↦ ((hZ₁ i₁ hi₁).mul (hZ₂ i₂ hi₂)).mul measurable_const)

/-- Symmetry (`Matrix.IsHermitian`) of `lagWindowCovMatrix K k Z T` for a lag-window kernel `K`. -/
theorem IsLagWindowKernel.isHermitian_lagWindowCovMatrix {ι : Type*} {K : ℝ → ℝ}
    (hK : IsLagWindowKernel K) (k : ℝ) (Z : ℤ → ι → ℝ) (T : ℕ) :
    (lagWindowCovMatrix K k Z T).IsHermitian := by
  ext j₁ j₂; simp only [Matrix.conjTranspose_apply, star_trivial, lagWindowCovMatrix_apply]
  congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [show ((i₂ : ℝ) - (i₁ : ℝ)) / k = -(((i₁ : ℝ) - (i₂ : ℝ)) / k) by ring, hK.symm]; ring

/-- Positive semidefiniteness of `lagWindowCovMatrix K k Z T` for any lag-window kernel `K`. -/
theorem IsLagWindowKernel.posSemidef_lagWindowCovMatrix {ι : Type*} [Finite ι] {K : ℝ → ℝ}
    (hK : IsLagWindowKernel K) (k : ℝ) (Z : ℤ → ι → ℝ) (T : ℕ) :
    (lagWindowCovMatrix K k Z T).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let M : Matrix (Fin T) ι ℝ := Matrix.of fun s j ↦ Z ((s.1 : ℤ) + 1) j
  have hbij (f : ℤ → ℝ) : ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), f i = ∑ s : Fin T, f ((s.1 : ℤ) + 1) :=
    (Finset.sum_bij (fun (s : Fin T) _ ↦ (s.1 : ℤ) + 1)
      (fun _ _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun i hi ↦ ⟨⟨(i - 1).toNat, by rw [Finset.mem_Icc] at hi; omega⟩, Finset.mem_univ _,
        by rw [Finset.mem_Icc] at hi; dsimp only; omega⟩) (fun _ _ ↦ rfl)).symm
  have hmat : lagWindowCovMatrix K k Z T = (T : ℝ)⁻¹ • (Mᴴ * kernelMatrix K k T * M) := by
    ext j₁ j₂; simp only [lagWindowCovMatrix_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply,
      kernelMatrix_apply, M]
    congr 1; rw [hbij]; simp_rw [hbij, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [show ((((s.1 : ℤ) + 1 : ℤ) : ℝ) - (((t.1 : ℤ) + 1 : ℤ) : ℝ)) / k =
      ((s.1 : ℝ) - (t.1 : ℝ)) / k by push_cast; ring]; ring
  have hpsd := (hK.posSemidef_kernelMatrix k T).conjTranspose_mul_mul_same M
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd ⊢
  refine ⟨hK.isHermitian_lagWindowCovMatrix k Z T, fun x ↦ ?_⟩
  rw [hmat, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T)) (hpsd.2 x)

/-! ### Schur Lag-Window Bilinear Bounds -/

/-- Schur Cauchy–Schwarz bilinear bound for a lag-window kernel over arbitrary finite subsets
`S₁ S₂ : Finset ℤ` and bandwidth `k > 0`. -/
theorem abs_sum_kernel_mul_le {K : ℝ → ℝ} (hK : IsLagWindowKernel K) {k : ℝ} (hk : 0 < k)
    (S₁ S₂ : Finset ℤ) (u w : ℤ → ℝ) :
    |∑ i₁ ∈ S₁, ∑ i₂ ∈ S₂, K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * u i₁ * w i₂| ≤
      (2 * ∑' s : ℕ, K ((s : ℝ) / k)) * Real.sqrt (∑ i₁ ∈ S₁, (u i₁) ^ 2) *
        Real.sqrt (∑ i₂ ∈ S₂, (w i₂) ^ 2) := by
  let B : ℝ := 2 * ∑' s : ℕ, K ((s : ℝ) / k)
  have hB_nn : 0 ≤ B := mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ hK.nonneg _)
  have habs : |∑ i₁ ∈ S₁, ∑ i₂ ∈ S₂, K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * u i₁ * w i₂| ≤
      ∑ p ∈ S₁ ×ˢ S₂, (Real.sqrt (K (((p.1 : ℝ) - (p.2 : ℝ)) / k)) * |u p.1|) *
        (Real.sqrt (K (((p.1 : ℝ) - (p.2 : ℝ)) / k)) * |w p.2|) := by
    refine (Finset.abs_sum_le_sum_abs _ S₁).trans
      ((Finset.sum_le_sum fun i₁ _ ↦ Finset.abs_sum_le_sum_abs _ S₂).trans ?_)
    rw [← Finset.sum_product']; refine Finset.sum_le_sum fun p _ ↦ le_of_eq ?_
    set r : ℝ := K (((p.1 : ℝ) - (p.2 : ℝ)) / k)
    rw [abs_mul, abs_mul, abs_of_nonneg (hK.nonneg _), ← Real.mul_self_sqrt (hK.nonneg _)]; ring
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (S₁ ×ˢ S₂)
    (fun p ↦ Real.sqrt (K (((p.1 : ℝ) - (p.2 : ℝ)) / k)) * |u p.1|)
    (fun p ↦ Real.sqrt (K (((p.1 : ℝ) - (p.2 : ℝ)) / k)) * |w p.2|)
  have hsq (U V : Finset ℤ) (v : ℤ → ℝ) :
      ∑ a ∈ U, ∑ b ∈ V, (Real.sqrt (K (((a : ℝ) - (b : ℝ)) / k)) * |v a|) ^ 2 ≤
        B * ∑ a ∈ U, (v a) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a _ ↦ ?_
    have hrew : ∑ b ∈ V, (Real.sqrt (K (((a : ℝ) - (b : ℝ)) / k)) * |v a|) ^ 2 =
        (v a) ^ 2 * ∑ b ∈ V, K (((a : ℝ) - (b : ℝ)) / k) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hK.nonneg _), sq_abs, mul_comm]
    rw [hrew, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hK.sum_div_le_two_mul_tsum hk V a) (sq_nonneg _)
  have hsq₁ : ∑ p ∈ S₁ ×ˢ S₂, (Real.sqrt (K (((p.1 : ℝ) - (p.2 : ℝ)) / k)) * |u p.1|) ^ 2 ≤
      B * ∑ i₁ ∈ S₁, (u i₁) ^ 2 := by rw [Finset.sum_product]; exact hsq S₁ S₂ u
  have hsq₂ : ∑ p ∈ S₁ ×ˢ S₂, (Real.sqrt (K (((p.1 : ℝ) - (p.2 : ℝ)) / k)) * |w p.2|) ^ 2 ≤
      B * ∑ i₂ ∈ S₂, (w i₂) ^ 2 := by
    rw [Finset.sum_product_right]; refine (Finset.sum_congr rfl fun i₂ _ ↦
      Finset.sum_congr rfl fun i₁ _ ↦ ?_).trans_le (hsq S₂ S₁ w)
    rw [show ((i₁ : ℝ) - (i₂ : ℝ)) / k = -(((i₂ : ℝ) - (i₁ : ℝ)) / k) by ring, hK.symm]
  refine (habs.trans hcs).trans ((mul_le_mul (Real.sqrt_le_sqrt hsq₁) (Real.sqrt_le_sqrt hsq₂)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [Real.sqrt_mul hB_nn, Real.sqrt_mul hB_nn, mul_mul_mul_comm, Real.mul_self_sqrt hB_nn,
    ← mul_assoc]

/-- Natural-number companion of `abs_sum_kernel_mul_le` over finite subsets `S₁ S₂ : Finset ℕ`. -/
theorem abs_sum_nat_kernel_mul_le {K : ℝ → ℝ} (hK : IsLagWindowKernel K) {k : ℝ} (hk : 0 < k)
    (S₁ S₂ : Finset ℕ) (u w : ℕ → ℝ) :
    |∑ i₁ ∈ S₁, ∑ i₂ ∈ S₂, K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * u i₁ * w i₂| ≤
      (2 * ∑' s : ℕ, K ((s : ℝ) / k)) * Real.sqrt (∑ i₁ ∈ S₁, (u i₁) ^ 2) *
        Real.sqrt (∑ i₂ ∈ S₂, (w i₂) ^ 2) := by
  have hinj : Function.Injective (Nat.cast : ℕ → ℤ) := Nat.cast_injective
  have hmain := abs_sum_kernel_mul_le hK hk (S₁.image (Nat.cast : ℕ → ℤ))
    (S₂.image (Nat.cast : ℕ → ℤ)) (fun z ↦ u z.toNat) (fun z ↦ w z.toNat)
  have hsum : ∑ z₁ ∈ S₁.image (Nat.cast : ℕ → ℤ), ∑ z₂ ∈ S₂.image (Nat.cast : ℕ → ℤ),
        K (((z₁ : ℝ) - (z₂ : ℝ)) / k) * u z₁.toNat * w z₂.toNat =
      ∑ i₁ ∈ S₁, ∑ i₂ ∈ S₂, K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * u i₁ * w i₂ := by
    rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h]; simp
  have hsq (S : Finset ℕ) (v : ℕ → ℝ) :
      ∑ z ∈ S.image (Nat.cast : ℕ → ℤ), (v z.toNat) ^ 2 = ∑ i ∈ S, (v i) ^ 2 := by
    rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h]; simp
  rwa [hsum, hsq S₁ u, hsq S₂ w] at hmain

/-! ### Lag-Window Covariance Matrix Rate and Consistency -/

private lemma card_Icc_one_add_le (T s : ℕ) : (Finset.Icc (1 + (s : ℤ)) (T : ℤ)).card ≤ T := by
  rw [Int.card_Icc]; omega

private lemma sum_Icc_mul_kernel_eq_diag_add_offDiag {K : ℝ → ℝ} (hK_symm : ∀ x, K (-x) = K x)
    (k : ℝ) (T : ℕ) (A : ℤ → ℤ → ℝ) :
    ∑ i₁ ∈ Finset.Icc (1 : ℤ) (T : ℤ), ∑ i₂ ∈ Finset.Icc (1 : ℤ) (T : ℤ),
        A i₁ i₂ * K (((i₁ : ℝ) - (i₂ : ℝ)) / k) =
      ∑ s ∈ Finset.range T, K ((s : ℝ) / k) *
        (∑ i ∈ Finset.Icc (1 + (s : ℤ)) (T : ℤ), A i (i - (s : ℤ))) +
      ∑ s ∈ (Finset.range T).erase 0, K ((s : ℝ) / k) *
        (∑ i ∈ Finset.Icc (1 + (s : ℤ)) (T : ℤ), A (i - (s : ℤ)) i) := by
  set S : Finset ℤ := Finset.Icc (1 : ℤ) (T : ℤ)
  rw [← Finset.sum_product', ← Finset.sum_filter_add_sum_filter_not (S ×ˢ S) (fun p ↦ p.2 ≤ p.1)]
  congr 1
  · simp_rw [Finset.mul_sum]; symm
    rw [Finset.sum_sigma' (Finset.range T) (fun s ↦ Finset.Icc (1 + (s : ℤ)) (T : ℤ))
      (fun s i ↦ K ((s : ℝ) / k) * A i (i - (s : ℤ)))]
    refine Finset.sum_bij (fun x _ ↦ (x.2, x.2 - (x.1 : ℤ))) (fun x hx ↦ ?_)
      (fun x₁ _ x₂ _ hab ↦ ?_) (fun p hp ↦ ?_) (fun x _ ↦ ?_)
    · simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc] at hx ⊢; omega
    · simp only [Prod.mk.injEq] at hab; exact Sigma.ext (by omega) (heq_of_eq hab.1)
    · simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      exact ⟨⟨(p.1 - p.2).toNat, p.1⟩,
        by simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]; omega,
        Prod.ext rfl (by dsimp only; omega)⟩
    · rw [show ((x.2 : ℝ) - ((x.2 - (x.1 : ℤ) : ℤ) : ℝ)) / k = (x.1 : ℝ) / k by
        push_cast; ring, mul_comm]
  · simp_rw [Finset.mul_sum]; symm
    rw [Finset.sum_sigma' ((Finset.range T).erase 0) (fun s ↦ Finset.Icc (1 + (s : ℤ)) (T : ℤ))
      (fun s i ↦ K ((s : ℝ) / k) * A (i - (s : ℤ)) i)]
    refine Finset.sum_bij (fun x _ ↦ (x.2 - (x.1 : ℤ), x.2)) (fun x hx ↦ ?_)
      (fun x₁ _ x₂ _ hab ↦ ?_) (fun p hp ↦ ?_) (fun x _ ↦ ?_)
    · simp only [S, Finset.mem_sigma, Finset.mem_erase, Finset.mem_range, Finset.mem_filter,
        Finset.mem_product, Finset.mem_Icc] at hx ⊢; omega
    · simp only [Prod.mk.injEq] at hab; exact Sigma.ext (by omega) (heq_of_eq hab.2)
    · simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      exact ⟨⟨(p.2 - p.1).toNat, p.2⟩,
        by simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega,
        Prod.ext (by dsimp only; omega) rfl⟩
    · rw [show (((x.2 - (x.1 : ℤ) : ℤ) : ℝ) - (x.2 : ℝ)) / k = -((x.1 : ℝ) / k) by
        push_cast; ring, hK_symm, mul_comm]

private lemma abs_bias_lagWindowCov_le {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {K : ℝ → ℝ} (hK : IsLagWindowKernel K) {α k B : ℝ} (hα : 2 < α) (hB_nn : 0 ≤ B)
    {Z : ℤ → ι → Ω → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hcov : ∀ (i₁ i₂ : ℤ) (j₁ j₂ : ι), i₁ < i₂ →
      (1 + ((i₂ - i₁ : ℤ) : ℝ)) ^ (α - 1) * |∫ ω, Z i₁ j₁ ω * Z i₂ j₂ ω ∂P| ≤ B) (j₁ j₂ : ι) :
    |(T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (1 : ℤ) (T : ℤ), ∑ i₂ ∈ Finset.Icc (1 : ℤ) (T : ℤ),
        (∫ ω, Z i₁ j₁ ω * Z i₂ j₂ ω ∂P) * (K (((i₁ : ℝ) - (i₂ : ℝ)) / k) - 1)| ≤
      2 * B * ∑' l : ℕ, (1 - K ((l : ℝ) / k)) / (1 + (l : ℝ)) ^ (α - 1) := by
  have hsum := hK.summable_sub_div_rpow hα k
  have hdiag_le (U : Finset ℕ) (r₁ r₂ : ι) :
      |∑ s ∈ U, (K ((s : ℝ) / k) - 1) *
          ∑ i ∈ Finset.Icc (1 + (s : ℤ)) (T : ℤ), ∫ ω, Z (i - (s : ℤ)) r₁ ω * Z i r₂ ω ∂P| ≤
        (T : ℝ) * B * ∑' l : ℕ, (1 - K ((l : ℝ) / k)) / (1 + (l : ℝ)) ^ (α - 1) := by
    refine (Finset.abs_sum_le_sum_abs _ U).trans ((Finset.sum_le_sum
      (g := fun s : ℕ ↦ (T : ℝ) * B * ((1 - K ((s : ℝ) / k)) / (1 + (s : ℝ)) ^ (α - 1)))
      fun s _ ↦ ?_).trans ?_)
    · rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr (hK.le_one _)), neg_sub]
      rcases s with _ | n
      · simp [hK.at_zero]
      · have hstep : |∑ i ∈ Finset.Icc (1 + ((n + 1 : ℕ) : ℤ)) (T : ℤ),
            ∫ ω, Z (i - ((n + 1 : ℕ) : ℤ)) r₁ ω * Z i r₂ ω ∂P| ≤
            (T : ℝ) * (B / (1 + ((n + 1 : ℕ) : ℝ)) ^ (α - 1)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
            (g := fun _ : ℤ ↦ B / (1 + ((n + 1 : ℕ) : ℝ)) ^ (α - 1)) fun i _ ↦ ?_).trans ?_)
          · rw [le_div_iff₀ (by positivity), mul_comm,
              show ((n + 1 : ℕ) : ℝ) = ((i - (i - ((n + 1 : ℕ) : ℤ)) : ℤ) : ℝ) by push_cast; ring]
            exact hcov _ i r₁ r₂ (by omega)
          · rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast card_Icc_one_add_le T (n + 1)) (div_nonneg hB_nn (by positivity))
        exact (mul_le_mul_of_nonneg_left hstep (sub_nonneg.mpr (hK.le_one _))).trans_eq (by ring)
    · rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
        (hsum.sum_le_tsum U fun l _ ↦ div_nonneg (sub_nonneg.mpr (hK.le_one _)) (by positivity))
        (mul_nonneg (Nat.cast_nonneg T) hB_nn)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  rw [sum_Icc_mul_kernel_eq_diag_add_offDiag (K := fun x ↦ K x - 1) (fun x ↦ by rw [hK.symm]) k T
    (fun i₁ i₂ ↦ ∫ ω, Z i₁ j₁ ω * Z i₂ j₂ ω ∂P),
    show ∑ s ∈ Finset.range T, (K ((s : ℝ) / k) - 1) *
        ∑ i ∈ Finset.Icc (1 + (s : ℤ)) (T : ℤ), ∫ ω, Z i j₁ ω * Z (i - (s : ℤ)) j₂ ω ∂P =
      ∑ s ∈ Finset.range T, (K ((s : ℝ) / k) - 1) *
        ∑ i ∈ Finset.Icc (1 + (s : ℤ)) (T : ℤ), ∫ ω, Z (i - (s : ℤ)) j₂ ω * Z i j₁ ω ∂P from
      Finset.sum_congr rfl fun _ _ ↦ congrArg _ (Finset.sum_congr rfl fun _ _ ↦
        integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)),
    abs_mul, abs_of_pos (inv_pos.mpr hT_pos)]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (hdiag_le _ j₂ j₁) (hdiag_le _ j₁ j₂))) (inv_nonneg.mpr hT_pos.le)).trans_eq ?_
  field_simp [hT_pos.ne']; ring

private lemma summable_shift_sub_le {δ : ℕ → ℝ} (hδ_nn : ∀ l, 0 ≤ δ l) (hδ_sum : Summable δ)
    (s : ℕ) : Summable (fun k : ℕ ↦ if s ≤ k + 1 then δ (k + 1 - s) else 0) ∧
      ∑' k : ℕ, (if s ≤ k + 1 then δ (k + 1 - s) else 0) ≤ ∑' l : ℕ, δ l := by
  have hpart (N : ℕ) :
      ∑ k ∈ Finset.range N, (if s ≤ k + 1 then δ (k + 1 - s) else 0) ≤ ∑' l : ℕ, δ l := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.sum_image (f := δ)
      (g := fun k ↦ k + 1 - s) fun a ha b hb hab ↦ by
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2; dsimp only at hab; omega]
    exact hδ_sum.sum_le_tsum _ fun _ _ ↦ hδ_nn _
  have hs := summable_of_sum_range_le (fun _ ↦ by split_ifs; exacts [hδ_nn _, le_rfl]) hpart
  exact ⟨hs, hs.tsum_le_of_sum_range_le hpart⟩

section FluctuationHelper

variable {E ι : Type*} [MeasurableSpace E] (μ : ℤ → Measure E) {gZ : ℤ → ι → (ℕ → E) → ℝ}
  (hgZ : ∀ i j, Measurable (gZ i j)) {q C₁ : ℝ} (hq : 4 ≤ q) (hC₁ : 0 ≤ C₁)
  (hmemZ : ∀ i j, MemLp (causalProcess (gZ i j) i) (ENNReal.ofReal q) (Measure.infinitePi μ) ∧
    (eLpNorm (causalProcess (gZ i j) i) (ENNReal.ofReal q) (Measure.infinitePi μ)).toReal ≤ C₁)
  {δZ : ℕ → ℝ} (hδZ_nn : ∀ l, 0 ≤ δZ l)
  (hδZ_le : ∀ i j (l : ℕ), physDepCoeff (gZ i j) μ (ENNReal.ofReal q) i (l : ℤ) ≤ δZ l)

private noncomputable def prodLagFunctional (G₁ G₂ : (ℕ → E) → ℝ) (i : ℤ) (s : ℕ) (u : ℕ → E) : ℝ :=
  G₁ u * G₂ (fun r ↦ u (r + s)) -
    ∫ ω, causalProcess G₁ i ω * causalProcess G₂ (i - (s : ℤ)) ω ∂Measure.infinitePi μ

private lemma measurable_prodLagFunctional {G₁ G₂ : (ℕ → E) → ℝ} (hG₁ : Measurable G₁)
    (hG₂ : Measurable G₂) (i : ℤ) (s : ℕ) : Measurable (prodLagFunctional μ G₁ G₂ i s) :=
  (hG₁.mul (hG₂.comp (Measurable.of_eval fun r ↦ measurable_pi_apply (r + s)))).sub measurable_const

private lemma causalProcess_prodLagFunctional (G₁ G₂ : (ℕ → E) → ℝ) (i : ℤ) (s : ℕ) (ω : ℤ → E) :
    causalProcess (prodLagFunctional μ G₁ G₂ i s) i ω =
      causalProcess G₁ i ω * causalProcess G₂ (i - (s : ℤ)) ω -
        ∫ ω', causalProcess G₁ i ω' * causalProcess G₂ (i - (s : ℤ)) ω' ∂Measure.infinitePi μ := by
  simp only [causalProcess_apply, prodLagFunctional]
  rw [show (fun r : ℕ ↦ ω (i - ((r + s : ℕ) : ℤ))) = fun r : ℕ ↦ ω (i - (s : ℤ) - (r : ℤ)) from
    funext fun r ↦ congrArg ω (by push_cast; ring)]

private noncomputable def diagLagSum (gZ : ℤ → ι → (ℕ → E) → ℝ) (T s : ℕ) (r₁ r₂ : ι)
    (ω : ℤ → E) : ℝ := ∑ i ∈ Finset.Icc (1 + (s : ℤ)) (T : ℤ),
  (causalProcess (gZ i r₁) i ω * causalProcess (gZ (i - (s : ℤ)) r₂) (i - (s : ℤ)) ω -
    ∫ ω', causalProcess (gZ i r₁) i ω' *
      causalProcess (gZ (i - (s : ℤ)) r₂) (i - (s : ℤ)) ω' ∂Measure.infinitePi μ)

private noncomputable def fluctLagWindowCov (gZ : ℤ → ι → (ℕ → E) → ℝ) (K : ℝ → ℝ) (k : ℝ)
    (T : ℕ) (j₁ j₂ : ι) (ω : ℤ → E) : ℝ :=
  (T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (1 : ℤ) (T : ℤ), ∑ i₂ ∈ Finset.Icc (1 : ℤ) (T : ℤ),
    (causalProcess (gZ i₁ j₁) i₁ ω * causalProcess (gZ i₂ j₂) i₂ ω -
      ∫ ω', causalProcess (gZ i₁ j₁) i₁ ω' * causalProcess (gZ i₂ j₂) i₂ ω' ∂Measure.infinitePi μ) *
      K (((i₁ : ℝ) - (i₂ : ℝ)) / k)

variable [∀ r, IsProbabilityMeasure (μ r)]

include hgZ hq hC₁ hmemZ hδZ_nn hδZ_le in
private lemma physDepCoeff_prodLagFunctional_le (s : ℕ) (j₁ j₂ : ι) (i : ℤ) (t : ℕ) :
    physDepCoeff (prodLagFunctional μ (gZ i j₁) (gZ (i - (s : ℤ)) j₂) i s) μ
      (ENNReal.ofReal (q / 2)) i (t : ℤ) ≤
      C₁ * δZ t + C₁ * (if s ≤ t then δZ (t - s) else 0) := by
  set P := Measure.infinitePi μ; set Q := P.prod P
  have hq0 : 0 < q := by linarith
  have hq21 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (q / 2) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ q / 2)
  let A₁ : (ℤ → E) × (ℤ → E) → ℝ := causalProcess (gZ i j₁) i ∘ Prod.fst
  let B₁ : (ℤ → E) × (ℤ → E) → ℝ := coupledCausalProcess (gZ i j₁) i (t : ℤ)
  let A₂ : (ℤ → E) × (ℤ → E) → ℝ := causalProcess (gZ (i - (s : ℤ)) j₂) (i - (s : ℤ)) ∘ Prod.fst
  let B₂ : (ℤ → E) × (ℤ → E) → ℝ :=
    coupledCausalProcess (gZ (i - (s : ℤ)) j₂) (i - (s : ℤ)) ((t : ℤ) - (s : ℤ))
  have hdiff : (fun w : (ℤ → E) × (ℤ → E) ↦
      causalProcess (prodLagFunctional μ (gZ i j₁) (gZ (i - (s : ℤ)) j₂) i s) i w.1 -
        coupledCausalProcess (prodLagFunctional μ (gZ i j₁) (gZ (i - (s : ℤ)) j₂) i s)
          i (t : ℤ) w) = (fun w ↦ (A₁ w - B₁ w) * A₂ w) + (fun w ↦ B₁ w * (A₂ w - B₂ w)) := by
    ext w; simp only [Pi.add_apply, Function.comp_apply, causalProcess_prodLagFunctional,
      coupledCausalProcess_of_nonneg _ (Int.natCast_nonneg t), A₁, B₁, A₂, B₂]
    have hterm2 : causalProcess (gZ (i - (s : ℤ)) j₂) (i - (s : ℤ))
        (Function.update w.1 (i - (t : ℤ)) (w.2 (i - (t : ℤ)))) = B₂ w := by
      by_cases hst : (s : ℤ) ≤ (t : ℤ)
      · rw [show B₂ w = _ from coupledCausalProcess_of_nonneg _ (by omega) w,
          show i - (s : ℤ) - ((t : ℤ) - (s : ℤ)) = i - (t : ℤ) by ring]
      · rw [show B₂ w = _ from coupledCausalProcess_of_lt _ (by omega) w]
        simp only [causalProcess_apply]; congr 1; ext r; exact Function.update_of_ne (by omega) _ _
    rw [hterm2]; ring
  have hP1 := eLpNorm_mul_half_le hq0
    (((hmemZ i j₁).1.comp_measurePreserving (measurePreserving_fst (μ := P) (ν := P))).sub
      (memLp_coupledCausalProcess (hgZ i j₁) (hmemZ i j₁).1 (t : ℤ)))
    ((hmemZ (i - (s : ℤ)) j₂).1.comp_measurePreserving (measurePreserving_fst (μ := P) (ν := P)))
  have hP2 := eLpNorm_mul_half_le hq0 (memLp_coupledCausalProcess (hgZ i j₁) (hmemZ i j₁).1 (t : ℤ))
    (((hmemZ (i - (s : ℤ)) j₂).1.comp_measurePreserving
      (measurePreserving_fst (μ := P) (ν := P))).sub
      (memLp_coupledCausalProcess (hgZ (i - (s : ℤ)) j₂) (hmemZ (i - (s : ℤ)) j₂).1
        ((t : ℤ) - (s : ℤ))))
  have h1_le : (eLpNorm (fun w ↦ (A₁ w - B₁ w) * A₂ w) (ENNReal.ofReal (q / 2)) Q).toReal ≤
      C₁ * δZ t := by
    have hd1 : (eLpNorm (A₁ - B₁) (ENNReal.ofReal q) Q).toReal ≤ δZ t := by
      have hd := hδZ_le i j₁ t; rwa [physDepCoeff_def] at hd
    have ha2 : (eLpNorm A₂ (ENNReal.ofReal q) Q).toReal ≤ C₁ := by
      dsimp only [A₂]; rw [eLpNorm_comp_measurePreserving
        (hmemZ (i - (s : ℤ)) j₂).1.aestronglyMeasurable (measurePreserving_fst (μ := P) (ν := P))]
      exact (hmemZ _ j₂).2
    exact (hP1.2.trans (mul_le_mul hd1 ha2 ENNReal.toReal_nonneg (hδZ_nn t))).trans_eq (mul_comm ..)
  have h2_le : (eLpNorm (fun w ↦ B₁ w * (A₂ w - B₂ w)) (ENNReal.ofReal (q / 2)) Q).toReal ≤
      C₁ * (if s ≤ t then δZ (t - s) else 0) := by
    have hb1 : (eLpNorm B₁ (ENNReal.ofReal q) Q).toReal ≤ C₁ := by
      dsimp only [B₁]; rw [eLpNorm_coupledCausalProcess_eq (hgZ i j₁) μ _ i t]; exact (hmemZ i j₁).2
    have hd2 : (eLpNorm (A₂ - B₂) (ENNReal.ofReal q) Q).toReal ≤
        if s ≤ t then δZ (t - s) else 0 := by
      change (eLpNorm (fun w ↦ causalProcess (gZ (i - (s : ℤ)) j₂) (i - (s : ℤ)) w.1 -
        coupledCausalProcess (gZ (i - (s : ℤ)) j₂) (i - (s : ℤ)) ((t : ℤ) - (s : ℤ)) w)
        (ENNReal.ofReal q) ((Measure.infinitePi μ).prod (Measure.infinitePi μ))).toReal ≤ _
      rw [← physDepCoeff_def]; split_ifs with hst
      · rw [show (t : ℤ) - (s : ℤ) = ((t - s : ℕ) : ℤ) by omega]; exact hδZ_le _ j₂ (t - s)
      · exact le_of_eq (physDepCoeff_of_lt_zero _ _ _ _ (by omega))
    exact hP2.2.trans (mul_le_mul hb1 hd2 ENNReal.toReal_nonneg hC₁)
  rw [physDepCoeff_def, hdiff]
  exact (eLpNorm_toReal_add_le hq21 hP1.1 hP2.1).trans (add_le_add h1_le h2_le)

include hgZ hq hC₁ hmemZ hδZ_nn hδZ_le in
private lemma eLpNorm_diagSum_prodLag_le (hδZ_sum : Summable δZ) (T s : ℕ) (j₁ j₂ : ι) :
    MemLp (diagLagSum μ gZ T s j₁ j₂) (ENNReal.ofReal (q / 2)) (Measure.infinitePi μ) ∧
      (eLpNorm (diagLagSum μ gZ T s j₁ j₂) (ENNReal.ofReal (q / 2)) (Measure.infinitePi μ)).toReal ≤
        (discreteBdgConst (q / 2)) ^ (1 / (q / 2)) * Real.sqrt (T : ℝ) *
          (2 * C₁ ^ 2 + 2 * C₁ * ∑' l : ℕ, δZ l) := by
  set P := Measure.infinitePi μ; set S_d : Finset ℤ := Finset.Icc (1 + (s : ℤ)) (T : ℤ)
  have hq0 : 0 < q := by linarith
  have hq21 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (q / 2) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ q / 2)
  let W : ℤ → (ℕ → E) → ℝ := fun i ↦ prodLagFunctional μ (gZ i j₁) (gZ (i - (s : ℤ)) j₂) i s
  have hW_mem (i : ℤ) : MemLp (causalProcess (W i) i) (ENNReal.ofReal (q / 2)) P ∧
      (eLpNorm (causalProcess (W i) i) (ENNReal.ofReal (q / 2)) P).toReal ≤ 2 * C₁ ^ 2 ∧
      ∫ ω, causalProcess (W i) i ω ∂P = 0 := by
    have hprod := eLpNorm_mul_half_le hq0 (hmemZ i j₁).1 (hmemZ (i - (s : ℤ)) j₂).1
    have hp_le := hprod.2.trans ((mul_le_mul (hmemZ i j₁).2 (hmemZ _ j₂).2 ENNReal.toReal_nonneg
      hC₁).trans_eq (sq C₁).symm)
    set c0 : ℝ := ∫ ω', causalProcess (gZ i j₁) i ω' *
      causalProcess (gZ (i - (s : ℤ)) j₂) (i - (s : ℤ)) ω' ∂P
    have h1 := (integral_rpow_eq_eLpNorm_toReal_rpow one_pos (show MemLp _ (ENNReal.ofReal 1) P by
      rw [ENNReal.ofReal_one]; exact hprod.1.mono_exponent hq21)).2
    simp only [Real.rpow_one, ENNReal.ofReal_one] at h1
    have hc0 : |c0| ≤ C₁ ^ 2 := (abs_integral_le_integral_abs.trans_eq h1).trans
      ((ENNReal.toReal_mono hprod.1.eLpNorm_ne_top
        (eLpNorm_le_eLpNorm_of_exponent_le hq21)).trans hp_le)
    have hW_eq : causalProcess (W i) i = (fun ω ↦ causalProcess (gZ i j₁) i ω *
        causalProcess (gZ (i - (s : ℤ)) j₂) (i - (s : ℤ)) ω) + fun _ ↦ -c0 :=
      funext fun ω ↦ (causalProcess_prodLagFunctional μ _ _ i s ω).trans (sub_eq_add_neg _ _)
    refine ⟨hW_eq ▸ hprod.1.add (memLp_const (-c0)), ?_, ?_⟩
    · rw [hW_eq]; refine (eLpNorm_toReal_add_le hq21 hprod.1 (memLp_const (-c0))).trans
        ((add_le_add hp_le ?_).trans_eq (two_mul (C₁ ^ 2)).symm)
      rw [eLpNorm_const (-c0) (ENNReal.ofReal_ne_zero_iff.mpr (by linarith))
        (IsProbabilityMeasure.ne_zero P), Real.eNorm_eq_ofReal_abs, abs_neg,
        measure_univ, ENNReal.one_rpow, mul_one, ENNReal.toReal_ofReal (abs_nonneg _)]; exact hc0
    · dsimp only [W]; simp_rw [causalProcess_prodLagFunctional]
      rw [integral_sub (hprod.1.integrable hq21) (integrable_const c0), integral_const,
        probReal_univ, one_smul, sub_self]
  let δW : ℕ → ℝ := fun t ↦ C₁ * δZ t + C₁ * (if s ≤ t then δZ (t - s) else 0)
  have hδW_nn (t : ℕ) : 0 ≤ δW t := add_nonneg (mul_nonneg hC₁ (hδZ_nn t))
    (mul_nonneg hC₁ (by split_ifs; exacts [hδZ_nn _, le_rfl]))
  have hsh := summable_shift_sub_le hδZ_nn hδZ_sum s
  have hδ1_sum : Summable (fun k : ℕ ↦ δZ (k + 1)) := (summable_nat_add_iff 1).mpr hδZ_sum
  have hδ1_le : ∑' k : ℕ, δZ (k + 1) ≤ ∑' l : ℕ, δZ l := by
    rw [← hδZ_sum.sum_add_tsum_nat_add 1, Finset.sum_range_one]; linarith [hδZ_nn 0]
  have hδW_sum : Summable (fun k : ℕ ↦ δW (k + 1)) :=
    (hδ1_sum.mul_left C₁).add (hsh.1.mul_left C₁)
  have hδW_tsum : ∑' k : ℕ, δW (k + 1) ≤ 2 * C₁ * ∑' l : ℕ, δZ l := by
    dsimp only [δW]
    rw [Summable.tsum_add (hδ1_sum.mul_left C₁) (hsh.1.mul_left C₁), tsum_mul_left, tsum_mul_left]
    linarith [mul_le_mul_of_nonneg_left hδ1_le hC₁, mul_le_mul_of_nonneg_left hsh.2 hC₁]
  have hF_eq : diagLagSum μ gZ T s j₁ j₂ =
      ∑ i ∈ S_d, fun ω ↦ (1 : ℝ) * causalProcess (W i) i ω := by
    ext; simp only [diagLagSum, S_d, W, Finset.sum_apply, one_mul, causalProcess_prodLagFunctional]
  rw [hF_eq]; refine ⟨memLp_finsetSum' S_d fun i _ ↦ (hW_mem i).1.const_mul 1, ?_⟩
  have hbdg := eLpNorm_sum_causalProcess_le μ (g := W) (S := S_d)
    (fun i _ ↦ measurable_prodLagFunctional μ (hgZ i j₁) (hgZ (i - (s : ℤ)) j₂) i s)
    (by linarith : 2 ≤ q / 2) (fun i _ ↦ (hW_mem i).1) (fun i _ ↦ (hW_mem i).2.2)
    (fun _ ↦ (1 : ℝ)) (by positivity : 0 ≤ 2 * C₁ ^ 2) (fun i _ ↦ (hW_mem i).2.1)
    hδW_nn hδW_sum (fun i _ k ↦
      physDepCoeff_prodLagFunctional_le μ hgZ hq hC₁ hmemZ hδZ_nn hδZ_le s j₁ j₂ i (k + 1))
  have hcard : ∑ _i ∈ S_d, (1 : ℝ) ^ 2 ≤ (T : ℝ) := by
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_Icc_one_add_le T s
  exact hbdg.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcard)
      (Real.rpow_nonneg (discreteBdgConst_pos (q / 2)).le _))
    (by linarith : 2 * C₁ ^ 2 + ∑' k : ℕ, δW (k + 1) ≤ 2 * C₁ ^ 2 + 2 * C₁ * ∑' l : ℕ, δZ l)
    (add_nonneg (by positivity) (tsum_nonneg fun _ ↦ hδW_nn _))
    (mul_nonneg (Real.rpow_nonneg (discreteBdgConst_pos (q / 2)).le _) (Real.sqrt_nonneg _)))

include hgZ hq hC₁ hmemZ hδZ_nn hδZ_le in
private lemma eLpNorm_fluct_lagWindowCov_le (hδZ_sum : Summable δZ) {K : ℝ → ℝ}
    (hK : IsLagWindowKernel K) {k : ℝ} (hk : 0 < k) {T : ℕ} (hT : 1 ≤ T) (j₁ j₂ : ι) :
    MemLp (fluctLagWindowCov μ gZ K k T j₁ j₂) (ENNReal.ofReal (q / 2)) (Measure.infinitePi μ) ∧
      (eLpNorm (fluctLagWindowCov μ gZ K k T j₁ j₂) (ENNReal.ofReal (q / 2))
        (Measure.infinitePi μ)).toReal ≤
        2 * (discreteBdgConst (q / 2)) ^ (1 / (q / 2)) * (T : ℝ) ^ (-(1 / 2 : ℝ)) *
          (2 * C₁ ^ 2 + 2 * C₁ * ∑' l : ℕ, δZ l) * ∑' s : ℕ, K ((s : ℝ) / k) := by
  set P := Measure.infinitePi μ
  have hq21 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (q / 2) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ q / 2)
  have hD := eLpNorm_diagSum_prodLag_le μ hgZ hq hC₁ hmemZ hδZ_nn hδZ_le hδZ_sum T
  have hFluct_eq : fluctLagWindowCov μ gZ K k T j₁ j₂ = (T : ℝ)⁻¹ •
      ((∑ s ∈ Finset.range T, K ((s : ℝ) / k) • diagLagSum μ gZ T s j₁ j₂) +
        (∑ s ∈ (Finset.range T).erase 0, K ((s : ℝ) / k) • diagLagSum μ gZ T s j₂ j₁)) := by
    ext ω; simp only [fluctLagWindowCov, diagLagSum, Pi.smul_apply, Pi.add_apply, Finset.sum_apply,
      smul_eq_mul]
    congr 1; rw [sum_Icc_mul_kernel_eq_diag_add_offDiag hK.symm k T
      (fun i₁ i₂ ↦ causalProcess (gZ i₁ j₁) i₁ ω * causalProcess (gZ i₂ j₂) i₂ ω -
        ∫ ω', causalProcess (gZ i₁ j₁) i₁ ω' * causalProcess (gZ i₂ j₂) i₂ ω' ∂P)]
    congr 1; refine Finset.sum_congr rfl fun s _ ↦ congrArg (K ((s : ℝ) / k) * ·)
      (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [mul_comm (causalProcess (gZ (i - (s : ℤ)) j₁) (i - (s : ℤ)) ω),
      show ∫ ω', causalProcess (gZ (i - (s : ℤ)) j₁) (i - (s : ℤ)) ω' *
          causalProcess (gZ i j₂) i ω' ∂P =
        ∫ ω', causalProcess (gZ i j₂) i ω' *
          causalProcess (gZ (i - (s : ℤ)) j₁) (i - (s : ℤ)) ω' ∂P from
        integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)]
  have hS1_mem := memLp_finsetSum' (Finset.range T) fun s _ ↦ (hD s j₁ j₂).1.const_smul (K (s / k))
  have hS2_mem := memLp_finsetSum' ((Finset.range T).erase 0)
    fun s _ ↦ (hD s j₂ j₁).1.const_smul (K (s / k))
  rw [hFluct_eq]; refine ⟨(hS1_mem.add hS2_mem).const_smul _, ?_⟩
  set B_d : ℝ := (discreteBdgConst (q / 2)) ^ (1 / (q / 2)) * Real.sqrt (T : ℝ) *
    (2 * C₁ ^ 2 + 2 * C₁ * ∑' l : ℕ, δZ l)
  have hBd_nn : 0 ≤ B_d := mul_nonneg (mul_nonneg
    (Real.rpow_nonneg (discreteBdgConst_pos (q / 2)).le _) (Real.sqrt_nonneg _))
    (add_nonneg (by positivity) (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ hδZ_nn _)))
  have hpart_le (U : Finset ℕ) (r₁ r₂ : ι) :
      (eLpNorm (∑ s ∈ U, K ((s : ℝ) / k) • diagLagSum μ gZ T s r₁ r₂)
        (ENNReal.ofReal (q / 2)) P).toReal ≤ B_d * ∑' s : ℕ, K ((s : ℝ) / k) := by
    refine (eLpNorm_toReal_sum_le hq21 fun s _ ↦ (hD s r₁ r₂).1.const_smul _).trans ?_
    have h1 : ∑ s ∈ U, (eLpNorm (K ((s : ℝ) / k) • diagLagSum μ gZ T s r₁ r₂)
        (ENNReal.ofReal (q / 2)) P).toReal ≤ (∑ s ∈ U, K ((s : ℝ) / k)) * B_d := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal (hK.nonneg _),
        ENNReal.toReal_ofReal (hK.nonneg _)]
      exact mul_le_mul_of_nonneg_left (hD s r₁ r₂).2 (hK.nonneg _)
    exact h1.trans ((mul_le_mul_of_nonneg_right
      ((hK.tsum_div_le hk).1.sum_le_tsum U fun _ _ ↦ hK.nonneg _) hBd_nn).trans_eq (mul_comm _ _))
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal (inv_nonneg.mpr hT_pos.le),
    ENNReal.toReal_ofReal (inv_nonneg.mpr hT_pos.le)]
  refine (mul_le_mul_of_nonneg_left ((eLpNorm_toReal_add_le hq21 hS1_mem hS2_mem).trans
    (add_le_add (hpart_le _ j₁ j₂) (hpart_le _ j₂ j₁))) (inv_nonneg.mpr hT_pos.le)).trans_eq ?_
  have hThalf : (T : ℝ) ^ (-(1 / 2 : ℝ)) = (T : ℝ)⁻¹ * Real.sqrt (T : ℝ) := by
    rw [← Real.rpow_neg_one (T : ℝ), Real.sqrt_eq_rpow, ← Real.rpow_add hT_pos]; congr 1; norm_num
  rw [hThalf]; dsimp only [B_d]; ring

end FluctuationHelper

private lemma isBigOProb_of_rate_le_const_mul {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {P : ∀ T, Measure (Ω T)} {X : ∀ T, Ω T → ℝ} {r₁ r₂ : ℕ → ℝ}
    (hX : IsBigOProb P X r₁) {K₀ : ℝ} (hK₀ : 0 < K₀)
    (hr : ∀ᶠ T in atTop, |r₁ T| ≤ K₀ * |r₂ T|) : IsBigOProb P X r₂ := by
  rw [isBigOProb_iff] at hX ⊢; intro ε hε; obtain ⟨C, hC, hEv⟩ := hX ε hε
  refine ⟨C * K₀, mul_pos hC hK₀, ?_⟩; filter_upwards [hEv, hr] with T hT hle
  exact (measure_mono fun _ hω ↦
    ((mul_le_mul_of_nonneg_left hle hC.le).trans_eq (mul_assoc _ _ _).symm).trans_lt hω).trans hT

private lemma measurable_sup' {Ω α : Type*} [MeasurableSpace Ω] {s : Finset α} (hs : s.Nonempty)
    {f : α → Ω → ℝ} (hf : ∀ a ∈ s, Measurable (f a)) :
    Measurable (fun ω ↦ s.sup' hs (fun a ↦ f a ω)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    rw [show (fun ω ↦ (Finset.cons a t hat).sup' _ (fun b ↦ f b ω)) =
        f a ⊔ (fun ω ↦ t.sup' ht (fun b ↦ f b ω)) from funext fun ω ↦ Finset.sup'_cons ht _]
    exact (hf a (Finset.mem_cons_self a t)).sup (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

/-- Uniform max-entry $O_p(v_T T^\beta + k_T T^{8 \alpha_p / m + \beta - 1 / 2})$ convergence of
`lagWindowCovMatrix` to `normalizedSumCovMatrix` for any $(m / 2, \alpha - 1, \beta)$-medium range
dependent array with $|\iota_T| = O(T^{\alpha_p})$, lag-window kernel `K`, and $k_T \to \infty$. -/
theorem lagWindowCovMatrix_sub_normalizedSumCovMatrix_isBigOProb_of_mrd
    {E : Type*} [MeasurableSpace E] {ι : ℕ → Type*} [∀ T, Fintype (ι T)] [∀ T, Nonempty (ι T)]
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {gZ : ∀ T, ℤ → ι T → (ℕ → E) → ℝ} {m α β αp : ℝ}
    (hZ : IsMediumRangeDependent μ gZ (m / 2) (α - 1) β)
    (hp₁ : ∃ Cp ≥ 0, ∀ᶠ T in atTop, (Fintype.card (ι T) : ℝ) ≤ Cp * (T : ℝ) ^ αp)
    {K : ℝ → ℝ} (hK : IsLagWindowKernel K) {k : ℕ → ℝ} (hk : Tendsto k atTop atTop) :
    let P := fun T ↦ Measure.infinitePi (μ T)
    let Z := fun T (i : ℤ) (r : ι T) ↦ causalProcess (gZ T i r) i
    IsBigOProb P
      (fun T ω ↦ Finset.univ.sup' Finset.univ_nonempty fun p : ι T × ι T ↦
        |lagWindowCovMatrix K (k T) (fun i r ↦ Z T i r ω) T p.1 p.2 -
          normalizedSumCovMatrix (P T) (Z T) T p.1 p.2|)
      (fun T ↦ kernelBiasRate α (k T) * (T : ℝ) ^ β +
        k T * (T : ℝ) ^ (8 * αp / m + β - 1 / 2)) := by
  intro P Z
  obtain ⟨hm4, hα1, hβ, hgZ, hmemZ, _, _, ⟨C₁, hC₁, hC₁_ev⟩, ⟨C₂, hC₂, hdep_ev⟩⟩ :=
    isMediumRangeDependent_iff.mp hZ
  have ⟨hm, hα⟩ : 8 ≤ m ∧ 2 < α := ⟨by linarith, by linarith⟩
  obtain ⟨Ccov, hCcov, hcov_ev⟩ := mediumRangeDependent_cov_decay hZ
  obtain ⟨C_K, hCK_pos, hCK_le⟩ := hK.sum_sub_div_rpow_le hα
  obtain ⟨Cp, _, hp₁_ev⟩ := hp₁
  have hk2_ev : ∀ᶠ T in atTop, 2 ≤ k T := hk.eventually_ge_atTop 2
  let r₁ : ℕ → ℝ := fun T ↦ kernelBiasRate α (k T) * (T : ℝ) ^ β
  let r₂ : ℕ → ℝ := fun T ↦ k T * (T : ℝ) ^ (8 * αp / m + β - 1 / 2)
  let r₂' : ℕ → ℝ := fun T ↦ k T * (T : ℝ) ^ (β - 1 / 2)
  let Bias : ∀ T, ι T × ι T → ℝ := fun T p ↦ (T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (1 : ℤ) (T : ℤ),
    ∑ i₂ ∈ Finset.Icc (1 : ℤ) (T : ℤ),
      (∫ ω, Z T i₁ p.1 ω * Z T i₂ p.2 ω ∂P T) * (K (((i₁ : ℝ) - (i₂ : ℝ)) / k T) - 1)
  let Fluct : ∀ T, ι T × ι T → (ℤ → E) → ℝ := fun T p ↦
    fluctLagWindowCov (μ T) (gZ T) K (k T) T p.1 p.2
  have hsup_nn {T : ℕ} (f : ι T × ι T → ℝ) :
      0 ≤ Finset.univ.sup' Finset.univ_nonempty fun p ↦ |f p| :=
    (abs_nonneg _).trans (Finset.le_sup' (fun p ↦ |f p|) (Finset.mem_univ (Classical.arbitrary _)))
  have hr_pos : ∀ᶠ T in atTop, 0 < r₁ T ∧ 0 < r₂ T := by
    filter_upwards [eventually_ge_atTop 1, hk2_ev] with T hT1 hk2
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
    exact ⟨mul_pos (kernelBiasRate_pos (by linarith)) (Real.rpow_pos_of_pos hT_pos _),
      mul_pos (by linarith) (Real.rpow_pos_of_pos hT_pos _)⟩
  have hBias_O : IsBigOProb P
      (fun T _ ↦ Finset.univ.sup' Finset.univ_nonempty fun p : ι T × ι T ↦ |Bias T p|)
      (fun T ↦ r₁ T + r₂ T) := by
    refine isBigOProb_of_const_bound (C := 2 * Ccov * C_K + 1) (by positivity) ?_
    filter_upwards [eventually_ge_atTop 1, hk2_ev, hcov_ev, hr_pos] with T hT1 hk2 hcov ⟨hr1, hr2⟩ _
    rw [abs_of_nonneg (hsup_nn (Bias T)), abs_of_pos (add_pos hr1 hr2), Finset.sup'_le_iff]
    rintro ⟨j₁, j₂⟩ _
    have hb1 := abs_bias_lagWindowCov_le (P T) hK hα
      (mul_nonneg hCcov (Real.rpow_nonneg (Nat.cast_nonneg T) β)) hT1 hcov j₁ j₂ (k := k T)
    have hmul := (mul_le_mul_of_nonneg_left (hCK_le (k T) hk2) (mul_nonneg zero_le_two
      (mul_nonneg hCcov (Real.rpow_nonneg (Nat.cast_nonneg T) β)))).trans_eq
      (show _ = (2 * Ccov * C_K) * r₁ T by dsimp only [r₁]; ring)
    nlinarith [hb1.trans hmul, hr1.le, hr2.le, mul_nonneg hCcov hCK_pos.le]
  have hIK_nn : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), K x :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ hK.nonneg _
  let Cf : ℝ := 2 * (discreteBdgConst (m / 4)) ^ (1 / (m / 4)) *
    (2 * C₁ ^ 2 + 2 * C₁ * C₂) * (1 + ∫ x in Set.Ioi (0 : ℝ), K x)
  have hCf_nn : 0 ≤ Cf := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
    (Real.rpow_nonneg (discreteBdgConst_pos (m / 4)).le _)) (by positivity)) (by linarith)
  have hFluct_lp : ∀ᶠ T in atTop, ∀ p ∈ (Finset.univ : Finset (ι T × ι T)),
      eLpNorm (Fluct T p) (ENNReal.ofReal (m / 4)) (P T) ≤ ENNReal.ofReal (Cf * |r₂' T|) := by
    filter_upwards [eventually_ge_atTop 1, hk2_ev, hC₁_ev, hdep_ev] with
      T hT1 hk2 hle ⟨hbdd, htail⟩ ⟨j₁, j₂⟩ _
    let δZ : ℕ → ℝ := fun l ↦ supPhysDepCoeff (gZ T) (μ T) (ENNReal.ofReal (m / 2)) (l : ℤ)
    have hδZ_tsum : ∑' l : ℕ, δZ l ≤ C₂ * (T : ℝ) ^ β := by
      simpa only [δZ, zero_add, Nat.cast_zero, add_zero, Real.one_rpow, one_mul] using (htail 0).2
    have hfl := eLpNorm_fluct_lagWindowCov_le (μ T) (hgZ T) hm4 hC₁
      (fun i r ↦ ⟨hmemZ T i r, hle i r⟩) (fun _ ↦ supPhysDepCoeff_nonneg _ _ _ _)
      (fun i r l ↦ physDepCoeff_le_supPhysDepCoeff (hbdd l) i r)
      (by simpa only [δZ, zero_add] using (htail 0).1) hK (by linarith : 0 < k T) hT1 j₁ j₂
    rw [show (m / 2) / 2 = m / 4 by ring] at hfl; rw [← ENNReal.ofReal_toReal hfl.1.eLpNorm_ne_top]
    refine ENNReal.ofReal_le_ofReal (hfl.2.trans ?_)
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
    have hmid : 2 * C₁ ^ 2 + 2 * C₁ * ∑' l : ℕ, δZ l ≤
        (2 * C₁ ^ 2 + 2 * C₁ * C₂) * (T : ℝ) ^ β := by
      linarith [mul_le_mul_of_nonneg_left hδZ_tsum (mul_nonneg zero_le_two hC₁),
        le_mul_of_one_le_right (by positivity : 0 ≤ 2 * C₁ ^ 2)
          (Real.one_le_rpow (by exact_mod_cast hT1 : (1 : ℝ) ≤ (T : ℝ)) hβ)]
    have hprod := mul_le_mul hmid
      (by linarith [(hK.tsum_div_le (by linarith : 0 < k T)).2] :
        ∑' s : ℕ, K ((s : ℝ) / k T) ≤ (1 + ∫ x in Set.Ioi (0 : ℝ), K x) * k T)
      (tsum_nonneg fun _ ↦ hK.nonneg _) (mul_nonneg (by positivity) (Real.rpow_nonneg hT_pos.le _))
    have hc0 : 0 ≤ 2 * (discreteBdgConst (m / 4)) ^ (1 / (m / 4)) * (T : ℝ) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (discreteBdgConst_pos (m / 4)).le _))
        (Real.rpow_nonneg hT_pos.le _)
    refine (le_of_eq (mul_assoc _ _ _)).trans ((mul_le_mul_of_nonneg_left hprod hc0).trans_eq ?_)
    rw [abs_of_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hT_pos _))]; dsimp only [Cf, r₂']
    rw [show (T : ℝ) ^ (β - 1 / 2) = (T : ℝ) ^ (-(1 / 2 : ℝ)) * (T : ℝ) ^ β by
      rw [← Real.rpow_add hT_pos]; congr 1; ring]; ring
  have hFluct_sup := isBigOProb_sup'_of_eLpNorm_le (s := fun T ↦ (Finset.univ : Finset (ι T × ι T)))
    (fun _ ↦ Finset.univ_nonempty) (ENNReal.ofReal_ne_zero_iff.mpr (by linarith))
    ENNReal.ofReal_ne_top hCf_nn hFluct_lp
  let Cp' : ℝ := max Cp 1
  have hCp'_pos : 0 < Cp' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hFluct_r₂ : IsBigOProb P
      (fun T ω ↦ Finset.univ.sup' Finset.univ_nonempty fun p : ι T × ι T ↦ |Fluct T p ω|) r₂ := by
    refine isBigOProb_of_rate_le_const_mul hFluct_sup (Real.rpow_pos_of_pos hCp'_pos (8 / m)) ?_
    filter_upwards [eventually_ge_atTop 1, hk2_ev, hp₁_ev, hr_pos] with T hT1 hk2 hpT ⟨_, hr2⟩
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
    rw [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ m / 4),
      show (1 : ℝ) / (m / 4) = 4 / m by field_simp [show m ≠ 0 by linarith]]
    have hcard_le : (((Finset.univ : Finset (ι T × ι T)).card : ℕ) : ℝ) ≤
        (Cp' * (T : ℝ) ^ αp) ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, Nat.cast_mul, ← sq]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _)
        (hpT.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hT_pos.le _))) 2
    have hrpow_card : (((Finset.univ : Finset (ι T × ι T)).card : ℕ) : ℝ) ^ (4 / m) ≤
        Cp' ^ (8 / m) * (T : ℝ) ^ (8 * αp / m) := by
      refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le (by positivity)).trans_eq ?_
      rw [← Real.rpow_natCast (_ * _), ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
        Real.mul_rpow hCp'_pos.le (Real.rpow_nonneg hT_pos.le _), ← Real.rpow_mul hT_pos.le]
      congr 2 <;> ring
    have hr2'_pos : 0 < r₂' T := mul_pos (by linarith) (Real.rpow_pos_of_pos hT_pos _)
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      abs_of_pos hr2'_pos, abs_of_pos hr2]
    refine (mul_le_mul_of_nonneg_right hrpow_card hr2'_pos.le).trans_eq ?_
    dsimp only [r₂', r₂]; rw [show (T : ℝ) ^ (8 * αp / m + β - 1 / 2) =
      (T : ℝ) ^ (8 * αp / m) * (T : ℝ) ^ (β - 1 / 2) by
        rw [← Real.rpow_add hT_pos]; congr 1; ring]; ring
  have hFluct_O := isBigOProb_mono hFluct_r₂ (r₂ := fun T ↦ r₁ T + r₂ T)
    (hr_pos.mono fun T ⟨hr1, hr2⟩ ↦ by rw [abs_of_pos hr2, abs_of_pos (add_pos hr1 hr2)]; linarith)
  refine isBigOProb_of_le_eventually (isBigOProb_add hFluct_O hBias_O)
    (Eventually.of_forall fun T ↦ Eventually.of_forall fun ω ↦ ?_)
  rw [abs_of_nonneg (hsup_nn _), abs_of_nonneg (add_nonneg (hsup_nn _) (hsup_nn _)),
    Finset.sup'_le_iff]; intro p hp
  have hsplit : lagWindowCovMatrix K (k T) (fun i r ↦ Z T i r ω) T p.1 p.2 -
      normalizedSumCovMatrix (P T) (Z T) T p.1 p.2 = Fluct T p ω + Bias T p := by
    simp only [lagWindowCovMatrix_apply, normalizedSumCovMatrix_apply, Fluct, fluctLagWindowCov,
      Bias, Z, P, ← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ by ring
  rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add
    (Finset.le_sup' (fun q : ι T × ι T ↦ |Fluct T q ω|) hp)
    (Finset.le_sup' (fun q : ι T × ι T ↦ |Bias T q|) hp))

/-- Uniform max-entry $O_p(v_T T^{\alpha \mathcal{B}} +
k_T T^{8 \alpha_p / m + \alpha \mathcal{B} - 1 / 2})$ convergence of `lagWindowCovMatrix` to
`normalizedSumCovMatrix` for centered quadratic linear combinations of an $(m, \alpha)$-short range
dependent sequence (`m ≥ 8`, `α > 2`, `ℬ ≥ 0`). -/
theorem lagWindowCovMatrix_sub_normalizedSumCovMatrix_isBigOProb
    {E : Type*} [MeasurableSpace E] {ι : ℕ → Type*} [∀ T, Fintype (ι T)] [∀ T, Nonempty (ι T)]
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {g : ℕ → ℤ → (ℕ → E) → ℝ} {m α ℬ αp : ℝ} (hm : 8 ≤ m) (hα : 2 < α) (hℬ : 0 ≤ ℬ)
    (hX : IsShortRangeDependentScalar μ g m α)
    (d : ℕ → ℕ) (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ ℬ)
    (a : ∀ T, ι T → Fin (d T + 1) → ℝ)
    (ha : ∃ Ca ≥ 0, ∀ᶠ T in atTop, ∀ r : ι T, ∑ j : Fin (d T + 1), (a T r j) ^ 2 ≤ Ca ^ 2)
    (hp₁ : ∃ Cp ≥ 0, ∀ᶠ T in atTop, (Fintype.card (ι T) : ℝ) ≤ Cp * (T : ℝ) ^ αp)
    {K : ℝ → ℝ} (hK : IsLagWindowKernel K) {k : ℕ → ℝ} (hk : Tendsto k atTop atTop) :
    let P := fun T ↦ Measure.infinitePi (μ T)
    let Z := fun T (i : ℤ) (r : ι T) ↦
      causalProcess (quadraticCombFunctional (g T) (μ T) (d T) (a T r) i) i
    IsBigOProb P
      (fun T ω ↦ Finset.univ.sup' Finset.univ_nonempty fun p : ι T × ι T ↦
        |lagWindowCovMatrix K (k T) (fun i r ↦ Z T i r ω) T p.1 p.2 -
          normalizedSumCovMatrix (P T) (Z T) T p.1 p.2|)
      (fun T ↦ kernelBiasRate α (k T) * (T : ℝ) ^ (α * ℬ) +
        k T * (T : ℝ) ^ (8 * αp / m + α * ℬ - 1 / 2)) :=
  lagWindowCovMatrix_sub_normalizedSumCovMatrix_isBigOProb_of_mrd
    (isMediumRangeDependent_quadraticLinearComb hm hα hℬ hX d hd a ha) hp₁ hK hk

/-- Under `GaussianApproxExponentCond m α ℬ αp αs αl`, `9 / 4 < α`, `0 < ℬ`, and polynomial
bandwidth `k T = T ^ (4 * α * ℬ)` eventually, the lag-window covariance error rate tends to `0`. -/
theorem tendsto_covEstRate_zero {m α ℬ αp αs αl : ℝ} (hα : 9 / 4 < α) (hℬ : 0 < ℬ)
    (hexp : GaussianApproxExponentCond m α ℬ αp αs αl)
    {k : ℕ → ℝ} (hk : ∀ᶠ T in atTop, k T = (T : ℝ) ^ (4 * α * ℬ)) :
    Tendsto (fun T : ℕ ↦ kernelBiasRate α (k T) * (T : ℝ) ^ (α * ℬ) +
      k T * (T : ℝ) ^ (8 * αp / m + α * ℬ - 1 / 2)) atTop (𝓝 0) := by
  have hab_pos : 0 < α * ℬ := mul_pos (by linarith) hℬ
  have hfluct_neg : 0 < -(8 * αp / m + 5 * α * ℬ - 1 / 2) := by
    have h16 := hexp.sixteen_sum_lt_one; rw [mul_div_assoc] at h16 ⊢; linarith
  have hfluct : Tendsto (fun T : ℕ ↦ k T * (T : ℝ) ^ (8 * αp / m + α * ℬ - 1 / 2))
      atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop hfluct_neg).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1, hk] with T hT1 hkT
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
    simp only [Function.comp_def, neg_neg, hkT, ← Real.rpow_add hT_pos]; congr 1; ring
  have hbias : Tendsto (fun T : ℕ ↦ kernelBiasRate α (k T) * (T : ℝ) ^ (α * ℬ)) atTop (𝓝 0) := by
    rcases lt_trichotomy α 3 with hlt | rfl | hgt
    · refine ((tendsto_rpow_neg_atTop (by nlinarith : 0 < -(α * ℬ * (9 - 4 * α)))).comp
        tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 1, hk] with T hT1 hkT
      have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
      simp only [Function.comp_def, neg_neg, hkT, kernelBiasRate_of_lt_three hlt,
        ← Real.rpow_mul hT_pos.le, ← Real.rpow_add hT_pos]; congr 1; ring
    · have h0 := ((isLittleO_log_rpow_atTop (by linarith : 0 < 9 * ℬ)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul (12 * ℬ)
      rw [mul_zero] at h0; refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1, hk] with T hT1 hkT
      have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
      simp only [Function.comp_def, hkT, show (4 : ℝ) * 3 * ℬ = 12 * ℬ by ring,
        kernelBiasRate_three, Real.log_rpow hT_pos, div_eq_mul_inv, ← Real.rpow_neg hT_pos.le]
      rw [show (-(9 * ℬ) : ℝ) = -(12 * ℬ) + 3 * ℬ by ring, Real.rpow_add hT_pos]; ring
    · refine ((tendsto_rpow_neg_atTop (by positivity : 0 < 3 * α * ℬ)).comp
        tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 1, hk] with T hT1 hkT
      have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
      simp only [Function.comp_def, hkT, kernelBiasRate_of_three_lt hgt, one_div,
        ← Real.rpow_neg hT_pos.le, ← Real.rpow_add hT_pos]; congr 1; ring
  simpa only [add_zero] using hbias.add hfluct

/-- Bandwidth $o_p(1)$ consistency of `lagWindowCovMatrix` for `normalizedSumCovMatrix` under
`GaussianApproxExponentCond`, `9 / 4 < α`, `0 < ℬ`, and `k T = T ^ (4 * α * ℬ)` eventually. -/
theorem lagWindowCovMatrix_sub_normalizedSumCovMatrix_isLittleOProb
    {E : Type*} [MeasurableSpace E] {ι : ℕ → Type*} [∀ T, Fintype (ι T)] [∀ T, Nonempty (ι T)]
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {g : ℕ → ℤ → (ℕ → E) → ℝ} {m α ℬ αp αs αl : ℝ} (hm : 8 ≤ m) (hα : 9 / 4 < α) (hℬ : 0 < ℬ)
    (hX : IsShortRangeDependentScalar μ g m α)
    (d : ℕ → ℕ) (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ ℬ)
    (a : ∀ T, ι T → Fin (d T + 1) → ℝ)
    (ha : ∃ Ca ≥ 0, ∀ᶠ T in atTop, ∀ r : ι T, ∑ j : Fin (d T + 1), (a T r j) ^ 2 ≤ Ca ^ 2)
    (hp₁ : ∃ Cp ≥ 0, ∀ᶠ T in atTop, (Fintype.card (ι T) : ℝ) ≤ Cp * (T : ℝ) ^ αp)
    (hexp : GaussianApproxExponentCond m α ℬ αp αs αl) {K : ℝ → ℝ} (hK : IsLagWindowKernel K)
    {k : ℕ → ℝ} (hk : ∀ᶠ T in atTop, k T = (T : ℝ) ^ (4 * α * ℬ)) :
    let P := fun T ↦ Measure.infinitePi (μ T)
    let Z := fun T (i : ℤ) (r : ι T) ↦
      causalProcess (quadraticCombFunctional (g T) (μ T) (d T) (a T r) i) i
    IsLittleOProb P
      (fun T ω ↦ Finset.univ.sup' Finset.univ_nonempty fun p : ι T × ι T ↦
        |lagWindowCovMatrix K (k T) (fun i r ↦ Z T i r ω) T p.1 p.2 -
          normalizedSumCovMatrix (P T) (Z T) T p.1 p.2|)
      (fun _ ↦ 1) := by
  intro P Z
  have hk_top : Tendsto k atTop atTop :=
    ((tendsto_rpow_atTop (mul_pos (mul_pos (by norm_num) (by linarith)) hℬ)).comp
      tendsto_natCast_atTop_atTop).congr' (hk.mono fun _ hT ↦ hT.symm)
  have hbig := lagWindowCovMatrix_sub_normalizedSumCovMatrix_isBigOProb hm (by linarith) hℬ.le
    hX d hd a ha hp₁ hK hk_top
  refine isLittleOProb_of_isBigOProb_mul_tendsto_zero
    (by simpa only [mul_one] using hbig) (tendsto_covEstRate_zero hα hℬ hexp hk)

end Papers.arxiv_2110_14067
