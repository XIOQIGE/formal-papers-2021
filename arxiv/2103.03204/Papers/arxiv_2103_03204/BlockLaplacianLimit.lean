module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alicja Dembczak-Kołodziejczyk and Anna Lytova,
"On the empirical spectral distribution for certain models related to sample covariance matrices
with different correlations", arXiv:2103.03204 (v1), https://arxiv.org/abs/2103.03204. Original
paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_03204.SparseBlockModels
public import Papers.arxiv_2103_03204.StieltjesAsymptotics

import Mathlib.Probability.Independence.Integration

/-!
# Empirical Spectral Limit of the Sparse Block Laplacian (`arXiv:2103.03204v1`)

This module formalizes the resolvent trace variance bound (`Lemma \ref{l:var2}`) and the weak
convergence in probability of the empirical spectral distribution of the sparse block Laplacian
matrix `ℒ_{rd}` to the scaled Marchenko–Pastur law (`Theorem \ref{t:2}`, `\eqref{fAfL}`) in
the unified regime `d → ∞`, `r * p_r / d → c ≥ 0`.

## Main declarations

* `Papers.«arxiv-2103.03204».tendsto_integral_norm_trace_blockDiffCov_mul_inv_blockLaplacianMatrix`:
  uniform vanishing of `Var[tr(Q^{kℓ} (ℒ_{rd} - z I)⁻¹)]` as `d → ∞` (`Lemma \ref{l:var2}`).
* `Papers.«arxiv-2103.03204».tendstoWeaklyInProb_blockLaplacianMatrix`:
  weak convergence in probability of the empirical spectral distribution of `ℒ_{rd}` to
  `scaledMarchenkoPasturMeasure 2 c` (`Theorem \ref{t:2}`, `\eqref{fAfL}`).

## Source correspondence

* `main.tex` (`arXiv:2103.03204v1`):
  `\label{t:2}`, `\eqref{fAfL}`, `\label{s:t2}`, `\eqref{QXY}`, `\label{l:var2}`.

## Formalization notes

None.
-/

public section
noncomputable section

open Complex Filter Function Matrix MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ComplexConjugate ENNReal Matrix NNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2103_03204

/-! ### 1. Sparse block bilinear forms, overlap counts, and resolvent column bounds -/

section SparseBlockAlgebra

private lemma zero_or_one_nonneg {x : ℝ} (hx : x = 0 ∨ x = 1) : 0 ≤ x := by
  rcases hx with rfl | rfl <;> norm_num

private lemma zero_or_one_le_one {x : ℝ} (hx : x = 0 ∨ x = 1) : x ≤ 1 := by
  rcases hx with rfl | rfl <;> norm_num

private lemma zero_or_one_sq {x : ℝ} (hx : x = 0 ∨ x = 1) : x ^ 2 = x := by
  rcases hx with rfl | rfl <;> norm_num

private def blockOverlapSign {R : ℕ} (k ℓ i j : Fin R) : ℝ :=
  ((if k = i then (1 : ℝ) else 0) - (if ℓ = i then 1 else 0)) -
    ((if k = j then 1 else 0) - (if ℓ = j then 1 else 0))

private lemma abs_blockOverlapSign_le {R : ℕ} (k ℓ i j : Fin R) :
    |blockOverlapSign k ℓ i j| ≤
      (if k = i then (1 : ℝ) else 0) + (if ℓ = i then 1 else 0) +
        (if k = j then 1 else 0) + (if ℓ = j then 1 else 0) := by
  dsimp only [blockOverlapSign]
  have h1 : |((if k = i then (1 : ℝ) else 0) - (if ℓ = i then 1 else 0)) -
      ((if k = j then 1 else 0) - (if ℓ = j then 1 else 0))| ≤
      |(if k = i then (1 : ℝ) else 0) - (if ℓ = i then 1 else 0)| +
        |(if k = j then 1 else 0) - (if ℓ = j then 1 else 0)| := abs_sub _ _
  have h2 : |(if k = i then (1 : ℝ) else 0) - (if ℓ = i then 1 else 0)| ≤
      (if k = i then (1 : ℝ) else 0) + (if ℓ = i then 1 else 0) := by split_ifs <;> norm_num
  have h3 : |(if k = j then (1 : ℝ) else 0) - (if ℓ = j then 1 else 0)| ≤
      (if k = j then (1 : ℝ) else 0) + (if ℓ = j then 1 else 0) := by split_ifs <;> norm_num
  linarith

private lemma sum_abs_blockOverlapSign_le {R : ℕ} (k ℓ : Fin R) :
    ∑ p : UpperPair R, |blockOverlapSign k ℓ p.1.1 p.1.2| ≤ 4 * (R : ℝ) := by
  let g : Fin R × Fin R → ℝ := fun q ↦
    (if k = q.1 then (1 : ℝ) else 0) + (if ℓ = q.1 then 1 else 0) +
      (if k = q.2 then 1 else 0) + (if ℓ = q.2 then 1 else 0)
  have hsub : ∑ p : UpperPair R, |blockOverlapSign k ℓ p.1.1 p.1.2| ≤ ∑ q : Fin R × Fin R, g q := by
    calc
      ∑ p : UpperPair R, |blockOverlapSign k ℓ p.1.1 p.1.2|
          ≤ ∑ p : UpperPair R, g p.1 :=
        Finset.sum_le_sum fun p _ ↦ abs_blockOverlapSign_le k ℓ p.1.1 p.1.2
      _ = ∑ q ∈ Finset.univ.filter (fun q : Fin R × Fin R ↦ q.1 < q.2), g q := by
        rw [Finset.sum_subtype (p := fun q : Fin R × Fin R ↦ q.1 < q.2) _ (fun _ ↦ by simp)]
      _ ≤ ∑ q : Fin R × Fin R, g q :=
        Finset.sum_le_univ_sum_of_nonneg fun q ↦ by dsimp only [g]; positivity
  have htot : ∑ q : Fin R × Fin R, g q = 4 * (R : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp [g, Finset.sum_add_distrib, Finset.sum_ite_eq, apply_ite Finset.card]
    ring
  exact hsub.trans_eq htot

private lemma blockDiffCov_map_ofReal_mulVec_apply {R D : ℕ} (k ℓ : Fin R)
    (Y : Fin R × Fin D → ℂ) (i : Fin R) (α : Fin D) :
    (((blockDiffCov D k ℓ).map Complex.ofReal) *ᵥ Y) (i, α) =
      (↑((D : ℝ)⁻¹) : ℂ) *
        (((if i = k then (1 : ℂ) else 0) - (if i = ℓ then 1 else 0)) * (Y (k, α) - Y (ℓ, α))) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.map_apply,
    blockDiffCov_apply, ofReal_mul, ofReal_sub, apply_ite Complex.ofReal, ofReal_one, ofReal_zero]
  have hinner (j : Fin R) :
      ∑ β : Fin D,
          (↑((D : ℝ)⁻¹) : ℂ) * (((if i = k then (1 : ℂ) else 0) - (if i = ℓ then 1 else 0)) *
            ((if j = k then (1 : ℂ) else 0) - (if j = ℓ then 1 else 0)) *
            (if α = β then (1 : ℂ) else 0)) * Y (j, β) =
        (↑((D : ℝ)⁻¹) : ℂ) * (((if i = k then (1 : ℂ) else 0) - (if i = ℓ then 1 else 0)) *
          (((if j = k then (1 : ℂ) else 0) - (if j = ℓ then 1 else 0)) * Y (j, α))) := by
    rw [Finset.sum_eq_single α]
    · simp; ring
    · intro β _ hβ; simp [Ne.symm hβ]
    · intro h; exact absurd (Finset.mem_univ α) h
  have houter :
      (∑ j : Fin R, ∑ β : Fin D,
          (↑((D : ℝ)⁻¹) : ℂ) * (((if i = k then (1 : ℂ) else 0) - (if i = ℓ then 1 else 0)) *
            ((if j = k then (1 : ℂ) else 0) - (if j = ℓ then 1 else 0)) *
            (if α = β then (1 : ℂ) else 0)) * Y (j, β)) =
        ∑ j : Fin R,
          (↑((D : ℝ)⁻¹) : ℂ) * (((if i = k then (1 : ℂ) else 0) - (if i = ℓ then 1 else 0)) *
            (((if j = k then (1 : ℂ) else 0) - (if j = ℓ then 1 else 0)) * Y (j, α))) :=
    Finset.sum_congr rfl fun j _ ↦ hinner j
  rw [houter, ← Finset.mul_sum, ← Finset.mul_sum]; congr 2
  have hk_sum : ∑ j : Fin R, (if j = k then (1 : ℂ) else 0) * Y (j, α) = Y (k, α) := by
    rw [Finset.sum_eq_single k]; · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hℓ_sum : ∑ j : Fin R, (if j = ℓ then (1 : ℂ) else 0) * Y (j, α) = Y (ℓ, α) := by
    rw [Finset.sum_eq_single ℓ]; · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ ℓ) h
  simp only [sub_mul, Finset.sum_sub_distrib, hk_sum, hℓ_sum]

private lemma dotProduct_map_ofReal_blockDiffCov_mulVec {R D : ℕ} (k ℓ : Fin R)
    (X Y : Fin R × Fin D → ℂ) :
    X ⬝ᵥ (((blockDiffCov D k ℓ).map Complex.ofReal) *ᵥ Y) =
      (↑((D : ℝ)⁻¹) : ℂ) * ∑ γ : Fin D, (X (k, γ) - X (ℓ, γ)) * (Y (k, γ) - Y (ℓ, γ)) := by
  simp only [dotProduct, Fintype.sum_prod_type]
  simp_rw [blockDiffCov_map_ofReal_mulVec_apply]
  have houter (α : Fin D) :
      ∑ i : Fin R, X (i, α) *
          ((↑((D : ℝ)⁻¹) : ℂ) * (((if i = k then (1 : ℂ) else 0) - (if i = ℓ then 1 else 0)) *
            (Y (k, α) - Y (ℓ, α)))) =
        (↑((D : ℝ)⁻¹) : ℂ) * ((X (k, α) - X (ℓ, α)) * (Y (k, α) - Y (ℓ, α))) := by
    have hk_sum : ∑ i : Fin R, X (i, α) * ((↑((D : ℝ)⁻¹) : ℂ) *
        ((if i = k then (1 : ℂ) else 0) * (Y (k, α) - Y (ℓ, α)))) =
        (↑((D : ℝ)⁻¹) : ℂ) * (X (k, α) * (Y (k, α) - Y (ℓ, α))) := by
      rw [Finset.sum_eq_single k]; · simp; ring
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hℓ_sum : ∑ i : Fin R, X (i, α) * ((↑((D : ℝ)⁻¹) : ℂ) *
        ((if i = ℓ then (1 : ℂ) else 0) * (Y (k, α) - Y (ℓ, α)))) =
        (↑((D : ℝ)⁻¹) : ℂ) * (X (ℓ, α) * (Y (k, α) - Y (ℓ, α))) := by
      rw [Finset.sum_eq_single ℓ]; · simp; ring
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ ℓ) h
    have hrew (i : Fin R) :
        X (i, α) * ((↑((D : ℝ)⁻¹) : ℂ) *
            (((if i = k then (1 : ℂ) else 0) - (if i = ℓ then 1 else 0)) *
              (Y (k, α) - Y (ℓ, α)))) =
          X (i, α) * ((↑((D : ℝ)⁻¹) : ℂ) *
              ((if i = k then (1 : ℂ) else 0) * (Y (k, α) - Y (ℓ, α)))) -
            X (i, α) * ((↑((D : ℝ)⁻¹) : ℂ) *
              ((if i = ℓ then (1 : ℂ) else 0) * (Y (k, α) - Y (ℓ, α)))) := by ring
    simp_rw [hrew, Finset.sum_sub_distrib, hk_sum, hℓ_sum]; ring
  rw [Finset.sum_comm]; simp_rw [houter, ← Finset.mul_sum]

private lemma sum_norm_sq_slice_le {R D : ℕ} (X : Fin R × Fin D → ℂ) (k : Fin R) :
    ∑ γ : Fin D, ‖X (k, γ)‖ ^ 2 ≤ ‖WithLp.toLp 2 X‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun i : Fin R ↦ ∑ γ : Fin D, ‖X (i, γ)‖ ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)

private lemma sum_norm_sub_slice_sq_le {R D : ℕ} (X : Fin R × Fin D → ℂ) (k ℓ : Fin R) :
    ∑ γ : Fin D, ‖X (k, γ) - X (ℓ, γ)‖ ^ 2 ≤
      2 * ∑ γ : Fin D, ‖X (k, γ)‖ ^ 2 + 2 * ∑ γ : Fin D, ‖X (ℓ, γ)‖ ^ 2 := by
  have hpt (γ : Fin D) : ‖X (k, γ) - X (ℓ, γ)‖ ^ 2 ≤ 2 * ‖X (k, γ)‖ ^ 2 + 2 * ‖X (ℓ, γ)‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (X (k, γ)) (X (ℓ, γ))) 2,
      sq_nonneg (‖X (k, γ)‖ - ‖X (ℓ, γ)‖)]
  calc
    ∑ γ : Fin D, ‖X (k, γ) - X (ℓ, γ)‖ ^ 2
        ≤ ∑ γ : Fin D, (2 * ‖X (k, γ)‖ ^ 2 + 2 * ‖X (ℓ, γ)‖ ^ 2) :=
      Finset.sum_le_sum fun γ _ ↦ hpt γ
    _ = 2 * ∑ γ : Fin D, ‖X (k, γ)‖ ^ 2 + 2 * ∑ γ : Fin D, ‖X (ℓ, γ)‖ ^ 2 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma norm_dotProduct_map_ofReal_blockDiffCov_mulVec_sq_le {R D : ℕ} (k ℓ : Fin R)
    (X Y : Fin R × Fin D → ℂ) :
    ‖X ⬝ᵥ (((blockDiffCov D k ℓ).map Complex.ofReal) *ᵥ Y)‖ ^ 2 ≤
      ((D : ℝ)⁻¹) ^ 2 *
        (∑ γ : Fin D, ‖X (k, γ) - X (ℓ, γ)‖ ^ 2) *
        (∑ γ : Fin D, ‖Y (k, γ) - Y (ℓ, γ)‖ ^ 2) := by
  rw [dotProduct_map_ofReal_blockDiffCov_mulVec, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), mul_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hsum_le : ‖∑ γ : Fin D, (X (k, γ) - X (ℓ, γ)) * (Y (k, γ) - Y (ℓ, γ))‖ ≤
      ∑ γ : Fin D, ‖X (k, γ) - X (ℓ, γ)‖ * ‖Y (k, γ) - Y (ℓ, γ)‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) hsum_le 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun γ ↦ ‖X (k, γ) - X (ℓ, γ)‖) (fun γ ↦ ‖Y (k, γ) - Y (ℓ, γ)‖))

private lemma norm_dotProduct_map_ofReal_blockDiffCov_mulVec_blockDiffVec_le {R D : ℕ}
    (k ℓ i j : Fin R) (X : Fin R × Fin D → ℂ) (u : Fin D → ℝ) :
    ‖X ⬝ᵥ (((blockDiffCov D k ℓ).map Complex.ofReal) *ᵥ vecOfReal (blockDiffVec i j u))‖ ≤
      |blockOverlapSign k ℓ i j| * (D : ℝ)⁻¹ *
        (2 * ‖WithLp.toLp 2 X‖ * ‖WithLp.toLp 2 u‖) := by
  rw [dotProduct_map_ofReal_blockDiffCov_mulVec]
  have hterm (γ : Fin D) :
      (X (k, γ) - X (ℓ, γ)) *
          (vecOfReal (blockDiffVec i j u) (k, γ) - vecOfReal (blockDiffVec i j u) (ℓ, γ)) =
        (blockOverlapSign k ℓ i j : ℂ) * ((X (k, γ) - X (ℓ, γ)) * (u γ : ℂ)) := by
    simp only [vecOfReal_apply, blockDiffVec_apply, blockOverlapSign]
    push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hcs_sq :
      ‖∑ γ : Fin D, (X (k, γ) - X (ℓ, γ)) * (u γ : ℂ)‖ ^ 2 ≤
        (2 * ‖WithLp.toLp 2 X‖ * ‖WithLp.toLp 2 u‖) ^ 2 := by
    have hsum_le : ‖∑ γ : Fin D, (X (k, γ) - X (ℓ, γ)) * (u γ : ℂ)‖ ≤
        ∑ γ : Fin D, ‖X (k, γ) - X (ℓ, γ)‖ * |u γ| :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
    have hcs := (pow_le_pow_left₀ (norm_nonneg _) hsum_le 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun γ ↦ ‖X (k, γ) - X (ℓ, γ)‖) (fun γ ↦ |u γ|))
    have hX4 : ∑ γ : Fin D, ‖X (k, γ) - X (ℓ, γ)‖ ^ 2 ≤ 4 * ‖WithLp.toLp 2 X‖ ^ 2 := by
      linarith [sum_norm_sub_slice_sq_le X k ℓ, sum_norm_sq_slice_le X k, sum_norm_sq_slice_le X ℓ]
    have hu2 : ∑ γ : Fin D, |u γ| ^ 2 = ‖WithLp.toLp 2 u‖ ^ 2 := by
      rw [norm_toLp_two_sq]; exact Finset.sum_congr rfl fun _ _ ↦ sq_abs _
    rw [hu2] at hcs
    exact hcs.trans ((mul_le_mul_of_nonneg_right hX4 (sq_nonneg _)).trans_eq (by ring))
  have hcs : ‖∑ γ : Fin D, (X (k, γ) - X (ℓ, γ)) * (u γ : ℂ)‖ ≤
      2 * ‖WithLp.toLp 2 X‖ * ‖WithLp.toLp 2 u‖ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hcs_sq
  have hnonneg : 0 ≤ |blockOverlapSign k ℓ i j| * (D : ℝ)⁻¹ := by positivity
  calc
    (D : ℝ)⁻¹ * (|blockOverlapSign k ℓ i j| *
        ‖∑ γ : Fin D, (X (k, γ) - X (ℓ, γ)) * (u γ : ℂ)‖)
        = (|blockOverlapSign k ℓ i j| * (D : ℝ)⁻¹) *
            ‖∑ γ : Fin D, (X (k, γ) - X (ℓ, γ)) * (u γ : ℂ)‖ := by ring
    _ ≤ (|blockOverlapSign k ℓ i j| * (D : ℝ)⁻¹) *
          (2 * ‖WithLp.toLp 2 X‖ * ‖WithLp.toLp 2 u‖) :=
      mul_le_mul_of_nonneg_left hcs hnonneg

private lemma norm_toLp_map_ofReal_blockDiffCov_mulVec_sq_le {R D : ℕ} (k ℓ : Fin R)
    (Z : Fin R × Fin D → ℂ) :
    ‖WithLp.toLp 2 (((blockDiffCov D k ℓ).map Complex.ofReal) *ᵥ Z)‖ ^ 2 ≤
      4 * ((D : ℝ)⁻¹) ^ 2 *
        (∑ γ : Fin D, ‖Z (k, γ)‖ ^ 2 + ∑ γ : Fin D, ‖Z (ℓ, γ)‖ ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hrow (i : Fin R) :
      ∑ α : Fin D, ‖(((blockDiffCov D k ℓ).map Complex.ofReal) *ᵥ Z) (i, α)‖ ^ 2 =
        ((D : ℝ)⁻¹) ^ 2 * ((if i = k then (1 : ℝ) else 0) - (if i = ℓ then 1 else 0)) ^ 2 *
          ∑ α : Fin D, ‖Z (k, α) - Z (ℓ, α)‖ ^ 2 := by
    simp_rw [blockDiffCov_map_ofReal_mulVec_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) D)), mul_pow]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    by_cases hik : i = k <;> by_cases hiℓ : i = ℓ <;> by_cases hkℓ : k = ℓ <;> simp_all
  simp_rw [hrow, ← Finset.sum_mul, ← Finset.mul_sum]
  have hsum_coeff :
      ∑ i : Fin R, ((if i = k then (1 : ℝ) else 0) - (if i = ℓ then 1 else 0)) ^ 2 ≤ 2 := by
    have hpt (i : Fin R) :
        ((if i = k then (1 : ℝ) else 0) - (if i = ℓ then 1 else 0)) ^ 2 ≤
          (if i = k then (1 : ℝ) else 0) + (if i = ℓ then 1 else 0) := by
      by_cases hik : i = k <;> by_cases hiℓ : i = ℓ <;> by_cases hkℓ : k = ℓ <;> simp_all
    exact (Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq (by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; norm_num)
  have hslice := sum_norm_sub_slice_sq_le Z k ℓ
  calc
    ((D : ℝ)⁻¹) ^ 2 *
        (∑ i : Fin R, ((if i = k then (1 : ℝ) else 0) - (if i = ℓ then 1 else 0)) ^ 2) *
        ∑ α : Fin D, ‖Z (k, α) - Z (ℓ, α)‖ ^ 2
        ≤ ((D : ℝ)⁻¹) ^ 2 * 2 *
            (2 * ∑ γ : Fin D, ‖Z (k, γ)‖ ^ 2 + 2 * ∑ γ : Fin D, ‖Z (ℓ, γ)‖ ^ 2) := by
      gcongr
    _ = 4 * ((D : ℝ)⁻¹) ^ 2 *
          (∑ γ : Fin D, ‖Z (k, γ)‖ ^ 2 + ∑ γ : Fin D, ‖Z (ℓ, γ)‖ ^ 2) := by ring

private lemma l2_opNorm_map_ofReal_blockDiffCov_le {R D : ℕ} (k ℓ : Fin R) :
    ‖(blockDiffCov D k ℓ).map Complex.ofReal‖ ≤ 4 * (D : ℝ)⁻¹ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hsq := norm_toLp_map_ofReal_blockDiffCov_mulVec_sq_le k ℓ x.ofLp
  have hk := sum_norm_sq_slice_le x.ofLp k
  have hℓ := sum_norm_sq_slice_le x.ofLp ℓ
  rw [WithLp.toLp_ofLp] at hk hℓ
  have hsq2 : ‖WithLp.toLp 2 (((blockDiffCov D k ℓ).map Complex.ofReal) *ᵥ x.ofLp)‖ ^ 2 ≤
      (4 * (D : ℝ)⁻¹ * ‖x‖) ^ 2 := by
    calc
      ‖WithLp.toLp 2 (((blockDiffCov D k ℓ).map Complex.ofReal) *ᵥ x.ofLp)‖ ^ 2
          ≤ 4 * ((D : ℝ)⁻¹) ^ 2 * (‖x‖ ^ 2 + ‖x‖ ^ 2) := hsq.trans (by gcongr)
      _ = 8 * ((D : ℝ)⁻¹ * ‖x‖) ^ 2 := by ring
      _ ≤ 16 * ((D : ℝ)⁻¹ * ‖x‖) ^ 2 := by gcongr; norm_num
      _ = (4 * (D : ℝ)⁻¹ * ‖x‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq2

private lemma blockDiffCov_mul_sum_upperPair {R D : ℕ} (hR : 2 ≤ R) (hD : 1 ≤ D)
    (k ℓ : Fin R) :
    blockDiffCov D k ℓ * ∑ p : UpperPair R, blockDiffCov D p.1.1 p.1.2 =
      ((R : ℝ) / (D : ℝ)) • blockDiffCov D k ℓ := by
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hR)
  have hR1_pos : (0 : ℝ) < (R : ℝ) - 1 := by
    have : (2 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hD)
  have hcard : (Fintype.card (UpperPair R) : ℝ) = (R : ℝ) * ((R : ℝ) - 1) / 2 := by
    rw [card_upperPair]
    have hsub : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one]
    have hdvd : 2 ∣ R * (R - 1) := (Nat.even_mul_pred_self R).two_dvd
    rw [Nat.cast_div hdvd (by norm_num), Nat.cast_mul, hsub, Nat.cast_ofNat]
  have hcard_ne : (Fintype.card (UpperPair R) : ℝ) ≠ 0 := by rw [hcard]; positivity
  have hsum_eq : (∑ p : UpperPair R, blockDiffCov D p.1.1 p.1.2) =
      (Fintype.card (UpperPair R) : ℝ) • blockDiffCovAvg R D := by
    rw [blockDiffCovAvg_def, smul_smul, mul_inv_cancel₀ hcard_ne, one_smul]
  have hrem_mul : blockDiffCov D k ℓ * blockDiffCovRem R D =
      (2 / ((R : ℝ) * ((R : ℝ) - 1) * (D : ℝ))) • blockDiffCov D k ℓ := by
    ext ⟨i, α⟩ ⟨j, β⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiffCov_apply, blockDiffCovRem_def,
      Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    have hinner (m : Fin R) :
        ∑ γ : Fin D,
            (D : ℝ)⁻¹ * (((if i = k then (1 : ℝ) else 0) - (if i = ℓ then 1 else 0)) *
              ((if m = k then 1 else 0) - (if m = ℓ then 1 else 0)) *
              (if α = γ then 1 else 0)) *
            (if m ≠ j ∧ γ = β then -2 / ((R : ℝ) * ((R : ℝ) - 1) * (D : ℝ)) else 0) =
          (D : ℝ)⁻¹ * (((if i = k then (1 : ℝ) else 0) - (if i = ℓ then 1 else 0)) *
            (if α = β then 1 else 0) * (-2 / ((R : ℝ) * ((R : ℝ) - 1) * (D : ℝ)))) *
            (((if m = k then (1 : ℝ) else 0) - (if m = ℓ then 1 else 0)) *
              (if m ≠ j then 1 else 0)) := by
      rw [Finset.sum_eq_single α]
      · by_cases hαβ : α = β <;> by_cases hmj : m ≠ j <;> simp [hαβ, hmj]; ring
      · intro γ _ hγ; simp [Ne.symm hγ]
      · intro h; exact absurd (Finset.mem_univ α) h
    simp_rw [hinner, ← Finset.mul_sum]
    have hm_sum :
        (∑ m : Fin R, ((if m = k then (1 : ℝ) else 0) - (if m = ℓ then 1 else 0)) *
          (if m ≠ j then 1 else 0)) =
        -((if j = k then (1 : ℝ) else 0) - (if j = ℓ then 1 else 0)) := by
      have hk_sum : ∑ m : Fin R, (if m = k then (1 : ℝ) else 0) * (if m ≠ j then 1 else 0) =
          1 - (if j = k then 1 else 0) := by
        rw [Finset.sum_eq_single k]
        · by_cases hjk : j = k
          · simp [hjk]
          · simp [hjk, Ne.symm hjk]
        · intro m _ hm; simp [hm]
        · intro h; exact absurd (Finset.mem_univ k) h
      have hℓ_sum : ∑ m : Fin R, (if m = ℓ then (1 : ℝ) else 0) * (if m ≠ j then 1 else 0) =
          1 - (if j = ℓ then 1 else 0) := by
        rw [Finset.sum_eq_single ℓ]
        · by_cases hjℓ : j = ℓ
          · simp [hjℓ]
          · simp [hjℓ, Ne.symm hjℓ]
        · intro m _ hm; simp [hm]
        · intro h; exact absurd (Finset.mem_univ ℓ) h
      simp only [sub_mul, Finset.sum_sub_distrib, hk_sum, hℓ_sum]; ring
    rw [hm_sum]; ring
  rw [hsum_eq, Matrix.mul_smul, blockDiffCovAvg_eq hR hD, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_one, hrem_mul, smul_add, smul_smul, smul_smul, ← add_smul, hcard]
  congr 1
  field_simp [hR_pos.ne', hR1_pos.ne', hD_pos.ne']; ring

private def blockDiffSub {R D : ℕ} (k ℓ : Fin R)
    (M : Matrix (Fin R × Fin D) (Fin R × Fin D) ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun α β ↦ M (k, α) (k, β) + M (ℓ, α) (ℓ, β) - M (k, α) (ℓ, β) - M (ℓ, α) (k, β)

private lemma dotProduct_mulVec_blockDiffVec {R D : ℕ} (k ℓ : Fin R)
    (M : Matrix (Fin R × Fin D) (Fin R × Fin D) ℝ) (u : Fin D → ℝ) :
    blockDiffVec k ℓ u ⬝ᵥ (M *ᵥ blockDiffVec k ℓ u) = u ⬝ᵥ (blockDiffSub k ℓ M *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, blockDiffVec_apply, blockDiffSub,
    Matrix.of_apply, Finset.mul_sum]
  have hcol (i : Fin R) (α β : Fin D) :
      ∑ j : Fin R, ((if i = k then (1 : ℝ) else 0) - (if i = ℓ then 1 else 0)) * u α *
          (M (i, α) (j, β) * (((if j = k then (1 : ℝ) else 0) - (if j = ℓ then 1 else 0)) * u β)) =
        ((if i = k then (1 : ℝ) else 0) - (if i = ℓ then 1 else 0)) * u α *
          ((M (i, α) (k, β) - M (i, α) (ℓ, β)) * u β) := by
    have hk_sum : ∑ j : Fin R, ((if i = k then (1 : ℝ) else 0) - (if i = ℓ then 1 else 0)) * u α *
        (M (i, α) (j, β) * ((if j = k then (1 : ℝ) else 0) * u β)) =
        ((if i = k then (1 : ℝ) else 0) - (if i = ℓ then 1 else 0)) * u α *
          (M (i, α) (k, β) * u β) := by
      rw [Finset.sum_eq_single k]; · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hℓ_sum : ∑ j : Fin R, ((if i = k then (1 : ℝ) else 0) - (if i = ℓ then 1 else 0)) * u α *
        (M (i, α) (j, β) * ((if j = ℓ then (1 : ℝ) else 0) * u β)) =
        ((if i = k then (1 : ℝ) else 0) - (if i = ℓ then 1 else 0)) * u α *
          (M (i, α) (ℓ, β) * u β) := by
      rw [Finset.sum_eq_single ℓ]; · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ ℓ) h
    have hrew (j : Fin R) :
        ((if i = k then (1 : ℝ) else 0) - (if i = ℓ then 1 else 0)) * u α *
            (M (i, α) (j, β) *
              (((if j = k then (1 : ℝ) else 0) - (if j = ℓ then 1 else 0)) * u β)) =
          ((if i = k then (1 : ℝ) else 0) - (if i = ℓ then 1 else 0)) * u α *
              (M (i, α) (j, β) * ((if j = k then (1 : ℝ) else 0) * u β)) -
            ((if i = k then (1 : ℝ) else 0) - (if i = ℓ then 1 else 0)) * u α *
              (M (i, α) (j, β) * ((if j = ℓ then (1 : ℝ) else 0) * u β)) := by ring
    simp_rw [hrew, Finset.sum_sub_distrib, hk_sum, hℓ_sum]; ring
  have hswap (i : Fin R) (α : Fin D) :
      ∑ j : Fin R, ∑ β : Fin D,
          ((if i = k then (1 : ℝ) else 0) - (if i = ℓ then 1 else 0)) * u α *
            (M (i, α) (j, β) *
              (((if j = k then (1 : ℝ) else 0) - (if j = ℓ then 1 else 0)) * u β)) =
        ∑ β : Fin D, ((if i = k then (1 : ℝ) else 0) - (if i = ℓ then 1 else 0)) * u α *
          ((M (i, α) (k, β) - M (i, α) (ℓ, β)) * u β) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun β _ ↦ hcol i α β
  simp_rw [hswap]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hk_sum : ∑ i : Fin R, (if i = k then (1 : ℝ) else 0) * u α *
      ((M (i, α) (k, β) - M (i, α) (ℓ, β)) * u β) =
      u α * ((M (k, α) (k, β) - M (k, α) (ℓ, β)) * u β) := by
    rw [Finset.sum_eq_single k]; · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hℓ_sum : ∑ i : Fin R, (if i = ℓ then (1 : ℝ) else 0) * u α *
      ((M (i, α) (k, β) - M (i, α) (ℓ, β)) * u β) =
      u α * ((M (ℓ, α) (k, β) - M (ℓ, α) (ℓ, β)) * u β) := by
    rw [Finset.sum_eq_single ℓ]; · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ ℓ) h
  have hrew (i : Fin R) :
      ((if i = k then (1 : ℝ) else 0) - (if i = ℓ then 1 else 0)) * u α *
          ((M (i, α) (k, β) - M (i, α) (ℓ, β)) * u β) =
        (if i = k then (1 : ℝ) else 0) * u α * ((M (i, α) (k, β) - M (i, α) (ℓ, β)) * u β) -
          (if i = ℓ then (1 : ℝ) else 0) * u α *
            ((M (i, α) (k, β) - M (i, α) (ℓ, β)) * u β) := by ring
  simp_rw [hrew, Finset.sum_sub_distrib, hk_sum, hℓ_sum]; ring

private lemma l2_opNorm_blockDiffSub_le {R D : ℕ} (k ℓ : Fin R)
    (M : Matrix (Fin R × Fin D) (Fin R × Fin D) ℝ) :
    ‖blockDiffSub k ℓ M‖ ≤ 4 * ‖M‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hslice (m₁ m₂ : Fin R) :
      ‖WithLp.toLp 2 (fun α : Fin D ↦ (M *ᵥ blockUnitVec m₂ x.ofLp) (m₁, α))‖ ≤ ‖M‖ * ‖x‖ := by
    have hsq : ‖WithLp.toLp 2 (fun α : Fin D ↦ (M *ᵥ blockUnitVec m₂ x.ofLp) (m₁, α))‖ ^ 2 ≤
        ‖WithLp.toLp 2 (M *ᵥ blockUnitVec m₂ x.ofLp)‖ ^ 2 := by
      rw [norm_toLp_two_sq, norm_toLp_two_sq, Fintype.sum_prod_type]
      exact Finset.single_le_sum
        (f := fun i : Fin R ↦ ∑ α : Fin D, (M *ᵥ blockUnitVec m₂ x.ofLp) (i, α) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m₁)
    calc
      ‖WithLp.toLp 2 (fun α : Fin D ↦ (M *ᵥ blockUnitVec m₂ x.ofLp) (m₁, α))‖
          ≤ ‖WithLp.toLp 2 (M *ᵥ blockUnitVec m₂ x.ofLp)‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      _ ≤ ‖M‖ * ‖WithLp.toLp 2 (blockUnitVec m₂ x.ofLp)‖ :=
        M.l2_opNorm_mulVec (WithLp.toLp 2 (blockUnitVec m₂ x.ofLp))
      _ = ‖M‖ * ‖x‖ := by rw [norm_toLp_blockUnitVec, WithLp.toLp_ofLp]
  have hdecomp :
      WithLp.toLp 2 (blockDiffSub k ℓ M *ᵥ x.ofLp) =
        WithLp.toLp 2 (fun α ↦ (M *ᵥ blockUnitVec k x.ofLp) (k, α)) +
        WithLp.toLp 2 (fun α ↦ (M *ᵥ blockUnitVec ℓ x.ofLp) (ℓ, α)) -
        WithLp.toLp 2 (fun α ↦ (M *ᵥ blockUnitVec ℓ x.ofLp) (k, α)) -
        WithLp.toLp 2 (fun α ↦ (M *ᵥ blockUnitVec k x.ofLp) (ℓ, α)) := by
    ext α
    have hmul (m₁ m₂ : Fin R) :
        (M *ᵥ blockUnitVec m₂ x.ofLp) (m₁, α) = ∑ β : Fin D, M (m₁, α) (m₂, β) * x.ofLp β := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockUnitVec_apply]
      rw [Finset.sum_eq_single m₂]; · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ m₂) h
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply, hmul]
    simp only [Matrix.mulVec, dotProduct, blockDiffSub, Matrix.of_apply, sub_mul, add_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
  change ‖WithLp.toLp 2 (blockDiffSub k ℓ M *ᵥ x.ofLp)‖ ≤ 4 * ‖M‖ * ‖x‖
  rw [hdecomp]
  calc
    ‖WithLp.toLp 2 (fun α ↦ (M *ᵥ blockUnitVec k x.ofLp) (k, α)) +
          WithLp.toLp 2 (fun α ↦ (M *ᵥ blockUnitVec ℓ x.ofLp) (ℓ, α)) -
          WithLp.toLp 2 (fun α ↦ (M *ᵥ blockUnitVec ℓ x.ofLp) (k, α)) -
          WithLp.toLp 2 (fun α ↦ (M *ᵥ blockUnitVec k x.ofLp) (ℓ, α))‖
        ≤ ‖WithLp.toLp 2 (fun α ↦ (M *ᵥ blockUnitVec k x.ofLp) (k, α)) +
            WithLp.toLp 2 (fun α ↦ (M *ᵥ blockUnitVec ℓ x.ofLp) (ℓ, α)) -
            WithLp.toLp 2 (fun α ↦ (M *ᵥ blockUnitVec ℓ x.ofLp) (k, α))‖ +
          ‖WithLp.toLp 2 (fun α ↦ (M *ᵥ blockUnitVec k x.ofLp) (ℓ, α))‖ := norm_sub_le _ _
    _ ≤ ‖WithLp.toLp 2 (fun α ↦ (M *ᵥ blockUnitVec k x.ofLp) (k, α)) +
          WithLp.toLp 2 (fun α ↦ (M *ᵥ blockUnitVec ℓ x.ofLp) (ℓ, α))‖ +
        ‖WithLp.toLp 2 (fun α ↦ (M *ᵥ blockUnitVec ℓ x.ofLp) (k, α))‖ +
        ‖WithLp.toLp 2 (fun α ↦ (M *ᵥ blockUnitVec k x.ofLp) (ℓ, α))‖ := by
      gcongr; exact norm_sub_le _ _
    _ ≤ ‖WithLp.toLp 2 (fun α ↦ (M *ᵥ blockUnitVec k x.ofLp) (k, α))‖ +
        ‖WithLp.toLp 2 (fun α ↦ (M *ᵥ blockUnitVec ℓ x.ofLp) (ℓ, α))‖ +
        ‖WithLp.toLp 2 (fun α ↦ (M *ᵥ blockUnitVec ℓ x.ofLp) (k, α))‖ +
        ‖WithLp.toLp 2 (fun α ↦ (M *ᵥ blockUnitVec k x.ofLp) (ℓ, α))‖ := by
      gcongr; exact norm_add_le _ _
    _ ≤ ‖M‖ * ‖x‖ + ‖M‖ * ‖x‖ + ‖M‖ * ‖x‖ + ‖M‖ * ‖x‖ := by gcongr <;> exact hslice _ _
    _ = 4 * ‖M‖ * ‖x‖ := by ring

private lemma sum_weightedRankOneSum_norm_mulVec_sq_le
    {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (ξ : α → ℝ) (y : α → ι → ℝ) {z : ℂ} (hz : z.im ≠ 0) (q₀ : ι) :
    let G : Matrix ι ι ℂ := ((weightedRankOneSum ξ y).map Complex.ofReal - z • 1)⁻¹
    ∑ a : α, ξ a * ‖(G *ᵥ vecOfReal (y a)) q₀‖ ^ 2 ≤
      |z.im|⁻¹ * (‖z‖ * |z.im|⁻¹ + 1) := by
  intro G
  let L : Matrix ι ι ℝ := weightedRankOneSum ξ y
  have hL : L.IsHermitian := isHermitian_weightedRankOneSum ξ y
  have hGT : Gᵀ = G := IsHermitian.transpose_inv_map_ofReal_sub_smul_one hL z
  have hAG : L.map Complex.ofReal * G = z • G + 1 := by
    have hunit : IsUnit ((L.map Complex.ofReal - z • 1).det) :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hL.map_ofReal.isUnit_sub_smul_one_of_im_ne_zero hz)
    have hmul : (L.map Complex.ofReal - z • 1) * G = 1 := Matrix.mul_nonsing_inv _ hunit
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_iff_eq_add, add_comm] at hmul
    exact hmul
  have hsum_eq :
      ∑ a : α, (ξ a : ℂ) * (star ((G *ᵥ vecOfReal (y a)) q₀) * (G *ᵥ vecOfReal (y a)) q₀) =
        (Gᴴ * (z • G + 1)) q₀ q₀ := by
    rw [← hAG]
    have hterm (a : α) :
        (ξ a : ℂ) * (star ((G *ᵥ vecOfReal (y a)) q₀) * (G *ᵥ vecOfReal (y a)) q₀) =
          ∑ q₁ : ι, ∑ q₂ : ι,
            Gᴴ q₀ q₁ * (((ξ a : ℂ) * ((y a q₁ : ℂ) * (y a q₂ : ℂ))) * G q₂ q₀) := by
      have hGsym (q₁ : ι) : star (G q₀ q₁) = Gᴴ q₀ q₁ := by
        have h1 : G q₀ q₁ = G q₁ q₀ := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hGT q₁) q₀
        rw [h1, Matrix.conjTranspose_apply]
      simp only [Matrix.mulVec, dotProduct, vecOfReal_apply, star_sum, star_mul, Complex.star_def,
        Complex.conj_ofReal, hGsym, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
      have hGsym2 : G q₀ q₂ = G q₂ q₀ := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hGT q₂) q₀
      rw [hGsym2]; ring
    simp_rw [hterm]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    rw [Finset.sum_comm]
    simp only [Matrix.mul_apply, Matrix.map_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
    simp only [L, weightedRankOneSum_apply, ofReal_sum, ofReal_mul, Finset.mul_sum, Finset.sum_mul]
  have hre_eq :
      ∑ a : α, ξ a * ‖(G *ᵥ vecOfReal (y a)) q₀‖ ^ 2 = ((Gᴴ * (z • G + 1)) q₀ q₀).re := by
    have hpt (a : α) :
        ((ξ a : ℂ) * (star ((G *ᵥ vecOfReal (y a)) q₀) * (G *ᵥ vecOfReal (y a)) q₀)).re =
          ξ a * ‖(G *ᵥ vecOfReal (y a)) q₀‖ ^ 2 := by
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    rw [← hsum_eq, Complex.re_sum]
    exact Finset.sum_congr rfl fun a _ ↦ (hpt a).symm
  have hG_norm : ‖G‖ ≤ |z.im|⁻¹ := hL.map_ofReal.l2_opNorm_inv_sub_smul_one_le hz
  have hGH_norm : ‖Gᴴ‖ ≤ |z.im|⁻¹ := by
    have hHerm : (Gᴴ)ᴴ = G := Matrix.conjTranspose_conjTranspose G
    calc
      ‖Gᴴ‖ = ‖(Gᴴ)ᴴ‖ := (Matrix.l2_opNorm_conjTranspose Gᴴ).symm
      _ = ‖G‖ := by rw [hHerm]
      _ ≤ |z.im|⁻¹ := hG_norm
  have hone_norm : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  have hrhs_norm : ‖Gᴴ * (z • G + 1)‖ ≤ |z.im|⁻¹ * (‖z‖ * |z.im|⁻¹ + 1) := by
    calc
      ‖Gᴴ * (z • G + 1)‖ ≤ ‖Gᴴ‖ * ‖z • G + 1‖ := norm_mul_le _ _
      _ ≤ ‖Gᴴ‖ * (‖z • G‖ + ‖(1 : Matrix ι ι ℂ)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      _ = ‖Gᴴ‖ * (‖z‖ * ‖G‖ + ‖(1 : Matrix ι ι ℂ)‖) := by rw [norm_smul]
      _ ≤ |z.im|⁻¹ * (‖z‖ * |z.im|⁻¹ + 1) := by gcongr
  rw [hre_eq]
  exact (Complex.re_le_norm _).trans ((Matrix.norm_apply_le_l2_opNorm _ q₀ q₀).trans hrhs_norm)

end SparseBlockAlgebra

/-! ### 2. Variance bound for `tr(Q^{kℓ} G_r)` (`Lemma \ref{l:var2}`) -/

section BlockDiffCovTraceVariance

/-- Quantitative variance bound for `(Q^{kℓ} G).trace` (`Lemma \ref{l:var2}`): for `1 ≤ D`,
Bernoulli-supported weights `ξ_q ∈ {0, 1}` a.e., and block vectors bounded by `‖v_q‖₂² ≤ C₀` a.e.,
`Var[tr(Q^{kℓ} G)] ≤ (32 * max C₀ 0 / |z.im| ^ 3) * (‖z‖ / |z.im| + 1) * D⁻¹`. -/
theorem integral_norm_trace_blockDiffCov_mul_inv_blockLaplacianMatrix_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {R D : ℕ} (hD : 1 ≤ D)
    {ξ : UpperPair R → Ω → ℝ} (hξ_meas : ∀ q, AEMeasurable (ξ q) P)
    (hiξ : iIndepFun ξ P) (hξ_zero_one : ∀ q, ∀ᵐ ω ∂P, ξ q ω = 0 ∨ ξ q ω = 1)
    {v : UpperPair R → Ω → Fin D → ℝ} (hv_meas : ∀ q, AEMeasurable (v q) P)
    (hiv : iIndepFun v P) (hξv : IndepFun (fun ω q ↦ ξ q ω) (fun ω q ↦ v q ω) P)
    {C₀ : ℝ} (hv_bdd : ∀ q, ∀ᵐ ω ∂P, ‖WithLp.toLp 2 (v q ω)‖ ^ 2 ≤ C₀)
    (k ℓ : Fin R) {z : ℂ} (hz : z.im ≠ 0) :
    let G : Ω → Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ := fun ω ↦
      ((blockLaplacianMatrix (fun q ↦ ξ q ω) (fun q ↦ v q ω)).map Complex.ofReal - z • 1)⁻¹
    let Q : Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ := (blockDiffCov D k ℓ).map Complex.ofReal
    ∫ ω, ‖(Q * G ω).trace - ∫ ω', (Q * G ω').trace ∂P‖ ^ 2 ∂P ≤
      (32 * max C₀ 0 / |z.im| ^ 3) * (‖z‖ / |z.im| + 1) * (D : ℝ)⁻¹ := by
  intro G Q
  let Y : UpperPair R → Ω → Fin R × Fin D → ℝ := fun p ω ↦ blockDiffVec p.1.1 p.1.2 (v p ω)
  have hY_meas (p : UpperPair R) : AEMeasurable (Y p) P := by
    have hmap : Measurable (fun u : Fin D → ℝ ↦ blockDiffVec p.1.1 p.1.2 u) :=
      measurable_pi_iff.2 fun q ↦ by
        simp only [blockDiffVec_apply]; exact measurable_const.mul (measurable_pi_apply q.2)
    exact hmap.comp_aemeasurable (hv_meas p)
  have hiY : iIndepFun Y P :=
    hiv.comp (fun p u ↦ blockDiffVec p.1.1 p.1.2 u) fun p ↦
      measurable_pi_iff.2 fun q ↦ by
        simp only [blockDiffVec_apply]; exact measurable_const.mul (measurable_pi_apply q.2)
  have hξY : IndepFun (fun ω p ↦ ξ p ω) (fun ω p ↦ Y p ω) P := by
    have hmap : Measurable (fun w : UpperPair R → Fin D → ℝ ↦
        fun p : UpperPair R ↦ blockDiffVec p.1.1 p.1.2 (w p)) :=
      measurable_pi_iff.2 fun p ↦ measurable_pi_iff.2 fun q ↦ by
        simp only [blockDiffVec_apply]
        exact measurable_const.mul ((measurable_pi_apply q.2).comp (measurable_pi_apply p))
    exact hξv.comp measurable_id hmap
  have hG_eq (ω : Ω) :
      G ω = ((weightedRankOneSum (fun p ↦ ξ p ω) (fun p ↦ Y p ω)).map Complex.ofReal -
        z • 1)⁻¹ := by
    dsimp only [G, Y]; rw [blockLaplacianMatrix_eq_weightedRankOneSum]
  simp_rw [hG_eq]
  refine (integral_norm_trace_weightedRankOneSum_sub_mean_sq_le
    hξ_meas hiξ hY_meas hiY hξY Q hz).trans ?_
  let G_full : Ω → Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ := fun ω ↦
    ((weightedRankOneSum (fun p ↦ ξ p ω) (fun p ↦ Y p ω)).map Complex.ofReal - z • 1)⁻¹
  let G_er : UpperPair R → Ω → Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ := fun p ω ↦
    ((weightedRankOneSumErase (fun b ↦ ξ b ω) (fun b ↦ Y b ω) p).map Complex.ofReal - z • 1)⁻¹
  have hint_term (p : UpperPair R) :
      Integrable (fun ω ↦ ‖(Q * (G_full ω - G_er p ω)).trace‖ ^ 2) P := by
    have hm1 := (memLp_trace_mul_inv_weightedRankOneSum hξ_meas hY_meas Q hz).aemeasurable
    have hm2 : AEMeasurable (fun ω ↦ (Q * G_er p ω).trace) P :=
      (Finset.measurable_sum _ fun _ _ ↦ Matrix.measurable_apply).comp_aemeasurable
        (aemeasurable_mul_inv_weightedRankOneSumErase hξ_meas hY_meas Q z p)
    have hmeq : (fun ω ↦ ‖(Q * (G_full ω - G_er p ω)).trace‖ ^ 2) =
        fun ω ↦ ‖(Q * G_full ω).trace - (Q * G_er p ω).trace‖ ^ 2 :=
      funext fun ω ↦ by rw [Matrix.mul_sub, Matrix.trace_sub]
    rw [hmeq]
    refine Integrable.of_bound ((hm1.sub hm2).norm.pow_const 2).aestronglyMeasurable
      (((Fintype.card (Fin R × Fin D) : ℝ) * (‖Q‖ * (2 * |z.im|⁻¹))) ^ 2)
      (.of_forall fun ω ↦ ?_)
    have hGf : ‖G_full ω‖ ≤ |z.im|⁻¹ :=
      (isHermitian_weightedRankOneSum _ _).map_ofReal.l2_opNorm_inv_sub_smul_one_le hz
    have hGe : ‖G_er p ω‖ ≤ |z.im|⁻¹ :=
      (isHermitian_weightedRankOneSumErase _ _ p).map_ofReal.l2_opNorm_inv_sub_smul_one_le hz
    have htr1 : ‖(Q * G_full ω).trace - (Q * G_er p ω).trace‖ ≤
        (Fintype.card (Fin R × Fin D) : ℝ) * (‖Q‖ * (2 * |z.im|⁻¹)) := by
      rw [← Matrix.trace_sub, ← Matrix.mul_sub]
      refine (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _)))
          (Nat.cast_nonneg _))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) htr1 2
  rw [← integral_finsetSum Finset.univ fun p _ ↦ hint_term p]
  have hae_all : ∀ᵐ ω ∂P,
      (∀ p : UpperPair R, ξ p ω = 0 ∨ ξ p ω = 1) ∧
        (∀ p : UpperPair R, ‖WithLp.toLp 2 (v p ω)‖ ^ 2 ≤ C₀) :=
    (ae_all_iff.2 hξ_zero_one).and (ae_all_iff.2 hv_bdd)
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hD)
  have hz_pos : 0 < |z.im| := abs_pos.mpr hz
  have hC₀_nn : 0 ≤ max C₀ 0 := le_max_right C₀ 0
  have hae_sum : ∀ᵐ ω ∂P,
      ∑ p : UpperPair R, ‖(Q * (G_full ω - G_er p ω)).trace‖ ^ 2 ≤
        (32 * max C₀ 0 / |z.im| ^ 3) * (‖z‖ / |z.im| + 1) * (D : ℝ)⁻¹ := by
    filter_upwards [hae_all] with ω ⟨hξω, hvω⟩
    have hpt (p : UpperPair R) :
        ‖(Q * (G_full ω - G_er p ω)).trace‖ ^ 2 ≤
          ((D : ℝ)⁻¹) ^ 2 * (8 * max C₀ 0 / |z.im| ^ 2) *
            (2 * ∑ γ : Fin D, ξ p ω * ‖(G_full ω *ᵥ vecOfReal (Y p ω)) (k, γ)‖ ^ 2 +
              2 * ∑ γ : Fin D, ξ p ω * ‖(G_full ω *ᵥ vecOfReal (Y p ω)) (ℓ, γ)‖ ^ 2) := by
      have htr :
          (Q * (G_full ω - G_er p ω)).trace =
            -(ξ p ω : ℂ) *
              ((G_er p ω *ᵥ vecOfReal (Y p ω)) ⬝ᵥ
                (Q *ᵥ (G_full ω *ᵥ vecOfReal (Y p ω)))) := by
        have h1 :
            (Q * (G_full ω - G_er p ω)).trace =
              -(ξ p ω : ℂ) *
                (vecOfReal (Y p ω) ⬝ᵥ
                  ((G_er p ω * Q * G_full ω) *ᵥ vecOfReal (Y p ω))) := by
          dsimp only [G_full, G_er]
          rw [weightedRankOneSum_eq_erase_add (fun b ↦ ξ b ω) (fun b ↦ Y b ω) p]
          exact IsHermitian.trace_mul_inv_map_ofReal_add_smul_vecMulVec_sub
            (isHermitian_weightedRankOneSumErase _ _ p) Q (ξ p ω) (Y p ω) hz
        rw [h1]; congr 1
        have hGerT : (G_er p ω)ᵀ = G_er p ω :=
          IsHermitian.transpose_inv_map_ofReal_sub_smul_one
            (isHermitian_weightedRankOneSumErase _ _ p) z
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, hGerT, Matrix.mulVec_mulVec]
      rw [htr, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        zero_or_one_sq (hξω p)]
      have hbil := norm_dotProduct_map_ofReal_blockDiffCov_mulVec_sq_le k ℓ
        (G_er p ω *ᵥ vecOfReal (Y p ω)) (G_full ω *ᵥ vecOfReal (Y p ω))
      have hYp_norm : ‖WithLp.toLp 2 (Y p ω)‖ ^ 2 ≤ 2 * max C₀ 0 := by
        dsimp only [Y]; rw [norm_toLp_blockDiffVec_sq (ne_of_lt p.2)]
        exact mul_le_mul_of_nonneg_left ((hvω p).trans (le_max_left C₀ 0)) zero_le_two
      have hGer_norm : ‖G_er p ω‖ ≤ |z.im|⁻¹ :=
        (isHermitian_weightedRankOneSumErase _ _ p).map_ofReal.l2_opNorm_inv_sub_smul_one_le hz
      have hX_norm_sq : ‖WithLp.toLp 2 (G_er p ω *ᵥ vecOfReal (Y p ω))‖ ^ 2 ≤
          2 * max C₀ 0 / |z.im| ^ 2 := by
        have hmv := (G_er p ω).l2_opNorm_mulVec (WithLp.toLp 2 (vecOfReal (Y p ω)))
        rw [norm_toLp_vecOfReal] at hmv
        have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hmv
        rw [mul_pow] at hsq
        calc
          ‖WithLp.toLp 2 (G_er p ω *ᵥ vecOfReal (Y p ω))‖ ^ 2
              ≤ ‖G_er p ω‖ ^ 2 * ‖WithLp.toLp 2 (Y p ω)‖ ^ 2 := hsq
          _ ≤ (|z.im|⁻¹) ^ 2 * (2 * max C₀ 0) := by gcongr
          _ = 2 * max C₀ 0 / |z.im| ^ 2 := by ring
      have hX_slice :
          ∑ γ : Fin D,
              ‖(G_er p ω *ᵥ vecOfReal (Y p ω)) (k, γ) -
                (G_er p ω *ᵥ vecOfReal (Y p ω)) (ℓ, γ)‖ ^ 2 ≤
            8 * max C₀ 0 / |z.im| ^ 2 := by
        calc
          ∑ γ : Fin D,
              ‖(G_er p ω *ᵥ vecOfReal (Y p ω)) (k, γ) -
                (G_er p ω *ᵥ vecOfReal (Y p ω)) (ℓ, γ)‖ ^ 2
              ≤ 2 * ∑ γ : Fin D, ‖(G_er p ω *ᵥ vecOfReal (Y p ω)) (k, γ)‖ ^ 2 +
                  2 * ∑ γ : Fin D, ‖(G_er p ω *ᵥ vecOfReal (Y p ω)) (ℓ, γ)‖ ^ 2 :=
            sum_norm_sub_slice_sq_le _ k ℓ
          _ ≤ 2 * (2 * max C₀ 0 / |z.im| ^ 2) + 2 * (2 * max C₀ 0 / |z.im| ^ 2) := by
            gcongr <;> exact (sum_norm_sq_slice_le _ _).trans hX_norm_sq
          _ = 8 * max C₀ 0 / |z.im| ^ 2 := by ring
      have hY_slice := sum_norm_sub_slice_sq_le (G_full ω *ᵥ vecOfReal (Y p ω)) k ℓ
      have hstep :
          ‖(G_er p ω *ᵥ vecOfReal (Y p ω)) ⬝ᵥ
              (Q *ᵥ (G_full ω *ᵥ vecOfReal (Y p ω)))‖ ^ 2 ≤
            ((D : ℝ)⁻¹) ^ 2 * (8 * max C₀ 0 / |z.im| ^ 2) *
              (2 * ∑ γ : Fin D, ‖(G_full ω *ᵥ vecOfReal (Y p ω)) (k, γ)‖ ^ 2 +
                2 * ∑ γ : Fin D, ‖(G_full ω *ᵥ vecOfReal (Y p ω)) (ℓ, γ)‖ ^ 2) :=
        hbil.trans (mul_le_mul (mul_le_mul_of_nonneg_left hX_slice (sq_nonneg _)) hY_slice
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
      refine (mul_le_mul_of_nonneg_left hstep (zero_or_one_nonneg (hξω p))).trans_eq ?_
      simp only [mul_add, Finset.mul_sum]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun _ _ ↦ by ring)
        (Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hswap (m : Fin R) :
        (∑ p : UpperPair R, ∑ γ : Fin D, ξ p ω * ‖(G_full ω *ᵥ vecOfReal (Y p ω)) (m, γ)‖ ^ 2) =
          ∑ γ : Fin D, ∑ p : UpperPair R, ξ p ω * ‖(G_full ω *ᵥ vecOfReal (Y p ω)) (m, γ)‖ ^ 2 :=
      Finset.sum_comm
    have hcol_bound (m : Fin R) :
        ∑ γ : Fin D, ∑ p : UpperPair R, ξ p ω * ‖(G_full ω *ᵥ vecOfReal (Y p ω)) (m, γ)‖ ^ 2 ≤
          (D : ℝ) * (|z.im|⁻¹ * (‖z‖ * |z.im|⁻¹ + 1)) := by
      have hγ (γ : Fin D) :
          ∑ p : UpperPair R, ξ p ω * ‖(G_full ω *ᵥ vecOfReal (Y p ω)) (m, γ)‖ ^ 2 ≤
            |z.im|⁻¹ * (‖z‖ * |z.im|⁻¹ + 1) :=
        sum_weightedRankOneSum_norm_mulVec_sq_le (fun p ↦ ξ p ω) (fun p ↦ Y p ω) hz (m, γ)
      exact (Finset.sum_le_sum fun γ _ ↦ hγ γ).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    calc
      ∑ p : UpperPair R, ‖(Q * (G_full ω - G_er p ω)).trace‖ ^ 2
          ≤ ∑ p : UpperPair R, ((D : ℝ)⁻¹) ^ 2 * (8 * max C₀ 0 / |z.im| ^ 2) *
              (2 * ∑ γ : Fin D, ξ p ω * ‖(G_full ω *ᵥ vecOfReal (Y p ω)) (k, γ)‖ ^ 2 +
                2 * ∑ γ : Fin D, ξ p ω * ‖(G_full ω *ᵥ vecOfReal (Y p ω)) (ℓ, γ)‖ ^ 2) :=
        Finset.sum_le_sum fun p _ ↦ hpt p
      _ = ((D : ℝ)⁻¹) ^ 2 * (8 * max C₀ 0 / |z.im| ^ 2) *
            (2 * ∑ γ : Fin D, ∑ p : UpperPair R,
                ξ p ω * ‖(G_full ω *ᵥ vecOfReal (Y p ω)) (k, γ)‖ ^ 2 +
              2 * ∑ γ : Fin D, ∑ p : UpperPair R,
                ξ p ω * ‖(G_full ω *ᵥ vecOfReal (Y p ω)) (ℓ, γ)‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hswap k, hswap ℓ]
      _ ≤ ((D : ℝ)⁻¹) ^ 2 * (8 * max C₀ 0 / |z.im| ^ 2) *
            (2 * ((D : ℝ) * (|z.im|⁻¹ * (‖z‖ * |z.im|⁻¹ + 1))) +
              2 * ((D : ℝ) * (|z.im|⁻¹ * (‖z‖ * |z.im|⁻¹ + 1)))) := by
        gcongr
        · exact hcol_bound k
        · exact hcol_bound ℓ
      _ = (32 * max C₀ 0 / |z.im| ^ 3) * (‖z‖ / |z.im| + 1) * (D : ℝ)⁻¹ := by
        field_simp [hD_pos.ne', hz_pos.ne']; ring
  exact (integral_mono_ae (integrable_finsetSum Finset.univ fun p _ ↦ hint_term p)
    (integrable_const _) hae_sum).trans_eq (by simp)

/-- Uniform self-averaging of `tr(Q^{kℓ} G_r)` (`Lemma \ref{l:var2}`): as `d_r → ∞`,
`sup_{k, ℓ} Var[tr(Q^{kℓ} (ℒ_{rd} - z I)⁻¹)] → 0` for every `z : ℂ` with `z.im ≠ 0`. -/
theorem tendsto_integral_norm_trace_blockDiffCov_mul_inv_blockLaplacianMatrix
    {R D : ℕ → ℕ} (hD_top : Tendsto D atTop atTop)
    {Ω : ℕ → Type*} [∀ r, MeasurableSpace (Ω r)]
    {P : ∀ r, Measure (Ω r)} [∀ r, IsProbabilityMeasure (P r)]
    {ξ : ∀ r, UpperPair (R r) → Ω r → ℝ}
    (hξ_meas : ∀ r q, AEMeasurable (ξ r q) (P r))
    (hiξ : ∀ r, iIndepFun (ξ r) (P r))
    (hξ_zero_one : ∀ r q, ∀ᵐ ω ∂(P r), ξ r q ω = 0 ∨ ξ r q ω = 1)
    {v : ∀ r, UpperPair (R r) → Ω r → Fin (D r) → ℝ}
    (hv_meas : ∀ r q, AEMeasurable (v r q) (P r))
    (hiv : ∀ r, iIndepFun (v r) (P r))
    (hξv : ∀ r, IndepFun (fun ω q ↦ ξ r q ω) (fun ω q ↦ v r q ω) (P r))
    {C₀ : ℝ} (hv_bdd : ∀ r q, ∀ᵐ ω ∂(P r), ‖WithLp.toLp 2 (v r q ω)‖ ^ 2 ≤ C₀)
    {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun r ↦ ⨆ (k : Fin (R r)) (ℓ : Fin (R r)),
      ∫ ω, ‖((blockDiffCov (D r) k ℓ).map Complex.ofReal *
          ((blockLaplacianMatrix (fun q ↦ ξ r q ω) (fun q ↦ v r q ω)).map Complex.ofReal -
            z • 1)⁻¹).trace -
        ∫ ω', ((blockDiffCov (D r) k ℓ).map Complex.ofReal *
          ((blockLaplacianMatrix (fun q ↦ ξ r q ω') (fun q ↦ v r q ω')).map Complex.ofReal -
            z • 1)⁻¹).trace ∂(P r)‖ ^ 2 ∂(P r))
      atTop (𝓝 0) := by
  let K : ℝ := (32 * max C₀ 0 / |z.im| ^ 3) * (‖z‖ / |z.im| + 1)
  have hK_nn : 0 ≤ K := by
    have hz_pos : 0 < |z.im| := abs_pos.mpr hz
    have hC₀_nn : 0 ≤ max C₀ 0 := le_max_right C₀ 0
    dsimp only [K]; positivity
  have hlim : Tendsto (fun r ↦ K * (D r : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hD_top))
  refine squeeze_zero' (Eventually.of_forall fun r ↦ ?_) ?_ hlim
  · refine Real.iSup_nonneg fun k ↦ Real.iSup_nonneg fun ℓ ↦ ?_
    exact integral_nonneg fun _ ↦ sq_nonneg _
  · filter_upwards [hD_top.eventually (eventually_ge_atTop 1)] with r hr
    refine Real.iSup_le (fun k ↦ Real.iSup_le (fun ℓ ↦ ?_) (by positivity)) (by positivity)
    exact integral_norm_trace_blockDiffCov_mul_inv_blockLaplacianMatrix_le
      hr (hξ_meas r) (hiξ r) (hξ_zero_one r) (hv_meas r) (hiv r) (hξv r) (hv_bdd r) k ℓ hz

end BlockDiffCovTraceVariance

end Papers.arxiv_2103_03204
