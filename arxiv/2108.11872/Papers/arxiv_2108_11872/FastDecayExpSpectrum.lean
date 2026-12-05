module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Richards, Edgar Dobriban, Patrick
   Rebeschini, "Comparing Classes of Estimators: When does Gradient Descent Beat Ridge
   Regression in Linear Models?", arXiv:2108.11872, https://arxiv.org/abs/2108.11872. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2108_11872.FastDecayBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Exponential-Decay Spectral Threshold Bounds and Diagonal Gaussian Models

Formalization of spectral helper utilities, diagonal Gaussian model eigenvalue identification, and
the explicit upper bounds and diagonal Gaussian counterexamples for the decreasing-error threshold
`fastDecayUMin` ($u_{\min}(\eta)$) and its $1/16$ relaxation `fastDecayUMinWith (1 / 16)` when the
empirical covariance eigenvalues decay exponentially ($s_i = e^{-\rho (i - 1)}$).

## Main declarations

- `Papers.arxiv_2108_11872.expDecayC`: exponential-decay threshold factor $C_{\rho}$.
- `Papers.arxiv_2108_11872.diag_gaussian_sampleCov`,
  `Papers.arxiv_2108_11872.diag_gaussian_rank`,
  `Papers.arxiv_2108_11872.diag_gaussian_eigenvalues`,
  `Papers.arxiv_2108_11872.diag_gaussian_posEigenvalues`,
  `Papers.arxiv_2108_11872.rank2_small_model_bounds`: spectral identification and rank-2 lower
  bound lemmas for diagonal Gaussian linear regression models.
- `Papers.arxiv_2108_11872.exp_decay_uMinWith_bound`,
  `Papers.arxiv_2108_11872.exp_decay_uMin_bound`: explicit geometric-series upper bounds on
  `fastDecayUMinWith (1 / 16)` and `fastDecayUMin` under exponential decay ($0 < \rho \le 2$,
  $\lambda_{\star} \le 1 / 2$).
- `Papers.arxiv_2108_11872.exp_decay_uMin_counterexample_large_rho`,
  `Papers.arxiv_2108_11872.exp_decay_uMin_counterexample_small_rank`,
  `Papers.arxiv_2108_11872.exp_decay_uMin_counterexample_lam_near_one`: concrete diagonal
  Gaussian counterexamples for large $\rho$, insufficient rank, and $\lambda_{\star}$ near $1$.

## Source correspondence

- Exponential-decay threshold proposition (`prop:Expdecay`): Appendix B.8, lines 38–50 and
  473–549.

## Formalization Notes

- Proposition `prop:Expdecay` drops the $i = 1$ leading term $1$ in $\sum_{i=1}^r s_i \le 1 +
  \rho^{-1}$, causing the stated bound to fail for large $\rho$ (witnessed by
  `exp_decay_uMin_counterexample_large_rho` at $\rho = 10$), omits the rank hypothesis
  $1 + \rho^{-1} \log(1 / \lambda_{\star}) \le r$ (witnessed by
  `exp_decay_uMin_counterexample_small_rank`), and requires bounding $\lambda_{\star}$ away from
  $1$ (e.g., $\lambda_{\star} \le 1 / 2$; witnessed by
  `exp_decay_uMin_counterexample_lam_near_one` at $\lambda_{\star} = 999 / 1000$).
-/

public section

noncomputable section

open MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2108_11872

/-! ### Exponential Threshold Constant and Elementary Helpers -/

section Constants

/-- Exponential-decay threshold constant
$C_{\rho} = 2 e + 4 e^{1 + \rho} (1 - e^{-1/64})^{-1}$. -/
@[expose] def expDecayC (ρ : ℝ) : ℝ :=
  2 * Real.exp 1 + 4 * Real.exp (1 + ρ) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹

theorem expDecayC_def (ρ : ℝ) :
    expDecayC ρ =
      2 * Real.exp 1 + 4 * Real.exp (1 + ρ) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹ := rfl

@[simp, grind =]
theorem expDecayC_apply (ρ : ℝ) :
    expDecayC ρ =
      2 * Real.exp 1 + 4 * Real.exp (1 + ρ) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹ := rfl

/-- Rational enclosure `x / (1 + x) ≤ 1 - exp (-x) ≤ x` for `0 < x`. -/
theorem one_sub_exp_neg_bounds {x : ℝ} (hx : 0 < x) :
    x / (1 + x) ≤ 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) ≤ x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h3 : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by positivity) h2
  have h4 : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity of `1 - exp (-1/64)`. -/
theorem c64_pos : 0 < 1 - Real.exp (-(1 / 64 : ℝ)) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))

/-- Upper bound `1 - exp (-1/64) ≤ 1/64`. -/
theorem c64_le : 1 - Real.exp (-(1 / 64 : ℝ)) ≤ 1 / 64 :=
  (one_sub_exp_neg_bounds (by norm_num : (0 : ℝ) < 1 / 64)).2

/-- Lower bound `1/65 ≤ 1 - exp (-1/64)`. -/
theorem inv_65_le_c64 : (1 / 65 : ℝ) ≤ 1 - Real.exp (-(1 / 64 : ℝ)) := by
  have h := (one_sub_exp_neg_bounds (by norm_num : (0 : ℝ) < 1 / 64)).1
  norm_num at h; exact h

private lemma inv_c64_ge : (64 : ℝ) ≤ (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹ := by
  rw [le_inv_comm₀ (by norm_num) c64_pos]; simpa only [one_div] using c64_le

private lemma inv_c64_le : (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹ ≤ 65 := by
  rw [inv_le_comm₀ c64_pos (by norm_num)]; simpa only [one_div] using inv_65_le_c64

/-- Strict positivity of `1 - exp (-1/16)`. -/
theorem c16_pos : 0 < 1 - Real.exp (-(1 / 16 : ℝ)) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))

/-- Upper bound `1 - exp (-1/16) ≤ 1/16`. -/
theorem c16_le : 1 - Real.exp (-(1 / 16 : ℝ)) ≤ 1 / 16 :=
  (one_sub_exp_neg_bounds (by norm_num : (0 : ℝ) < 1 / 16)).2

/-- Lower bound `1/17 ≤ 1 - exp (-1/16)`. -/
theorem inv_17_le_c16 : (1 / 17 : ℝ) ≤ 1 - Real.exp (-(1 / 16 : ℝ)) := by
  have h := (one_sub_exp_neg_bounds (by norm_num : (0 : ℝ) < 1 / 16)).1
  norm_num at h; exact h

private lemma inv_c16_ge : (16 : ℝ) ≤ (1 - Real.exp (-(1 / 16 : ℝ)))⁻¹ := by
  rw [le_inv_comm₀ (by norm_num) c16_pos]; simpa only [one_div] using c16_le

/-- Ratio upper bound `(1 - exp (-1/64)) / (1 - exp (-1/16)) ≤ 17/64`. -/
theorem c64_div_c16_le :
    (1 - Real.exp (-(1 / 64 : ℝ))) / (1 - Real.exp (-(1 / 16 : ℝ))) ≤ 17 / 64 := by
  rw [div_le_div_iff₀ c16_pos (by norm_num)]
  have h1 := c64_le; have h2 := inv_17_le_c16; nlinarith

/-- Positivity of `expDecayC ρ` for every `ρ : ℝ`. -/
theorem expDecayC_pos (ρ : ℝ) : 0 < expDecayC ρ := by
  rw [expDecayC_apply]; have hc := c64_pos; positivity

/-- Lower bound `2 < expDecayC ρ` for every `ρ : ℝ`. -/
theorem two_lt_expDecayC (ρ : ℝ) : 2 < expDecayC ρ := by
  rw [expDecayC_apply]; have hc := c64_pos
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have htail : 0 < 4 * Real.exp (1 + ρ) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹ := by positivity
  linarith

/-- Lower bound `695 * Real.exp ρ < expDecayC ρ` for every `ρ : ℝ`. -/
theorem expDecayC_gt_mul_exp {ρ : ℝ} : 695 * Real.exp ρ < expDecayC ρ := by
  rw [expDecayC_apply]; have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hmul : 4 * Real.exp 1 * Real.exp ρ * 64 ≤
      4 * Real.exp (1 + ρ) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹ := by
    rw [Real.exp_add, mul_assoc 4 (Real.exp 1) (Real.exp ρ)]
    exact mul_le_mul_of_nonneg_left inv_c64_ge (by positivity)
  have h2e : 0 < 2 * Real.exp 1 := by positivity
  nlinarith [Real.exp_pos ρ]

/-- Positivity of `fastDecayB lam s` for `0 < lam` and `0 < s`. -/
theorem fastDecayB_pos {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s) :
    0 < fastDecayB lam s := by rw [fastDecayB_apply]; positivity

/-- Upper bound `fastDecayB lam s ≤ lam / s` for `0 < lam` and `0 < s`. -/
theorem fastDecayB_le_div {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s) :
    fastDecayB lam s ≤ lam / s := by
  rw [fastDecayB_apply]; exact div_le_div_of_nonneg_left hlam.le hs (by linarith)

/-- Lower bound `lam / (2 * s) ≤ fastDecayB lam s` when `0 < lam ≤ s`. -/
theorem div_le_fastDecayB {lam s : ℝ} (hlam : 0 < lam) (hls : lam ≤ s) :
    lam / (2 * s) ≤ fastDecayB lam s := by
  rw [fastDecayB_apply]; have hs : 0 < s := hlam.trans_le hls
  exact div_le_div_of_nonneg_left hlam.le (by positivity) (by linarith)

/-- Pointwise quadratic bound `fastDecayB lam s * s * (1 + s / lam) ^ 2 ≤ (2 / lam) * s`. -/
theorem fastDecayQuadTerm_le {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s)
    (hlam1 : lam ≤ 1) (hs1 : s ≤ 1) :
    fastDecayB lam s * s * (1 + s / lam) ^ 2 ≤ (2 / lam) * s := by
  have hid : fastDecayB lam s * s * (1 + s / lam) ^ 2 = s * ((lam + s) / lam) := by
    rw [fastDecayB_apply]; field_simp
  rw [hid, mul_comm (2 / lam)]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hlam.le) hs.le

private lemma rpow_neg_cancel {x p q : ℝ} (hx : 0 < x) (hpq : p * q = 1) : (x ^ p) ^ q = x := by
  rw [← Real.rpow_mul hx.le, hpq, Real.rpow_one]

/-- Equivalence `y < x ^ (-α) ↔ x < y ^ (-α⁻¹)` for `0 < x, y, α`. -/
theorem rpow_neg_lt_iff_gt {x y α : ℝ} (hx : 0 < x) (hy : 0 < y) (hα : 0 < α) :
    y < x ^ (-α) ↔ x < y ^ (-α⁻¹) := by
  constructor <;> intro h
  · have h1 := Real.rpow_lt_rpow_of_neg hy h (neg_lt_zero.mpr (inv_pos.mpr hα))
    rwa [rpow_neg_cancel hx (neg_mul_neg α α⁻¹ ▸ mul_inv_cancel₀ hα.ne')] at h1
  · have h1 := Real.rpow_lt_rpow_of_neg hx h (neg_lt_zero.mpr hα)
    rwa [rpow_neg_cancel hy (neg_mul_neg α⁻¹ α ▸ inv_mul_cancel₀ hα.ne')] at h1

private lemma rpow_neg_le_iff_ge {x y α : ℝ} (hx : 0 < x) (hy : 0 < y) (hα : 0 < α) :
    x ^ (-α) ≤ y ↔ y ^ (-α⁻¹) ≤ x := by
  rw [← not_lt, ← not_lt]; exact not_congr (rpow_neg_lt_iff_gt hx hy hα)

/-- Bounding a guarded `Finset.Ico` sum by a full `Fin r` sum of nonnegative terms. -/
theorem sum_Ico_le_univ {r a b : ℕ} (hb : b ≤ r) (g : Fin r → ℝ) (hg0 : ∀ j, 0 ≤ g j) :
    ∑ i ∈ Finset.Ico a b, (if hi : i < r then g ⟨i, hi⟩ else 0) ≤ ∑ j : Fin r, g j := by
  have hr : ∑ j : Fin r, g j =
      ∑ i ∈ Finset.range r, (if hi : i < r then g ⟨i, hi⟩ else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if hi : i < r then g ⟨i, hi⟩ else 0)]
    exact Finset.sum_congr rfl fun j _ => by simp [j.2]
  rw [hr]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi => Finset.mem_range.mpr ((Finset.mem_Ico.mp hi).2.trans_le hb))
    fun _ _ _ => by split_ifs; exacts [hg0 _, le_rfl]

private lemma sum_fin_congr_rank {r s : ℕ} (h : r = s) (f : Fin r → ℝ) :
    ∑ i : Fin r, f i = ∑ j : Fin s, f ⟨j.1, Nat.lt_of_lt_of_eq j.2 h.symm⟩ :=
  Fintype.sum_equiv (finCongr h) f (fun j => f ⟨j.1, Nat.lt_of_lt_of_eq j.2 h.symm⟩)
    (fun _ => rfl)

/-- Closed-form geometric sum over `Finset.Ico a b`. -/
theorem geom_sum_Ico_eq {x : ℝ} (hx : x ≠ 1) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, x ^ i = (x ^ b - x ^ a) / (x - 1) := by
  have h := Finset.sum_range_add_sum_Ico (fun i : ℕ => x ^ i) hab
  rw [geom_sum_eq hx a, geom_sum_eq hx b] at h
  have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have heq : (x ^ b - 1) / (x - 1) - (x ^ a - 1) / (x - 1) = (x ^ b - x ^ a) / (x - 1) := by
    field_simp; ring
  linarith

end Constants

/-! ### Diagonal Gaussian Model Spectral Identification -/

section DiagonalSpectrum

private lemma list_ofFn_sort_ge {r : ℕ} (s : Fin r → ℝ) (hs : Antitone s) :
    (Finset.univ.val.map s).sort (· ≥ ·) = List.ofFn s := by
  have hperm : ((Finset.univ.val.map s).sort (· ≥ ·)).Perm (List.ofFn s) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    have hfin : (Finset.univ : Finset (Fin r)).val = (List.finRange r : Multiset (Fin r)) := rfl
    rw [hfin, Multiset.map_coe, ← List.ofFn_eq_map]
  have hsorted₁ := Multiset.pairwise_sort (Finset.univ.val.map s) (· ≥ ·)
  have hsorted₂ : List.Pairwise (· ≥ ·) (List.ofFn s) := by
    rw [List.pairwise_ofFn]; exact fun i j hij => hs hij.le
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hsorted₁ hsorted₂

/-- Sample covariance of a diagonal Gaussian linear model with positive spectrum `s`. -/
theorem diag_gaussian_sampleCov (r : ℕ) [NeZero r] (s : Fin r → ℝ) (hs_pos : ∀ i, 0 < s i)
    (σ : ℝ) (hσ : 0 < σ) :
    (gaussianLinearModel r r
      (Matrix.diagonal fun i : Fin r => Real.sqrt ((r : ℝ) * s i)) σ 1 hσ one_pos).sampleCov =
      Matrix.diagonal s := by
  rw [LinearRegressionModel.sampleCov_def]
  change ((r : ℝ)⁻¹) • ((Matrix.diagonal fun i : Fin r => Real.sqrt ((r : ℝ) * s i))ᵀ *
      Matrix.diagonal fun i : Fin r => Real.sqrt ((r : ℝ) * s i)) = Matrix.diagonal s
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  ext i j; simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs with hij
  · have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos r)
    rw [Real.mul_self_sqrt (by positivity [hs_pos i]), ← mul_assoc, inv_mul_cancel₀ hr_pos.ne',
      one_mul]
  · simp

/-- Full rank `r` of a diagonal Gaussian linear model with strictly positive spectrum `s`. -/
theorem diag_gaussian_rank (r : ℕ) [NeZero r] (s : Fin r → ℝ) (hs_pos : ∀ i, 0 < s i)
    (σ : ℝ) (hσ : 0 < σ) :
    (gaussianLinearModel r r
      (Matrix.diagonal fun i : Fin r => Real.sqrt ((r : ℝ) * s i)) σ 1
      hσ one_pos).sampleCov.rank = r := by
  rw [diag_gaussian_sampleCov r s hs_pos σ hσ, Matrix.rank_diagonal]
  have hcard : Fintype.card {i : Fin r // s i ≠ 0} = Fintype.card (Fin r) :=
    Fintype.card_congr ⟨fun x => x.1, fun i => ⟨i, (hs_pos i).ne'⟩, fun _ => rfl, fun _ => rfl⟩
  simpa only [Fintype.card_fin] using hcard

/-- Exact eigenvalue identification for a diagonal Gaussian model with positive antitone `s`. -/
theorem diag_gaussian_eigenvalues (r : ℕ) [NeZero r] (s : Fin r → ℝ) (hs_pos : ∀ i, 0 < s i)
    (hs_anti : Antitone s) (σ : ℝ) (hσ : 0 < σ) :
    ∀ i : Fin r,
      (gaussianLinearModel r r
        (Matrix.diagonal fun i : Fin r => Real.sqrt ((r : ℝ) * s i)) σ 1
        hσ one_pos).eigenvalues i = s i := by
  let M := gaussianLinearModel r r
    (Matrix.diagonal fun i : Fin r => Real.sqrt ((r : ℝ) * s i)) σ 1 hσ one_pos
  have hsort := M.isHermitian_sampleCov.sort_roots_charpoly_eq_eigenvalues₀
  have hchar : M.sampleCov.charpoly = ∏ i : Fin r, (Polynomial.X - Polynomial.C (s i)) := by
    rw [diag_gaussian_sampleCov r s hs_pos σ hσ, Matrix.charpoly_diagonal]
  have hroots : M.sampleCov.charpoly.roots = Finset.univ.val.map s := by
    rw [hchar]; exact Polynomial.roots_prod_X_sub_C_map Finset.univ s
  have hre : M.sampleCov.charpoly.roots.map RCLike.re = Finset.univ.val.map s := by
    rw [hroots]; simp only [RCLike.re_to_real, Multiset.map_id']
  rw [hre, list_ofFn_sort_ge s hs_anti] at hsort
  have hofFn : List.ofFn (M.isHermitian_sampleCov.eigenvalues₀ ∘
      Fin.cast (Fintype.card_fin r).symm) = List.ofFn s := by
    convert hsort.symm using 1; exact List.ext_get (by simp) (by simp)
  intro i; exact congrFun (List.ofFn_injective hofFn) i

/-- Positive eigenvalue identification for a diagonal Gaussian model with positive antitone `s`. -/
theorem diag_gaussian_posEigenvalues (r : ℕ) [NeZero r] (s : Fin r → ℝ)
    (hs_pos : ∀ i, 0 < s i) (hs_anti : Antitone s) (σ : ℝ) (hσ : 0 < σ) :
    let M := gaussianLinearModel r r
      (Matrix.diagonal fun i : Fin r => Real.sqrt ((r : ℝ) * s i)) σ 1 hσ one_pos
    ∀ i : Fin M.sampleCov.rank,
      M.posEigenvalues i =
        s ⟨i.1, Nat.lt_of_lt_of_eq i.2 (diag_gaussian_rank r s hs_pos σ hσ)⟩ := by
  intro M _; exact diag_gaussian_eigenvalues r s hs_pos hs_anti σ hσ _

/-- Rank-2 diagonal Gaussian small-rank feasibility and lower-bound witness for `fastDecayUMin`. -/
theorem rank2_small_model_bounds (s : Fin 2 → ℝ) (hs_pos : ∀ i, 0 < s i)
    (hs_anti : Antitone s) (hs0 : s 0 = 1) (hs1_le : s 1 ≤ 1 / 2)
    (σ : ℝ) (hσ : 0 < σ)
    (hlam_lt : σ ^ 2 < s 1) (hlam_ub : 4 * σ ^ 2 ≤ 1 - Real.exp (-(1 / 64 : ℝ))) :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i => Real.sqrt ((2 : ℝ) * s i)
    let M := gaussianLinearModel 2 2 X σ 1 hσ one_pos
    (∃ u : ℝ, 2 * M.optLam < u ∧ u ≤ M.eigenvalues ⟨0, NeZero.pos 2⟩ ∧
      0 < fastDecayDenom M u ∧ fastDecayA M u (M.optLam ^ 3) ≤ 1 - Real.exp (-(1 / 64 : ℝ))) ∧
      2 * s 1 ≤ fastDecayUMin M (M.optLam ^ 3) := by
  intro X M
  have hrank : M.sampleCov.rank = 2 := diag_gaussian_rank 2 s hs_pos σ hσ
  have heig : ∀ i : Fin M.sampleCov.rank,
      M.posEigenvalues i = s ⟨i.1, Nat.lt_of_lt_of_eq i.2 hrank⟩ :=
    fun i => diag_gaussian_posEigenvalues 2 s hs_pos hs_anti σ hσ i
  have hopt_val : M.optLam = σ ^ 2 := by
    change σ ^ 2 * ((2 : ℕ) : ℝ) / (1 * ((2 : ℕ) : ℝ)) = σ ^ 2; norm_num
  have hlam0 := M.optLam_pos
  have hk0 : 0 < M.sampleCov.rank := by rw [hrank]; decide
  have hk1 : 1 < M.sampleCov.rank := by rw [hrank]; decide
  have hm0 : M.posEigenvalues ⟨0, hk0⟩ = 1 := by rw [heig]; exact hs0
  have hm1 : M.posEigenvalues ⟨1, hk1⟩ = s 1 := by rw [heig]; rfl
  have heig0 : M.eigenvalues ⟨0, NeZero.pos 2⟩ = 1 := hm0
  have hden1 : fastDecayDenom M 1 = fastDecayB M.optLam (s 1) := by
    rw [fastDecayDenom_apply, sum_fin_congr_rank hrank, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one]
    rw [show M.posEigenvalues ⟨0, Nat.lt_of_lt_of_eq (by decide) hrank.symm⟩ = 1 from hm0,
      show M.posEigenvalues ⟨1, Nat.lt_of_lt_of_eq (by decide) hrank.symm⟩ = s 1 from hm1]
    have hnot0 : ¬ (M.optLam < (1 : ℝ) ∧ (1 : ℝ) ≤ 1 / 2) := by norm_num
    have hcond1 : M.optLam < s 1 ∧ s 1 ≤ 1 / 2 := ⟨hopt_val ▸ hlam_lt, hs1_le⟩
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnot0),
      ite_eq_left_iff.mpr (fun h => absurd hcond1 h), zero_add]
  have hden1_pos : 0 < fastDecayDenom M 1 := hden1 ▸ fastDecayB_pos hlam0 (hs_pos 1)
  have hA1_le : fastDecayA M 1 (M.optLam ^ 3) ≤ 1 - Real.exp (-(1 / 64 : ℝ)) := by
    rw [fastDecayA_apply]
    have htail0 : (∑ i : Fin M.sampleCov.rank, if (1 : ℝ) < M.posEigenvalues i then
        fastDecayB M.optLam (M.posEigenvalues i) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => ite_eq_right_iff.mpr fun h => by
        rw [heig i] at h
        have hi0 : (0 : Fin 2) ≤ ⟨i.1, Nat.lt_of_lt_of_eq i.2 hrank⟩ := Fin.zero_le _
        linarith [hs_anti hi0, hs0]
    have hquad_ub : ∑ i : Fin M.sampleCov.rank, fastDecayB M.optLam (M.posEigenvalues i) *
        M.posEigenvalues i * (1 + M.posEigenvalues i / M.optLam) ^ 2 ≤ 4 / M.optLam := by
      have hterm : ∀ i : Fin M.sampleCov.rank, fastDecayB M.optLam (M.posEigenvalues i) *
          M.posEigenvalues i * (1 + M.posEigenvalues i / M.optLam) ^ 2 ≤ 2 / M.optLam := fun i => by
        have hsi1 : M.posEigenvalues i ≤ 1 := by
          rw [heig i]
          have hi0 : (0 : Fin 2) ≤ ⟨i.1, Nat.lt_of_lt_of_eq i.2 hrank⟩ := Fin.zero_le _
          linarith [hs_anti hi0, hs0]
        have h1 := fastDecayQuadTerm_le hlam0 (M.posEigenvalues_pos i) (by linarith) hsi1
        calc _ ≤ (2 / M.optLam) * M.posEigenvalues i := h1
          _ ≤ (2 / M.optLam) * 1 := mul_le_mul_of_nonneg_left hsi1 (by positivity)
          _ = 2 / M.optLam := mul_one _
      calc _ ≤ ∑ _i : Fin M.sampleCov.rank, (2 / M.optLam) := Finset.sum_le_sum fun i _ => hterm i
        _ = 4 / M.optLam := by simp [hrank]; ring
    have hb1_lb : M.optLam / 2 ≤ fastDecayDenom M 1 := by
      rw [hden1, fastDecayB_apply]
      exact div_le_div_of_nonneg_left hlam0.le (by positivity [hs_pos 1]) (by linarith)
    have hnum_ub : (∑ i : Fin M.sampleCov.rank, if (1 : ℝ) < M.posEigenvalues i then
          fastDecayB M.optLam (M.posEigenvalues i) else 0) +
        (M.optLam ^ 3 / 2) * ∑ i : Fin M.sampleCov.rank, fastDecayB M.optLam (M.posEigenvalues i) *
          M.posEigenvalues i * (1 + M.posEigenvalues i / M.optLam) ^ 2 ≤
        2 * M.optLam ^ 2 := by
      rw [htail0, zero_add]
      have h1 := mul_le_mul_of_nonneg_left hquad_ub (by positivity : 0 ≤ M.optLam ^ 3 / 2)
      exact h1.trans_eq (by field_simp; ring)
    have hdiv_ub : (2 * M.optLam ^ 2) / (M.optLam / 2) ≤ 1 - Real.exp (-(1 / 64 : ℝ)) := by
      rw [show (2 * M.optLam ^ 2) / (M.optLam / 2) = 4 * M.optLam by field_simp; ring]
      exact hopt_val ▸ hlam_ub
    exact (div_le_div₀ (by positivity) hnum_ub (by positivity) hb1_lb).trans hdiv_ub
  have hfeas : ∃ u : ℝ, 2 * M.optLam < u ∧ u ≤ M.eigenvalues ⟨0, NeZero.pos 2⟩ ∧
      0 < fastDecayDenom M u ∧ fastDecayA M u (M.optLam ^ 3) ≤ 1 - Real.exp (-(1 / 64 : ℝ)) :=
    ⟨1, by linarith, by rw [heig0], hden1_pos, hA1_le⟩
  refine ⟨hfeas, ?_⟩
  rw [fastDecayUMin_apply, fastDecayUMinWith_apply]
  refine le_csInf ?_ fun u hu => ?_
  · obtain ⟨u, hu1, _, hu3, hu4⟩ := hfeas; exact ⟨u, hu1, hu3, hu4⟩
  · by_contra hlt; push Not at hlt
    have hden0 : fastDecayDenom M u = 0 := by
      rw [fastDecayDenom_apply]; refine Finset.sum_eq_zero fun i _ => ?_
      have hi_le : s 1 ≤ M.posEigenvalues i := by
        rw [heig i]; apply hs_anti; exact Fin.le_last _
      exact ite_eq_right_iff.mpr fun h => by linarith [h.2]
    linarith [hu.2.1]

end DiagonalSpectrum

/-! ### Exponential Decay (`prop:Expdecay`) -/

section ExponentialDecay

private lemma exp_decay_tail_sum_le (r : ℕ) {ρ lam u : ℝ} (hρ : 0 < ρ) (hlam : 0 < lam)
    (hu : 0 < u) :
    ∑ i : Fin r,
        (if u < Real.exp (-ρ * (i : ℝ)) then fastDecayB lam (Real.exp (-ρ * (i : ℝ))) else 0) ≤
      lam * (Real.exp ρ / u) / (Real.exp ρ - 1) := by
  have hexp_gt : 1 < Real.exp ρ := Real.one_lt_exp_iff.mpr hρ
  have hexp_sub_pos : 0 < Real.exp ρ - 1 := sub_pos.mpr hexp_gt
  rcases le_or_gt 1 u with hu1 | hu1
  · have hzero : ∑ i : Fin r, (if u < Real.exp (-ρ * (i : ℝ)) then
        fastDecayB lam (Real.exp (-ρ * (i : ℝ))) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => ite_eq_right_iff.mpr fun h =>
        absurd h (not_lt.mpr ((Real.exp_le_one_iff.mpr (by nlinarith)).trans hu1))
    rw [hzero]; positivity
  · set M₀ : ℕ := Nat.ceil (ρ⁻¹ * Real.log (1 / u))
    have hterm : ∀ i : ℕ,
        (if u < Real.exp (-ρ * (i : ℝ)) then fastDecayB lam (Real.exp (-ρ * (i : ℝ))) else 0) ≤
          if i ∈ Finset.range M₀ then lam * (Real.exp ρ) ^ i else 0 := by
      intro i; split_ifs with hlt hmem
      · have hid : lam / Real.exp (-ρ * (i : ℝ)) = lam * (Real.exp ρ) ^ i := by
          rw [← Real.exp_nat_mul, show (i : ℝ) * ρ = ρ * (i : ℝ) by ring,
            show -ρ * (i : ℝ) = -(ρ * (i : ℝ)) by ring, Real.exp_neg, div_inv_eq_mul]
        exact (fastDecayB_le_div hlam (Real.exp_pos _)).trans_eq hid
      · exfalso; apply hmem; rw [Finset.mem_range]
        have h1 : ρ * (i : ℝ) < Real.log (1 / u) := by
          have hlog_lt := (Real.log_lt_iff_lt_exp hu).mpr hlt; rw [one_div, Real.log_inv]; linarith
        exact Nat.lt_ceil.mpr
          ((mul_lt_mul_of_pos_left h1 (inv_pos.mpr hρ)).trans_eq' (by field_simp))
      · positivity
      · exact le_rfl
    have hsum1 :
        ∑ i : Fin r, (if u < Real.exp (-ρ * (i : ℝ)) then
            fastDecayB lam (Real.exp (-ρ * (i : ℝ))) else 0) ≤
          ∑ i ∈ Finset.range M₀, lam * (Real.exp ρ) ^ i := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
        if u < Real.exp (-ρ * (i : ℝ)) then fastDecayB lam (Real.exp (-ρ * (i : ℝ))) else 0)]
      calc ∑ i ∈ Finset.range r, _ ≤ ∑ i ∈ Finset.range (r + M₀), _ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_right r M₀))
              fun _ _ _ => by split_ifs; exacts [(fastDecayB_pos hlam (Real.exp_pos _)).le, le_rfl]
        _ ≤ ∑ i ∈ Finset.range (r + M₀),
              (if i ∈ Finset.range M₀ then lam * (Real.exp ρ) ^ i else 0) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = ∑ i ∈ Finset.range M₀, lam * (Real.exp ρ) ^ i := by
            rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
            ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have hpow_le : (Real.exp ρ) ^ M₀ - 1 ≤ Real.exp ρ / u := by
      rcases Nat.eq_zero_or_pos M₀ with hM0 | hMpos
      · rw [hM0, pow_zero, sub_self]; positivity
      · have hrho_lt : ρ * ((M₀ - 1 : ℕ) : ℝ) < Real.log (1 / u) := by
          have h1 := mul_lt_mul_of_pos_left (Nat.lt_ceil.mp (Nat.sub_lt hMpos one_pos)) hρ
          rwa [mul_inv_cancel_left₀ hρ.ne'] at h1
        have hexp_lt : (Real.exp ρ) ^ (M₀ - 1) < 1 / u := by
          rw [← Real.exp_nat_mul, mul_comm]
          exact (Real.exp_lt_exp.mpr hrho_lt).trans_eq (Real.exp_log (one_div_pos.mpr hu))
        have hpow_eq : (Real.exp ρ) ^ M₀ = Real.exp ρ * (Real.exp ρ) ^ (M₀ - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hMpos, pow_succ']
        have hmul := hpow_eq ▸ mul_lt_mul_of_pos_left hexp_lt (Real.exp_pos ρ)
        linarith [show Real.exp ρ * (1 / u) = Real.exp ρ / u by ring]
    rw [← Finset.mul_sum, geom_sum_eq hexp_gt.ne' M₀] at hsum1
    calc _ ≤ lam * (((Real.exp ρ) ^ M₀ - 1) / (Real.exp ρ - 1)) := hsum1
      _ ≤ lam * ((Real.exp ρ / u) / (Real.exp ρ - 1)) := by gcongr
      _ = lam * (Real.exp ρ / u) / (Real.exp ρ - 1) := by ring

private lemma exp_decay_denom_ge
    {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω) {ρ u : ℝ} (hρ : 0 < ρ)
    (hrank : 1 + ρ⁻¹ * Real.log (1 / M.optLam) ≤ M.sampleCov.rank)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = Real.exp (-ρ * (i : ℝ)))
    (h2lam : 2 * M.optLam ≤ u) (hu2 : u ≤ 2) :
    (1 - 2 * Real.exp ρ * M.optLam / u) / (2 * (Real.exp ρ - 1)) ≤ fastDecayDenom M u := by
  have hlam := M.optLam_pos; have hu_pos : 0 < u := by linarith
  have hexp_gt : 1 < Real.exp ρ := Real.one_lt_exp_iff.mpr hρ
  have hexp_sub_pos : 0 < Real.exp ρ - 1 := sub_pos.mpr hexp_gt
  let a : ℕ := Nat.ceil (ρ⁻¹ * Real.log (2 / u))
  let b : ℕ := Nat.ceil (ρ⁻¹ * Real.log (1 / M.optLam))
  have ha_nonneg : 0 ≤ ρ⁻¹ * Real.log (2 / u) :=
    mul_nonneg (inv_nonneg.mpr hρ.le) (Real.log_nonneg ((one_le_div hu_pos).mpr hu2))
  have hlog_le : ρ⁻¹ * Real.log (2 / u) ≤ ρ⁻¹ * Real.log (1 / M.optLam) := by
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (inv_nonneg.mpr hρ.le)
    rw [div_le_div_iff₀ hu_pos hlam, one_mul]; exact h2lam
  have hab : a ≤ b := Nat.ceil_mono hlog_le
  have hb_lt_rank : b < M.sampleCov.rank := by
    have hb_lt : (b : ℝ) < 1 + ρ⁻¹ * Real.log (1 / M.optLam) := by
      linarith [Nat.ceil_lt_add_one (ha_nonneg.trans hlog_le)]
    exact Nat.cast_lt.mp (hb_lt.trans_le hrank)
  have hsum_ge : ∑ i ∈ Finset.Ico a b, (M.optLam / 2) * (Real.exp ρ) ^ i ≤ fastDecayDenom M u := by
    rw [fastDecayDenom_apply]
    refine le_trans (Finset.sum_le_sum fun i hi => ?_)
      (sum_Ico_le_univ hb_lt_rank.le
        (fun j => if M.optLam < M.posEigenvalues j ∧ M.posEigenvalues j ≤ u / 2
          then fastDecayB M.optLam (M.posEigenvalues j) else 0)
        fun j => by split_ifs; exacts [(fastDecayB_pos hlam (M.posEigenvalues_pos j)).le, le_rfl])
    have hi_a : a ≤ i := (Finset.mem_Ico.mp hi).1; have hi_b : i < b := (Finset.mem_Ico.mp hi).2
    have hi_rank : i < M.sampleCov.rank := hi_b.trans hb_lt_rank
    have hsi : M.posEigenvalues ⟨i, hi_rank⟩ = Real.exp (-ρ * (i : ℝ)) := heig ⟨i, hi_rank⟩
    have hle_u2 : Real.exp (-ρ * (i : ℝ)) ≤ u / 2 := by
      have hrho_ge : Real.log (2 / u) ≤ ρ * (i : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left (Nat.ceil_le.mp hi_a) hρ.le
        rwa [mul_inv_cancel_left₀ hρ.ne'] at h1
      have hexp_ge : 2 / u ≤ Real.exp (ρ * (i : ℝ)) :=
        (Real.exp_log (div_pos zero_lt_two hu_pos)).symm.trans_le (Real.exp_le_exp.mpr hrho_ge)
      rw [show -ρ * (i : ℝ) = -(ρ * (i : ℝ)) by ring, Real.exp_neg, ← one_div,
        div_le_div_iff₀ (Real.exp_pos _) zero_lt_two]
      have h2 := mul_le_mul_of_nonneg_left hexp_ge hu_pos.le
      rw [mul_div_cancel₀ _ hu_pos.ne'] at h2; linarith
    have hgt_lam : M.optLam < Real.exp (-ρ * (i : ℝ)) := by
      have hrho_lt : ρ * (i : ℝ) < Real.log (1 / M.optLam) := by
        have h1 := mul_lt_mul_of_pos_left (Nat.lt_ceil.mp hi_b) hρ
        rwa [mul_inv_cancel_left₀ hρ.ne'] at h1
      have hexp_lt : Real.exp (ρ * (i : ℝ)) < 1 / M.optLam :=
        (Real.exp_lt_exp.mpr hrho_lt).trans_eq (Real.exp_log (one_div_pos.mpr hlam))
      rw [show -ρ * (i : ℝ) = -(ρ * (i : ℝ)) by ring, Real.exp_neg,
        lt_inv_comm₀ hlam (Real.exp_pos _)]
      simpa only [one_div] using hexp_lt
    have hid : M.optLam / (2 * Real.exp (-ρ * (i : ℝ))) = (M.optLam / 2) * (Real.exp ρ) ^ i := by
      rw [← Real.exp_nat_mul, show (i : ℝ) * ρ = ρ * (i : ℝ) by ring,
        show -ρ * (i : ℝ) = -(ρ * (i : ℝ)) by ring, Real.exp_neg]; field_simp
    split_ifs with h1
    · rw [hsi]; exact hid ▸ div_le_fastDecayB hlam hgt_lam.le
    · exact absurd ⟨hsi ▸ hgt_lam, hsi ▸ hle_u2⟩ h1
  have hb_pow : 1 / M.optLam ≤ (Real.exp ρ) ^ b := by
    have hrho_ge : Real.log (1 / M.optLam) ≤ ρ * (b : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left (Nat.le_ceil (ρ⁻¹ * Real.log (1 / M.optLam))) hρ.le
      rwa [mul_inv_cancel_left₀ hρ.ne'] at h1
    rw [← Real.exp_nat_mul, mul_comm]
    exact (Real.exp_log (one_div_pos.mpr hlam)).symm.trans_le (Real.exp_le_exp.mpr hrho_ge)
  have ha_pow : (Real.exp ρ) ^ a ≤ 2 * Real.exp ρ / u := by
    rcases Nat.eq_zero_or_pos a with ha0 | hapos
    · rw [ha0, pow_zero]
      have h1 := one_le_mul_of_one_le_of_one_le hexp_gt.le ((one_le_div hu_pos).mpr hu2)
      linarith [show Real.exp ρ * (2 / u) = 2 * Real.exp ρ / u by ring]
    · have hrho_lt : ρ * ((a - 1 : ℕ) : ℝ) < Real.log (2 / u) := by
        have h1 := mul_lt_mul_of_pos_left (Nat.lt_ceil.mp (Nat.sub_lt hapos one_pos)) hρ
        rwa [mul_inv_cancel_left₀ hρ.ne'] at h1
      have hexp_lt : (Real.exp ρ) ^ (a - 1) < 2 / u := by
        rw [← Real.exp_nat_mul, mul_comm]
        exact (Real.exp_lt_exp.mpr hrho_lt).trans_eq (Real.exp_log (div_pos zero_lt_two hu_pos))
      have hpow_eq : (Real.exp ρ) ^ a = Real.exp ρ * (Real.exp ρ) ^ (a - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hapos, pow_succ']
      rw [hpow_eq]; have hmul := mul_le_mul_of_nonneg_left hexp_lt.le (Real.exp_pos ρ).le
      linarith [show Real.exp ρ * (2 / u) = 2 * Real.exp ρ / u by ring]
  have hmul_eq : (M.optLam / 2) * ((1 / M.optLam - 2 * Real.exp ρ / u) / (Real.exp ρ - 1)) =
      (1 - 2 * Real.exp ρ * M.optLam / u) / (2 * (Real.exp ρ - 1)) := by field_simp
  calc _ = (M.optLam / 2) * ((1 / M.optLam - 2 * Real.exp ρ / u) / (Real.exp ρ - 1)) := hmul_eq.symm
    _ ≤ (M.optLam / 2) * (((Real.exp ρ) ^ b - (Real.exp ρ) ^ a) / (Real.exp ρ - 1)) := by gcongr
    _ = ∑ i ∈ Finset.Ico a b, (M.optLam / 2) * (Real.exp ρ) ^ i := by
        rw [← Finset.mul_sum, geom_sum_Ico_eq hexp_gt.ne' hab]
    _ ≤ fastDecayDenom M u := hsum_ge

private lemma exp_decay_quad_sum_le
    {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω) {ρ : ℝ} (hρ : 0 < ρ) (hlam1 : M.optLam ≤ 1)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = Real.exp (-ρ * (i : ℝ))) :
    ∑ i : Fin M.sampleCov.rank,
        fastDecayB M.optLam (M.posEigenvalues i) * M.posEigenvalues i *
          (1 + M.posEigenvalues i / M.optLam) ^ 2 ≤
      (2 / M.optLam) * (Real.exp ρ / (Real.exp ρ - 1)) := by
  have hterm : ∀ i : Fin M.sampleCov.rank,
      fastDecayB M.optLam (M.posEigenvalues i) * M.posEigenvalues i *
          (1 + M.posEigenvalues i / M.optLam) ^ 2 ≤ (2 / M.optLam) * Real.exp (-ρ * (i : ℝ)) :=
    fun i => (heig i) ▸ fastDecayQuadTerm_le M.optLam_pos (M.posEigenvalues_pos i) hlam1
      (by rw [heig i]; exact Real.exp_le_one_iff.mpr (by nlinarith))
  have hsum_s : ∑ i : Fin M.sampleCov.rank, (2 / M.optLam) * Real.exp (-ρ * (i : ℝ)) =
      (2 / M.optLam) * ((1 - Real.exp (-ρ) ^ M.sampleCov.rank) / (1 - Real.exp (-ρ))) := by
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i : ℕ => Real.exp (-ρ * (i : ℝ)))]
    simp_rw [show ∀ i : ℕ, Real.exp (-ρ * (i : ℝ)) = Real.exp (-ρ) ^ i from fun i => by
      rw [← Real.exp_nat_mul, mul_comm (-ρ)]]
    have hne : Real.exp (-ρ) ≠ 1 := (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hρ)).ne
    rw [geom_sum_eq hne]; congr 1
    have h1 : Real.exp (-ρ) - 1 ≠ 0 := sub_ne_zero.mpr hne
    have h2 : 1 - Real.exp (-ρ) ≠ 0 := sub_ne_zero.mpr hne.symm
    field_simp; ring
  have hexp_lt : Real.exp (-ρ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hρ)
  have hfrac_le : (1 - Real.exp (-ρ) ^ M.sampleCov.rank) / (1 - Real.exp (-ρ)) ≤
      Real.exp ρ / (Real.exp ρ - 1) := by
    have h1 : (1 - Real.exp (-ρ) ^ M.sampleCov.rank) / (1 - Real.exp (-ρ)) ≤
        1 / (1 - Real.exp (-ρ)) := div_le_div_of_nonneg_right
      (by linarith [pow_nonneg (Real.exp_pos (-ρ)).le M.sampleCov.rank]) (sub_pos.mpr hexp_lt).le
    have h2 : 1 / (1 - Real.exp (-ρ)) = Real.exp ρ / (Real.exp ρ - 1) := by
      rw [Real.exp_neg]; have hne : Real.exp ρ - 1 ≠ 0 :=
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr hρ)).ne'
      field_simp
    exact h1.trans_eq h2
  calc _ ≤ ∑ i : Fin M.sampleCov.rank, (2 / M.optLam) * Real.exp (-ρ * (i : ℝ)) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = _ := hsum_s
    _ ≤ (2 / M.optLam) * (Real.exp ρ / (Real.exp ρ - 1)) := by
        have := M.optLam_pos; gcongr

private lemma exp_decay_A_master
    {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω) {ρ η u : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hrank : 1 + ρ⁻¹ * Real.log (1 / M.optLam) ≤ M.sampleCov.rank)
    (hlam : M.optLam ≤ 1 / 2)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = Real.exp (-ρ * (i : ℝ)))
    (hη0 : 0 < η)
    (hη : η ≤ (M.optLam / (8 * Real.exp 1)) * (Real.exp ρ / (1 + Real.exp ρ)) *
      (1 - Real.exp (-(1 / 64 : ℝ))))
    (hu_lo : (expDecayC ρ / 2) * M.optLam ≤ u) (hu2 : u ≤ 2) :
    2 * M.optLam < u ∧ 0 < fastDecayDenom M u ∧
      fastDecayA M u η ≤
        (2 * Real.exp ρ * M.optLam / u +
          2 * 7.39 * ((1 / (8 * 2.7182818283 : ℝ)) * (1 - Real.exp (-(1 / 64 : ℝ))))) /
            (1 - 2 * Real.exp ρ * M.optLam / u) := by
  have hlam0 := M.optLam_pos; have hC_pos := expDecayC_pos ρ
  have hC_gt : 347 * Real.exp ρ < expDecayC ρ / 2 := by
    linarith [expDecayC_gt_mul_exp (ρ := ρ), Real.exp_pos ρ]
  have h2_lt_C2 : 2 < expDecayC ρ / 2 := by nlinarith [(Real.one_lt_exp_iff.mpr hρ0).le]
  have h2lam_lt_u : 2 * M.optLam < u := by nlinarith
  have hu_pos : 0 < u := by linarith
  have hratio_lt : 2 * Real.exp ρ * M.optLam / u < 2 / 347 := by
    have h1 : 347 * Real.exp ρ * M.optLam < u := by nlinarith
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have h1m_pos : 0 < 1 - 2 * Real.exp ρ * M.optLam / u := by linarith
  have hden_ge := exp_decay_denom_ge M hρ0 hrank heig h2lam_lt_u.le hu2
  have hexp_sub_pos : 0 < Real.exp ρ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hρ0)
  have hden_pos : 0 < fastDecayDenom M u := lt_of_lt_of_le (div_pos h1m_pos (by positivity)) hden_ge
  have htail_le : (∑ i : Fin M.sampleCov.rank, if u < M.posEigenvalues i
      then fastDecayB M.optLam (M.posEigenvalues i) else 0) ≤
      M.optLam * (Real.exp ρ / u) / (Real.exp ρ - 1) := by
    simp_rw [heig]; exact exp_decay_tail_sum_le M.sampleCov.rank hρ0 hlam0 hu_pos
  have hquad_le := exp_decay_quad_sum_le M hρ0 (by linarith) heig
  have hnum_le : ((∑ i : Fin M.sampleCov.rank, if u < M.posEigenvalues i
        then fastDecayB M.optLam (M.posEigenvalues i) else 0) +
      (η / 2) * ∑ i : Fin M.sampleCov.rank, fastDecayB M.optLam (M.posEigenvalues i) *
        M.posEigenvalues i * (1 + M.posEigenvalues i / M.optLam) ^ 2) ≤
      (Real.exp ρ * M.optLam / u + Real.exp ρ * (η / M.optLam)) / (Real.exp ρ - 1) := by
    have hq2 := mul_le_mul_of_nonneg_left hquad_le (by positivity : 0 ≤ η / 2)
    have halg : M.optLam * (Real.exp ρ / u) / (Real.exp ρ - 1) +
        (η / 2) * ((2 / M.optLam) * (Real.exp ρ / (Real.exp ρ - 1))) =
        (Real.exp ρ * M.optLam / u + Real.exp ρ * (η / M.optLam)) / (Real.exp ρ - 1) := by
      field_simp
    linarith
  have hA_le : fastDecayA M u η ≤
      (2 * Real.exp ρ * M.optLam / u + 2 * Real.exp ρ * (η / M.optLam)) /
        (1 - 2 * Real.exp ρ * M.optLam / u) := by
    have hraw : fastDecayA M u η ≤
        ((Real.exp ρ * M.optLam / u + Real.exp ρ * (η / M.optLam)) / (Real.exp ρ - 1)) /
          ((1 - 2 * Real.exp ρ * M.optLam / u) / (2 * (Real.exp ρ - 1))) := by
      rw [fastDecayA_apply]
      exact div_le_div₀ (div_nonneg (by positivity) hexp_sub_pos.le) hnum_le
        (div_pos h1m_pos (by positivity)) hden_ge
    refine hraw.trans_eq ?_
    have hne1 : Real.exp ρ - 1 ≠ 0 := hexp_sub_pos.ne'
    have hne2 : 1 - 2 * Real.exp ρ * M.optLam / u ≠ 0 := h1m_pos.ne'
    field_simp
  have he_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hexp_le2 : Real.exp ρ ≤ 7.39 := by
    have h1 := Real.exp_le_exp.mpr hρ2; have he_hi := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith
  have hη_lam : η / M.optLam ≤ (1 / (8 * 2.7182818283 : ℝ)) * (1 - Real.exp (-(1 / 64 : ℝ))) := by
    have hfrac : Real.exp ρ / (1 + Real.exp ρ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have h1 : η / M.optLam ≤ (1 / (8 * Real.exp 1)) * (Real.exp ρ / (1 + Real.exp ρ)) *
        (1 - Real.exp (-(1 / 64 : ℝ))) := (div_le_iff₀ hlam0).mpr (hη.trans_eq (by ring))
    have hc := c64_pos
    calc η / M.optLam
        ≤ (1 / (8 * Real.exp 1)) * 1 * (1 - Real.exp (-(1 / 64 : ℝ))) :=
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hfrac (by positivity)) hc.le).trans' h1
      _ ≤ (1 / (8 * 2.7182818283 : ℝ)) * (1 - Real.exp (-(1 / 64 : ℝ))) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)) hc.le
  have h2eta : 2 * Real.exp ρ * (η / M.optLam) ≤
      2 * 7.39 * ((1 / (8 * 2.7182818283 : ℝ)) * (1 - Real.exp (-(1 / 64 : ℝ)))) :=
    mul_le_mul (by linarith) hη_lam (by positivity) (by norm_num)
  exact ⟨h2lam_lt_u, hden_pos, hA_le.trans (div_le_div_of_nonneg_right (by linarith) h1m_pos.le)⟩

private lemma exp_decay_denom_two_ge
    {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω) {ρ : ℝ} (hρ : 0 < ρ)
    (hrank : 1 + ρ⁻¹ * Real.log (1 / M.optLam) ≤ M.sampleCov.rank)
    (hlam1 : M.optLam < 1)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = Real.exp (-ρ * (i : ℝ))) :
    (1 - M.optLam) / (2 * (Real.exp ρ - 1)) ≤ fastDecayDenom M 2 := by
  have hlam := M.optLam_pos
  have hexp_gt : 1 < Real.exp ρ := Real.one_lt_exp_iff.mpr hρ
  have hexp_sub_pos : 0 < Real.exp ρ - 1 := sub_pos.mpr hexp_gt
  let b : ℕ := Nat.ceil (ρ⁻¹ * Real.log (1 / M.optLam))
  have hb_nonneg : 0 ≤ ρ⁻¹ * Real.log (1 / M.optLam) :=
    mul_nonneg (inv_nonneg.mpr hρ.le) (Real.log_nonneg (one_le_one_div hlam hlam1.le))
  have hb_lt_rank : b < M.sampleCov.rank := by
    have hb_lt : (b : ℝ) < 1 + ρ⁻¹ * Real.log (1 / M.optLam) := by
      linarith [Nat.ceil_lt_add_one hb_nonneg]
    exact Nat.cast_lt.mp (hb_lt.trans_le hrank)
  have hsum_ge : ∑ i ∈ Finset.range b, (M.optLam / 2) * (Real.exp ρ) ^ i ≤ fastDecayDenom M 2 := by
    rw [fastDecayDenom_apply, ← Nat.Ico_zero_eq_range]
    refine le_trans (Finset.sum_le_sum fun i hi => ?_)
      (sum_Ico_le_univ hb_lt_rank.le
        (fun j => if M.optLam < M.posEigenvalues j ∧ M.posEigenvalues j ≤ 2 / 2
          then fastDecayB M.optLam (M.posEigenvalues j) else 0)
        fun j => by split_ifs; exacts [(fastDecayB_pos hlam (M.posEigenvalues_pos j)).le, le_rfl])
    have hi_b : i < b := (Finset.mem_Ico.mp hi).2
    have hi_rank : i < M.sampleCov.rank := hi_b.trans hb_lt_rank
    have hsi : M.posEigenvalues ⟨i, hi_rank⟩ = Real.exp (-ρ * (i : ℝ)) := heig ⟨i, hi_rank⟩
    have hle_one : Real.exp (-ρ * (i : ℝ)) ≤ 2 / 2 :=
      (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le) (Nat.cast_nonneg i))).trans
        (by norm_num)
    have hgt_lam : M.optLam < Real.exp (-ρ * (i : ℝ)) := by
      have hrho_lt : ρ * (i : ℝ) < Real.log (1 / M.optLam) := by
        have h1 := mul_lt_mul_of_pos_left (Nat.lt_ceil.mp hi_b) hρ
        rwa [mul_inv_cancel_left₀ hρ.ne'] at h1
      have hexp_lt : Real.exp (ρ * (i : ℝ)) < 1 / M.optLam :=
        (Real.exp_lt_exp.mpr hrho_lt).trans_eq (Real.exp_log (one_div_pos.mpr hlam))
      rw [show -ρ * (i : ℝ) = -(ρ * (i : ℝ)) by ring, Real.exp_neg,
        lt_inv_comm₀ hlam (Real.exp_pos _)]
      simpa only [one_div] using hexp_lt
    have hid : M.optLam / (2 * Real.exp (-ρ * (i : ℝ))) = (M.optLam / 2) * (Real.exp ρ) ^ i := by
      rw [← Real.exp_nat_mul, show (i : ℝ) * ρ = ρ * (i : ℝ) by ring,
        show -ρ * (i : ℝ) = -(ρ * (i : ℝ)) by ring, Real.exp_neg]; field_simp
    split_ifs with h1
    · rw [hsi]; exact hid ▸ div_le_fastDecayB hlam hgt_lam.le
    · exact absurd ⟨hsi ▸ hgt_lam, hsi ▸ hle_one⟩ h1
  have hb_pow : 1 / M.optLam ≤ (Real.exp ρ) ^ b := by
    have hrho_ge : Real.log (1 / M.optLam) ≤ ρ * (b : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left (Nat.le_ceil (ρ⁻¹ * Real.log (1 / M.optLam))) hρ.le
      rwa [mul_inv_cancel_left₀ hρ.ne'] at h1
    rw [← Real.exp_nat_mul, mul_comm]
    exact (Real.exp_log (one_div_pos.mpr hlam)).symm.trans_le (Real.exp_le_exp.mpr hrho_ge)
  have hmul_eq : (M.optLam / 2) * ((1 / M.optLam - 1) / (Real.exp ρ - 1)) =
      (1 - M.optLam) / (2 * (Real.exp ρ - 1)) := by field_simp
  calc _ = (M.optLam / 2) * ((1 / M.optLam - 1) / (Real.exp ρ - 1)) := hmul_eq.symm
    _ ≤ (M.optLam / 2) * (((Real.exp ρ) ^ b - 1) / (Real.exp ρ - 1)) := by gcongr
    _ = ∑ i ∈ Finset.range b, (M.optLam / 2) * (Real.exp ρ) ^ i := by
        rw [← Finset.mul_sum, geom_sum_eq hexp_gt.ne' b]
    _ ≤ fastDecayDenom M 2 := hsum_ge

private lemma exp_decay_u2_mem
    {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω) {ρ η : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hrank : 1 + ρ⁻¹ * Real.log (1 / M.optLam) ≤ M.sampleCov.rank)
    (hlam : M.optLam ≤ 1 / 2)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = Real.exp (-ρ * (i : ℝ)))
    (hη0 : 0 < η)
    (hη : η ≤ (M.optLam / (8 * Real.exp 1)) * (Real.exp ρ / (1 + Real.exp ρ)) *
      (1 - Real.exp (-(1 / 64 : ℝ)))) :
    0 < fastDecayDenom M 2 ∧ fastDecayA M 2 η ≤ 1 - Real.exp (-(1 / 64 : ℝ)) := by
  have hlam0 := M.optLam_pos
  have hlam1 : M.optLam < 1 := by linarith
  have hden_ge := exp_decay_denom_two_ge M hρ0 hrank hlam1 heig
  have hexp_gt : 1 < Real.exp ρ := Real.one_lt_exp_iff.mpr hρ0
  have hexp_sub_pos : 0 < Real.exp ρ - 1 := sub_pos.mpr hexp_gt
  have hden_pos : 0 < fastDecayDenom M 2 :=
    lt_of_lt_of_le (div_pos (by linarith) (by positivity)) hden_ge
  have htail0 : (∑ i : Fin M.sampleCov.rank,
      if (2 : ℝ) < M.posEigenvalues i then fastDecayB M.optLam (M.posEigenvalues i) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => ite_eq_right_iff.mpr fun h => by
      rw [heig i] at h; linarith [Real.exp_le_one_iff.mpr (by nlinarith : -ρ * (i : ℝ) ≤ 0)]
  have hsum_s_le : ∑ i : Fin M.sampleCov.rank, M.posEigenvalues i ≤
      Real.exp ρ / (Real.exp ρ - 1) := by
    simp_rw [heig]
    have hsum_s : ∑ i : Fin M.sampleCov.rank, Real.exp (-ρ * (i : ℝ)) =
        (1 - Real.exp (-ρ) ^ M.sampleCov.rank) / (1 - Real.exp (-ρ)) := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => Real.exp (-ρ * (i : ℝ)))]
      simp_rw [show ∀ i : ℕ, Real.exp (-ρ * (i : ℝ)) = Real.exp (-ρ) ^ i from fun i => by
        rw [← Real.exp_nat_mul, mul_comm (-ρ)]]
      have hne : Real.exp (-ρ) ≠ 1 := (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hρ0)).ne
      rw [geom_sum_eq hne]
      have h1 : Real.exp (-ρ) - 1 ≠ 0 := sub_ne_zero.mpr hne
      have h2 : 1 - Real.exp (-ρ) ≠ 0 := sub_ne_zero.mpr hne.symm
      field_simp; ring
    have hexp_lt : Real.exp (-ρ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hρ0)
    have h1 : (1 - Real.exp (-ρ) ^ M.sampleCov.rank) / (1 - Real.exp (-ρ)) ≤
        1 / (1 - Real.exp (-ρ)) := div_le_div_of_nonneg_right
      (by linarith [pow_nonneg (Real.exp_pos (-ρ)).le M.sampleCov.rank]) (sub_pos.mpr hexp_lt).le
    have h2 : 1 / (1 - Real.exp (-ρ)) = Real.exp ρ / (Real.exp ρ - 1) := by
      rw [Real.exp_neg]; have hne : Real.exp ρ - 1 ≠ 0 := hexp_sub_pos.ne'; field_simp
    exact hsum_s.trans_le (h1.trans_eq h2)
  have hr_pos : 0 < M.sampleCov.rank := by
    have hprod : 0 < ρ⁻¹ * Real.log (1 / M.optLam) :=
      mul_pos (inv_pos.mpr hρ0) (Real.log_pos (one_lt_one_div hlam0 hlam1))
    have hr_gt1 : (1 : ℝ) < M.sampleCov.rank := by linarith
    exact Nat.cast_pos.mp (lt_trans zero_lt_one hr_gt1)
  have hden_b0 : M.optLam / (M.optLam + 1) ≤ fastDecayDenom M 2 := by
    rw [fastDecayDenom_apply]
    have h0 : M.posEigenvalues ⟨0, hr_pos⟩ = 1 := by rw [heig ⟨0, hr_pos⟩]; simp
    have hmem : (if M.optLam < M.posEigenvalues ⟨0, hr_pos⟩ ∧ M.posEigenvalues ⟨0, hr_pos⟩ ≤ 2 / 2
        then fastDecayB M.optLam (M.posEigenvalues ⟨0, hr_pos⟩) else 0) =
        M.optLam / (M.optLam + 1) := by
      simp [h0, hlam1, fastDecayB_apply, add_comm]
    exact hmem ▸ Finset.single_le_sum (f := fun j : Fin M.sampleCov.rank =>
      if M.optLam < M.posEigenvalues j ∧ M.posEigenvalues j ≤ 2 / 2
      then fastDecayB M.optLam (M.posEigenvalues j) else 0)
      (fun j _ => by split_ifs; exacts [(fastDecayB_pos hlam0 (M.posEigenvalues_pos j)).le, le_rfl])
      (Finset.mem_univ (⟨0, hr_pos⟩ : Fin M.sampleCov.rank))
  refine ⟨hden_pos, ?_⟩
  rw [fastDecayA_apply, htail0, zero_add]
  have he_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hc := c64_pos
  rcases le_or_gt ρ 1 with hρ1 | hρ1
  · have hquad_le := exp_decay_quad_sum_le M hρ0 hlam1.le heig
    have hnum_le : (η / 2) * ∑ i : Fin M.sampleCov.rank, fastDecayB M.optLam (M.posEigenvalues i) *
          M.posEigenvalues i * (1 + M.posEigenvalues i / M.optLam) ^ 2 ≤
        (1 / (8 * Real.exp 1)) * (Real.exp ρ / (1 + Real.exp ρ)) *
          (Real.exp ρ / (Real.exp ρ - 1)) * (1 - Real.exp (-(1 / 64 : ℝ))) := by
      have h1 := mul_le_mul_of_nonneg_left hquad_le (by positivity : 0 ≤ η / 2)
      have h2 : (η / 2) * ((2 / M.optLam) * (Real.exp ρ / (Real.exp ρ - 1))) =
          (η / M.optLam) * (Real.exp ρ / (Real.exp ρ - 1)) := by field_simp
      have h3 : η / M.optLam ≤ (1 / (8 * Real.exp 1)) * (Real.exp ρ / (1 + Real.exp ρ)) *
          (1 - Real.exp (-(1 / 64 : ℝ))) := (div_le_iff₀ hlam0).mpr (hη.trans_eq (by ring))
      calc _ ≤ (η / M.optLam) * (Real.exp ρ / (Real.exp ρ - 1)) := h1.trans_eq h2
        _ ≤ ((1 / (8 * Real.exp 1)) * (Real.exp ρ / (1 + Real.exp ρ)) *
              (1 - Real.exp (-(1 / 64 : ℝ)))) * (Real.exp ρ / (Real.exp ρ - 1)) :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = _ := by ring
    have hden_14 : 1 / (4 * (Real.exp ρ - 1)) ≤ fastDecayDenom M 2 := by
      refine le_trans ?_ hden_ge
      rw [show (1 : ℝ) / (4 * (Real.exp ρ - 1)) = (1 / 2) / (2 * (Real.exp ρ - 1)) by
        have hne : Real.exp ρ - 1 ≠ 0 := hexp_sub_pos.ne'; field_simp; norm_num]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hdiv_le : ((1 / (8 * Real.exp 1)) * (Real.exp ρ / (1 + Real.exp ρ)) *
          (Real.exp ρ / (Real.exp ρ - 1)) * (1 - Real.exp (-(1 / 64 : ℝ)))) /
          (1 / (4 * (Real.exp ρ - 1))) ≤ 1 - Real.exp (-(1 / 64 : ℝ)) := by
      have hid : ((1 / (8 * Real.exp 1)) * (Real.exp ρ / (1 + Real.exp ρ)) *
            (Real.exp ρ / (Real.exp ρ - 1)) * (1 - Real.exp (-(1 / 64 : ℝ)))) /
            (1 / (4 * (Real.exp ρ - 1))) =
          ((Real.exp ρ * Real.exp ρ) / (2 * Real.exp 1 * (1 + Real.exp ρ))) *
            (1 - Real.exp (-(1 / 64 : ℝ))) := by
        have hne : Real.exp ρ - 1 ≠ 0 := hexp_sub_pos.ne'; field_simp; ring
      rw [hid]
      have hexp_le1 : Real.exp ρ ≤ Real.exp 1 := Real.exp_le_exp.mpr hρ1
      have hfac : (Real.exp ρ * Real.exp ρ) / (2 * Real.exp 1 * (1 + Real.exp ρ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hsq : Real.exp ρ * Real.exp ρ ≤ Real.exp 1 * Real.exp 1 :=
          mul_le_mul hexp_le1 hexp_le1 (Real.exp_pos ρ).le (Real.exp_pos 1).le
        nlinarith
      exact mul_le_of_le_one_left hc.le hfac
    exact (div_le_div₀ (by positivity) hnum_le (by positivity) hden_14).trans hdiv_le
  · have he_sub_pos : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)
    have hexp_ratio : Real.exp ρ / (Real.exp ρ - 1) ≤ Real.exp 1 / (Real.exp 1 - 1) := by
      rw [div_le_div_iff₀ hexp_sub_pos he_sub_pos]
      have hle : Real.exp 1 ≤ Real.exp ρ := Real.exp_le_exp.mpr hρ1.le
      nlinarith
    have hfrac : Real.exp ρ / (1 + Real.exp ρ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hη_lam : η / M.optLam ≤ (1 / (8 * Real.exp 1)) * (1 - Real.exp (-(1 / 64 : ℝ))) := by
      have h1 : η / M.optLam ≤ (1 / (8 * Real.exp 1)) * (Real.exp ρ / (1 + Real.exp ρ)) *
          (1 - Real.exp (-(1 / 64 : ℝ))) := (div_le_iff₀ hlam0).mpr (hη.trans_eq (by ring))
      calc η / M.optLam
          ≤ (1 / (8 * Real.exp 1)) * 1 * (1 - Real.exp (-(1 / 64 : ℝ))) :=
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hfrac (by positivity)) hc.le).trans' h1
        _ = _ := by ring
    rcases le_or_gt (1 / 12 : ℝ) M.optLam with hlam12 | hlam12
    · have hquad_le := exp_decay_quad_sum_le M hρ0 hlam1.le heig
      have hnum_le : (η / 2) * ∑ i : Fin M.sampleCov.rank,
            fastDecayB M.optLam (M.posEigenvalues i) * M.posEigenvalues i *
              (1 + M.posEigenvalues i / M.optLam) ^ 2 ≤
          (1 / (8 * (Real.exp 1 - 1))) * (1 - Real.exp (-(1 / 64 : ℝ))) := by
        have h1 := mul_le_mul_of_nonneg_left hquad_le (by positivity : 0 ≤ η / 2)
        have h2 : (η / 2) * ((2 / M.optLam) * (Real.exp ρ / (Real.exp ρ - 1))) =
            (η / M.optLam) * (Real.exp ρ / (Real.exp ρ - 1)) := by field_simp
        have h3 : (1 / (8 * Real.exp 1)) * (1 - Real.exp (-(1 / 64 : ℝ))) *
            (Real.exp 1 / (Real.exp 1 - 1)) =
            (1 / (8 * (Real.exp 1 - 1))) * (1 - Real.exp (-(1 / 64 : ℝ))) := by
          have hene : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'; field_simp
        exact ((h1.trans_eq h2).trans (mul_le_mul hη_lam hexp_ratio (by positivity)
          (by positivity))).trans_eq h3
      have hden_13 : (1 / 13 : ℝ) ≤ fastDecayDenom M 2 := by
        refine le_trans ?_ hden_b0
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      have hdiv_le : ((1 / (8 * (Real.exp 1 - 1))) * (1 - Real.exp (-(1 / 64 : ℝ)))) /
            (1 / 13 : ℝ) ≤ 1 - Real.exp (-(1 / 64 : ℝ)) := by
        have hid : ((1 / (8 * (Real.exp 1 - 1))) * (1 - Real.exp (-(1 / 64 : ℝ)))) /
              (1 / 13 : ℝ) =
            (13 / (8 * (Real.exp 1 - 1))) * (1 - Real.exp (-(1 / 64 : ℝ))) := by ring
        rw [hid]; refine mul_le_of_le_one_left hc.le ?_
        rw [div_le_one (by positivity)]; linarith
      exact (div_le_div₀ (by positivity) hnum_le (by norm_num) hden_13).trans hdiv_le
    · have hquad_le : ∑ i : Fin M.sampleCov.rank,
            fastDecayB M.optLam (M.posEigenvalues i) * M.posEigenvalues i *
              (1 + M.posEigenvalues i / M.optLam) ^ 2 ≤
          ((13 / 12 : ℝ) / M.optLam) * (Real.exp ρ / (Real.exp ρ - 1)) := by
        have hterm : ∀ i : Fin M.sampleCov.rank,
            fastDecayB M.optLam (M.posEigenvalues i) * M.posEigenvalues i *
              (1 + M.posEigenvalues i / M.optLam) ^ 2 ≤
            ((13 / 12 : ℝ) / M.optLam) * M.posEigenvalues i := fun i => by
          have hsi1 : M.posEigenvalues i ≤ 1 := by
            rw [heig i]; exact Real.exp_le_one_iff.mpr (by nlinarith)
          have hid : fastDecayB M.optLam (M.posEigenvalues i) * M.posEigenvalues i *
              (1 + M.posEigenvalues i / M.optLam) ^ 2 =
              M.posEigenvalues i * ((M.optLam + M.posEigenvalues i) / M.optLam) := by
            rw [fastDecayB_apply]; field_simp
          rw [hid, mul_comm ((13 / 12 : ℝ) / M.optLam)]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (by linarith) hlam0.le) (M.posEigenvalues_pos i).le
        calc _ ≤ ∑ i : Fin M.sampleCov.rank, ((13 / 12 : ℝ) / M.optLam) * M.posEigenvalues i :=
              Finset.sum_le_sum fun i _ => hterm i
          _ = ((13 / 12 : ℝ) / M.optLam) * ∑ i : Fin M.sampleCov.rank, M.posEigenvalues i :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ ((13 / 12 : ℝ) / M.optLam) * (Real.exp ρ / (Real.exp ρ - 1)) :=
              mul_le_mul_of_nonneg_left hsum_s_le (by positivity)
      have hnum_le : (η / 2) * ∑ i : Fin M.sampleCov.rank,
            fastDecayB M.optLam (M.posEigenvalues i) * M.posEigenvalues i *
              (1 + M.posEigenvalues i / M.optLam) ^ 2 ≤
          ((13 / 24 : ℝ) / (8 * (Real.exp 1 - 1))) * (1 - Real.exp (-(1 / 64 : ℝ))) := by
        have h1 := mul_le_mul_of_nonneg_left hquad_le (by positivity : 0 ≤ η / 2)
        have h2 : (η / 2) * (((13 / 12 : ℝ) / M.optLam) * (Real.exp ρ / (Real.exp ρ - 1))) =
            (13 / 24 : ℝ) * (η / M.optLam) * (Real.exp ρ / (Real.exp ρ - 1)) := by field_simp; ring
        have h3 : (13 / 24 : ℝ) * ((1 / (8 * Real.exp 1)) * (1 - Real.exp (-(1 / 64 : ℝ)))) *
            (Real.exp 1 / (Real.exp 1 - 1)) =
            ((13 / 24 : ℝ) / (8 * (Real.exp 1 - 1))) * (1 - Real.exp (-(1 / 64 : ℝ))) := by
          have hene : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'; field_simp
        exact ((h1.trans_eq h2).trans (mul_le_mul (mul_le_mul_of_nonneg_left hη_lam (by norm_num))
          hexp_ratio (by positivity) (by positivity))).trans_eq h3
      have hden_lb : (11 / 12 : ℝ) / (2 * (7.39 - 1)) ≤ fastDecayDenom M 2 := by
        have hexp_le2 : Real.exp ρ ≤ 7.39 := by
          have h1 := Real.exp_le_exp.mpr hρ2
          have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          nlinarith
        refine le_trans ?_ hden_ge
        exact div_le_div₀ (by linarith) (by linarith) (by positivity) (by linarith)
      have hdiv_le : (((13 / 24 : ℝ) / (8 * (Real.exp 1 - 1))) * (1 - Real.exp (-(1 / 64 : ℝ)))) /
            ((11 / 12 : ℝ) / (2 * (7.39 - 1))) ≤ 1 - Real.exp (-(1 / 64 : ℝ)) := by
        have hid : (((13 / 24 : ℝ) / (8 * (Real.exp 1 - 1))) * (1 - Real.exp (-(1 / 64 : ℝ)))) /
              ((11 / 12 : ℝ) / (2 * (7.39 - 1))) =
            (((13 / 24 : ℝ) * (2 * (7.39 - 1))) / ((11 / 12 : ℝ) * (8 * (Real.exp 1 - 1)))) *
              (1 - Real.exp (-(1 / 64 : ℝ))) := by
          have hne : Real.exp 1 - 1 ≠ 0 := he_sub_pos.ne'; field_simp
        rw [hid]; refine mul_le_of_le_one_left hc.le ?_
        rw [div_le_one (by positivity)]; linarith
      exact (div_le_div₀ (by positivity) hnum_le (by positivity) hden_lb).trans hdiv_le

/-- Parametric $1/16$ exponential-decay threshold bound: for $0 < \rho \le 2$ under the rank,
$\lambda_{\star} \le 1 / 2$, and stepsize conditions of `prop:Expdecay`, the threshold set is
nonempty and `fastDecayUMinWith (1 / 16) M η ≤ (expDecayC ρ / 2) * M.optLam`. -/
theorem exp_decay_uMinWith_bound
    {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω) {ρ η : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hrank : 1 + ρ⁻¹ * Real.log (1 / M.optLam) ≤ M.sampleCov.rank)
    (hlam : M.optLam ≤ 1 / 2)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = Real.exp (-ρ * (i : ℝ)))
    (hη0 : 0 < η)
    (hη : η ≤ (M.optLam / (8 * Real.exp 1)) * (Real.exp ρ / (1 + Real.exp ρ)) *
      (1 - Real.exp (-(1 / 64 : ℝ)))) :
    (∃ u : ℝ, 2 * M.optLam < u ∧ 0 < fastDecayDenom M u ∧
        fastDecayA M u η ≤ 1 - Real.exp (-(1 / 16 : ℝ))) ∧
      fastDecayUMinWith (1 / 16) M η ≤ (expDecayC ρ / 2) * M.optLam := by
  by_cases hC2 : 2 ≤ (expDecayC ρ / 2) * M.optLam
  · obtain ⟨hden, hA64⟩ := exp_decay_u2_mem M hρ0 hρ2 hrank hlam heig hη0 hη
    have hA16 : fastDecayA M 2 η ≤ 1 - Real.exp (-(1 / 16 : ℝ)) :=
      hA64.trans (sub_le_sub_left (Real.exp_le_exp.mpr (by norm_num)) 1)
    have h2lam : 2 * M.optLam < 2 := by linarith
    refine ⟨⟨2, h2lam, hden, hA16⟩,
      (fastDecayUMinWith_le_of_mem M h2lam hden hA16).trans hC2⟩
  · push Not at hC2
    set u := (expDecayC ρ / 2) * M.optLam
    obtain ⟨h2lam, hden_pos, hA_le⟩ :=
      exp_decay_A_master M hρ0 hρ2 hrank hlam heig hη0 hη le_rfl hC2.le
    have hu_pos : 0 < u := mul_pos (div_pos (expDecayC_pos ρ) two_pos) M.optLam_pos
    have hC_gt : 347 * Real.exp ρ < expDecayC ρ / 2 := by
      linarith [expDecayC_gt_mul_exp (ρ := ρ), Real.exp_pos ρ]
    have hratio_le : 2 * Real.exp ρ * M.optLam / u ≤ 2 / 347 := by
      have h1 : 347 * Real.exp ρ * M.optLam < u := mul_lt_mul_of_pos_right hC_gt M.optLam_pos
      rw [div_le_div_iff₀ hu_pos (by norm_num)]; nlinarith
    have hc := c64_pos; have hcl := c64_le
    have hnum_ub : 2 * Real.exp ρ * M.optLam / u + 2 * 7.39 *
        ((1 / (8 * 2.7182818283 : ℝ)) * (1 - Real.exp (-(1 / 64 : ℝ)))) ≤
        2 / 347 + 2 * 7.39 * ((1 / (8 * 2.7182818283 : ℝ)) * (1 / 64 : ℝ)) := by linarith
    have hdiv_le :
        (2 * Real.exp ρ * M.optLam / u +
            2 * 7.39 * ((1 / (8 * 2.7182818283 : ℝ)) * (1 - Real.exp (-(1 / 64 : ℝ))))) /
            (1 - 2 * Real.exp ρ * M.optLam / u) ≤
          (2 / 347 + 2 * 7.39 * ((1 / (8 * 2.7182818283 : ℝ)) * (1 / 64 : ℝ))) /
            (345 / 347 : ℝ) :=
      div_le_div₀ (by norm_num) hnum_ub (by norm_num) (by linarith)
    have hA_c16 : fastDecayA M u η ≤ 1 - Real.exp (-(1 / 16 : ℝ)) :=
      hA_le.trans (hdiv_le.trans ((by norm_num :
        (2 / 347 + 2 * 7.39 * ((1 / (8 * 2.7182818283 : ℝ)) * (1 / 64 : ℝ))) /
          (345 / 347 : ℝ) ≤ 1 / 17).trans inv_17_le_c16))
    exact ⟨⟨u, h2lam, hden_pos, hA_c16⟩, fastDecayUMinWith_le_of_mem M h2lam hden_pos hA_c16⟩

/-- Canonical Proposition `prop:Expdecay` (for $0 < \rho \le 2$): under the rank,
$\lambda_{\star} \le 1 / 2$, and stepsize conditions, the feasible set is nonempty and
`fastDecayUMin M η ≤ expDecayC ρ * M.optLam`. -/
theorem exp_decay_uMin_bound
    {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω) {ρ η : ℝ}
    (hρ0 : 0 < ρ) (hρ2 : ρ ≤ 2)
    (hrank : 1 + ρ⁻¹ * Real.log (1 / M.optLam) ≤ M.sampleCov.rank)
    (hlam : M.optLam ≤ 1 / 2)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = Real.exp (-ρ * (i : ℝ)))
    (hη0 : 0 < η)
    (hη : η ≤ (M.optLam / (8 * Real.exp 1)) * (Real.exp ρ / (1 + Real.exp ρ)) *
      (1 - Real.exp (-(1 / 64 : ℝ)))) :
    (∃ u : ℝ, 2 * M.optLam < u ∧ 0 < fastDecayDenom M u ∧
        fastDecayA M u η ≤ 1 - Real.exp (-(1 / 64 : ℝ))) ∧
      fastDecayUMin M η ≤ expDecayC ρ * M.optLam := by
  by_cases hC2 : 2 ≤ expDecayC ρ * M.optLam
  · obtain ⟨hden, hA64⟩ := exp_decay_u2_mem M hρ0 hρ2 hrank hlam heig hη0 hη
    have h2lam : 2 * M.optLam < 2 := by linarith
    refine ⟨⟨2, h2lam, hden, hA64⟩, ?_⟩
    rw [fastDecayUMin_apply]; exact (fastDecayUMinWith_le_of_mem M h2lam hden hA64).trans hC2
  · push Not at hC2
    set u := expDecayC ρ * M.optLam
    obtain ⟨h2lam, hden_pos, hA_le⟩ :=
      exp_decay_A_master M hρ0 hρ2 hrank hlam heig hη0 hη
        (by nlinarith [expDecayC_pos ρ, M.optLam_pos]) hC2.le
    have hu_pos : 0 < u := mul_pos (expDecayC_pos ρ) M.optLam_pos
    have hratio_le : 2 * Real.exp ρ * M.optLam / u ≤ 2 / 695 := by
      have h1 : 695 * Real.exp ρ * M.optLam < u :=
        mul_lt_mul_of_pos_right (expDecayC_gt_mul_exp (ρ := ρ)) M.optLam_pos
      rw [div_le_div_iff₀ hu_pos (by norm_num)]; nlinarith
    have hc64_lb := inv_65_le_c64; have hc := c64_pos
    have hnum_le : 2 * Real.exp ρ * M.optLam / u + 2 * 7.39 *
        ((1 / (8 * 2.7182818283 : ℝ)) * (1 - Real.exp (-(1 / 64 : ℝ)))) ≤
        ((2 / 695 : ℝ) * 65 + 2 * 7.39 * (1 / (8 * 2.7182818283 : ℝ))) *
          (1 - Real.exp (-(1 / 64 : ℝ))) := by nlinarith
    have hdiv_le :
        (2 * Real.exp ρ * M.optLam / u +
            2 * 7.39 * ((1 / (8 * 2.7182818283 : ℝ)) * (1 - Real.exp (-(1 / 64 : ℝ))))) /
            (1 - 2 * Real.exp ρ * M.optLam / u) ≤
          (((2 / 695 : ℝ) * 65 + 2 * 7.39 * (1 / (8 * 2.7182818283 : ℝ))) /
            (693 / 695 : ℝ)) * (1 - Real.exp (-(1 / 64 : ℝ))) := by
      calc
        (2 * Real.exp ρ * M.optLam / u +
            2 * 7.39 * ((1 / (8 * 2.7182818283 : ℝ)) * (1 - Real.exp (-(1 / 64 : ℝ))))) /
            (1 - 2 * Real.exp ρ * M.optLam / u)
          ≤ (((2 / 695 : ℝ) * 65 + 2 * 7.39 * (1 / (8 * 2.7182818283 : ℝ))) *
                (1 - Real.exp (-(1 / 64 : ℝ)))) / (693 / 695 : ℝ) :=
            div_le_div₀ (by positivity) hnum_le (by norm_num) (by linarith)
        _ = _ := by ring
    have hA_c64 : fastDecayA M u η ≤ 1 - Real.exp (-(1 / 64 : ℝ)) :=
      hA_le.trans (hdiv_le.trans (mul_le_of_le_one_left c64_pos.le (by norm_num)))
    refine ⟨⟨u, h2lam, hden_pos, hA_c64⟩, ?_⟩
    rw [fastDecayUMin_apply]; exact fastDecayUMinWith_le_of_mem M h2lam hden_pos hA_c64

/-- Counterexample showing that Proposition `prop:Expdecay` fails for large $\rho$: on a
diagonal $4 \times 4$ Gaussian model with $\rho = 10$, $\lambda_{\star} = e^{-29}$, and
$\eta = (\lambda_{\star} / (8 e)) (e^{10} / (1 + e^{10})) (1 - e^{-1/64})$, all hypotheses
($1 + \rho^{-1} \log(1 / \lambda_{\star}) \le r$, $\lambda_{\star} < (2 C_{\rho})^{-1}$,
and `(etaexp)`) hold, yet the feasible set $\{u > 2 \lambda_{\star} : \mathrm{denom}(u) > 0,
A(u, \eta) \le 1 - e^{-1/64}\}$ is completely empty. -/
theorem exp_decay_uMin_counterexample_large_rho :
    ∃ (n d : ℕ) (_ : NeZero n) (_ : NeZero d)
      (Ω : Type) (_ : MeasurableSpace Ω) (M : LinearRegressionModel n d Ω)
      (ρ η : ℝ),
      0 < ρ ∧ 1 + ρ⁻¹ * Real.log (1 / M.optLam) ≤ M.sampleCov.rank ∧
        M.optLam < (2 * expDecayC ρ)⁻¹ ∧
        (∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = Real.exp (-ρ * (i : ℝ))) ∧
        0 < η ∧
        η ≤ (M.optLam / (8 * Real.exp 1)) * (Real.exp ρ / (1 + Real.exp ρ)) *
          (1 - Real.exp (-(1 / 64 : ℝ))) ∧
        ∀ u : ℝ, 2 * M.optLam < u →
          fastDecayDenom M u = 0 ∨ 1 - Real.exp (-(1 / 64 : ℝ)) < fastDecayA M u η := by
  let s : Fin 4 → ℝ := fun i => Real.exp (-10 * (i : ℝ))
  have hs_pos : ∀ i : Fin 4, 0 < s i := fun i => Real.exp_pos _
  have hs_anti : Antitone s := fun i j hij =>
    Real.exp_le_exp.mpr (by nlinarith [show (i : ℝ) ≤ j from Nat.cast_le.mpr hij])
  let σ : ℝ := Real.exp (-29 / 2); have hσ : 0 < σ := Real.exp_pos _
  let X : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal fun i => Real.sqrt ((4 : ℝ) * s i)
  let M := gaussianLinearModel 4 4 X σ 1 hσ one_pos
  let η : ℝ := (M.optLam / (8 * Real.exp 1)) * (Real.exp 10 / (1 + Real.exp 10)) *
    (1 - Real.exp (-(1 / 64 : ℝ)))
  refine ⟨4, 4, inferInstance, inferInstance, (Fin 4 → ℝ) × (Fin 4 → ℝ), inferInstance,
    M, 10, η, ?_⟩
  have hrank : M.sampleCov.rank = 4 := diag_gaussian_rank 4 s hs_pos σ hσ
  have heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = Real.exp (-10 * (i : ℝ)) :=
    fun i => diag_gaussian_posEigenvalues 4 s hs_pos hs_anti σ hσ i
  have hopt_val : M.optLam = Real.exp (-29) := by
    change σ ^ 2 * ((4 : ℕ) : ℝ) / (1 * ((4 : ℕ) : ℝ)) = Real.exp (-29)
    dsimp [σ]; rw [← Real.exp_nat_mul]; norm_num
  have hrank_cond : 1 + (10 : ℝ)⁻¹ * Real.log (1 / M.optLam) ≤ M.sampleCov.rank := by
    rw [hrank, hopt_val, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]; norm_num
  have hlam_cond : M.optLam < (2 * expDecayC 10)⁻¹ := by
    have he_lo := Real.exp_one_gt_d9; have he_hi := Real.exp_one_lt_d9
    have h11 : (Real.exp 1) ^ 11 ≤ (2.7182818286 : ℝ) ^ 11 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le he_hi.le 11
    have hC_lt : 2 * expDecayC 10 < 10 ^ 8 := by
      rw [expDecayC_apply, show Real.exp (1 + 10) = (Real.exp 1) ^ 11 by
        rw [← Real.exp_nat_mul]; norm_num]
      have h65 : 4 * (Real.exp 1) ^ 11 * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹ ≤
          4 * (2.7182818286 : ℝ) ^ 11 * 65 :=
        mul_le_mul (by linarith) inv_c64_le (inv_nonneg.mpr c64_pos.le) (by norm_num)
      norm_num at h65 ⊢; linarith
    have hexp29_gt : (10 : ℝ) ^ 8 < Real.exp 29 := by
      rw [show Real.exp 29 = (Real.exp 1) ^ 29 by rw [← Real.exp_nat_mul]; norm_num]
      have h29 : (2.7182818283 : ℝ) ^ 29 ≤ (Real.exp 1) ^ 29 :=
        pow_le_pow_left₀ (by norm_num) he_lo.le 29
      norm_num at h29 ⊢; linarith
    have := expDecayC_pos 10
    rw [hopt_val, Real.exp_neg, inv_lt_inv₀ (Real.exp_pos 29) (by positivity)]
    exact hC_lt.trans hexp29_gt
  have hη_pos : 0 < η := by have hc := c64_pos; have hlam := M.optLam_pos; dsimp [η]; positivity
  refine ⟨by norm_num, hrank_cond, hlam_cond, heig, hη_pos, le_rfl, fun u _ => ?_⟩
  by_cases hden0 : fastDecayDenom M u = 0
  · exact Or.inl hden0
  · right
    have hden_pos : 0 < fastDecayDenom M u :=
      lt_of_le_of_ne (fastDecayDenom_nonneg M u) (Ne.symm hden0)
    have hden_ub : fastDecayDenom M u ≤ 2 * Real.exp (-9) := by
      have hle_sum : fastDecayDenom M u ≤ ∑ i : Fin M.sampleCov.rank,
          if M.optLam < M.posEigenvalues i then
            fastDecayB M.optLam (M.posEigenvalues i) else 0 := by
        rw [fastDecayDenom_apply]; refine Finset.sum_le_sum fun i _ => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd h1.1 h2
        · exact (fastDecayB_pos M.optLam_pos (M.posEigenvalues_pos i)).le
        · exact le_rfl
      have hsum4 : (∑ i : Fin M.sampleCov.rank, if M.optLam < M.posEigenvalues i then
              fastDecayB M.optLam (M.posEigenvalues i) else 0) ≤
            Real.exp (-29) + Real.exp (-19) + Real.exp (-9) := by
        rw [sum_fin_congr_rank hrank, Fin.sum_univ_four]
        let f : Fin 4 → ℝ := fun j =>
          if M.optLam < M.posEigenvalues ⟨j.1, Nat.lt_of_lt_of_eq j.2 hrank.symm⟩ then
            fastDecayB M.optLam (M.posEigenvalues ⟨j.1, Nat.lt_of_lt_of_eq j.2 hrank.symm⟩) else 0
        have hb_le : ∀ (j : Fin 4) (hj : j.1 < 4), f j ≤ M.optLam / Real.exp (-10 * (j : ℝ)) :=
          fun j hj => by
            have hlam := M.optLam_pos; dsimp [f]; split_ifs
            · rw [heig ⟨j.1, Nat.lt_of_lt_of_eq hj hrank.symm⟩]
              exact fastDecayB_le_div hlam (Real.exp_pos _)
            · positivity
        have h0 := hb_le 0 (by decide); have h1 := hb_le 1 (by decide)
        have h2 := hb_le 2 (by decide)
        have h3 : f 3 = 0 := by
          dsimp [f]; refine ite_eq_right_iff.mpr fun h => ?_
          rw [heig ⟨3, Nat.lt_of_lt_of_eq (by decide) hrank.symm⟩, hopt_val] at h
          exact absurd h (not_lt.mpr (Real.exp_le_exp.mpr (by norm_num)))
        have hid0 : M.optLam / Real.exp (-10 * ((0 : Fin 4) : ℝ)) = Real.exp (-29) := by
          rw [hopt_val]; norm_num
        have hid1 : M.optLam / Real.exp (-10 * ((1 : Fin 4) : ℝ)) = Real.exp (-19) := by
          rw [hopt_val, ← Real.exp_sub]; norm_num
        have hid2 : M.optLam / Real.exp (-10 * ((2 : Fin 4) : ℝ)) = Real.exp (-9) := by
          rw [hopt_val, ← Real.exp_sub]; norm_num
        linarith
      have h20 : Real.exp (-20) ≤ 1 / 2 := by
        rw [show (-20 : ℝ) = -(20 : ℝ) by norm_num, Real.exp_neg, ← one_div,
          div_le_iff₀ (Real.exp_pos 20)]; linarith [Real.add_one_le_exp (20 : ℝ)]
      have h10 : Real.exp (-10) ≤ 1 / 2 := by
        rw [show (-10 : ℝ) = -(10 : ℝ) by norm_num, Real.exp_neg, ← one_div,
          div_le_iff₀ (Real.exp_pos 10)]; linarith [Real.add_one_le_exp (10 : ℝ)]
      have h1 : Real.exp (-29) ≤ (1 / 2 : ℝ) * Real.exp (-9) := by
        rw [show (-29 : ℝ) = -9 + -20 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos (-9)]
      have h2 : Real.exp (-19) ≤ (1 / 2 : ℝ) * Real.exp (-9) := by
        rw [show (-19 : ℝ) = -9 + -10 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos (-9)]
      linarith
    have hquad_lb : M.optLam⁻¹ ≤ ∑ i : Fin M.sampleCov.rank,
        fastDecayB M.optLam (M.posEigenvalues i) * M.posEigenvalues i *
          (1 + M.posEigenvalues i / M.optLam) ^ 2 := by
      let i0 : Fin M.sampleCov.rank := ⟨0, by rw [hrank]; decide⟩
      have hterm0 : M.optLam⁻¹ ≤ fastDecayB M.optLam (M.posEigenvalues i0) *
          M.posEigenvalues i0 * (1 + M.posEigenvalues i0 / M.optLam) ^ 2 := by
        have hsi0 : M.posEigenvalues i0 = 1 := by rw [heig i0]; simp [i0]
        rw [hsi0, fastDecayB_apply]; have hlam0 := M.optLam_pos
        have hid : (M.optLam / (M.optLam + 1)) * 1 * (1 + 1 / M.optLam) ^ 2 = 1 + M.optLam⁻¹ := by
          field_simp
        linarith
      refine hterm0.trans (Finset.single_le_sum (f := fun i : Fin M.sampleCov.rank =>
        fastDecayB M.optLam (M.posEigenvalues i) * M.posEigenvalues i *
          (1 + M.posEigenvalues i / M.optLam) ^ 2) (fun i _ => ?_) (Finset.mem_univ i0))
      have hlam0 := M.optLam_pos; have hsi := M.posEigenvalues_pos i
      have hb := fastDecayB_pos hlam0 hsi; positivity
    have hA_lb : ((η / 2) * M.optLam⁻¹) / (2 * Real.exp (-9)) ≤ fastDecayA M u η := by
      rw [fastDecayA_apply]
      have hnum_lb : (η / 2) * M.optLam⁻¹ ≤ (∑ i : Fin M.sampleCov.rank, if u < M.posEigenvalues i
          then fastDecayB M.optLam (M.posEigenvalues i) else 0) +
          (η / 2) * ∑ i : Fin M.sampleCov.rank, fastDecayB M.optLam (M.posEigenvalues i) *
            M.posEigenvalues i * (1 + M.posEigenvalues i / M.optLam) ^ 2 := by
        have htail_nn : 0 ≤ ∑ i : Fin M.sampleCov.rank,
            if u < M.posEigenvalues i then fastDecayB M.optLam (M.posEigenvalues i) else 0 :=
          Finset.sum_nonneg fun i _ => by
            split_ifs; exacts [(fastDecayB_pos M.optLam_pos (M.posEigenvalues_pos i)).le, le_rfl]
        linarith [mul_le_mul_of_nonneg_left hquad_lb (by positivity : 0 ≤ η / 2)]
      have hlam0 := M.optLam_pos
      exact div_le_div₀ (le_trans (by positivity) hnum_lb) hnum_lb hden_pos hden_ub
    have hcoeff_gt : 1 - Real.exp (-(1 / 64 : ℝ)) <
        ((η / 2) * M.optLam⁻¹) / (2 * Real.exp (-9)) := by
      have hexp_inv : (Real.exp 1 * Real.exp (-9))⁻¹ = Real.exp 8 := by
        rw [← Real.exp_add, show (1 : ℝ) + -9 = -8 by norm_num, Real.exp_neg, inv_inv]
      have hid : ((η / 2) * M.optLam⁻¹) / (2 * Real.exp (-9)) =
          (Real.exp 8 / 32) * (Real.exp 10 / (1 + Real.exp 10)) *
            (1 - Real.exp (-(1 / 64 : ℝ))) := by
        dsimp [η]
        calc ((M.optLam / (8 * Real.exp 1) * (Real.exp 10 / (1 + Real.exp 10)) *
              (1 - Real.exp (-(1 / 64)))) / 2 * M.optLam⁻¹) / (2 * Real.exp (-9))
            = (1 / 32) * (Real.exp 1 * Real.exp (-9))⁻¹ * (Real.exp 10 / (1 + Real.exp 10)) *
                (1 - Real.exp (-(1 / 64))) * (M.optLam * M.optLam⁻¹) := by ring
          _ = _ := by rw [hexp_inv, mul_inv_cancel₀ M.optLam_pos.ne', mul_one]; ring
      rw [hid]
      have hexp10_ge : (1 / 2 : ℝ) ≤ Real.exp 10 / (1 + Real.exp 10) := by
        rw [le_div_iff₀ (by positivity)]
        linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 10)]
      have hexp8_gt : (64 : ℝ) < Real.exp 8 := by
        have h1 : (2 : ℝ) ^ 8 < (Real.exp 1) ^ 8 := by gcongr; linarith [Real.exp_one_gt_d9]
        have h2 : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
        norm_num at h1; linarith
      have hmul_gt : 1 < (Real.exp 8 / 32) * (Real.exp 10 / (1 + Real.exp 10)) := by nlinarith
      nlinarith [c64_pos]
    exact hcoeff_gt.trans_le hA_lb

/-- Counterexample showing that Proposition `prop:Expdecay` fails when the rank condition
$1 + \rho^{-1} \log(1 / \lambda_{\star}) \le r$ is omitted: on a diagonal $2 \times 2$
Gaussian model with $\rho = 1$, $\lambda_{\star} = 10^{-4}$, and $\eta = \lambda_{\star}^3$,
both `(etaexp)` and $\lambda_{\star} < (2 C_1)^{-1}$ hold and the feasible set below $s_1$ is
nonempty, yet $C_1 \lambda_{\star} < u_{\min}(\eta)$. -/
theorem exp_decay_uMin_counterexample_small_rank :
    ∃ (n d : ℕ) (_ : NeZero n) (_ : NeZero d)
      (Ω : Type) (_ : MeasurableSpace Ω) (M : LinearRegressionModel n d Ω)
      (η : ℝ),
      M.sampleCov.rank = 2 ∧
        M.optLam < (2 * expDecayC 1)⁻¹ ∧
        (∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = Real.exp (-(1 : ℝ) * (i : ℝ))) ∧
        0 < η ∧
        η ≤ (M.optLam / (8 * Real.exp 1)) * (Real.exp 1 / (1 + Real.exp 1)) *
          (1 - Real.exp (-(1 / 64 : ℝ))) ∧
        (∃ u : ℝ, 2 * M.optLam < u ∧ u ≤ M.eigenvalues ⟨0, NeZero.pos d⟩ ∧
          0 < fastDecayDenom M u ∧ fastDecayA M u η ≤ 1 - Real.exp (-(1 / 64 : ℝ))) ∧
        expDecayC 1 * M.optLam < fastDecayUMin M η := by
  let s : Fin 2 → ℝ := fun i => Real.exp (-(1 : ℝ) * (i : ℝ))
  have hs_pos : ∀ i : Fin 2, 0 < s i := fun i => Real.exp_pos _
  have hs_anti : Antitone s := fun i j hij =>
    Real.exp_le_exp.mpr (by nlinarith [show (i : ℝ) ≤ j from Nat.cast_le.mpr hij])
  let σ : ℝ := 1 / 100
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i => Real.sqrt ((2 : ℝ) * s i)
  let M := gaussianLinearModel 2 2 X σ 1 (by norm_num) one_pos
  let η : ℝ := M.optLam ^ 3
  refine ⟨2, 2, inferInstance, inferInstance, (Fin 2 → ℝ) × (Fin 2 → ℝ), inferInstance,
    M, η, ?_⟩
  have hrank : M.sampleCov.rank = 2 := diag_gaussian_rank 2 s hs_pos σ (by norm_num)
  have heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = Real.exp (-(1 : ℝ) * (i : ℝ)) :=
    fun i => diag_gaussian_posEigenvalues 2 s hs_pos hs_anti σ (by norm_num) i
  have hopt_val : M.optLam = 1 / 10000 := by
    change σ ^ 2 * ((2 : ℕ) : ℝ) / (1 * ((2 : ℕ) : ℝ)) = 1 / 10000; dsimp [σ]; norm_num
  have hC1_lt : expDecayC 1 < 2500 := by
    have he_hi := Real.exp_one_lt_d9
    have h2 : (Real.exp 1) ^ 2 ≤ (2.7182818286 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le he_hi.le 2
    rw [expDecayC_apply, show Real.exp (1 + 1) = (Real.exp 1) ^ 2 by
      rw [← Real.exp_nat_mul]; norm_num]
    have h1 : 4 * (Real.exp 1) ^ 2 * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹ ≤
        4 * (2.7182818286 : ℝ) ^ 2 * 65 :=
      mul_le_mul (by linarith) inv_c64_le (inv_nonneg.mpr c64_pos.le) (by norm_num)
    norm_num at h1 ⊢; linarith
  have hlam_cond : M.optLam < (2 * expDecayC 1)⁻¹ := by
    have := expDecayC_pos 1
    rw [hopt_val, show (1 / 10000 : ℝ) = (10000 : ℝ)⁻¹ by norm_num,
      inv_lt_inv₀ (by positivity) (by positivity)]
    linarith
  have hη_pos : 0 < η := pow_pos M.optLam_pos 3
  have hη_cond : η ≤ (M.optLam / (8 * Real.exp 1)) * (Real.exp 1 / (1 + Real.exp 1)) *
      (1 - Real.exp (-(1 / 64 : ℝ))) := by
    have he_hi := Real.exp_one_lt_d9
    have hid : (M.optLam / (8 * Real.exp 1)) * (Real.exp 1 / (1 + Real.exp 1)) *
        (1 - Real.exp (-(1 / 64 : ℝ))) =
        M.optLam / (8 * (1 + Real.exp 1)) * (1 - Real.exp (-(1 / 64 : ℝ))) := by
      have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'; field_simp
    rw [hid]
    have hden_gt : (30 : ℝ)⁻¹ ≤ (8 * (1 + Real.exp 1))⁻¹ := inv_anti₀ (by positivity) (by linarith)
    have h1 : (M.optLam / 30) * (1 / 65) ≤
        (M.optLam / (8 * (1 + Real.exp 1))) * (1 - Real.exp (-(1 / 64 : ℝ))) := by
      refine mul_le_mul ?_ inv_65_le_c64 (by norm_num) (by positivity)
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hden_gt M.optLam_pos.le
    have h2 : η ≤ (M.optLam / 30) * (1 / 65) := by dsimp [η]; rw [hopt_val]; norm_num
    linarith
  have hexp_ge : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    have he_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos 1)]; linarith
  have hexp_le : Real.exp (-1) ≤ 1 / 2 := by
    have he_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos 1)]; linarith
  have hs0 : s 0 = 1 := by simp [s]
  have hs1 : s 1 = Real.exp (-1) := by simp [s]
  obtain ⟨hfeas, humin_ge⟩ := rank2_small_model_bounds s hs_pos hs_anti hs0 (hs1 ▸ hexp_le)
    σ (by norm_num) (by rw [hs1]; dsimp [σ]; linarith)
    (by have := inv_65_le_c64; dsimp [σ]; linarith)
  have hlt_main : expDecayC 1 * M.optLam < 2 * s 1 := by
    rw [hopt_val, hs1]; nlinarith
  exact ⟨hrank, hlam_cond, heig, hη_pos, hη_cond, hfeas, hlt_main.trans_le humin_ge⟩

/-- Counterexample showing that Proposition `prop:Expdecay` requires $\lambda_{\star}$ to be
bounded away from $1$: on a diagonal $500 \times 500$ Gaussian model with $\rho = 1 / 100$,
$\lambda_{\star} = 999 / 1000 < 1$, and
$\eta = (\lambda_{\star} / (8 e)) (e^{\rho} / (1 + e^{\rho})) (1 - e^{-1/64})$, all hypotheses
($0 < \rho \le 2$, $1 + \rho^{-1} \log(1 / \lambda_{\star}) \le r$, $\lambda_{\star} < 1$, and
`(etaexp)`) hold, yet the feasible set $\{u > 2 \lambda_{\star} : \mathrm{denom}(u) > 0,
A(u, \eta) \le 1 - e^{-1/64}\}$ is empty. -/
theorem exp_decay_uMin_counterexample_lam_near_one :
    ∃ (n d : ℕ) (_ : NeZero n) (_ : NeZero d)
      (Ω : Type) (_ : MeasurableSpace Ω) (M : LinearRegressionModel n d Ω)
      (ρ η : ℝ),
      0 < ρ ∧ ρ ≤ 2 ∧ 1 + ρ⁻¹ * Real.log (1 / M.optLam) ≤ M.sampleCov.rank ∧
        M.optLam < 1 ∧
        (∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = Real.exp (-ρ * (i : ℝ))) ∧
        0 < η ∧
        η ≤ (M.optLam / (8 * Real.exp 1)) * (Real.exp ρ / (1 + Real.exp ρ)) *
          (1 - Real.exp (-(1 / 64 : ℝ))) ∧
        ∀ u : ℝ, 2 * M.optLam < u →
          fastDecayDenom M u = 0 ∨ 1 - Real.exp (-(1 / 64 : ℝ)) < fastDecayA M u η := by
  let ρ : ℝ := 1 / 100
  let s : Fin 500 → ℝ := fun i => Real.exp (-ρ * (i : ℝ))
  have hs_pos : ∀ i : Fin 500, 0 < s i := fun i => Real.exp_pos _
  have hs_anti : Antitone s := fun i j hij =>
    Real.exp_le_exp.mpr (by dsimp [ρ]; nlinarith [show (i : ℝ) ≤ j from Nat.cast_le.mpr hij])
  let σ : ℝ := Real.sqrt (999 / 1000)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (by norm_num)
  let X : Matrix (Fin 500) (Fin 500) ℝ := Matrix.diagonal fun i => Real.sqrt ((500 : ℝ) * s i)
  let M := gaussianLinearModel 500 500 X σ 1 hσ one_pos
  let η : ℝ := (M.optLam / (8 * Real.exp 1)) * (Real.exp ρ / (1 + Real.exp ρ)) *
    (1 - Real.exp (-(1 / 64 : ℝ)))
  refine ⟨500, 500, inferInstance, inferInstance,
    (Fin 500 → ℝ) × (Fin 500 → ℝ), inferInstance, M, ρ, η, ?_⟩
  have hrank : M.sampleCov.rank = 500 := diag_gaussian_rank 500 s hs_pos σ hσ
  have heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = Real.exp (-ρ * (i : ℝ)) :=
    fun i => diag_gaussian_posEigenvalues 500 s hs_pos hs_anti σ hσ i
  have hopt_val : M.optLam = 999 / 1000 := by
    change σ ^ 2 * ((500 : ℕ) : ℝ) / (1 * ((500 : ℕ) : ℝ)) = 999 / 1000
    dsimp [σ]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hrank_cond : 1 + ρ⁻¹ * Real.log (1 / M.optLam) ≤ M.sampleCov.rank := by
    rw [hrank, hopt_val]
    have hlog : Real.log (1 / (999 / 1000 : ℝ)) ≤ 1 / 999 := by
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / (999 / 1000))
      linarith
    dsimp [ρ]; norm_num at hlog ⊢; linarith
  have hη_pos : 0 < η := by have hc := c64_pos; have hlam := M.optLam_pos; dsimp [η]; positivity
  refine ⟨by norm_num, by norm_num, hrank_cond, by linarith, heig, hη_pos, le_rfl, fun u _ => ?_⟩
  by_cases hden0 : fastDecayDenom M u = 0
  · exact Or.inl hden0
  · right
    have hden_pos : 0 < fastDecayDenom M u :=
      lt_of_le_of_ne (fastDecayDenom_nonneg M u) (Ne.symm hden0)
    have hden_ub : fastDecayDenom M u ≤ 1 / 2 := by
      have hle_s1 : ∀ i : Fin M.sampleCov.rank, i.1 ≠ 0 → M.posEigenvalues i < M.optLam := by
        intro i hi0
        have hi1 : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hi0)
        have h1 : Real.exp (-ρ * (i : ℝ)) ≤ Real.exp (-ρ) :=
          Real.exp_le_exp.mpr (by dsimp [ρ]; nlinarith)
        have h2 : Real.exp (-ρ) ≤ (1 + ρ)⁻¹ := by
          rw [Real.exp_neg]; exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp ρ])
        rw [heig i, hopt_val]; dsimp [ρ] at h2 ⊢; norm_num at h2; linarith
      have hle_b0 : fastDecayDenom M u ≤ fastDecayB M.optLam 1 := by
        rw [fastDecayDenom_apply, sum_fin_congr_rank hrank]
        have h0_eq : M.posEigenvalues ⟨0, Nat.lt_of_lt_of_eq (by decide) hrank.symm⟩ = 1 := by
          rw [heig _]; simp
        have hsum_single : ∑ j : Fin 500,
            (if M.optLam < M.posEigenvalues ⟨j.1, Nat.lt_of_lt_of_eq j.2 hrank.symm⟩ ∧
                M.posEigenvalues ⟨j.1, Nat.lt_of_lt_of_eq j.2 hrank.symm⟩ ≤ u / 2
              then fastDecayB M.optLam
                (M.posEigenvalues ⟨j.1, Nat.lt_of_lt_of_eq j.2 hrank.symm⟩)
              else 0) ≤
            ∑ j : Fin 500, if j = 0 then fastDecayB M.optLam 1 else 0 := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hj : j = 0
          · subst hj; simp only [ite_true, Fin.val_zero]; rw [h0_eq]
            split_ifs
            · exact le_rfl
            · exact (fastDecayB_pos M.optLam_pos one_pos).le
          · have hlt := hle_s1 ⟨j.1, Nat.lt_of_lt_of_eq j.2 hrank.symm⟩ (Fin.val_ne_of_ne hj)
            simp only [hj, ite_false]
            split_ifs with hcond
            · exact absurd hcond.1 (not_lt.mpr hlt.le)
            · exact le_rfl
        simpa using hsum_single
      have hb0_le : fastDecayB M.optLam 1 ≤ 1 / 2 := by
        rw [fastDecayB_apply, hopt_val]; norm_num
      exact hle_b0.trans hb0_le
    have hquad_lb : (500 / 6 : ℝ) ≤ ∑ i : Fin M.sampleCov.rank,
        fastDecayB M.optLam (M.posEigenvalues i) * M.posEigenvalues i *
          (1 + M.posEigenvalues i / M.optLam) ^ 2 := by
      have hterm_ge : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i ≤
          fastDecayB M.optLam (M.posEigenvalues i) * M.posEigenvalues i *
            (1 + M.posEigenvalues i / M.optLam) ^ 2 := fun i => by
        have hlam0 := M.optLam_pos; have hsi := M.posEigenvalues_pos i
        have hid : fastDecayB M.optLam (M.posEigenvalues i) * M.posEigenvalues i *
            (1 + M.posEigenvalues i / M.optLam) ^ 2 =
            M.posEigenvalues i * (1 + M.posEigenvalues i / M.optLam) := by
          rw [fastDecayB_apply]; field_simp
        rw [hid]
        exact le_mul_of_one_le_right hsi.le (by linarith [div_pos hsi hlam0])
      have hsum_s : ∑ i : Fin M.sampleCov.rank, M.posEigenvalues i =
          (1 - Real.exp (-5)) / (1 - Real.exp (-ρ)) := by
        simp_rw [heig]
        rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => Real.exp (-ρ * (i : ℝ))), hrank]
        simp_rw [show ∀ i : ℕ, Real.exp (-ρ * (i : ℝ)) = Real.exp (-ρ) ^ i from fun i => by
          rw [← Real.exp_nat_mul, mul_comm (-ρ)]]
        have hne : Real.exp (-ρ) ≠ 1 := (Real.exp_lt_one_iff.mpr (by dsimp [ρ]; norm_num)).ne
        rw [geom_sum_eq hne]
        have hpow500 : Real.exp (-ρ) ^ 500 = Real.exp (-5) := by
          rw [← Real.exp_nat_mul]; dsimp [ρ]; norm_num
        rw [hpow500]
        have h1 : Real.exp (-ρ) - 1 ≠ 0 := sub_ne_zero.mpr hne
        have h2 : 1 - Real.exp (-ρ) ≠ 0 := sub_ne_zero.mpr hne.symm
        field_simp; ring
      have hexp5 : Real.exp (-5) ≤ 1 / 6 := by
        rw [Real.exp_neg]; have h := Real.add_one_le_exp (5 : ℝ)
        rw [← one_div]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      have h1m_rho : 1 - Real.exp (-ρ) ≤ 1 / 100 := by
        have h := Real.add_one_le_exp (-ρ); dsimp [ρ] at h ⊢; linarith
      have hden_pos' : 0 < 1 - Real.exp (-ρ) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by dsimp [ρ]; norm_num))
      have hsum_lb : (500 / 6 : ℝ) ≤ (1 - Real.exp (-5)) / (1 - Real.exp (-ρ)) := by
        calc (500 / 6 : ℝ) = (5 / 6 : ℝ) / (1 / 100 : ℝ) := by norm_num
          _ ≤ (1 - Real.exp (-5)) / (1 - Real.exp (-ρ)) :=
              div_le_div₀ (by norm_num) (by linarith) hden_pos' h1m_rho
      exact hsum_lb.trans (hsum_s ▸ Finset.sum_le_sum fun i _ => hterm_ge i)
    have hA_lb : (η / 2 * (500 / 6)) / (1 / 2) ≤ fastDecayA M u η := by
      rw [fastDecayA_apply]
      have htail_nn : 0 ≤ ∑ i : Fin M.sampleCov.rank,
          if u < M.posEigenvalues i then fastDecayB M.optLam (M.posEigenvalues i) else 0 :=
        Finset.sum_nonneg fun i _ => by
          split_ifs; exacts [(fastDecayB_pos M.optLam_pos (M.posEigenvalues_pos i)).le, le_rfl]
      have hnum_lb : η / 2 * (500 / 6) ≤ (∑ i : Fin M.sampleCov.rank, if u < M.posEigenvalues i
          then fastDecayB M.optLam (M.posEigenvalues i) else 0) +
          (η / 2) * ∑ i : Fin M.sampleCov.rank, fastDecayB M.optLam (M.posEigenvalues i) *
            M.posEigenvalues i * (1 + M.posEigenvalues i / M.optLam) ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hquad_lb (by positivity : 0 ≤ η / 2)]
      exact div_le_div₀ (by positivity) hnum_lb hden_pos hden_ub
    have hη_lb : (999 / (1000 * 16 * 2.72) : ℝ) * (1 - Real.exp (-(1 / 64 : ℝ))) < η := by
      have he_hi : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hfrac : (1 / 2 : ℝ) < Real.exp ρ / (1 + Real.exp ρ) := by
        rw [lt_div_iff₀ (by positivity)]
        linarith [Real.one_lt_exp_iff.mpr (by dsimp [ρ]; norm_num : (0 : ℝ) < ρ)]
      have h1 : (999 / (1000 * 8 * 2.72) : ℝ) < M.optLam / (8 * Real.exp 1) := by
        rw [hopt_val, show (999 / (1000 * 8 * 2.72) : ℝ) = (999 / 1000 : ℝ) / (8 * 2.72) by ring]
        exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
      have h2 : (999 / (1000 * 16 * 2.72) : ℝ) <
          (M.optLam / (8 * Real.exp 1)) * (Real.exp ρ / (1 + Real.exp ρ)) := by nlinarith
      exact mul_lt_mul_of_pos_right h2 c64_pos
    have hfinal : 1 - Real.exp (-(1 / 64 : ℝ)) < (η / 2 * (500 / 6)) / (1 / 2) := by
      have hc := c64_pos
      have hfac : (1 : ℝ) < (999 / (1000 * 16 * 2.72) : ℝ) * (500 / 6) := by norm_num
      calc 1 - Real.exp (-(1 / 64 : ℝ))
          < ((999 / (1000 * 16 * 2.72) : ℝ) * (500 / 6)) * (1 - Real.exp (-(1 / 64 : ℝ))) :=
            lt_mul_of_one_lt_left hc hfac
        _ = ((999 / (1000 * 16 * 2.72) : ℝ) * (1 - Real.exp (-(1 / 64 : ℝ))) / 2 *
              (500 / 6)) / (1 / 2) := by ring
        _ < (η / 2 * (500 / 6)) / (1 / 2) := by gcongr
    exact hfinal.trans_le hA_lb

end ExponentialDecay

end Papers.arxiv_2108_11872
