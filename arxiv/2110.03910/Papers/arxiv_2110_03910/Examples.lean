module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamshad Husain, Uqba Rafat, "Inertial
   Modified S-Iteration Process for Split Monotone Inclusion and Fixed Point Problem In Real
   Hilbert Space", arXiv:2110.03910, https://arxiv.org/abs/2110.03910. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_03910.Preliminaries
public import Papers.arxiv_2110_03910.Algorithm
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Papers.arxiv_2110_03910.StrongConvergence

/-!
# Numerical Example and Infinite-Dimensional Non-Vacuity Witness

Section 4 numerical example analysis (convergence proof and fixed-point/table discrepancy checks)
and a joint infinite-dimensional $\ell^2(\mathbb{N})$ non-vacuity witness for all main
convergence theorems (`arXiv:2110.03910`, Husain and Rafat, 2021).

## Main declarations

- `Papers.arxiv_2110_03910.exampleS`, `Papers.arxiv_2110_03910.exampleU`,
  `Papers.arxiv_2110_03910.exampleV`, `Papers.arxiv_2110_03910.exampleA`,
  `Papers.arxiv_2110_03910.exampleJ'`, `Papers.arxiv_2110_03910.exampleSeq`: operators and
  iteration sequence for Section 4 Example 1.
- `Papers.arxiv_2110_03910.example_4_1_fixedPoint_discrepancy`,
  `Papers.arxiv_2110_03910.example_4_1_table_discrepancy`: verification of source discrepancies
  in Example 1 ($1 \notin \mathrm{Fix}(\mathfrak{J}')$, nonexpansiveness failures, and Table 1
  step mismatches).
- `Papers.arxiv_2110_03910.example_4_1_tendsto_one`: unconditional convergence
  $\lim_{n\to\infty} x_n = 1$ for every initial pair $(x_0, x_1) \in \mathbb{R}^2$.
- `Papers.arxiv_2110_03910.l2Witness_not_finiteDimensional`,
  `Papers.arxiv_2110_03910.joint_nonvacuity_l2`: infinite-dimensional $\ell^2(\mathbb{N})$
  instance jointly satisfying all hypotheses and conclusions of the Section 3 theorems under
  cocoercivity step-size bounds.

## Source correspondence

- `ASVAO-Template.tex` (`arXiv:2110.03910`), Section 4:
  - Example 1 (lines 499–510): `exampleS`, `exampleU`, `exampleV`, `exampleA`,
    `exampleJ'`, `exampleSeq`, `example_4_1_tendsto_one`.
  - Table 1 (lines 511–541): `example_4_1_table_discrepancy`.

## Formalization Notes

- Example 1 (`ASVAO-Template.tex:509, 539`) states $1 \in \Sigma$ and uses affine maps
  $\mathcal{U}(x) = (9x - 7)/2$, $\mathcal{V}(x) = (5x - 2)/3$, which are not nonexpansive and
  yield $\mathfrak{J}'(1) = 1 + 9/160000 \ne 1$ (`example_4_1_fixedPoint_discrepancy`). Because
  $\alpha_n = 1/(n+1) \to 0$, the iteration still converges to $1$ for every $(x_0, x_1)$
  (`example_4_1_tendsto_one`).
- Table 1 (`ASVAO-Template.tex:519-533`) lists iterate values inconsistent with recurrence (4.1)
  (`example_4_1_table_discrepancy`).
-/

public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2110_03910

section NumericalExample

/-- The contraction $S(x) = (x + 3) / 4$ on $\mathbb{R}$. -/
@[expose] noncomputable def exampleS (x : ℝ) : ℝ := (x + 3) / 4

/-- Pointwise evaluation formula for `exampleS`. -/
@[simp, grind =]
theorem exampleS_apply (x : ℝ) : exampleS x = (x + 3) / 4 := rfl

/-- The affine map $U(x) = (9x - 7) / 2$ on $\mathbb{R}$. -/
@[expose] noncomputable def exampleU (x : ℝ) : ℝ := (9 * x - 7) / 2

/-- Pointwise evaluation formula for `exampleU`. -/
@[simp, grind =]
theorem exampleU_apply (x : ℝ) : exampleU x = (9 * x - 7) / 2 := rfl

/-- The affine map $V(x) = (5x - 2) / 3$ on $\mathbb{R}$. -/
@[expose] noncomputable def exampleV (x : ℝ) : ℝ := (5 * x - 2) / 3

/-- Pointwise evaluation formula for `exampleV`. -/
@[simp, grind =]
theorem exampleV_apply (x : ℝ) : exampleV x = (5 * x - 2) / 3 := rfl

/-- The bounded linear operator $A(x) = -x / 2$ on $\mathbb{R}$. -/
@[expose] noncomputable def exampleA : ℝ →L[ℝ] ℝ :=
  (-1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ

/-- Pointwise evaluation formula for `exampleA`. -/
@[simp, grind =]
theorem exampleA_apply (x : ℝ) : exampleA x = -x / 2 := by
  simp only [exampleA, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  ring

/-- The composite split operator
$\mathfrak{J}'(x) = U(x + \gamma A^*(V(Ax) - Ax))$ with $\gamma = 0.000025$. -/
@[expose] noncomputable def exampleJ' (x : ℝ) : ℝ :=
  exampleU (x + (1 / 40000 : ℝ) • (ContinuousLinearMap.adjoint exampleA)
    (exampleV (exampleA x) - exampleA x))

/-- Explicit affine formula for `exampleJ'`. -/
@[simp, grind =]
theorem exampleJ'_apply (x : ℝ) :
    exampleJ' x = (9 / 2 + 3 / 160000) * x + (3 / 80000 - 7 / 2) := by
  have hadj : ∀ y : ℝ, ContinuousLinearMap.adjoint exampleA y = -y / 2 := fun y ↦ by
    have h1 : ⟪(1 : ℝ), ContinuousLinearMap.adjoint exampleA y⟫_ℝ = ⟪exampleA 1, y⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_right exampleA 1 y
    simp only [RCLike.inner_apply, conj_trivial, mul_one, exampleA_apply] at h1
    linarith
  simp only [exampleJ', hadj, exampleU_apply, exampleV_apply, exampleA_apply, smul_eq_mul]
  ring

/-- The numerical example sequence generated by the inertial modified S-iteration with
$\theta_n = 0.98$, $\alpha_n = 1/(n+1)$, and $\beta_n = (n+1)/(n+2)$. -/
@[expose] noncomputable def exampleSeq (x₀ x₁ : ℝ) : ℕ → ℝ :=
  inertialModSSeq exampleS exampleJ'
    (fun _ ↦ 49 / 50) (fun n ↦ 1 / (n + 1 : ℝ)) (fun n ↦ (n + 1 : ℝ) / (n + 2 : ℝ)) x₀ x₁

/-- Discrepancies in the fixed-point and nonexpansiveness properties of the numerical example:
while $S(1) = U(1) = V(1) = 1$, we have $\mathfrak{J}'(1) = 1 + 9/160000 \ne 1$, and none of
$U, V, \mathfrak{J}'$ is nonexpansive. -/
theorem example_4_1_fixedPoint_discrepancy :
    exampleS 1 = 1 ∧ exampleU 1 = 1 ∧ exampleV 1 = 1 ∧
      exampleJ' 1 = 1 + 9 / 160000 ∧ exampleJ' 1 ≠ 1 ∧
      ¬ LipschitzWith 1 exampleU ∧ ¬ LipschitzWith 1 exampleV ∧
      ¬ LipschitzWith 1 exampleJ' := by
  refine ⟨by norm_num, by norm_num, by norm_num, by simp; norm_num,
    by simp; norm_num, ?_, ?_, ?_⟩
  · intro h
    have h1 := h.dist_le_mul 1 0
    simp [Real.dist_eq] at h1
    norm_num at h1
  · intro h
    have h1 := h.dist_le_mul 1 0
    simp [Real.dist_eq] at h1
    norm_num at h1
  · intro h
    have h1 := h.dist_le_mul 1 0
    simp [Real.dist_eq] at h1
    norm_num at h1

/-- Numeric iterate discrepancy check: at step $n = 2$ for initial data $x_0 = x_1 = -0.1$,
$x_0 = x_1 = 0.1$, and $x_0 = 0.1, x_1 = 0.840001$, the exact recurrence evaluates to values
strictly outside neighborhoods of the published iterate entries $0.804445$ and $1.092317$. -/
theorem example_4_1_table_discrepancy :
    exampleSeq (-1 / 10) (-1 / 10) 2 < -3 / 10 ∧
      exampleSeq (1 / 10) (1 / 10) 2 < 1 / 10 ∧
      3 / 2 < exampleSeq (1 / 10) (840001 / 1000000) 2 := by
  dsimp only [exampleSeq]
  simp only [inertialModSSeq_add_two, inertialModSY_apply, inertialModSW_succ,
    inertialModSSeq_zero, exampleS_apply, exampleJ'_apply]
  norm_num

private lemma twoStep_contraction_tendsto_zero {u r : ℕ → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hr : Tendsto r atTop (𝓝 0))
    (hstep : ∀ k, u (k + 1) ≤ (1 / 2 : ℝ) * u k + r k) :
    Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hr (ε / 4) (by positivity)
  have hpow : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j * u K₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const (u K₀)
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hpow (ε / 2) (by positivity)
  have hle_sum : ∀ j : ℕ, u (K₀ + j) ≤ (1 / 2 : ℝ) ^ j * u K₀ + ε / 2 := by
    intro j
    induction j with
    | zero =>
      simp only [Nat.add_zero, pow_zero, one_mul]
      linarith
    | succ j ih =>
      have hrj : r (K₀ + j) < ε / 4 := by
        have h1 := hK₀ (K₀ + j) (by omega)
        rw [Real.dist_eq, sub_zero] at h1
        exact (le_abs_self _).trans_lt h1
      have hs := hstep (K₀ + j)
      have hpow_eq : (1 / 2 : ℝ) ^ (j + 1) * u K₀ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j * u K₀) := by
        ring
      rw [← Nat.add_assoc]
      linarith
  refine ⟨K₀ + J, fun n hn ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right K₀ J) hn)
  have hj : J ≤ j := by omega
  have h1 := hle_sum j
  have h2 := hJ j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (hu K₀))] at h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu (K₀ + j))]
  linarith

/-- Unconditional convergence of `exampleSeq x₀ x₁` to $1$ for every initial pair
$(x_0, x_1) \in \mathbb{R}^2$. -/
theorem example_4_1_tendsto_one (x₀ x₁ : ℝ) :
    Tendsto (exampleSeq x₀ x₁) atTop (𝓝 1) := by
  let x := exampleSeq x₀ x₁
  let e : ℕ → ℝ := fun n ↦ x n - 1
  have he_step : ∀ m ≥ 18,
      |e (m + 2)| ≤ (1 / 6 : ℝ) * |e (m + 1) + (49 / 50 : ℝ) * (e (m + 1) - e m)| +
        (9 / 160000 : ℝ) / (m + 2 : ℝ) := fun m hm ↦ by
    have hm1 : (18 : ℝ) ≤ m := Nat.cast_le.mpr hm
    set w_e : ℝ := e (m + 1) + (49 / 50 : ℝ) * (e (m + 1) - e m)
    set y_e : ℝ := ((m + 6 : ℝ) / (4 * (m + 3 : ℝ))) * w_e
    have hx2_eq : e (m + 2) =
        ((m + 1 : ℝ) / (4 * (m + 2 : ℝ)) +
          (9 / 2 + 3 / 160000 : ℝ) / (m + 2 : ℝ)) * y_e +
        (9 / 160000 : ℝ) / (m + 2 : ℝ) := by
      dsimp only [y_e, w_e, e, x, exampleSeq]
      rw [inertialModSSeq_add_two, inertialModSY_apply, inertialModSW_succ]
      simp only [exampleS_apply, exampleJ'_apply, smul_eq_mul]
      have hd1 : ((m + 1 : ℕ) : ℝ) + 1 = m + 2 := by push_cast; ring
      have hd2 : ((m + 1 : ℕ) : ℝ) + 2 = m + 3 := by push_cast; ring
      have hden2 : (m + 2 : ℝ) ≠ 0 := by linarith
      have hden3 : (m + 3 : ℝ) ≠ 0 := by linarith
      rw [hd1, hd2]
      field_simp [hden2, hden3]
      ring
    have hy_fac_pos : 0 ≤ (m + 6 : ℝ) / (4 * (m + 3 : ℝ)) := by positivity
    have hy_fac_le : (m + 6 : ℝ) / (4 * (m + 3 : ℝ)) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hx_fac_pos : 0 ≤ (m + 1 : ℝ) / (4 * (m + 2 : ℝ)) +
        (9 / 2 + 3 / 160000 : ℝ) / (m + 2 : ℝ) := by positivity
    have hx_fac_le : (m + 1 : ℝ) / (4 * (m + 2 : ℝ)) +
        (9 / 2 + 3 / 160000 : ℝ) / (m + 2 : ℝ) ≤ 1 / 2 := by
      have h1 : (m + 1 : ℝ) / (4 * (m + 2 : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      have h2 : (9 / 2 + 3 / 160000 : ℝ) / (m + 2 : ℝ) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      linarith
    have hprod_le : ((m + 1 : ℝ) / (4 * (m + 2 : ℝ)) +
        (9 / 2 + 3 / 160000 : ℝ) / (m + 2 : ℝ)) * ((m + 6 : ℝ) / (4 * (m + 3 : ℝ))) ≤
        1 / 6 := by
      calc _ ≤ (1 / 2 : ℝ) * (1 / 3 : ℝ) := mul_le_mul hx_fac_le hy_fac_le hy_fac_pos (by norm_num)
        _ = 1 / 6 := by norm_num
    rw [hx2_eq]
    calc |((m + 1 : ℝ) / (4 * (m + 2 : ℝ)) +
          (9 / 2 + 3 / 160000 : ℝ) / (m + 2 : ℝ)) * y_e + (9 / 160000 : ℝ) / (m + 2 : ℝ)|
        ≤ |((m + 1 : ℝ) / (4 * (m + 2 : ℝ)) +
            (9 / 2 + 3 / 160000 : ℝ) / (m + 2 : ℝ)) * y_e| +
            |(9 / 160000 : ℝ) / (m + 2 : ℝ)| := abs_add_le _ _
      _ = ((m + 1 : ℝ) / (4 * (m + 2 : ℝ)) +
            (9 / 2 + 3 / 160000 : ℝ) / (m + 2 : ℝ)) * ((m + 6 : ℝ) / (4 * (m + 3 : ℝ))) *
            |w_e| + (9 / 160000 : ℝ) / (m + 2 : ℝ) := by
          dsimp only [y_e]
          rw [abs_mul, abs_mul, abs_of_nonneg hx_fac_pos, abs_of_nonneg hy_fac_pos,
            abs_of_nonneg (div_nonneg (show (0 : ℝ) ≤ 9 / 160000 by norm_num)
              (show (0 : ℝ) ≤ (m : ℝ) + 2 by linarith))]
          ring
      _ ≤ (1 / 6 : ℝ) * |w_e| + (9 / 160000 : ℝ) / (m + 2 : ℝ) := by gcongr
  have he_max : ∀ m ≥ 18,
      |e (m + 2)| ≤ (1 / 2 : ℝ) * max |e (m + 1)| |e m| + (9 / 160000 : ℝ) / (m + 2 : ℝ) := by
    intro m hm
    have hw_tri : |e (m + 1) + (49 / 50 : ℝ) * (e (m + 1) - e m)| ≤
        3 * max |e (m + 1)| |e m| := by
      have h1 : |e (m + 1)| ≤ max |e (m + 1)| |e m| := le_max_left _ _
      have h2 : |e m| ≤ max |e (m + 1)| |e m| := le_max_right _ _
      calc |e (m + 1) + (49 / 50 : ℝ) * (e (m + 1) - e m)|
          = |(99 / 50 : ℝ) * e (m + 1) - (49 / 50 : ℝ) * e m| := by congr 1; ring
        _ ≤ |(99 / 50 : ℝ) * e (m + 1)| + |(49 / 50 : ℝ) * e m| := abs_sub _ _
        _ = (99 / 50 : ℝ) * |e (m + 1)| + (49 / 50 : ℝ) * |e m| := by
            rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 99 / 50 by norm_num),
              abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 49 / 50 by norm_num)]
        _ ≤ (99 / 50 : ℝ) * max |e (m + 1)| |e m| +
            (49 / 50 : ℝ) * max |e (m + 1)| |e m| := by gcongr
        _ ≤ 3 * max |e (m + 1)| |e m| := by linarith [le_trans (abs_nonneg (e m)) h2]
    calc |e (m + 2)|
        ≤ (1 / 6 : ℝ) * |e (m + 1) + (49 / 50 : ℝ) * (e (m + 1) - e m)| +
            (9 / 160000 : ℝ) / (m + 2 : ℝ) := he_step m hm
      _ ≤ (1 / 6 : ℝ) * (3 * max |e (m + 1)| |e m|) + (9 / 160000 : ℝ) / (m + 2 : ℝ) := by
          gcongr
      _ = (1 / 2 : ℝ) * max |e (m + 1)| |e m| + (9 / 160000 : ℝ) / (m + 2 : ℝ) := by ring
  let M : ℕ → ℝ := fun k ↦ max |e (18 + 2 * k + 1)| |e (18 + 2 * k)|
  have hM_nn : ∀ k, 0 ≤ M k := fun k ↦ le_trans (abs_nonneg _) (le_max_right _ _)
  have hM_step : ∀ k, M (k + 1) ≤ (1 / 2 : ℝ) * M k + (3 / 2 : ℝ) *
      ((9 / 160000 : ℝ) / (18 + 2 * k + 2 : ℝ)) := fun k ↦ by
    have h1 := he_max (18 + 2 * k) (by omega)
    have h2 := he_max (18 + 2 * k + 1) (by omega)
    have hcast : (18 + 2 * k + 2 : ℝ) = ((18 + 2 * k : ℕ) : ℝ) + 2 := by push_cast; ring
    rw [← hcast] at h1
    have hr_nn : 0 ≤ (9 / 160000 : ℝ) / (18 + 2 * k + 2 : ℝ) := by positivity
    have h2_max : max |e (18 + 2 * k + 2)| |e (18 + 2 * k + 1)| ≤
        M k + (9 / 160000 : ℝ) / (18 + 2 * k + 2 : ℝ) := by
      refine max_le ?_ (le_trans (le_max_left _ _) (le_add_of_nonneg_right hr_nn))
      calc |e (18 + 2 * k + 2)|
          ≤ (1 / 2 : ℝ) * M k + (9 / 160000 : ℝ) / (18 + 2 * k + 2 : ℝ) := h1
        _ ≤ M k + (9 / 160000 : ℝ) / (18 + 2 * k + 2 : ℝ) := by
            gcongr
            linarith [hM_nn k]
    have hr_le : (9 / 160000 : ℝ) / ((18 + 2 * k + 1 : ℕ) + 2 : ℝ) ≤
        (9 / 160000 : ℝ) / (18 + 2 * k + 2 : ℝ) := by
      gcongr
      push_cast
      linarith
    have h_e2 : |e (18 + 2 * (k + 1))| ≤
        (1 / 2 : ℝ) * M k + (3 / 2 : ℝ) * ((9 / 160000 : ℝ) / (18 + 2 * k + 2 : ℝ)) := by
      rw [show 18 + 2 * (k + 1) = (18 + 2 * k) + 2 by omega]
      calc |e ((18 + 2 * k) + 2)|
          ≤ (1 / 2 : ℝ) * M k + 1 * ((9 / 160000 : ℝ) / (18 + 2 * k + 2 : ℝ)) := by
            simpa only [one_mul] using h1
        _ ≤ (1 / 2 : ℝ) * M k + (3 / 2 : ℝ) * ((9 / 160000 : ℝ) / (18 + 2 * k + 2 : ℝ)) := by
            gcongr; norm_num
    have h_e3 : |e (18 + 2 * (k + 1) + 1)| ≤
        (1 / 2 : ℝ) * M k + (3 / 2 : ℝ) * ((9 / 160000 : ℝ) / (18 + 2 * k + 2 : ℝ)) := by
      rw [show 18 + 2 * (k + 1) + 1 = (18 + 2 * k + 1) + 2 by omega]
      calc |e ((18 + 2 * k + 1) + 2)|
          ≤ (1 / 2 : ℝ) * max |e (18 + 2 * k + 2)| |e (18 + 2 * k + 1)| +
              (9 / 160000 : ℝ) / ((18 + 2 * k + 1 : ℕ) + 2 : ℝ) := h2
        _ ≤ (1 / 2 : ℝ) * (M k + (9 / 160000 : ℝ) / (18 + 2 * k + 2 : ℝ)) +
              (9 / 160000 : ℝ) / (18 + 2 * k + 2 : ℝ) := add_le_add (by gcongr) hr_le
        _ = (1 / 2 : ℝ) * M k + (3 / 2 : ℝ) * ((9 / 160000 : ℝ) / (18 + 2 * k + 2 : ℝ)) := by
            ring
    exact max_le h_e3 h_e2
  have hr_lim : Tendsto (fun k : ℕ ↦ (3 / 2 : ℝ) * ((9 / 160000 : ℝ) / (18 + 2 * k + 2 : ℝ)))
      atTop (𝓝 0) := by
    have hden : Tendsto (fun k : ℕ ↦ (18 + 2 * k + 2 : ℝ)) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil b, fun k hk ↦ ?_⟩
      have : b ≤ k := le_trans (Nat.le_ceil b) (Nat.cast_le.mpr hk)
      linarith
    have hinv : Tendsto (fun k : ℕ ↦ (9 / 160000 : ℝ) / (18 + 2 * k + 2 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    simpa using hinv.const_mul (3 / 2 : ℝ)
  have hM_lim : Tendsto M atTop (𝓝 0) := twoStep_contraction_tendsto_zero hM_nn hr_lim hM_step
  have he_lim : Tendsto (fun n ↦ |e n|) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hM_lim ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := hM_lim ε hε
    refine ⟨18 + 2 * K, fun n hn ↦ ?_⟩
    set q := (n - 18) / 2
    have hq : K ≤ q := by omega
    have hKq := hK q hq
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hM_nn q)] at hKq
    rw [Real.dist_eq, sub_zero, abs_abs]
    rcases Nat.even_or_odd (n - 18) with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hqj : q = j := by omega
      have hnq : n = 18 + 2 * q := by omega
      rw [hnq]
      exact (le_max_right _ _).trans_lt hKq
    · have hqj : q = j := by omega
      have hnq : n = 18 + 2 * q + 1 := by omega
      rw [hnq]
      exact (le_max_left _ _).trans_lt hKq
  have hx_sub : Tendsto (fun n ↦ x n - 1) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs] using he_lim
  simpa using hx_sub.add (tendsto_const_nhds (x := (1 : ℝ)))

end NumericalExample

section JointNonVacuityWitness

/-- The Hilbert space $\ell^2(\mathbb{N})$ is not finite-dimensional. -/
theorem l2Witness_not_finiteDimensional :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let N := Module.finrank ℝ H + 1
  let b : Fin N → H := fun i ↦ lp.single (2 : ℝ≥0∞) i.val (1 : ℝ)
  have hb : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hcoeff : (∑ j : Fin N, g j • b j) i.val = (0 : H) i.val := congrArg (fun f ↦ f i.val) hg
    have hsum : (∑ j : Fin N, g j • b j) i.val =
        ∑ j : Fin N, g j * (b j) i.val := by
      clear hcoeff
      induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has, lp.coeFn_add, Pi.add_apply,
          lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ih]
    rw [hsum] at hcoeff
    have hzero : (0 : H) i.val = 0 := rfl
    rw [hzero] at hcoeff
    have hsingle : ∀ j : Fin N, (b j) i.val = if j = i then 1 else 0 := fun j ↦ by
      dsimp only [b]
      rw [lp.coeFn_single]
      by_cases hji : j = i
      · subst hji; simp [Pi.single_eq_same]
      · have hval : i.val ≠ j.val := fun h ↦ hji (Fin.ext h.symm)
        simp [hji, Pi.single_eq_of_ne hval]
    simp only [hsingle, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hcoeff
    exact hcoeff
  have hle := hb.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle
  omega

/-- Joint infinite-dimensional non-vacuity witness on $\ell^2(\mathbb{N})$: concrete choices
of operators, convex normal cone maximal monotone maps, step sizes, and inertial parameters
jointly satisfy every hypothesis (and conclusion) of `theorem_3_1_of_cocoercive`,
`theorem_3_2_of_cocoercive`, `theorem_3_3_of_cocoercive`, and `theorem_3_4_of_cocoercive`. -/
theorem joint_nonvacuity_l2 :
    (let H := lp (fun _ : ℕ ↦ ℝ) 2
    let v : H := lp.single (2 : ℝ≥0∞) 0 (1 : ℝ)
    let B : H → Set H := VariationalAnalysis.convexNormalCone (Metric.closedBall 0 1)
    let g : H → H := fun x ↦ x - v
    let A : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
    let S : H → H := fun x ↦ (1 / 2 : ℝ) • (x + v)
    let θ : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
    let α : ℕ → ℝ := fun _ ↦ 1 / 2
    let β : ℕ → ℝ := fun _ ↦ 1 / 2
    ¬ FiniteDimensional ℝ H ∧
      IsCocoercive 1 g ∧
      MonotoneOperator.IsMaximalMonotone B ∧
      (0 < (1 : ℝ) ∧ (1 : ℝ) ≤ 2 * 1 ∧ (0 : ℝ) ≤ 1 / 2 ∧
        (1 / 2 : ℝ) * ‖A‖ ^ 2 ≤ 2 - 1 / (2 * 1)) ∧
      LipschitzWith 1 S ∧
      Summable (fun n ↦ θ (n + 1)) ∧
      (∀ n ≥ 1, θ n ∈ Set.Icc (0 : ℝ) (1 / 2)) ∧
      ((1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1) ∧
      ((1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2)) ∧
      (∀ n ≥ 1, α n ∈ Set.Icc (1 / 4 : ℝ) (1 - 1 / 4)) ∧
      (∀ n ≥ 1, β n ∈ Set.Icc (1 / 4 : ℝ) (1 - 1 / 4)) ∧
      v ∈ Function.fixedPoints S ∩ smipSolSet g B g B A ∧
      SatisfiesConditionB Set.univ (Function.fixedPoints S ∩ smipSolSet g B g B A)
        S (splitResolventOp g B g B A 1 (1 / 2)) ∧
      IsSemicompactOn Set.univ S ∧
      Tendsto (inertialModSSeq S (splitResolventOp g B g B A 1 (1 / 2)) θ α β 0 ((2 : ℝ) • v))
        atTop (𝓝 v)) := by
  intro H v B g A S θ α β
  have hv_norm : ‖v‖ = 1 := by
    dsimp only [v]
    rw [lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num : (0 : ℝ≥0∞) < 2) 0 (1 : ℝ), norm_one]
  have hg_coc : IsCocoercive 1 g := by
    intro x y
    have hdiff : g x - g y = x - y := by dsimp only [g]; abel
    rw [one_mul, hdiff, real_inner_self_eq_norm_sq]
  have hB_max : MonotoneOperator.IsMaximalMonotone B :=
    MonotoneOperator.isMaximalMonotone_convexNormalCone ⟨0, by simp⟩
      Metric.isClosed_closedBall (convex_closedBall 0 1)
  have hAnorm : (1 / 2 : ℝ) * ‖A‖ ^ 2 ≤ 2 - 1 / (2 * 1) := by
    have h1 : ‖A‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have h2 : ‖A‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg A]
    linarith
  have hS_lip : LipschitzWith 1 S := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hdiff : S x - S y = (1 / 2 : ℝ) • (x - y) := by
      dsimp only [S]
      rw [← smul_sub]
      congr 1
      abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_nonneg (x - y)]
  have hS_contr : ∀ x : H, ‖x - v‖ ≤ 2 * ‖x - S x‖ := fun x ↦ by
    have h1 : x - S x = (1 / 2 : ℝ) • (x - v) := by
      dsimp only [S]
      rw [smul_add, smul_sub]
      module
    rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hv_S : v ∈ Function.fixedPoints S := by
    rw [Function.mem_fixedPoints_iff]
    dsimp only [S]
    module
  have hv_smip : v ∈ smipSolSet g B g B A := by
    rw [mem_smipSolSet_iff]
    have hv_ball : v ∈ Metric.closedBall (0 : H) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hv_norm]
    have h0B : (0 : H) ∈ B v := by
      dsimp only [B]
      rw [VariationalAnalysis.convexNormalCone_def]
      exact ⟨hv_ball, fun y _ ↦ by simp⟩
    exact ⟨⟨0, h0B, by simp [g]⟩, ⟨0, h0B, by simp [g, A]⟩⟩
  have hv_mem : v ∈ Function.fixedPoints S ∩ smipSolSet g B g B A := ⟨hv_S, hv_smip⟩
  have hθ_sum : Summable (fun n ↦ θ (n + 1)) :=
    (summable_geometric_two.comp_injective Nat.succ_injective)
  have hθ_bnd : ∀ n ≥ 1, θ n ∈ Set.Icc (0 : ℝ) (1 / 2) := fun n hn ↦ by
    refine ⟨pow_nonneg (by norm_num) n, ?_⟩
    have h1 : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    simpa only [pow_one] using h1
  have hCondB : SatisfiesConditionB Set.univ (Function.fixedPoints S ∩ smipSolSet g B g B A)
      S (splitResolventOp g B g B A 1 (1 / 2)) := by
    refine ⟨fun r ↦ r / 2, fun r hr ↦ by linarith, fun r₁ _ r₂ _ hle ↦ by linarith,
      by norm_num, fun r hr ↦ by linarith, fun x _ ↦ ?_⟩
    have hinf_le : Metric.infDist x (Function.fixedPoints S ∩ smipSolSet g B g B A) ≤ ‖x - v‖ := by
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hv_mem
    have h1 : Metric.infDist x (Function.fixedPoints S ∩ smipSolSet g B g B A) / 2 ≤ ‖x - S x‖ := by
      linarith [hS_contr x]
    exact h1.trans (le_max_left _ _)
  have hS_semi : IsSemicompactOn Set.univ S := by
    intro u _ _ hres
    refine ⟨v, Set.mem_univ _, id, strictMono_id, ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hS_contr (u n)) ?_
    simpa [dist_eq_norm] using hres.const_mul 2
  have h34 := theorem_3_4_of_cocoercive (μ := 1) (ν := 1) (lam := 1) (γ := 1 / 2)
    zero_lt_one zero_lt_one hg_coc hg_coc hB_max hB_max A zero_lt_one (by norm_num) (by norm_num)
    (by norm_num) hAnorm hS_lip (θ := θ) (α := α) (β := β) (θBar := 1 / 2) (δ := 1 / 4)
    0 ((2 : ℝ) • v) hθ_sum hθ_bnd ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (fun _ _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ _ ↦ ⟨by norm_num, by norm_num⟩)
    ⟨v, hv_mem⟩ hS_semi
  obtain ⟨q, hq_fix, hq_lim⟩ := h34
  have hqv : q = v := by
    have h0 : ‖q - v‖ ≤ 2 * ‖q - S q‖ := hS_contr q
    have hSq : S q = q := hq_fix.1
    rw [hSq, sub_self, norm_zero, mul_zero] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  refine ⟨l2Witness_not_finiteDimensional, hg_coc, hB_max,
    ⟨zero_lt_one, by norm_num, by norm_num, hAnorm⟩, hS_lip, hθ_sum, hθ_bnd,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩, fun _ _ ↦ ⟨by norm_num, by norm_num⟩,
    hv_mem, hCondB, hS_semi, hqv ▸ hq_lim⟩

end JointNonVacuityWitness

end Papers.arxiv_2110_03910
