module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Płociniczak, "On a discrete
   composition of the fractional integral and Caputo derivative", arXiv:2107.10489,
   https://arxiv.org/abs/2107.10489, DOI: https://doi.org/10.1016/j.cnsns.2021.106234. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Fractional Integral, L1 Caputo Discretizations, and Convolution Kernel Definitions

Foundational continuous and discrete fractional operators, weights, summation-interchange
identities, and Euler–Maclaurin scaled kernel definitions for Łukasz Płociniczak's
*On a discrete composition of the fractional integral and Caputo derivative*
(`arXiv:2107.10489`; *Commun. Nonlinear Sci. Numer. Simul.* **108** (2022), 106234).

## Main declarations

* `DiscreteFractional.continuous_composition`: the continuous composition identity
  $I^\alpha D^\alpha y(t) = I^\alpha I^{1-\alpha} y'(t) = I^1 y'(t) = y(t) - y(0)$ for
  $\alpha \in (0, 1)$ and $y \in C^1([0, t])$.
* `Papers.arxiv_2107_10489.DiscreteFractional.gridPoint`,
  `Papers.arxiv_2107_10489.DiscreteFractional.fracWeight`: uniform temporal grid points
  $t_i = i h$ and L1 quadrature weights $b_j(\beta) = j^\beta - (j - 1)^\beta$.
* `Papers.arxiv_2107_10489.DiscreteFractional.discreteFracIntegral`,
  `Papers.arxiv_2107_10489.DiscreteFractional.discreteCaputoDeriv`:
  rectangle-rule discrete fractional integral $J^\alpha$ and L1 Caputo derivative $\delta^\alpha$.
* `Papers.arxiv_2107_10489.DiscreteFractional.kernelConvSum`,
  `Papers.arxiv_2107_10489.DiscreteFractional.discreteFracIntegral_discreteCaputoDeriv_eq`,
  `Papers.arxiv_2107_10489.DiscreteFractional.discreteFracIntegral_discreteCaputoDeriv_sub_eq`:
  convolution kernel sum $S_m = \sum_{k=1}^m b_{m-k+1}(\alpha) b_k(1-\alpha)$ and exact
  summation-interchange identity expressing $J^\alpha \delta^\alpha u_n - (u_n - u_0)$ in terms of
  $S_{n-j}$ and $u_{j+1} - u_j$.
* `Papers.arxiv_2107_10489.DiscreteFractional.emKernel`,
  `Papers.arxiv_2107_10489.DiscreteFractional.scaledEMKernel`,
  `Papers.arxiv_2107_10489.DiscreteFractional.kernelConvSum_eq_mul_sum_emKernel`,
  `Papers.arxiv_2107_10489.DiscreteFractional.mul_integral_emKernel_eq`,
  `Papers.arxiv_2107_10489.DiscreteFractional.integral_scaledEMKernel_symm`: rescaled
  Euler–Maclaurin kernel $f(x)$ and its normalized variable-$y$ form,
  $\alpha \leftrightarrow 1 - \alpha$ reflection symmetry, and change-of-variables identity.
* `Papers.arxiv_2107_10489.DiscreteFractional.fIntError`,
  `Papers.arxiv_2107_10489.DiscreteFractional.discreteCompositionResidue`: numerical error and
  composition residue quantities.

## Source correspondence

* `main.tex` (`arXiv:2107.10489`):
  * Eq. (3): `Papers.arxiv_2107_10489.DiscreteFractional.continuous_composition`.
  * Eq. (6): `Papers.arxiv_2107_10489.DiscreteFractional.discreteFracIntegral`,
    `Papers.arxiv_2107_10489.DiscreteFractional.discreteCaputoDeriv`.
  * Eq. (7): `Papers.arxiv_2107_10489.DiscreteFractional.fracWeight`.
  * Eq. (13): `Papers.arxiv_2107_10489.DiscreteFractional.kernelConvSum`,
    `Papers.arxiv_2107_10489.DiscreteFractional.discreteFracIntegral_discreteCaputoDeriv_eq`,
    `Papers.arxiv_2107_10489.DiscreteFractional.discreteFracIntegral_discreteCaputoDeriv_sub_eq`.
  * Eq. (15): `Papers.arxiv_2107_10489.DiscreteFractional.emKernel`,
    `Papers.arxiv_2107_10489.DiscreteFractional.scaledEMKernel`,
    `Papers.arxiv_2107_10489.DiscreteFractional.kernelConvSum_eq_mul_sum_emKernel`,
    `Papers.arxiv_2107_10489.DiscreteFractional.mul_integral_emKernel_eq`,
    `Papers.arxiv_2107_10489.DiscreteFractional.integral_scaledEMKernel_symm`.
  * Eq. (32): `Papers.arxiv_2107_10489.DiscreteFractional.fIntError`.
  * Eq. (33): `Papers.arxiv_2107_10489.DiscreteFractional.discreteCompositionResidue`.
-/

@[expose] public section

open Filter MeasureTheory Set intervalIntegral

namespace Papers.arxiv_2107_10489.DiscreteFractional

/-! ### 1. Continuous Composition Identity -/

/-- **Continuous composition identity**: for $\alpha \in (0, 1)$, $t \ge 0$, and
$y \in C^1([0, t])$, the left-sided Riemann–Liouville fractional integral and Caputo derivative
anchored at $0$ satisfy
$I^\alpha D^\alpha y(t) = I^\alpha I^{1-\alpha} y'(t) = I^1 y'(t) = y(t) - y(0)$. -/
theorem continuous_composition {α t : ℝ} {y : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 ≤ t) (hy : ContDiffOn ℝ 1 y (Icc 0 t)) :
    riemannLiouvilleIntegral α 0 (caputoDeriv α 0 y) t =
        riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral (1 - α) 0 (deriv y)) t ∧
      riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral (1 - α) 0 (deriv y)) t =
        riemannLiouvilleIntegral 1 0 (deriv y) t ∧
      riemannLiouvilleIntegral 1 0 (deriv y) t = y t - y 0 := by
  have hcap : riemannLiouvilleIntegral α 0 (caputoDeriv α 0 y) t =
      riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral (1 - α) 0 (deriv y)) t := rfl
  refine ⟨hcap, ?_, ?_⟩
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · let g : ℝ → ℝ := derivWithin y (Icc 0 t)
      have hg_cont : ContinuousOn g (Icc 0 t) :=
        hy.continuousOn_derivWithin (uniqueDiffOn_Icc ht_pos) le_rfl
      have hg_eq : ∀ s ∈ Ioo 0 t, g s = deriv y s :=
        fun s hs ↦ derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
      have hcongr1 : riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral (1 - α) 0 (deriv y)) t =
          riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral (1 - α) 0 g) t :=
        riemannLiouvilleIntegral_congr fun u hu ↦
          riemannLiouvilleIntegral_congr fun s hs ↦ (hg_eq s ⟨hs.1, hs.2.trans hu.2⟩).symm
      have hcongr2 : riemannLiouvilleIntegral 1 0 (deriv y) t =
          riemannLiouvilleIntegral 1 0 g t :=
        riemannLiouvilleIntegral_congr fun s hs ↦ (hg_eq s hs).symm
      rw [hcongr1, hcongr2,
        riemannLiouvilleIntegral_riemannLiouvilleIntegral hα0 (by linarith) hg_cont
          ⟨ht_pos.le, le_rfl⟩,
        add_sub_cancel]
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht_pos.le]
      exact intervalIntegral.integral_deriv_of_contDiffOn_Icc hy ht_pos.le

/-! ### 2. Temporal Grid, Weights, and Discrete Operators -/

/-- Uniform temporal mesh point $t_i = i h$ for step size $h \in \mathbb{R}$ and index
$i \in \mathbb{N}$. -/
def gridPoint (h : ℝ) (i : ℕ) : ℝ := (i : ℝ) * h

/-- Definitional unfolding of `DiscreteFractional.gridPoint`. -/
lemma gridPoint_def (h : ℝ) (i : ℕ) : gridPoint h i = (i : ℝ) * h := rfl

/-- The initial grid point at index $0$ is $0$. -/
@[simp, grind =]
lemma gridPoint_zero (h : ℝ) : gridPoint h 0 = 0 := by simp [gridPoint]

/-- Successor identity for `DiscreteFractional.gridPoint`. -/
@[simp]
lemma gridPoint_succ (h : ℝ) (i : ℕ) : gridPoint h (i + 1) = (i : ℝ) * h + h := by
  simp [gridPoint, add_mul]

/-- Quadrature weight $b_j(\beta) := j^\beta - (j - 1)^\beta$ for $j \in \mathbb{N}$ and
$\beta \in \mathbb{R}$ (with natural subtraction guarding $j = 0$). -/
noncomputable def fracWeight (β : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) ^ β - ((j - 1 : ℕ) : ℝ) ^ β

/-- Definitional unfolding of `DiscreteFractional.fracWeight`. -/
lemma fracWeight_def (β : ℝ) (j : ℕ) :
    fracWeight β j = (j : ℝ) ^ β - ((j - 1 : ℕ) : ℝ) ^ β := rfl

/-- At $j = 0$, `fracWeight β 0 = 0`. -/
@[simp, grind =]
lemma fracWeight_zero (β : ℝ) : fracWeight β 0 = 0 := by simp [fracWeight]

/-- At $j = 1$ with $\beta > 0$, $b_1(\beta) = 1$. -/
@[simp, grind =]
lemma fracWeight_one {β : ℝ} (hβ : 0 < β) : fracWeight β 1 = 1 := by
  simp [fracWeight, Real.zero_rpow hβ.ne']

/-- For $j \ge 1$, $b_j(\beta) = j^\beta - (j - 1)^\beta$ in real arithmetic. -/
lemma fracWeight_eq_sub_one_of_one_le (β : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    fracWeight β j = (j : ℝ) ^ β - ((j : ℝ) - 1) ^ β := by
  rw [fracWeight_def, Nat.cast_sub hj, Nat.cast_one]

/-- For $\beta > 0$ and $j \ge 1$, the weight $b_j(\beta)$ is strictly positive. -/
theorem fracWeight_pos {β : ℝ} (hβ : 0 < β) {j : ℕ} (hj : 1 ≤ j) : 0 < fracWeight β j := by
  rw [fracWeight_def, sub_pos]
  exact Real.rpow_lt_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_lt hj one_pos) hβ

/-- For $\beta \ge 0$ and any $j \in \mathbb{N}$, $b_j(\beta) \ge 0$. -/
theorem fracWeight_nonneg {β : ℝ} (hβ : 0 ≤ β) (j : ℕ) : 0 ≤ fracWeight β j := by
  rw [fracWeight_def, sub_nonneg]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le j 1) hβ

/-- Telescoping sum of weights: for $\beta > 0$ and $m \in \mathbb{N}$,
$\sum_{j=1}^m b_j(\beta) = m^\beta$. -/
theorem sum_fracWeight_eq {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, fracWeight β j = (m : ℝ) ^ β := by
  induction m with
  | zero => simp [Real.zero_rpow hβ.ne']
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, fracWeight_def]
    simp only [Nat.add_sub_cancel]
    ring

/-- Rectangle-rule discretization of the fractional integral of order $\alpha$:
$J^\alpha u_n = \frac{h^\alpha}{\Gamma(1+\alpha)} \sum_{i=0}^{n-1} b_{n-i}(\alpha) u_{i+1}$. -/
noncomputable def discreteFracIntegral (α h : ℝ) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  (h ^ α / Real.Gamma (1 + α)) * ∑ i ∈ Finset.range n, fracWeight α (n - i) * u (i + 1)

/-- Definitional unfolding of `DiscreteFractional.discreteFracIntegral`. -/
lemma discreteFracIntegral_def (α h : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    discreteFracIntegral α h u n =
      (h ^ α / Real.Gamma (1 + α)) * ∑ i ∈ Finset.range n, fracWeight α (n - i) * u (i + 1) :=
  rfl

/-- L1 discretization of the Caputo fractional derivative of order $\alpha$:
$\delta^\alpha u_n = \frac{h^{-\alpha}}{\Gamma(2-\alpha)}
\sum_{i=0}^{n-1} b_{n-i}(1-\alpha)(u_{i+1} - u_i)$. -/
noncomputable def discreteCaputoDeriv (α h : ℝ) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  (h ^ (-α) / Real.Gamma (2 - α)) *
    ∑ i ∈ Finset.range n, fracWeight (1 - α) (n - i) * (u (i + 1) - u i)

/-- Definitional unfolding of `DiscreteFractional.discreteCaputoDeriv`. -/
lemma discreteCaputoDeriv_def (α h : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    discreteCaputoDeriv α h u n =
      (h ^ (-α) / Real.Gamma (2 - α)) *
        ∑ i ∈ Finset.range n, fracWeight (1 - α) (n - i) * (u (i + 1) - u i) :=
  rfl

/-- At step $n = 0$, `discreteFracIntegral` vanishes. -/
@[simp, grind =]
lemma discreteFracIntegral_zero_n (α h : ℝ) (u : ℕ → ℝ) :
    discreteFracIntegral α h u 0 = 0 := by simp [discreteFracIntegral]

/-- At step $n = 0$, `discreteCaputoDeriv` vanishes. -/
@[simp, grind =]
lemma discreteCaputoDeriv_zero_n (α h : ℝ) (u : ℕ → ℝ) :
    discreteCaputoDeriv α h u 0 = 0 := by simp [discreteCaputoDeriv]

/-- `discreteFracIntegral` vanishes on the zero sequence. -/
@[simp, grind =]
lemma discreteFracIntegral_zero_fun (α h : ℝ) (n : ℕ) :
    discreteFracIntegral α h 0 n = 0 := by simp [discreteFracIntegral]

/-- `discreteCaputoDeriv` vanishes on the zero sequence. -/
@[simp, grind =]
lemma discreteCaputoDeriv_zero_fun (α h : ℝ) (n : ℕ) :
    discreteCaputoDeriv α h 0 n = 0 := by simp [discreteCaputoDeriv]

/-- `discreteCaputoDeriv` vanishes on constant sequences. -/
@[simp]
lemma discreteCaputoDeriv_const (α h c : ℝ) (n : ℕ) :
    discreteCaputoDeriv α h (fun _ ↦ c) n = 0 := by simp [discreteCaputoDeriv]

/-- Additivity of `discreteFracIntegral`. -/
@[simp, grind =]
lemma discreteFracIntegral_add (α h : ℝ) (u v : ℕ → ℝ) (n : ℕ) :
    discreteFracIntegral α h (u + v) n =
      discreteFracIntegral α h u n + discreteFracIntegral α h v n := by
  simp only [discreteFracIntegral_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `discreteFracIntegral`. -/
@[simp, grind =]
lemma discreteFracIntegral_smul (α h c : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    discreteFracIntegral α h (c • u) n = c * discreteFracIntegral α h u n := by
  simp only [discreteFracIntegral_def, Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ i ∈ Finset.range n, fracWeight α (n - i) * (c * u (i + 1))) =
      c * ∑ i ∈ Finset.range n, fracWeight α (n - i) * u (i + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  ring

/-- Additivity of `discreteCaputoDeriv`. -/
@[simp, grind =]
lemma discreteCaputoDeriv_add (α h : ℝ) (u v : ℕ → ℝ) (n : ℕ) :
    discreteCaputoDeriv α h (u + v) n =
      discreteCaputoDeriv α h u n + discreteCaputoDeriv α h v n := by
  simp only [discreteCaputoDeriv_def, Pi.add_apply]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Scalar homogeneity of `discreteCaputoDeriv`. -/
@[simp, grind =]
lemma discreteCaputoDeriv_smul (α h c : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    discreteCaputoDeriv α h (c • u) n = c * discreteCaputoDeriv α h u n := by
  simp only [discreteCaputoDeriv_def, Pi.smul_apply, smul_eq_mul]
  calc
    h ^ (-α) / Real.Gamma (2 - α) *
        ∑ i ∈ Finset.range n, fracWeight (1 - α) (n - i) * (c * u (i + 1) - c * u i) =
      h ^ (-α) / Real.Gamma (2 - α) *
        ∑ i ∈ Finset.range n, c * (fracWeight (1 - α) (n - i) * (u (i + 1) - u i)) := by
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = c * (h ^ (-α) / Real.Gamma (2 - α) *
        ∑ i ∈ Finset.range n, fracWeight (1 - α) (n - i) * (u (i + 1) - u i)) := by
          rw [← Finset.mul_sum]; ring

/-- Congruence on `{1, ..., n}` for `discreteFracIntegral`. -/
lemma discreteFracIntegral_congr (α h : ℝ) {u v : ℕ → ℝ} {n : ℕ}
    (huv : ∀ i < n, u (i + 1) = v (i + 1)) :
    discreteFracIntegral α h u n = discreteFracIntegral α h v n := by
  simp only [discreteFracIntegral_def]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ by rw [huv i (Finset.mem_range.mp hi)]

/-- Congruence on `{0, ..., n}` for `discreteCaputoDeriv`. -/
lemma discreteCaputoDeriv_congr (α h : ℝ) {u v : ℕ → ℝ} {n : ℕ}
    (huv : ∀ i ≤ n, u i = v i) :
    discreteCaputoDeriv α h u n = discreteCaputoDeriv α h v n := by
  simp only [discreteCaputoDeriv_def]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ by
    have hin : i < n := Finset.mem_range.mp hi
    rw [huv (i + 1) hin, huv i hin.le]

/-! ### 3. Convolution Kernel Sum $S_m$ and Summation Interchange -/

/-- Discrete convolution kernel sum
$S_m := \sum_{k=1}^m b_{m-k+1}(\alpha) b_k(1-\alpha)$. -/
noncomputable def kernelConvSum (α : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m, fracWeight α (m - k + 1) * fracWeight (1 - α) k

/-- Definitional unfolding of `DiscreteFractional.kernelConvSum`. -/
lemma kernelConvSum_def (α : ℝ) (m : ℕ) :
    kernelConvSum α m =
      ∑ k ∈ Finset.Icc 1 m, fracWeight α (m - k + 1) * fracWeight (1 - α) k := rfl

/-- At $m = 0$, `kernelConvSum α 0 = 0`. -/
@[simp, grind =]
lemma kernelConvSum_zero (α : ℝ) : kernelConvSum α 0 = 0 := by simp [kernelConvSum]

/-- At $m = 1$ with $\alpha \in (0, 1)$, $S_1 = 1$. -/
@[simp, grind =]
lemma kernelConvSum_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    kernelConvSum α 1 = 1 := by
  simp [kernelConvSum, fracWeight_one hα0, fracWeight_one (sub_pos.mpr hα1)]

/-- For $\alpha \in (0, 1)$ and $m \ge 1$, the convolution kernel sum $S_m$ is strictly positive. -/
theorem kernelConvSum_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {m : ℕ} (hm : 1 ≤ m) :
    0 < kernelConvSum α m := by
  rw [kernelConvSum_def]
  refine Finset.sum_pos (fun k hk ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
  rw [Finset.mem_Icc] at hk
  exact mul_pos (fracWeight_pos hα0 (by omega)) (fracWeight_pos (sub_pos.mpr hα1) hk.1)

/-- Symmetry of the kernel convolution sum under $\alpha \mapsto 1 - \alpha$:
$S_m(1 - \alpha) = S_m(\alpha)$. -/
theorem kernelConvSum_symm (α : ℝ) (m : ℕ) :
    kernelConvSum (1 - α) m = kernelConvSum α m := by
  simp only [kernelConvSum_def, sub_sub_cancel]
  refine Finset.sum_bij (fun k _ ↦ m - k + 1)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
    (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
    (fun j hj ↦ ⟨m - j + 1, by rw [Finset.mem_Icc] at hj ⊢; omega, by
      rw [Finset.mem_Icc] at hj; omega⟩)
    (fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      rw [show m - (m - k + 1) + 1 = k by omega, mul_comm])

/-- **Summation-interchange composition formula**: for any $\alpha \in \mathbb{R}$, $h > 0$, any
sequence $u : \mathbb{N} \to \mathbb{R}$, and $n \in \mathbb{N}$,
$J^\alpha \delta^\alpha u_n = \frac{1}{\Gamma(1+\alpha)\Gamma(2-\alpha)}
\sum_{j=0}^{n-1} S_{n-j} (u_{j+1} - u_j)$. -/
theorem discreteFracIntegral_discreteCaputoDeriv_eq {α h : ℝ} (hh : 0 < h) (u : ℕ → ℝ) (n : ℕ) :
    discreteFracIntegral α h (discreteCaputoDeriv α h u) n =
      (1 / (Real.Gamma (1 + α) * Real.Gamma (2 - α))) *
        ∑ j ∈ Finset.range n, kernelConvSum α (n - j) * (u (j + 1) - u j) := by
  simp only [discreteFracIntegral_def, discreteCaputoDeriv_def]
  have hpow : h ^ α * h ^ (-α) = 1 := by
    rw [← Real.rpow_add hh, add_neg_cancel, Real.rpow_zero]
  have hconst : (h ^ α / Real.Gamma (1 + α)) * (h ^ (-α) / Real.Gamma (2 - α)) =
      1 / (Real.Gamma (1 + α) * Real.Gamma (2 - α)) := by
    calc
      (h ^ α / Real.Gamma (1 + α)) * (h ^ (-α) / Real.Gamma (2 - α)) =
        (h ^ α * h ^ (-α)) / (Real.Gamma (1 + α) * Real.Gamma (2 - α)) := by ring
      _ = 1 / (Real.Gamma (1 + α) * Real.Gamma (2 - α)) := by rw [hpow]
  have hpull : (∑ i ∈ Finset.range n, fracWeight α (n - i) *
        ((h ^ (-α) / Real.Gamma (2 - α)) *
          ∑ j ∈ Finset.range (i + 1), fracWeight (1 - α) (i + 1 - j) * (u (j + 1) - u j))) =
      (h ^ (-α) / Real.Gamma (2 - α)) *
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (i + 1),
          fracWeight α (n - i) * fracWeight (1 - α) (i + 1 - j) * (u (j + 1) - u j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, mul_comm (fracWeight α (n - i)), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpull, ← mul_assoc, hconst]
  congr 1
  have hite : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (i + 1),
        fracWeight α (n - i) * fracWeight (1 - α) (i + 1 - j) * (u (j + 1) - u j)) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        if j ≤ i then fracWeight α (n - i) * fracWeight (1 - α) (i + 1 - j) * (u (j + 1) - u j)
        else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i < n := Finset.mem_range.mp hi
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega) fun _ _ ↦ rfl
  rw [hite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j < n := Finset.mem_range.mp hj
  rw [← Finset.sum_filter, kernelConvSum_def, Finset.sum_mul]
  refine Finset.sum_bij (fun i _ ↦ i - j + 1)
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      omega)
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
      omega)
    (fun k hk ↦ ⟨j + k - 1, by
      rw [Finset.mem_Icc] at hk
      simp only [Finset.mem_filter, Finset.mem_range]
      omega, by
      rw [Finset.mem_Icc] at hk
      omega⟩)
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      rw [show n - j - (i - j + 1) + 1 = n - i by omega,
        show i + 1 - j = i - j + 1 by omega])

/-- Exact telescoping remainder decomposition:
$J^\alpha \delta^\alpha u_n - (u_n - u_0) =
\sum_{j=0}^{n-1} \left(\frac{S_{n-j}}{\Gamma(1+\alpha)\Gamma(2-\alpha)} - 1\right)
(u_{j+1} - u_j)$. -/
theorem discreteFracIntegral_discreteCaputoDeriv_sub_eq {α h : ℝ} (hh : 0 < h)
    (u : ℕ → ℝ) (n : ℕ) :
    discreteFracIntegral α h (discreteCaputoDeriv α h u) n - (u n - u 0) =
      ∑ j ∈ Finset.range n,
        (kernelConvSum α (n - j) / (Real.Gamma (1 + α) * Real.Gamma (2 - α)) - 1) *
          (u (j + 1) - u j) := by
  rw [discreteFracIntegral_discreteCaputoDeriv_eq hh u n, Finset.mul_sum,
    ← Finset.sum_range_sub u n, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-! ### 4. Euler–Maclaurin Rescaled Kernels and Numerical Error Observables -/

/-- Rescaled kernel function
$f(x) := \left((1 - \frac{x}{m} + \frac{1}{m})^\alpha - (1 - \frac{x}{m})^\alpha\right)
\left((\frac{x}{m})^{1-\alpha} - (\frac{x}{m} - \frac{1}{m})^{1-\alpha}\right)$
for the Euler–Maclaurin representation $S_m = m \sum_{k=1}^m f(k)$. -/
noncomputable def emKernel (α : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  ((1 - x / (m : ℝ) + 1 / (m : ℝ)) ^ α - (1 - x / (m : ℝ)) ^ α) *
    ((x / (m : ℝ)) ^ (1 - α) - (x / (m : ℝ) - 1 / (m : ℝ)) ^ (1 - α))

/-- Definitional unfolding of `DiscreteFractional.emKernel`. -/
lemma emKernel_def (α : ℝ) (m : ℕ) (x : ℝ) :
    emKernel α m x =
      ((1 - x / (m : ℝ) + 1 / (m : ℝ)) ^ α - (1 - x / (m : ℝ)) ^ α) *
        ((x / (m : ℝ)) ^ (1 - α) - (x / (m : ℝ) - 1 / (m : ℝ)) ^ (1 - α)) := rfl

/-- Normalized variable-$y$ kernel
$\bigl((1 - y + \frac{1}{m})^\alpha - (1 - y)^\alpha\bigr)
\bigl(y^{1-\alpha} - (y - \frac{1}{m})^{1-\alpha}\bigr)$ on $[1/m, 1]$. -/
noncomputable def scaledEMKernel (α : ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  ((1 - y + 1 / (m : ℝ)) ^ α - (1 - y) ^ α) *
    (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α))

/-- Definitional unfolding of `DiscreteFractional.scaledEMKernel`. -/
lemma scaledEMKernel_def (α : ℝ) (m : ℕ) (y : ℝ) :
    scaledEMKernel α m y =
      ((1 - y + 1 / (m : ℝ)) ^ α - (1 - y) ^ α) *
        (y ^ (1 - α) - (y - 1 / (m : ℝ)) ^ (1 - α)) := rfl

/-- Relation between `emKernel` and `scaledEMKernel`:
`emKernel α m x = scaledEMKernel α m (x / m)`. -/
@[simp, grind =]
lemma emKernel_eq_scaledEMKernel (α : ℝ) (m : ℕ) (x : ℝ) :
    emKernel α m x = scaledEMKernel α m (x / (m : ℝ)) := rfl

/-- Reflection invariance of `scaledEMKernel` under $\alpha \mapsto 1 - \alpha$ and
$y \mapsto 1 - y + 1/m$. -/
theorem scaledEMKernel_symm (α : ℝ) (m : ℕ) (y : ℝ) :
    scaledEMKernel (1 - α) m (1 - y + 1 / (m : ℝ)) = scaledEMKernel α m y := by
  simp only [scaledEMKernel_def, sub_sub_cancel]
  have h1 : 1 - (1 - y + 1 / (m : ℝ)) + 1 / (m : ℝ) = y := by ring
  have h2 : 1 - (1 - y + 1 / (m : ℝ)) = y - 1 / (m : ℝ) := by ring
  have h3 : 1 - y + 1 / (m : ℝ) - 1 / (m : ℝ) = 1 - y := by ring
  rw [h1, h2, h3, mul_comm]

/-- Representation $S_m = m \sum_{k=1}^m f(k)$ for $m \ge 1$. -/
theorem kernelConvSum_eq_mul_sum_emKernel (α : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    kernelConvSum α m = (m : ℝ) * ∑ k ∈ Finset.Icc 1 m, emKernel α m k := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  rw [kernelConvSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [fracWeight_eq_sub_one_of_one_le α (by omega), fracWeight_eq_sub_one_of_one_le (1 - α) hk.1,
    emKernel_def]
  have ha1 : ((m - k + 1 : ℕ) : ℝ) = (m : ℝ) * (1 - (k : ℝ) / m + 1 / m) := by
    rw [Nat.cast_add, Nat.cast_sub hk.2, Nat.cast_one]
    field_simp [hm_ne]
  have ha2 : ((m - k + 1 : ℕ) : ℝ) - 1 = (m : ℝ) * (1 - (k : ℝ) / m) := by
    rw [Nat.cast_add, Nat.cast_sub hk.2, Nat.cast_one]
    field_simp [hm_ne]
    ring
  have hb1 : (k : ℝ) = (m : ℝ) * ((k : ℝ) / m) := by field_simp [hm_ne]
  have hb2 : (k : ℝ) - 1 = (m : ℝ) * ((k : ℝ) / m - 1 / m) := by
    field_simp [hm_ne]
  have h1a_nn : 0 ≤ 1 - (k : ℝ) / m + 1 / m := by
    have heq : 1 - (k : ℝ) / m + 1 / m = ((m : ℝ) - k + 1) / m := by
      field_simp [hm_ne]
    rw [heq]
    have hkm : (k : ℝ) ≤ m := by exact_mod_cast hk.2
    exact div_nonneg (by linarith) hm_pos.le
  have h1b_nn : 0 ≤ 1 - (k : ℝ) / m :=
    sub_nonneg.mpr ((div_le_one hm_pos).mpr (by exact_mod_cast hk.2))
  have h2a_nn : 0 ≤ (k : ℝ) / m := div_nonneg (Nat.cast_nonneg k) hm_pos.le
  have h2b_nn : 0 ≤ (k : ℝ) / m - 1 / m := by
    have heq : (k : ℝ) / m - 1 / m = ((k : ℝ) - 1) / m := by
      field_simp [hm_ne]
    rw [heq]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    exact div_nonneg (by linarith) hm_pos.le
  have hfact1 : ((m - k + 1 : ℕ) : ℝ) ^ α - (((m - k + 1 : ℕ) : ℝ) - 1) ^ α =
      (m : ℝ) ^ α * ((1 - (k : ℝ) / m + 1 / m) ^ α - (1 - (k : ℝ) / m) ^ α) := by
    conv_lhs =>
      lhs; rw [ha1, Real.mul_rpow hm_pos.le h1a_nn]
    conv_lhs =>
      rhs; rw [ha2, Real.mul_rpow hm_pos.le h1b_nn]
    ring
  have hfact2 : (k : ℝ) ^ (1 - α) - ((k : ℝ) - 1) ^ (1 - α) =
      (m : ℝ) ^ (1 - α) * (((k : ℝ) / m) ^ (1 - α) - ((k : ℝ) / m - 1 / m) ^ (1 - α)) := by
    conv_lhs =>
      lhs; rw [hb1, Real.mul_rpow hm_pos.le h2a_nn]
    conv_lhs =>
      rhs; rw [hb2, Real.mul_rpow hm_pos.le h2b_nn]
    ring
  have hmpow : (m : ℝ) ^ α * (m : ℝ) ^ (1 - α) = (m : ℝ) := by
    rw [← Real.rpow_add hm_pos, add_sub_cancel, Real.rpow_one]
  rw [hfact1, hfact2]
  calc
    (m : ℝ) ^ α * ((1 - (k : ℝ) / m + 1 / m) ^ α - (1 - (k : ℝ) / m) ^ α) *
        ((m : ℝ) ^ (1 - α) * (((k : ℝ) / m) ^ (1 - α) - ((k : ℝ) / m - 1 / m) ^ (1 - α))) =
      ((m : ℝ) ^ α * (m : ℝ) ^ (1 - α)) *
        (((1 - (k : ℝ) / m + 1 / m) ^ α - (1 - (k : ℝ) / m) ^ α) *
          (((k : ℝ) / m) ^ (1 - α) - ((k : ℝ) / m - 1 / m) ^ (1 - α))) := by ring
    _ = (m : ℝ) * (((1 - (k : ℝ) / m + 1 / m) ^ α - (1 - (k : ℝ) / m) ^ α) *
          (((k : ℝ) / m) ^ (1 - α) - ((k : ℝ) / m - 1 / m) ^ (1 - α))) := by rw [hmpow]

/-- Change of variables $y = x / m$ in the Euler–Maclaurin integral ($m \ge 1$):
$m \int_1^m f(x)\,dx = m^2 \int_{1/m}^1 \mathrm{scaledEMKernel}_\alpha(m, y)\,dy$. -/
theorem mul_integral_emKernel_eq (α : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * (∫ x in (1 : ℝ)..(m : ℝ), emKernel α m x) =
      (m : ℝ) ^ 2 * ∫ y in (1 / (m : ℝ))..1, scaledEMKernel α m y := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcomp := intervalIntegral.integral_comp_div (scaledEMKernel α m) hm_pos.ne'
    (a := (1 : ℝ)) (b := (m : ℝ))
  simp only [emKernel_eq_scaledEMKernel, hcomp, smul_eq_mul, div_self hm_pos.ne']
  ring

/-- Symmetry of the main integral under $\alpha \mapsto 1 - \alpha$ via the substitution
$x = 1 - y + 1/m$. -/
theorem integral_scaledEMKernel_symm (α : ℝ) (m : ℕ) :
    ∫ y in (1 / (m : ℝ))..1, scaledEMKernel (1 - α) m y =
      ∫ y in (1 / (m : ℝ))..1, scaledEMKernel α m y := by
  have hcomp := intervalIntegral.integral_comp_sub_left (scaledEMKernel (1 - α) m)
    (1 + 1 / (m : ℝ)) (a := (1 / (m : ℝ))) (b := 1)
  have hcongr : ∫ x in (1 / (m : ℝ))..1, scaledEMKernel (1 - α) m (1 - x + 1 / (m : ℝ)) =
      ∫ x in (1 / (m : ℝ))..1, scaledEMKernel (1 - α) m (1 + 1 / (m : ℝ) - x) :=
    intervalIntegral.integral_congr fun x _ ↦ by ring_nf
  have hl : 1 + 1 / (m : ℝ) - 1 = 1 / (m : ℝ) := by ring
  have hr : 1 + 1 / (m : ℝ) - 1 / (m : ℝ) = 1 := by ring
  rw [hl, hr] at hcomp
  calc
    ∫ y in (1 / (m : ℝ))..1, scaledEMKernel (1 - α) m y =
      ∫ x in (1 / (m : ℝ))..1, scaledEMKernel (1 - α) m (1 + 1 / (m : ℝ) - x) := hcomp.symm
    _ = ∫ x in (1 / (m : ℝ))..1, scaledEMKernel (1 - α) m (1 - x + 1 / (m : ℝ)) := hcongr.symm
    _ = ∫ x in (1 / (m : ℝ))..1, scaledEMKernel α m x := by
      refine intervalIntegral.integral_congr fun x _ ↦ scaledEMKernel_symm α m x

/-- Asymptotic error observable $\bigl|m \int_1^m f(x)\,dx - \Gamma(1+\alpha)\Gamma(2-\alpha)\bigr|$
for the Euler–Maclaurin integral. -/
noncomputable def fIntError (α : ℝ) (m : ℕ) : ℝ :=
  |(m : ℝ) * (∫ x in (1 : ℝ)..(m : ℝ), emKernel α m x) -
    Real.Gamma (1 + α) * Real.Gamma (2 - α)|

/-- Definitional unfolding of `DiscreteFractional.fIntError`. -/
lemma fIntError_def (α : ℝ) (m : ℕ) :
    fIntError α m =
      |(m : ℝ) * (∫ x in (1 : ℝ)..(m : ℝ), emKernel α m x) -
        Real.Gamma (1 + α) * Real.Gamma (2 - α)| := rfl

/-- Symmetry of `fIntError` under $\alpha \mapsto 1 - \alpha$ for $m \ge 1$. -/
theorem fIntError_symm (α : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    fIntError (1 - α) m = fIntError α m := by
  simp only [fIntError_def, mul_integral_emKernel_eq _ hm, integral_scaledEMKernel_symm α m]
  rw [show (1 : ℝ) + (1 - α) = 2 - α by ring, show (2 : ℝ) - (1 - α) = 1 + α by ring,
    mul_comm (Real.Gamma (2 - α))]

/-- Discrete composition residue $\rho = |J^\alpha \delta^\alpha y_n - y_n + y_0|$ on the uniform
grid $t_k = k h$. -/
noncomputable def discreteCompositionResidue (α h : ℝ) (y : ℝ → ℝ) (n : ℕ) : ℝ :=
  |discreteFracIntegral α h (discreteCaputoDeriv α h (fun k ↦ y (gridPoint h k))) n -
    y (gridPoint h n) + y (gridPoint h 0)|

/-- Definitional unfolding of `DiscreteFractional.discreteCompositionResidue`. -/
lemma discreteCompositionResidue_def (α h : ℝ) (y : ℝ → ℝ) (n : ℕ) :
    discreteCompositionResidue α h y n =
      |discreteFracIntegral α h (discreteCaputoDeriv α h (fun k ↦ y (gridPoint h k))) n -
        y (gridPoint h n) + y (gridPoint h 0)| := rfl

end Papers.arxiv_2107_10489.DiscreteFractional
