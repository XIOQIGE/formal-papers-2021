module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjian Wang, Jack Xin, Zhiwen Zhang,
   "Convergence analysis of a Lagrangian numerical scheme in computing effective diffusivity of
   3D time-dependent flows", arXiv:2106.00953 (v1), https://arxiv.org/abs/2106.00953. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00953.PeriodErgodicity

import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Zero-Sum Brownian Bridge Linear Change of Variables and Determinant

This module establishes the finite-dimensional linear bridge change of variables used to obtain
an `N`-independent Doeblin minorization bound on `periodKernelDensity2D`:

1. **Harmonic square-root bound `sum_inv_sqrt_le`**: `∑ k ∈ Icc 1 N, 1 / √k ≤ 2 √N`.
2. **Bridge linear equivalence `bridgeEquiv1D` and exact determinant `abs_det_bridgeLin1D`**:
   reparametrizes `(z, x₁, …, xₘ)` into i.i.d. increments `(u₀, …, uₘ)` centered at
   `(y₀ - x₀) / N`, with exact determinant `√N * (√N / |σ|)^m` computed via lower-triangular
   cumulative summation `cumSumLM1D` and column-permuted upper-triangular reduction.
3. **Exact quadratic bridge identity `bridgeSumSq_eq`**: decomposes the `(m + 1)`-step Gaussian
   exponent into `(y₀ - x₀)² / σ² + ∑ k, (bridgeLin1D m σ w k)²`.

## Main declarations

* `Papers.«arxiv-2106.00953».sum_inv_sqrt_le`
* `Papers.«arxiv-2106.00953».extBridgePt`, `Papers.«arxiv-2106.00953».bridgeLin1D`,
  `Papers.«arxiv-2106.00953».bridgeLin1DInv`, `Papers.«arxiv-2106.00953».bridgeEquiv1D`,
  `Papers.«arxiv-2106.00953».abs_det_bridgeLin1D`,
  `Papers.«arxiv-2106.00953».det_bridgeLin1D_ne_zero`
* `Papers.«arxiv-2106.00953».bridgePath1D`, `Papers.«arxiv-2106.00953».bridgeSumSq_eq`

## Source correspondence

Supporting discrete probabilistic machinery for Section 4.3 (`thm:disc-to-cont`) of
`TDFlows-JSCV6.tex` (`arXiv:2106.00953v1`).
-/

public section

noncomputable section

open Set Function
open scoped Real

namespace Papers.arxiv_2106_00953

/-! ### 1. Elementary Harmonic Square-Root Bound -/

section SumInvSqrt

/-- Telescoping upper bound $\sum_{k=1}^N k^{-1/2} \le 2\sqrt{N}$. -/
theorem sum_inv_sqrt_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hs1 : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hle : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ N)
    have hdiff :
        (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) *
          (Real.sqrt ((N + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ)) = 1 := by
      have hsq1 : (Real.sqrt ((N + 1 : ℕ) : ℝ)) ^ 2 = ((N + 1 : ℕ) : ℝ) :=
        Real.sq_sqrt (by positivity)
      have hsq0 : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
      nlinarith [show ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 by push_cast; ring]
    have hterm : (1 : ℝ) / Real.sqrt ((N + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) := by
      have hsum_le : Real.sqrt ((N + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ) ≤
          2 * Real.sqrt ((N + 1 : ℕ) : ℝ) := by linarith
      have hpos_sum : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ) := by positivity
      calc (1 : ℝ) / Real.sqrt ((N + 1 : ℕ) : ℝ)
          = 2 / (2 * Real.sqrt ((N + 1 : ℕ) : ℝ)) := by field_simp [hs1.ne']
        _ ≤ 2 / (Real.sqrt ((N + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ)) := by gcongr
        _ = 2 * (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) := by
            rw [div_eq_iff hpos_sum.ne']
            linarith [hdiff]
    linarith

end SumInvSqrt

/-! ### 2. 1D Bridge Linear Map, Inverse, Determinant, and Sum of Squares -/

section BridgeLinear1D

/-- Boundary-extended coordinate map sending `(z, x₁, …, xₘ) : Fin (m + 1) → ℝ` at index
`i : ℕ` to `xᵢ` for `1 ≤ i ≤ m` and `0` at endpoints `i = 0` or `i ≥ m + 1`. -/
def extBridgePt (m : ℕ) (w : Fin (m + 1) → ℝ) (i : ℕ) : ℝ :=
  if h : 1 ≤ i ∧ i ≤ m then w ⟨i, by omega⟩ else 0

@[simp] theorem extBridgePt_zero (m : ℕ) (w : Fin (m + 1) → ℝ) : extBridgePt m w 0 = 0 := by
  simp [extBridgePt]

@[simp] theorem extBridgePt_succ_last (m : ℕ) (w : Fin (m + 1) → ℝ) :
    extBridgePt m w (m + 1) = 0 := by
  simp [extBridgePt]

theorem extBridgePt_pos {m : ℕ} (w : Fin (m + 1) → ℝ) {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) :
    extBridgePt m w i = w ⟨i, by omega⟩ := by
  simp [extBridgePt, hi1, him]

theorem extBridgePt_add (m : ℕ) (w₁ w₂ : Fin (m + 1) → ℝ) (i : ℕ) :
    extBridgePt m (w₁ + w₂) i = extBridgePt m w₁ i + extBridgePt m w₂ i := by
  by_cases h : 1 ≤ i ∧ i ≤ m <;> simp [extBridgePt, h]

theorem extBridgePt_smul (m : ℕ) (c : ℝ) (w : Fin (m + 1) → ℝ) (i : ℕ) :
    extBridgePt m (c • w) i = c * extBridgePt m w i := by
  by_cases h : 1 ≤ i ∧ i ≤ m <;> simp [extBridgePt, h]

@[fun_prop] theorem measurable_extBridgePt (m i : ℕ) :
    Measurable (fun w : Fin (m + 1) → ℝ ↦ extBridgePt m w i) := by
  dsimp only [extBridgePt]
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const

/-- Linear bridge change of variables `(z, x₁, …, xₘ) ↦ u` with
`uₖ = z / √N + (√N / σ) (x_{k+1} - xₖ)` (`x₀ = x_N = 0`, `N = m + 1`). -/
def bridgeLin1D (m : ℕ) (σ : ℝ) : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) where
  toFun w k :=
    w 0 / Real.sqrt ((m + 1 : ℕ) : ℝ) +
      (Real.sqrt ((m + 1 : ℕ) : ℝ) / σ) *
        (extBridgePt m w (k.1 + 1) - extBridgePt m w k.1)
  map_add' w₁ w₂ := by
    ext k; simp only [Pi.add_apply, extBridgePt_add]; ring
  map_smul' c w := by
    ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, extBridgePt_smul]; ring

theorem bridgeLin1D_apply (m : ℕ) (σ : ℝ) (w : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    bridgeLin1D m σ w k = w 0 / Real.sqrt ((m + 1 : ℕ) : ℝ) +
      (Real.sqrt ((m + 1 : ℕ) : ℝ) / σ) *
        (extBridgePt m w (k.1 + 1) - extBridgePt m w k.1) := by
  rfl

/-- Explicit linear inverse to `bridgeLin1D` recovering `(z, x₁, …, xₘ)` from `u`:
`z = (∑ uⱼ) / √N`, `xᵢ = (σ / √N) ∑_{j < i} (uⱼ - ū)`. -/
def bridgeLin1DInv (m : ℕ) (σ : ℝ) : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) where
  toFun u i :=
    if i.1 = 0 then (∑ j : Fin (m + 1), u j) / Real.sqrt ((m + 1 : ℕ) : ℝ)
    else (σ / Real.sqrt ((m + 1 : ℕ) : ℝ)) *
      ∑ j : Fin (m + 1), if j.1 < i.1 then
        (u j - (∑ l : Fin (m + 1), u l) / ((m + 1 : ℕ) : ℝ)) else 0
  map_add' u₁ u₂ := by
    ext i
    simp only [Pi.add_apply]
    split_ifs
    · rw [Finset.sum_add_distrib, add_div]
    · simp_rw [Finset.sum_add_distrib, add_div]
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
  map_smul' c u := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · simp_rw [← Finset.mul_sum]; ring
    · simp_rw [← Finset.mul_sum]
      have hsum : ∀ j : Fin (m + 1),
          (if j.1 < i.1 then c * u j - c * (∑ l : Fin (m + 1), u l) / ((m + 1 : ℕ) : ℝ)
            else 0) =
          c * (if j.1 < i.1 then u j - (∑ l : Fin (m + 1), u l) / ((m + 1 : ℕ) : ℝ) else 0) :=
        fun j ↦ by split_ifs <;> ring
      simp_rw [hsum, ← Finset.mul_sum]
      ring

theorem bridgeLin1DInv_apply (m : ℕ) (σ : ℝ) (u : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    bridgeLin1DInv m σ u i =
      if i.1 = 0 then (∑ j : Fin (m + 1), u j) / Real.sqrt ((m + 1 : ℕ) : ℝ)
      else (σ / Real.sqrt ((m + 1 : ℕ) : ℝ)) *
        ∑ j : Fin (m + 1), if j.1 < i.1 then
          (u j - (∑ l : Fin (m + 1), u l) / ((m + 1 : ℕ) : ℝ)) else 0 := by
  rfl

theorem bridgeLin1DInv_apply_zero (m : ℕ) (σ : ℝ) (u : Fin (m + 1) → ℝ) :
    bridgeLin1DInv m σ u 0 = (∑ j : Fin (m + 1), u j) / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
  simp [bridgeLin1DInv]

@[fun_prop] theorem measurable_bridgeLin1DInv (m : ℕ) (σ : ℝ) :
    Measurable (bridgeLin1DInv m σ) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  dsimp only [bridgeLin1DInv, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs
  · exact (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j).div_const _
  · refine measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ ?_)
    split_ifs
    · exact (measurable_pi_apply j).sub
        ((Finset.measurable_sum _ fun l _ ↦ measurable_pi_apply l).div_const _)
    · exact measurable_const

private theorem sum_telescope_bridge (f : ℕ → ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range k, (f (j + 1) - f j)) = f k - f 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

private theorem sum_fin_lt_eq_range {n k : ℕ} (hk : k ≤ n) (f : ℕ → ℝ) :
    (∑ j : Fin n, if j.1 < k then f j.1 else 0) = ∑ j ∈ Finset.range k, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j < k then f j else 0), ← Finset.sum_filter]
  have hfilt : (Finset.range n).filter (fun j ↦ j < k) = Finset.range k := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt]

private theorem sum_fin_lt_eq_range' {n k : ℕ} (hk : k ≤ n) (f : Fin n → ℝ) :
    (∑ j : Fin n, if j.1 < k then f j else 0) =
      ∑ j ∈ Finset.range k, if h : j < n then f ⟨j, h⟩ else 0 := by
  have hrew : (fun j : Fin n ↦ if j.1 < k then f j else 0) =
      fun j : Fin n ↦ if j.1 < k then (if h : j.1 < n then f ⟨j.1, h⟩ else 0) else 0 := by
    ext j; simp [j.isLt]
  rw [hrew]
  exact sum_fin_lt_eq_range hk (fun j ↦ if h : j < n then f ⟨j, h⟩ else 0)

private theorem sum_bridgeLin1D (m : ℕ) (σ : ℝ) (w : Fin (m + 1) → ℝ) :
    ∑ j : Fin (m + 1), bridgeLin1D m σ w j =
      Real.sqrt ((m + 1 : ℕ) : ℝ) * w 0 := by
  have htel : ∑ j : Fin (m + 1), (extBridgePt m w (j.1 + 1) - extBridgePt m w j.1) = 0 := by
    rw [Fin.sum_univ_eq_sum_range fun j ↦ extBridgePt m w (j + 1) - extBridgePt m w j,
      sum_telescope_bridge (extBridgePt m w) (m + 1),
      extBridgePt_succ_last, extBridgePt_zero, sub_self]
  dsimp only [bridgeLin1D, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, htel, mul_zero, add_zero]
  have hs : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  calc ((m + 1 : ℕ) : ℝ) * (w 0 / Real.sqrt ((m + 1 : ℕ) : ℝ))
      = (Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) *
          (w 0 / Real.sqrt ((m + 1 : ℕ) : ℝ)) := by rw [hsq]
    _ = Real.sqrt ((m + 1 : ℕ) : ℝ) * w 0 := by field_simp [hs.ne']

/-- Left inverse identity for `bridgeLin1D`. -/
theorem bridgeLin1D_inv_left (m : ℕ) {σ : ℝ} (hσ : σ ≠ 0) (w : Fin (m + 1) → ℝ) :
    bridgeLin1DInv m σ (bridgeLin1D m σ w) = w := by
  have hs : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hsum : ∑ j : Fin (m + 1), bridgeLin1D m σ w j =
      Real.sqrt ((m + 1 : ℕ) : ℝ) * w 0 := sum_bridgeLin1D m σ w
  have hmean : (∑ l : Fin (m + 1), bridgeLin1D m σ w l) / ((m + 1 : ℕ) : ℝ) =
      w 0 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
    rw [hsum]
    calc (Real.sqrt ((m + 1 : ℕ) : ℝ) * w 0) / ((m + 1 : ℕ) : ℝ)
        = (Real.sqrt ((m + 1 : ℕ) : ℝ) * w 0) /
            (Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
          rw [Real.mul_self_sqrt (by positivity)]
      _ = w 0 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by field_simp [hs.ne']
  ext i
  dsimp only [bridgeLin1DInv, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hi0 : i.1 = 0
  · simp only [hi0, ↓reduceIte]
    rw [hsum, mul_div_cancel_left₀ _ hs.ne']
    exact congrArg w (Fin.ext hi0.symm)
  · simp only [hi0, ↓reduceIte]
    have hdiff : ∀ j : Fin (m + 1),
        (if j.1 < i.1 then
          bridgeLin1D m σ w j - (∑ l : Fin (m + 1), bridgeLin1D m σ w l) / ((m + 1 : ℕ) : ℝ)
          else 0) =
        (Real.sqrt ((m + 1 : ℕ) : ℝ) / σ) *
          (if j.1 < i.1 then extBridgePt m w (j.1 + 1) - extBridgePt m w j.1 else 0) :=
      fun j ↦ by
        rw [hmean]
        dsimp only [bridgeLin1D, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs <;> ring
    simp_rw [hdiff, ← Finset.mul_sum,
      sum_fin_lt_eq_range i.isLt.le (fun j ↦ extBridgePt m w (j + 1) - extBridgePt m w j),
      sum_telescope_bridge (extBridgePt m w) i.1, extBridgePt_zero, sub_zero]
    have hi_pos : 1 ≤ i.1 := Nat.pos_of_ne_zero hi0
    have hi_le : i.1 ≤ m := Nat.lt_succ_iff.mp i.isLt
    rw [extBridgePt_pos w hi_pos hi_le, Fin.eta]
    field_simp [hσ, hs.ne']

/-- Right inverse identity for `bridgeLin1D`. -/
theorem bridgeLin1D_inv_right (m : ℕ) {σ : ℝ} (hσ : σ ≠ 0) (u : Fin (m + 1) → ℝ) :
    bridgeLin1D m σ (bridgeLin1DInv m σ u) = u := by
  have hs : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  set S : ℝ := ∑ j : Fin (m + 1), u j
  set ū : ℝ := S / ((m + 1 : ℕ) : ℝ)
  have hmean_sum : ∑ j : Fin (m + 1), (u j - ū) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hN0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [ū, S]
    field_simp [hN0]
    ring
  have hext : ∀ i : ℕ, i ≤ m + 1 →
      extBridgePt m (bridgeLin1DInv m σ u) i =
        (σ / Real.sqrt ((m + 1 : ℕ) : ℝ)) *
          ∑ j : Fin (m + 1), if j.1 < i then (u j - ū) else 0 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · simp
    · rcases eq_or_lt_of_le hi with rfl | hi_lt
      · rw [extBridgePt_succ_last]
        have hlt : ∀ j : Fin (m + 1), (if j.1 < m + 1 then u j - ū else 0) = u j - ū :=
          fun j ↦ by simp [j.isLt]
        simp_rw [hlt, hmean_sum, mul_zero]
      · have hi_le : i ≤ m := Nat.lt_succ_iff.mp hi_lt
        rw [extBridgePt_pos _ hi_pos hi_le]
        dsimp only [bridgeLin1DInv, LinearMap.coe_mk, AddHom.coe_mk]
        simp [Nat.ne_of_gt hi_pos, ū, S]
  ext k
  dsimp only [bridgeLin1D, LinearMap.coe_mk, AddHom.coe_mk]
  have hw0 : (bridgeLin1DInv m σ u) 0 = S / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
    simp [bridgeLin1DInv, S]
  rw [hw0, hext (k.1 + 1) k.isLt, hext k.1 k.isLt.le, ← mul_sub, ← Finset.sum_sub_distrib]
  have hstep : ∀ j : Fin (m + 1),
      (if j.1 < k.1 + 1 then u j - ū else 0) - (if j.1 < k.1 then u j - ū else 0) =
        if j = k then u j - ū else 0 := fun j ↦ by
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
      have h1 : j.1 < k.1 + 1 ↔ j.1 < k.1 := by omega
      simp [hjk, h1]
  simp_rw [hstep, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have hsq : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hcomp :
      (S / Real.sqrt ((m + 1 : ℕ) : ℝ)) / Real.sqrt ((m + 1 : ℕ) : ℝ) = ū := by
    rw [div_div, ← sq, hsq]
  rw [hcomp]
  have hcancel : (Real.sqrt ((m + 1 : ℕ) : ℝ) / σ) *
      ((σ / Real.sqrt ((m + 1 : ℕ) : ℝ)) * (u k - ū)) = u k - ū := by
    field_simp [hσ, hs.ne']
  rw [hcancel]
  ring

/-- Linear equivalence `(Fin (m + 1) → ℝ) ≃ₗ[ℝ] (Fin (m + 1) → ℝ)` corresponding to
`bridgeLin1D m σ` when `σ ≠ 0`. -/
def bridgeEquiv1D (m : ℕ) {σ : ℝ} (hσ : σ ≠ 0) :
    (Fin (m + 1) → ℝ) ≃ₗ[ℝ] (Fin (m + 1) → ℝ) where
  toLinearMap := bridgeLin1D m σ
  invFun := bridgeLin1DInv m σ
  left_inv := bridgeLin1D_inv_left m hσ
  right_inv := bridgeLin1D_inv_right m hσ

/-- Lower-triangular cumulative-sum operator `(cumSumLM1D m u)ᵢ = ∑_{j ≤ i} uⱼ` with
determinant `1`. -/
def cumSumLM1D (m : ℕ) : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) where
  toFun u i := ∑ j : Fin (m + 1), if j ≤ i then u j else 0
  map_add' u₁ u₂ := by
    ext i; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  map_smul' c u := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring

private theorem det_cumSumLM1D (m : ℕ) : LinearMap.det (cumSumLM1D m) = 1 := by
  rw [← LinearMap.det_toMatrix']
  set A := LinearMap.toMatrix' (cumSumLM1D m)
  have hA : ∀ i j : Fin (m + 1), A i j = if j ≤ i then (1 : ℝ) else 0 := fun i j ↦ by
    simp only [A, LinearMap.toMatrix'_apply, cumSumLM1D, LinearMap.coe_mk, AddHom.coe_mk]
    have hterm : ∀ k : Fin (m + 1),
        (if k ≤ i then (Pi.single j (1 : ℝ) : Fin (m + 1) → ℝ) k else 0) =
          if k = j then (if j ≤ i then (1 : ℝ) else 0) else 0 := fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    simp_rw [hterm, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  have htri : A.IsLowerTriangular := fun i j hij ↦ by
    change i < j at hij
    rw [hA]
    simp [not_le_of_gt hij]
  rw [Matrix.det_of_isLowerTriangular A htri]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp [hA]

private def colRot (m : ℕ) : Fin (m + 1) ≃ Fin (m + 1) where
  toFun j := if h : j.1 < m then ⟨j.1 + 1, by omega⟩ else 0
  invFun i := if h : i.1 = 0 then ⟨m, by omega⟩ else ⟨i.1 - 1, by omega⟩
  left_inv j := by
    have hj := j.isLt
    by_cases h : j.1 < m
    · ext; simp [h]
    · ext; simp [h]; omega
  right_inv i := by
    have hi := i.isLt
    by_cases h : i.1 = 0
    · ext; simp [h]
    · have hm : i.1 - 1 < m := by omega
      ext
      simp [h, hm]
      omega

private theorem cumSumLM1D_comp_bridgeLin1D (m : ℕ) (σ : ℝ) (w : Fin (m + 1) → ℝ)
    (i : Fin (m + 1)) :
    cumSumLM1D m (bridgeLin1D m σ w) i =
      (((i.1 : ℝ) + 1) / Real.sqrt ((m + 1 : ℕ) : ℝ)) * w 0 +
        (Real.sqrt ((m + 1 : ℕ) : ℝ) / σ) * extBridgePt m w (i.1 + 1) := by
  dsimp only [cumSumLM1D, LinearMap.coe_mk, AddHom.coe_mk]
  have hfilt : ∀ j : Fin (m + 1),
      (if j ≤ i then bridgeLin1D m σ w j else 0) =
        if j.1 < i.1 + 1 then bridgeLin1D m σ w j else 0 := fun j ↦ by
    have hiff : j ≤ i ↔ j.1 < i.1 + 1 := Nat.lt_succ_iff.symm
    simp only [hiff]
  simp_rw [hfilt]
  rw [sum_fin_lt_eq_range' (Nat.succ_le_of_lt i.isLt) (bridgeLin1D m σ w)]
  have hterm : ∀ j ∈ Finset.range (i.1 + 1),
      (if h : j < m + 1 then bridgeLin1D m σ w ⟨j, h⟩ else 0) =
        w 0 / Real.sqrt ((m + 1 : ℕ) : ℝ) +
          (Real.sqrt ((m + 1 : ℕ) : ℝ) / σ) *
            (extBridgePt m w (j + 1) - extBridgePt m w j) := fun j hj ↦ by
    have hjlt : j < m + 1 := lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.succ_le_of_lt i.isLt)
    simp [hjlt, bridgeLin1D]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
    sum_telescope_bridge (extBridgePt m w) (i.1 + 1), extBridgePt_zero, sub_zero]
  push_cast
  ring

/-- Exact absolute determinant `|det (bridgeLin1D m σ)| = √(m + 1) * (√(m + 1) / |σ|) ^ m`. -/
theorem abs_det_bridgeLin1D (m : ℕ) (σ : ℝ) :
    |LinearMap.det (bridgeLin1D m σ)| =
      Real.sqrt ((m + 1 : ℕ) : ℝ) * (Real.sqrt ((m + 1 : ℕ) : ℝ) / |σ|) ^ m := by
  have hs : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  set F : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) := (cumSumLM1D m).comp (bridgeLin1D m σ)
  have hdetF : LinearMap.det F = LinearMap.det (bridgeLin1D m σ) := by
    simp [F, LinearMap.det_comp, det_cumSumLM1D]
  rw [← hdetF, ← LinearMap.det_toMatrix']
  set B := LinearMap.toMatrix' F
  set R := B.reindex (Equiv.refl (Fin (m + 1))) (colRot m).symm
  have habs_R : |R.det| = |B.det| := Matrix.abs_det_reindex _ _ B
  rw [← habs_R]
  have hR_eval : ∀ i j : Fin (m + 1),
      R i j = cumSumLM1D m (bridgeLin1D m σ (Pi.single (colRot m j) 1)) i := fun i j ↦ by
    simp [R, B, F, LinearMap.toMatrix'_apply, Matrix.reindex_apply]
  have htri : R.IsUpperTriangular := by
    intro i j hij
    rw [hR_eval, cumSumLM1D_comp_bridgeLin1D]
    have hi_lt : i.1 < m + 1 := i.isLt
    have hj_lt : j.1 < m := Nat.lt_of_lt_of_le hij (Nat.lt_succ_iff.mp hi_lt)
    have hrot_pos : colRot m j = ⟨j.1 + 1, by omega⟩ := by
      simp [colRot, hj_lt]
    have hne0 : colRot m j ≠ 0 := by
      intro h0
      have hval := congrArg Fin.val h0
      rw [hrot_pos] at hval
      simp at hval
    have hw0 : (Pi.single (colRot m j) (1 : ℝ) : Fin (m + 1) → ℝ) 0 = 0 :=
      Pi.single_eq_of_ne hne0.symm _
    have hext : extBridgePt m (Pi.single (colRot m j) (1 : ℝ)) (i.1 + 1) = 0 := by
      by_cases him : i.1 + 1 ≤ m
      · rw [extBridgePt_pos _ (by omega) him]
        refine Pi.single_eq_of_ne ?_ _
        intro heq
        have hval := congrArg Fin.val heq
        rw [hrot_pos] at hval
        simp only at hval
        have hij' : j.1 < i.1 := hij
        omega
      · have heq : i.1 + 1 = m + 1 := by omega
        rw [heq, extBridgePt_succ_last]
    rw [hw0, hext, mul_zero, mul_zero, zero_add]
  rw [Matrix.det_of_isUpperTriangular htri]
  have hdiag : ∀ j : Fin (m + 1), R j j =
      if j.1 < m then Real.sqrt ((m + 1 : ℕ) : ℝ) / σ else Real.sqrt ((m + 1 : ℕ) : ℝ) := by
    intro j
    rw [hR_eval, cumSumLM1D_comp_bridgeLin1D]
    by_cases hjm : j.1 < m
    · simp only [hjm, ↓reduceIte]
      have hrot : colRot m j = ⟨j.1 + 1, by omega⟩ := by simp [colRot, hjm]
      have hne0 : (0 : Fin (m + 1)) ≠ colRot m j := by
        intro h0
        have hval := congrArg Fin.val h0
        rw [hrot] at hval
        simp at hval
      rw [Pi.single_eq_of_ne hne0, extBridgePt_pos _ (by omega) (by omega),
        show (⟨j.1 + 1, by omega⟩ : Fin (m + 1)) = colRot m j from hrot.symm,
        Pi.single_eq_same, mul_zero, zero_add, mul_one]
    · simp only [hjm, ↓reduceIte]
      have hj_lt : j.1 < m + 1 := j.isLt
      have hjm_eq : j.1 = m := by omega
      have hrot : colRot m j = 0 := by simp [colRot, hjm]
      rw [hrot, Pi.single_eq_same, hjm_eq, extBridgePt_succ_last, mul_zero, add_zero, mul_one]
      have hsq : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) :=
        Real.sq_sqrt (by positivity)
      have hN_eq : ((m : ℝ) + 1) = Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 := by
        simpa [Nat.cast_add, Nat.cast_one] using hsq.symm
      rw [hN_eq, sq, mul_div_cancel_right₀ _ hs.ne']
  have hprod : (∏ j : Fin (m + 1), R j j) =
      (Real.sqrt ((m + 1 : ℕ) : ℝ) / σ) ^ m * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
    rw [Fin.prod_univ_castSucc, hdiag (Fin.last m)]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte]
    have hinit : (∏ j : Fin m, R j.castSucc j.castSucc) =
        (Real.sqrt ((m + 1 : ℕ) : ℝ) / σ) ^ m := by
      have h1 : ∀ j : Fin m, R j.castSucc j.castSucc = Real.sqrt ((m + 1 : ℕ) : ℝ) / σ :=
        fun j ↦ by simp [hdiag, j.isLt]
      simp_rw [h1, Finset.prod_const, Finset.card_fin]
    rw [hinit]
  rw [hprod, abs_mul, abs_pow, abs_div, abs_of_pos hs, mul_comm]

/-- Nonvanishing of `LinearMap.det (bridgeLin1D m σ)` whenever `σ ≠ 0`. -/
theorem det_bridgeLin1D_ne_zero (m : ℕ) {σ : ℝ} (hσ : σ ≠ 0) :
    LinearMap.det (bridgeLin1D m σ) ≠ 0 := by
  intro h0
  have h := abs_det_bridgeLin1D m σ
  rw [h0, abs_zero] at h
  have hs : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hpos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) * (Real.sqrt ((m + 1 : ℕ) : ℝ) / |σ|) ^ m :=
    mul_pos hs (pow_pos (div_pos hs (abs_pos.mpr hσ)) m)
  linarith

/-- Affine bridge path `i ↦ (1 - i/N) x₀ + (i/N) y₀ + extBridgePt m w i` from `x₀` to `y₀`. -/
def bridgePath1D (m : ℕ) (x₀ y₀ : ℝ) (w : Fin (m + 1) → ℝ) (i : ℕ) : ℝ :=
  (1 - (i : ℝ) / ((m + 1 : ℕ) : ℝ)) * x₀ + ((i : ℝ) / ((m + 1 : ℕ) : ℝ)) * y₀ +
    extBridgePt m w i

theorem bridgePath1D_def (m : ℕ) (x₀ y₀ : ℝ) (w : Fin (m + 1) → ℝ) (i : ℕ) :
    bridgePath1D m x₀ y₀ w i =
      (1 - (i : ℝ) / ((m + 1 : ℕ) : ℝ)) * x₀ + ((i : ℝ) / ((m + 1 : ℕ) : ℝ)) * y₀ +
        extBridgePt m w i := by
  rfl

theorem bridgePath1D_pos {m : ℕ} (x₀ y₀ : ℝ) (w : Fin (m + 1) → ℝ) {i : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ m) :
    bridgePath1D m x₀ y₀ w i =
      (1 - (i : ℝ) / ((m + 1 : ℕ) : ℝ)) * x₀ + ((i : ℝ) / ((m + 1 : ℕ) : ℝ)) * y₀ +
        w ⟨i, by omega⟩ := by
  rw [bridgePath1D_def, extBridgePt_pos w hi1 him]

@[simp] theorem bridgePath1D_zero (m : ℕ) (x₀ y₀ : ℝ) (w : Fin (m + 1) → ℝ) :
    bridgePath1D m x₀ y₀ w 0 = x₀ := by
  simp [bridgePath1D]

@[simp] theorem bridgePath1D_last (m : ℕ) (x₀ y₀ : ℝ) (w : Fin (m + 1) → ℝ) :
    bridgePath1D m x₀ y₀ w (m + 1) = y₀ := by
  have hN0 : ((m : ℝ) + 1) ≠ 0 := by positivity
  simp only [bridgePath1D, extBridgePt_succ_last, add_zero, Nat.cast_add, Nat.cast_one]
  rw [div_self hN0]
  ring

@[fun_prop] theorem measurable_bridgePath1D (m : ℕ) (x₀ y₀ : ℝ) (i : ℕ) :
    Measurable (fun w : Fin (m + 1) → ℝ ↦ bridgePath1D m x₀ y₀ w i) := by
  unfold bridgePath1D
  exact measurable_const.add (measurable_extBridgePt m i)

/-- Exact 1D Gaussian exponent identity for `bridgePath1D` and `bridgeLin1D`. -/
theorem bridgeSumSq_eq (m : ℕ) {σ : ℝ} (hσ : σ ≠ 0) (x₀ y₀ : ℝ) (w : Fin (m + 1) → ℝ) :
    (w 0) ^ 2 + (((m + 1 : ℕ) : ℝ) / σ ^ 2) *
        ∑ k : Fin (m + 1), (bridgePath1D m x₀ y₀ w (k.1 + 1) - bridgePath1D m x₀ y₀ w k.1) ^ 2 =
      (y₀ - x₀) ^ 2 / σ ^ 2 + ∑ k : Fin (m + 1), (bridgeLin1D m σ w k) ^ 2 := by
  have hs : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hN0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  let Δ : Fin (m + 1) → ℝ := fun k ↦ extBridgePt m w (k.1 + 1) - extBridgePt m w k.1
  have hsum_Δ : ∑ k : Fin (m + 1), Δ k = 0 := by
    dsimp only [Δ]
    rw [Fin.sum_univ_eq_sum_range fun k ↦ extBridgePt m w (k + 1) - extBridgePt m w k,
      sum_telescope_bridge (extBridgePt m w) (m + 1),
      extBridgePt_succ_last, extBridgePt_zero, sub_self]
  have hstep : ∀ k : Fin (m + 1),
      bridgePath1D m x₀ y₀ w (k.1 + 1) - bridgePath1D m x₀ y₀ w k.1 =
        (y₀ - x₀) / ((m + 1 : ℕ) : ℝ) + Δ k := fun k ↦ by
    dsimp only [bridgePath1D, Δ]
    push_cast
    ring
  have hlin_sq :
      ∑ k : Fin (m + 1), (bridgeLin1D m σ w k) ^ 2 =
        (w 0) ^ 2 + (((m + 1 : ℕ) : ℝ) / σ ^ 2) * ∑ k : Fin (m + 1), (Δ k) ^ 2 := by
    have hterm : ∀ k : Fin (m + 1),
        (bridgeLin1D m σ w k) ^ 2 =
          (w 0 / Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 +
            2 * (w 0 / Real.sqrt ((m + 1 : ℕ) : ℝ)) * (Real.sqrt ((m + 1 : ℕ) : ℝ) / σ) * Δ k +
            (((m + 1 : ℕ) : ℝ) / σ ^ 2) * (Δ k) ^ 2 := fun k ↦ by
      dsimp only [bridgeLin1D, LinearMap.coe_mk, AddHom.coe_mk, Δ]
      have hsub : (Real.sqrt ((m + 1 : ℕ) : ℝ) / σ) ^ 2 = ((m + 1 : ℕ) : ℝ) / σ ^ 2 := by
        rw [div_pow, hsq]
      rw [add_sq, mul_pow, hsub]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, hsum_Δ, mul_zero, add_zero]
    rw [div_pow, hsq]
    have hcancel : ((m + 1 : ℕ) : ℝ) * ((w 0) ^ 2 / ((m + 1 : ℕ) : ℝ)) = (w 0) ^ 2 := by
      field_simp [hN0]
    rw [hcancel]
  have hpath_sq :
      ∑ k : Fin (m + 1), (bridgePath1D m x₀ y₀ w (k.1 + 1) - bridgePath1D m x₀ y₀ w k.1) ^ 2 =
        (y₀ - x₀) ^ 2 / ((m + 1 : ℕ) : ℝ) + ∑ k : Fin (m + 1), (Δ k) ^ 2 := by
    have hterm : ∀ k : Fin (m + 1),
        (bridgePath1D m x₀ y₀ w (k.1 + 1) - bridgePath1D m x₀ y₀ w k.1) ^ 2 =
          ((y₀ - x₀) / ((m + 1 : ℕ) : ℝ)) ^ 2 +
            2 * ((y₀ - x₀) / ((m + 1 : ℕ) : ℝ)) * Δ k + (Δ k) ^ 2 := fun k ↦ by
      rw [hstep k]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, hsum_Δ, mul_zero, add_zero]
    have hcancel : ((m + 1 : ℕ) : ℝ) * ((y₀ - x₀) / ((m + 1 : ℕ) : ℝ)) ^ 2 =
        (y₀ - x₀) ^ 2 / ((m + 1 : ℕ) : ℝ) := by
      field_simp [hN0]
    rw [hcancel]
  rw [hlin_sq, hpath_sq, mul_add]
  have hcancel2 : (((m + 1 : ℕ) : ℝ) / σ ^ 2) * ((y₀ - x₀) ^ 2 / ((m + 1 : ℕ) : ℝ)) =
      (y₀ - x₀) ^ 2 / σ ^ 2 := by
    field_simp [hσ, hN0]
  rw [hcancel2]
  ring

end BridgeLinear1D

end Papers.arxiv_2106_00953
