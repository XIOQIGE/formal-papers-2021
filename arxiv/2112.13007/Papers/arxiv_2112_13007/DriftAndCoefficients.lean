module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Carl
Mueller, Eyal Neuman, "The Effective Radius of Self Repelling Elastic Manifolds", arXiv:2112.13007
(staged source; published in The Annals of Applied Probability, 2023,
https://doi.org/10.1214/23-aap1956), https://arxiv.org/abs/2112.13007. Original paper copyright (c)
2021-2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: definitions, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2112_13007.NeumannLaplacian

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Linear Coordinate Drift and Fourier Drift Coefficient Bounds

This module formalizes Section 2.4 (`\eqref{u-drf2}`--`\eqref{u-drift}`) and
`Lemma \ref{lemma-coef}` (Section 4, `\eqref{0-coef}`--`\eqref{lam-0}`) of Mueller and Neuman
(*The Effective Radius of Self Repelling Elastic Manifolds*, `arXiv:2112.13007`):

1. **Axis modes `axisMode` ($j \mathbf{e}_i$)**: embedding 1D frequency modes along coordinate
   axes in $S_N^d$, with eigenvalue identity $\lambda_{j \mathbf{e}_i} = \lambda_j$ and
   eigenfunction factorization $\varphi_{j \mathbf{e}_i}(\mathbf{x}) = \phi_0^{d-1} \phi_j(x_i)$.
2. **Fourier drift coefficients `driftCoeff1D` ($\alpha_j$)**: expansion of the linear coordinate
   function $x_i$ on $S_N^1$ in the Neumann eigenbasis, vanishing of cosine coefficients
   $\alpha_{-k} = 0$ for $k > 0$, exact closed-form sine sum
   $\sum_{n=-N}^N n \sin(n Y_k) = \sin(N Y_k) / (2 \sin^2(Y_k / 2))$, and synthesis of the linear
   drift field `linearDriftField` from `driftModeShift`.
3. **Weighted $\ell^2$ energy bound (`Lemma \ref{lemma-coef}`)**:
   $\sum_{j \in S_N^1 \setminus \{0\}} \alpha_j^2 \lambda_{j \mathbf{e}_1} \le C N^d$ with explicit
   dimension-dependent constant $C = \pi^2 \cdot 3^d$.

## Main declarations

* `Papers.arxiv_2112_13007.axisMode`: axis-aligned mode $j \mathbf{e}_i \in S_N^d$.
* `Papers.arxiv_2112_13007.driftCoeff1D`: 1D coordinate Fourier coefficient $\alpha_j$.
* `Papers.arxiv_2112_13007.coord_eq_sum_driftCoeff1D`: coordinate expansion `\eqref{u-drf2}`.
* `Papers.arxiv_2112_13007.linearDriftField`, `Papers.arxiv_2112_13007.driftModeShift`,
  `Papers.arxiv_2112_13007.modeSynthesisField_driftModeShift`: linear drift field and its
  nonzero-mode Fourier representation `\eqref{u-drift}`.
* `Papers.arxiv_2112_13007.driftCoeff1D_of_neg`: vanishing of cosine drift coefficients
  `\eqref{0-coef}`.
* `Papers.arxiv_2112_13007.sum_mul_sin_eq_sin_div_two_mul_sq`: exact trigonometric identity for
  $\sum_{n=-N}^N n \sin(n Y_k)$.
* `Papers.arxiv_2112_13007.driftCoeff1D_sq_le`,
  `Papers.arxiv_2112_13007.sum_driftCoeff1D_sq_mul_eigVal_le`: quadratic decay `\eqref{abs-alp}`
  and the weighted drift energy bound (`Lemma \ref{lemma-coef}`).

## Source correspondence

* Section 2.4 (`\eqref{u-drf2}`--`\eqref{u-drift}`, `main.tex` lines 514--550): `axisMode`,
  `driftCoeff1D`, `coord_eq_sum_driftCoeff1D`, `linearDriftField`, `driftModeShift`,
  `modeSynthesisField_driftModeShift`.
* Section 4 (`\label{lemma-coef}`, `\eqref{0-coef}`--`\eqref{lam-0}`, `main.tex` lines 898--1005):
  `driftCoeff1D_of_neg`, `sum_mul_sin_eq_sin_div_two_mul_sq`, `driftCoeff1D_sq_le`,
  `sum_driftCoeff1D_sq_mul_eigVal_le`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2112_13007

/-! ### 1. Axis-Aligned Modes and Linear Coordinate Drift Expansion -/

section AxisModesAndDrift

/-- The axis-aligned frequency vector `j e_i ∈ S_N^d` with `j` in coordinate `i`
and `0` elsewhere. -/
def axisMode (d N : ℕ) (i : Fin d) (j : {j : ℤ // j ∈ cube1D N}) : CubePoint d N :=
  ⟨Function.update 0 i j.1,
    (mem_cube_iff d N _).mpr fun r ↦ by
      by_cases hri : r = i
      · subst hri; simp [(mem_cube1D_iff N j.1).mp j.2]
      · simp [hri]⟩

/-- Definitional unfolding of `axisMode`. -/
theorem axisMode_def (d N : ℕ) (i : Fin d) (j : {j : ℤ // j ∈ cube1D N}) :
    axisMode d N i j =
      ⟨Function.update 0 i j.1,
        (mem_cube_iff d N _).mpr fun r ↦ by
          by_cases hri : r = i
          · subst hri; simp [(mem_cube1D_iff N j.1).mp j.2]
          · simp [hri]⟩ :=
  rfl

/-- Coordinate projection of `axisMode d N i j` at `i`. -/
@[simp]
theorem axisMode_coord_self (d N : ℕ) (i : Fin d) (j : {j : ℤ // j ∈ cube1D N}) :
    (axisMode d N i j).coord i = j := by
  ext
  simp [axisMode_def]

/-- Coordinate projection of `axisMode d N i j` at `r ≠ i`. -/
@[simp]
theorem axisMode_coord_of_ne (d N : ℕ) (i : Fin d) (j : {j : ℤ // j ∈ cube1D N})
    {r : Fin d} (hri : r ≠ i) :
    (axisMode d N i j).coord r = ⟨0, (mem_cube1D_iff N 0).mpr ⟨by omega, by omega⟩⟩ := by
  ext
  simp [axisMode_def, hri]

/-- `axisMode d N i j` is nonzero whenever `j.1 ≠ 0`. -/
theorem axisMode_ne_zero {d N : ℕ} (i : Fin d) {j : {j : ℤ // j ∈ cube1D N}} (hj : j.1 ≠ 0) :
    axisMode d N i j ≠ CubePoint.zero d N := by
  intro h
  have hv := congrFun (congrArg Subtype.val h) i
  simp [axisMode_def, hj] at hv

/-- Eigenvalue of an axis mode `j e_i`: `λ_{j e_i} = λ_j`. -/
@[simp]
theorem eigVal_axisMode (d N : ℕ) (i : Fin d) (j : {j : ℤ // j ∈ cube1D N}) :
    eigVal (axisMode d N i j) = eigVal1D N j := by
  rw [eigVal_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), axisMode_coord_self]
  have hrest :
      (∑ r ∈ Finset.univ.erase i, eigVal1D N ((axisMode d N i j).coord r)) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [axisMode_coord_of_ne d N i j (Finset.mem_erase.mp hr).1, eigVal1D_zero]
  rw [hrest, add_zero]

/-- Eigenfunction of an axis mode `j e_i`:
`φ_{j e_i}(x) = (√(1 / (2 N + 1)))^(d - 1) · ϕ_j(x_i)`. -/
theorem eigMode_axisMode {d : ℕ} (N : ℕ) (i : Fin d)
    (j : {j : ℤ // j ∈ cube1D N}) (x : CubePoint d N) :
    eigMode (axisMode d N i j) x =
      (Real.sqrt (1 / (2 * (N : ℝ) + 1))) ^ (d - 1) * eigMode1D N j (x.coord i) := by
  rw [eigMode_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), axisMode_coord_self]
  have hrest :
      (∏ r ∈ Finset.univ.erase i, eigMode1D N ((axisMode d N i j).coord r) (x.coord r)) =
        (Real.sqrt (1 / (2 * (N : ℝ) + 1))) ^ (d - 1) := by
    have hterm : ∀ r ∈ Finset.univ.erase i,
        eigMode1D N ((axisMode d N i j).coord r) (x.coord r) =
          Real.sqrt (1 / (2 * (N : ℝ) + 1)) := fun r hr ↦ by
      rw [axisMode_coord_of_ne d N i j (Finset.mem_erase.mp hr).1, eigMode1D_zero]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [hrest, mul_comm]

/-- One-dimensional drift Fourier coefficient `α_j` (`\eqref{f-coef}`):
`α_0 = 0`, and `α_j = ϕ_0^(1 - d) ∑_{n = -N}^N n ϕ_j(n)` for `j ≠ 0`, where
`ϕ_0 = (2 N + 1)^(-1/2)`. -/
def driftCoeff1D (d N : ℕ) (j : {j : ℤ // j ∈ cube1D N}) : ℝ :=
  if j.1 = 0 then 0
  else (Real.sqrt (1 / (2 * (N : ℝ) + 1))) ^ (1 - (d : ℤ)) *
    ∑ n : {n : ℤ // n ∈ cube1D N}, (n.1 : ℝ) * eigMode1D N j n

/-- Definitional unfolding of `driftCoeff1D`. -/
theorem driftCoeff1D_def (d N : ℕ) (j : {j : ℤ // j ∈ cube1D N}) :
    driftCoeff1D d N j =
      if j.1 = 0 then 0
      else (Real.sqrt (1 / (2 * (N : ℝ) + 1))) ^ (1 - (d : ℤ)) *
        ∑ n : {n : ℤ // n ∈ cube1D N}, (n.1 : ℝ) * eigMode1D N j n :=
  rfl

/-- At `j = 0`, `driftCoeff1D` vanishes: `α_0 = 0`. -/
@[simp]
theorem driftCoeff1D_zero (d N : ℕ) (j : {j : ℤ // j ∈ cube1D N}) (hj : j.1 = 0) :
    driftCoeff1D d N j = 0 := by
  rw [driftCoeff1D_def, ite_eq_left hj]

/-- For `j ≠ 0`, `driftCoeff1D` equals `ϕ_0^(1 - d) ∑_{n = -N}^N n ϕ_j(n)`. -/
theorem driftCoeff1D_of_ne_zero (d N : ℕ) {j : {j : ℤ // j ∈ cube1D N}} (hj : j.1 ≠ 0) :
    driftCoeff1D d N j =
      (Real.sqrt (1 / (2 * (N : ℝ) + 1))) ^ (1 - (d : ℤ)) *
        ∑ n : {n : ℤ // n ∈ cube1D N}, (n.1 : ℝ) * eigMode1D N j n := by
  rw [driftCoeff1D_def, ite_eq_right hj]

private lemma sum_cube1D_coord_eq_zero (N : ℕ) :
    (∑ n : {n : ℤ // n ∈ cube1D N}, (n.1 : ℝ)) = 0 := by
  let negInv : {n : ℤ // n ∈ cube1D N} ≃ {n : ℤ // n ∈ cube1D N} :=
    { toFun := fun n ↦ ⟨-n.1, (mem_cube1D_iff N (-n.1)).mpr (by
        have := (mem_cube1D_iff N n.1).mp n.2; omega)⟩
      invFun := fun n ↦ ⟨-n.1, (mem_cube1D_iff N (-n.1)).mpr (by
        have := (mem_cube1D_iff N n.1).mp n.2; omega)⟩
      left_inv := fun n ↦ by ext; simp
      right_inv := fun n ↦ by ext; simp }
  have h1 :
      (∑ n : {n : ℤ // n ∈ cube1D N}, (n.1 : ℝ)) =
        ∑ n : {n : ℤ // n ∈ cube1D N}, -(n.1 : ℝ) := by
    conv_lhs => rw [← negInv.sum_comp]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [negInv]
  rw [Finset.sum_neg_distrib] at h1
  linarith

/-- One-dimensional coordinate expansion in the Neumann eigenbasis (`\eqref{u-drf2}`):
for `1 ≤ d` and `m ∈ S_N^1`, `m = ϕ_0^(d - 1) ∑_{j ∈ S_N^1 \ {0}} ϕ_j(m) α_j`. -/
theorem coord_eq_sum_driftCoeff1D {d : ℕ} (hd : 1 ≤ d) (N : ℕ) (m : {m : ℤ // m ∈ cube1D N}) :
    (m.1 : ℝ) =
      (Real.sqrt (1 / (2 * (N : ℝ) + 1))) ^ (d - 1) *
        ∑ j : {j : ℤ // j ∈ cube1D N}, eigMode1D N j m * driftCoeff1D d N j := by
  have hexp :
      (m.1 : ℝ) =
        ∑ j : {j : ℤ // j ∈ cube1D N},
          eigMode1D N j m *
            ∑ n : {n : ℤ // n ∈ cube1D N}, (n.1 : ℝ) * eigMode1D N j n := by
    have hinner :
        (∑ j : {j : ℤ // j ∈ cube1D N},
          eigMode1D N j m *
            ∑ n : {n : ℤ // n ∈ cube1D N}, (n.1 : ℝ) * eigMode1D N j n) =
        ∑ n : {n : ℤ // n ∈ cube1D N},
          (n.1 : ℝ) * ∑ j : {j : ℤ // j ∈ cube1D N}, eigMode1D N j m * eigMode1D N j n := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hinner]
    simp_rw [sum_eigMode1D_dual_eq_ite]
    have hite : ∀ n : {n : ℤ // n ∈ cube1D N},
        (n.1 : ℝ) * (if m = n then (1 : ℝ) else 0) = if n = m then (m.1 : ℝ) else 0 := fun n ↦ by
      split_ifs with h1 h2 h2
      · subst h1; rw [mul_one]
      · exfalso; exact h2 h1.symm
      · exfalso; exact h1 h2.symm
      · ring
    simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hexp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j.1 = 0
  · rw [driftCoeff1D_zero d N j hj, mul_zero, mul_zero]
    have hj_eq : j = ⟨0, (mem_cube1D_iff N 0).mpr ⟨by omega, by omega⟩⟩ := Subtype.ext hj
    rw [hj_eq]
    simp_rw [eigMode1D_zero, ← Finset.sum_mul, sum_cube1D_coord_eq_zero, zero_mul, mul_zero]
  · rw [driftCoeff1D_of_ne_zero d N hj]
    have hφ0_pos : 0 < Real.sqrt (1 / (2 * (N : ℝ) + 1)) := by positivity
    have hpow :
        (Real.sqrt (1 / (2 * (N : ℝ) + 1))) ^ (d - 1) *
          (Real.sqrt (1 / (2 * (N : ℝ) + 1))) ^ (1 - (d : ℤ)) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ hφ0_pos.ne']
      have hexp0 : ((d - 1 : ℕ) : ℤ) + (1 - (d : ℤ)) = 0 := by omega
      rw [hexp0, zpow_zero]
    calc
      eigMode1D N j m * ∑ n : {n : ℤ // n ∈ cube1D N}, (n.1 : ℝ) * eigMode1D N j n
        = ((Real.sqrt (1 / (2 * (N : ℝ) + 1))) ^ (d - 1) *
            (Real.sqrt (1 / (2 * (N : ℝ) + 1))) ^ (1 - (d : ℤ))) *
            (eigMode1D N j m * ∑ n : {n : ℤ // n ∈ cube1D N}, (n.1 : ℝ) * eigMode1D N j n) := by
          rw [hpow, one_mul]
      _ = (Real.sqrt (1 / (2 * (N : ℝ) + 1))) ^ (d - 1) *
            (eigMode1D N j m *
              ((Real.sqrt (1 / (2 * (N : ℝ) + 1))) ^ (1 - (d : ℤ)) *
                ∑ n : {n : ℤ // n ∈ cube1D N}, (n.1 : ℝ) * eigMode1D N j n)) := by
          ring

/-- The linear coordinate drift field `x ↦ a x` in `FieldSpace d d N` (Section 2.4). -/
def linearDriftField (d N : ℕ) (a : ℝ) : FieldSpace d d N :=
  fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦ a * (x.1 i : ℝ))

/-- Definitional unfolding of `linearDriftField`. -/
theorem linearDriftField_def (d N : ℕ) (a : ℝ) (x : CubePoint d N) :
    linearDriftField d N a x = WithLp.toLp 2 (fun i : Fin d ↦ a * (x.1 i : ℝ)) :=
  rfl

/-- Componentwise evaluation of `linearDriftField`. -/
@[simp, grind =]
theorem linearDriftField_apply (d N : ℕ) (a : ℝ) (x : CubePoint d N) (i : Fin d) :
    linearDriftField d N a x i = a * (x.1 i : ℝ) :=
  rfl

/-- The nonzero-mode Fourier shift `a α_j` on axis modes `k = j e_i` and `0` elsewhere
(`\eqref{u-drift}`). -/
def driftModeShift (d N : ℕ) (a : ℝ) (k : NonzeroMode d N) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦
    if k.1 = axisMode d N i (k.1.coord i) then a * driftCoeff1D d N (k.1.coord i) else 0)

/-- Definitional unfolding of `driftModeShift`. -/
theorem driftModeShift_def (d N : ℕ) (a : ℝ) (k : NonzeroMode d N) :
    driftModeShift d N a k =
      WithLp.toLp 2 (fun i : Fin d ↦
        if k.1 = axisMode d N i (k.1.coord i) then a * driftCoeff1D d N (k.1.coord i) else 0) :=
  rfl

/-- Componentwise evaluation of `driftModeShift`. -/
@[simp, grind =]
theorem driftModeShift_apply (d N : ℕ) (a : ℝ) (k : NonzeroMode d N) (i : Fin d) :
    driftModeShift d N a k i =
      if k.1 = axisMode d N i (k.1.coord i) then a * driftCoeff1D d N (k.1.coord i) else 0 :=
  rfl

/-- Synthesizing `driftModeShift d N a` reproduces `linearDriftField d N a` for `1 ≤ d`
(`\eqref{u-drift}`). -/
theorem modeSynthesisField_driftModeShift {d : ℕ} (hd : 1 ≤ d) (N : ℕ) (a : ℝ) :
    modeSynthesisField (driftModeShift d N a) = linearDriftField d N a := by
  ext x i
  rw [modeSynthesisField_apply, WithLp.ofLp_sum, Finset.sum_apply, linearDriftField_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, driftModeShift_apply]
  have hreindex :
      (∑ k : NonzeroMode d N,
        eigMode k.1 x *
          (if k.1 = axisMode d N i (k.1.coord i) then a * driftCoeff1D d N (k.1.coord i) else 0)) =
      ∑ j : {j : ℤ // j ∈ cube1D N},
        eigMode (axisMode d N i j) x * (a * driftCoeff1D d N j) := by
    have hsplit :
        (∑ j : {j : ℤ // j ∈ cube1D N},
          eigMode (axisMode d N i j) x * (a * driftCoeff1D d N j)) =
        ∑ j ∈ Finset.univ.filter (fun j : {j : ℤ // j ∈ cube1D N} ↦ j.1 ≠ 0),
          eigMode (axisMode d N i j) x * (a * driftCoeff1D d N j) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : {j : ℤ // j ∈ cube1D N} ↦ j.1 ≠ 0)]
      have hzero :
          (∑ j ∈ Finset.univ.filter (fun j : {j : ℤ // j ∈ cube1D N} ↦ ¬ j.1 ≠ 0),
            eigMode (axisMode d N i j) x * (a * driftCoeff1D d N j)) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj0 : j.1 = 0 := by simpa using (Finset.mem_filter.mp hj).2
        rw [driftCoeff1D_zero d N j hj0, mul_zero, mul_zero]
      rw [hzero, add_zero]
    have hfilter_lhs :
        (∑ k : NonzeroMode d N,
          eigMode k.1 x *
            (if k.1 = axisMode d N i (k.1.coord i) then
              a * driftCoeff1D d N (k.1.coord i) else 0)) =
        ∑ k ∈ Finset.univ.filter (fun k : NonzeroMode d N ↦ k.1 = axisMode d N i (k.1.coord i)),
          eigMode k.1 x * (a * driftCoeff1D d N (k.1.coord i)) := by
      simp_rw [mul_ite, mul_zero]
      rw [Finset.sum_filter]
    rw [hsplit, hfilter_lhs]
    refine Finset.sum_bij (fun k _ ↦ k.1.coord i) ?_ ?_ ?_ ?_
    · intro k hk
      have hk_ax : k.1 = axisMode d N i (k.1.coord i) := (Finset.mem_filter.mp hk).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hj0 ↦ k.2 ?_⟩
      rw [hk_ax]
      ext r
      by_cases hri : r = i
      · subst hri; simp only [axisMode_def, Function.update_self]; exact hj0
      · simp [axisMode_def, hri]
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 := (Finset.mem_filter.mp hk₁).2
      have h2 := (Finset.mem_filter.mp hk₂).2
      ext r
      have hval : k₁.1 = k₂.1 := by rw [h1, h2, heq]
      exact congrFun (congrArg Subtype.val hval) r
    · intro j hj
      have hj0 : j.1 ≠ 0 := (Finset.mem_filter.mp hj).2
      refine ⟨⟨axisMode d N i j, axisMode_ne_zero i hj0⟩, ?_, axisMode_coord_self d N i j⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [axisMode_coord_self]
    · intro k hk
      have hk_ax : k.1 = axisMode d N i (k.1.coord i) := (Finset.mem_filter.mp hk).2
      rw [← hk_ax]
  rw [hreindex]
  have hcoord := coord_eq_sum_driftCoeff1D hd N (x.coord i)
  have hfactor :
      (∑ j : {j : ℤ // j ∈ cube1D N},
        eigMode (axisMode d N i j) x * (a * driftCoeff1D d N j)) =
      a * ((Real.sqrt (1 / (2 * (N : ℝ) + 1))) ^ (d - 1) *
        ∑ j : {j : ℤ // j ∈ cube1D N}, eigMode1D N j (x.coord i) * driftCoeff1D d N j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eigMode_axisMode N i j x]
    ring
  rw [hfactor, ← hcoord, CubePoint.coord_val]

end AxisModesAndDrift

/-! ### 2. Trigonometric Sum and Weighted Drift Coefficient Bound (`Lemma \ref{lemma-coef}`) -/

section DriftCoefficientBounds

/-- Vanishing of cosine drift coefficients (`\eqref{0-coef}`): `α_j = 0` for `j < 0`. -/
theorem driftCoeff1D_of_neg (d N : ℕ) {j : {j : ℤ // j ∈ cube1D N}} (hj : j.1 < 0) :
    driftCoeff1D d N j = 0 := by
  rw [driftCoeff1D_of_ne_zero d N hj.ne]
  let negInv : {n : ℤ // n ∈ cube1D N} ≃ {n : ℤ // n ∈ cube1D N} :=
    { toFun := fun n ↦ ⟨-n.1, (mem_cube1D_iff N (-n.1)).mpr (by
        have := (mem_cube1D_iff N n.1).mp n.2; omega)⟩
      invFun := fun n ↦ ⟨-n.1, (mem_cube1D_iff N (-n.1)).mpr (by
        have := (mem_cube1D_iff N n.1).mp n.2; omega)⟩
      left_inv := fun n ↦ by ext; simp
      right_inv := fun n ↦ by ext; simp }
  have hsum_neg :
      (∑ n : {n : ℤ // n ∈ cube1D N}, (n.1 : ℝ) * eigMode1D N j n) =
        ∑ n : {n : ℤ // n ∈ cube1D N}, -((n.1 : ℝ) * eigMode1D N j n) := by
    conv_lhs => rw [← negInv.sum_comp]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have heven : eigMode1D N j (negInv n) = eigMode1D N j n := by
      rw [eigMode1D_of_neg N hj, eigMode1D_of_neg N hj]
      congr 1
      have hval : ((negInv n).1 : ℝ) = -(n.1 : ℝ) := by simp [negInv]
      rw [hval, mul_neg, Real.cos_neg]
    have hval : ((negInv n).1 : ℝ) = -(n.1 : ℝ) := by simp [negInv]
    rw [heven, hval, neg_mul]
  rw [Finset.sum_neg_distrib] at hsum_neg
  have hsum0 : (∑ n : {n : ℤ // n ∈ cube1D N}, (n.1 : ℝ) * eigMode1D N j n) = 0 := by linarith
  rw [hsum0, mul_zero]

private lemma sum_Icc_telescoping (g : ℤ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (g (n + 1) - g n)) =
      g ((N : ℤ) + 1) - g (-(N : ℤ)) := by
  have hbij :
      (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (g (n + 1) - g n)) =
        ∑ r ∈ Finset.range (2 * N + 1),
          (g (-(N : ℤ) + ((r + 1 : ℕ) : ℤ)) - g (-(N : ℤ) + (r : ℤ))) := by
    refine Finset.sum_bij (fun n _ ↦ (n + (N : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
    · intro n₁ hn₁ n₂ hn₂ h; rw [Finset.mem_Icc] at hn₁ hn₂; omega
    · intro r hr; rw [Finset.mem_range] at hr
      exact ⟨-(N : ℤ) + (r : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn; rw [Finset.mem_Icc] at hn
      have h1 : -(N : ℤ) + (((n + (N : ℤ)).toNat + 1 : ℕ) : ℤ) = n + 1 := by omega
      have h2 : -(N : ℤ) + ((n + (N : ℤ)).toNat : ℤ) = n := by omega
      rw [h1, h2]
  rw [hbij, Finset.sum_range_sub (fun r : ℕ ↦ g (-(N : ℤ) + (r : ℤ))) (2 * N + 1)]
  congr 1 <;> congr 1 <;> omega

/-- Exact trigonometric identity for `Y = (2k - 1)π / (2N + 1)`:
`2 sin²(Y / 2) ∑_{n = -N}^N n sin(n Y) = sin(N Y)`. -/
theorem two_mul_sin_sq_mul_sum_mul_sin_eq_sin (N k : ℕ) (hk : 1 ≤ k) :
    let Y : ℝ := (2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 1)
    2 * Real.sin (Y / 2) ^ 2 *
        (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (n : ℝ) * Real.sin ((n : ℝ) * Y)) =
      Real.sin ((N : ℝ) * Y) := by
  intro Y
  have hM_ne : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
  let c : ℤ → ℝ := fun m ↦ Real.cos (((m : ℝ) - 1 / 2) * Y)
  let s : ℤ → ℝ := fun m ↦ Real.sin ((m : ℝ) * Y)
  have hstep1 : ∀ n : ℤ,
      2 * Real.sin (Y / 2) * ((n : ℝ) * Real.sin ((n : ℝ) * Y)) =
        ((n : ℝ) * c n - ((n + 1 : ℤ) : ℝ) * c (n + 1)) + c (n + 1) := fun n ↦ by
    have htrig : 2 * Real.sin (Y / 2) * Real.sin ((n : ℝ) * Y) = c n - c (n + 1) := by
      dsimp [c]
      have ha : ((n : ℝ) - 1 / 2) * Y = (n : ℝ) * Y - Y / 2 := by ring
      have hb : (((n + 1 : ℤ) : ℝ) - 1 / 2) * Y = (n : ℝ) * Y + Y / 2 := by push_cast; ring
      rw [ha, hb, Real.cos_sub, Real.cos_add]
      ring
    calc
      2 * Real.sin (Y / 2) * ((n : ℝ) * Real.sin ((n : ℝ) * Y))
        = (n : ℝ) * (2 * Real.sin (Y / 2) * Real.sin ((n : ℝ) * Y)) := by ring
      _ = (n : ℝ) * (c n - c (n + 1)) := by rw [htrig]
      _ = ((n : ℝ) * c n - ((n + 1 : ℤ) : ℝ) * c (n + 1)) + c (n + 1) := by push_cast; ring
  have hc_hi : c ((N : ℤ) + 1) = 0 := by
    dsimp [c, Y]
    have harg : ((((N : ℤ) + 1 : ℤ) : ℝ) - 1 / 2) *
        ((2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 1)) =
        ((k - 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2 := by
      rw [Nat.cast_sub hk]; push_cast; field_simp [hM_ne]; ring
    rw [harg, Real.cos_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, Real.cos_pi_div_two]
    ring
  have hc_lo : c (-(N : ℤ)) = 0 := by
    dsimp [c, Y]
    have harg : (((-(N : ℤ) : ℤ) : ℝ) - 1 / 2) *
        ((2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 1)) =
        -(((k - 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2) := by
      rw [Nat.cast_sub hk]; push_cast; field_simp [hM_ne]; ring
    rw [harg, Real.cos_neg, Real.cos_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi,
      Real.cos_pi_div_two]
    ring
  have hsum1 :
      2 * Real.sin (Y / 2) *
        (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (n : ℝ) * Real.sin ((n : ℝ) * Y)) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c (n + 1) := by
    rw [Finset.mul_sum]
    simp_rw [hstep1, Finset.sum_add_distrib]
    have htel :
        (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((n : ℝ) * c n - ((n + 1 : ℤ) : ℝ) * c (n + 1))) = 0 := by
      have hneg :
          (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            ((n : ℝ) * c n - ((n + 1 : ℤ) : ℝ) * c (n + 1))) =
          -(∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            (((n + 1 : ℤ) : ℝ) * c (n + 1) - (n : ℝ) * c n)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun n _ ↦ by ring
      rw [hneg, sum_Icc_telescoping (fun m : ℤ ↦ (m : ℝ) * c m) N, hc_hi, hc_lo]
      ring
    rw [htel, zero_add]
  have hstep2 : ∀ n : ℤ, 2 * Real.sin (Y / 2) * c (n + 1) = s (n + 1) - s n := fun n ↦ by
    dsimp [c, s]
    have ha : ((n + 1 : ℤ) : ℝ) * Y = (((n + 1 : ℤ) : ℝ) - 1 / 2) * Y + Y / 2 := by push_cast; ring
    have hb : (n : ℝ) * Y = (((n + 1 : ℤ) : ℝ) - 1 / 2) * Y - Y / 2 := by push_cast; ring
    rw [ha, hb, Real.sin_add, Real.sin_sub]
    ring
  have hsum2 :
      2 * Real.sin (Y / 2) * (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c (n + 1)) =
        2 * Real.sin ((N : ℝ) * Y) := by
    rw [Finset.mul_sum]
    simp_rw [hstep2, sum_Icc_telescoping s N]
    dsimp [s, Y]
    have hsin_hi :
        Real.sin ((((N : ℤ) + 1 : ℤ) : ℝ) * ((2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 1))) =
          Real.sin ((N : ℝ) * ((2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 1))) := by
      have harg :
          (((N : ℤ) + 1 : ℤ) : ℝ) * ((2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 1)) =
          ((2 * k - 1 : ℕ) : ℝ) * Real.pi -
            (N : ℝ) * ((2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 1)) := by
        rw [Nat.cast_sub (by omega)]; push_cast; field_simp [hM_ne]; ring
      rw [harg, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
      have hodd : (-1 : ℝ) ^ (2 * k - 1) = -1 := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [show 2 * (k' + 1) - 1 = 2 * k' + 1 by omega, pow_succ, pow_mul]
        norm_num
      rw [hodd]
      ring
    have hsin_lo :
        Real.sin (((-(N : ℤ) : ℤ) : ℝ) * ((2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 1))) =
          -Real.sin ((N : ℝ) * ((2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 1))) := by
      rw [Int.cast_neg, Int.cast_natCast, neg_mul, Real.sin_neg]
    rw [hsin_hi, hsin_lo]
    ring
  calc
    2 * Real.sin (Y / 2) ^ 2 *
        (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (n : ℝ) * Real.sin ((n : ℝ) * Y))
      = (2 * Real.sin (Y / 2) *
          (2 * Real.sin (Y / 2) *
            (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (n : ℝ) * Real.sin ((n : ℝ) * Y)))) / 2 := by
        ring
    _ = (2 * Real.sin (Y / 2) * (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c (n + 1))) / 2 := by
        rw [hsum1]
    _ = (2 * Real.sin ((N : ℝ) * Y)) / 2 := by rw [hsum2]
    _ = Real.sin ((N : ℝ) * Y) := by ring

/-- Exact closed form of $\sum_{n = -N}^N n \sin(n Y_k)$ (`\eqref{abs-alp}` setup):
$\sum_{n = -N}^N n \sin(n Y_k) = \sin(N Y_k) / (2 \sin^2(Y_k / 2))$. -/
theorem sum_mul_sin_eq_sin_div_two_mul_sq (N k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) :
    let Y : ℝ := (2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 1)
    (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (n : ℝ) * Real.sin ((n : ℝ) * Y)) =
      Real.sin ((N : ℝ) * Y) / (2 * Real.sin (Y / 2) ^ 2) := by
  intro Y
  have hY_pos : 0 < Y / 2 := by
    dsimp [Y]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h2k1 : 0 < 2 * (k : ℝ) - 1 := by linarith
    positivity
  have hY_lt : Y / 2 < Real.pi := by
    dsimp [Y]
    rw [div_div, div_lt_iff₀ (by positivity)]
    have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Y / 2) := Real.sin_pos_of_pos_of_lt_pi hY_pos hY_lt
  have hden_ne : 2 * Real.sin (Y / 2) ^ 2 ≠ 0 := by positivity
  rw [eq_div_iff hden_ne, mul_comm]
  exact two_mul_sin_sq_mul_sum_mul_sin_eq_sin N k hk

/-- Quadratic decay bound on positive-frequency drift coefficients (`\eqref{abs-alp}`):
for `1 ≤ k ≤ N`, `α_k^2 ≤ (2 N + 1)^(d + 2) / (2 (2 k - 1)^4)`. -/
theorem driftCoeff1D_sq_le (d N : ℕ) {j : {j : ℤ // j ∈ cube1D N}} (hj : 0 < j.1) :
    driftCoeff1D d N j ^ 2 ≤ (2 * (N : ℝ) + 1) ^ (d + 2) / (2 * (2 * (j.1 : ℝ) - 1) ^ 4) := by
  have hj_le : j.1 ≤ (N : ℤ) := ((mem_cube1D_iff N j.1).mp j.2).2
  obtain ⟨k, hk_eq, hk1, hkN⟩ : ∃ k : ℕ, j.1 = (k : ℤ) ∧ 1 ≤ k ∧ k ≤ N :=
    ⟨j.1.toNat, (Int.toNat_of_nonneg hj.le).symm, by omega, by omega⟩
  have hj_real : (j.1 : ℝ) = (k : ℝ) := by rw [hk_eq]; norm_cast
  let Y : ℝ := (2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 1)
  have hsum_eq :
      (∑ n : {n : ℤ // n ∈ cube1D N}, (n.1 : ℝ) * eigMode1D N j n) =
        Real.sqrt (2 / (2 * (N : ℝ) + 1)) *
          ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (n : ℝ) * Real.sin ((n : ℝ) * Y) := by
    have hterm : ∀ n : {n : ℤ // n ∈ cube1D N},
        (n.1 : ℝ) * eigMode1D N j n =
          Real.sqrt (2 / (2 * (N : ℝ) + 1)) * ((n.1 : ℝ) * Real.sin ((n.1 : ℝ) * Y)) := fun n ↦ by
      rw [eigMode1D_of_pos N hj]
      dsimp [Y]
      rw [hj_real]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [cube1D_def]
    exact Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) (N : ℤ))
      (fun n : ℤ ↦ (n : ℝ) * Real.sin ((n : ℝ) * Y))
  have htrig := sum_mul_sin_eq_sin_div_two_mul_sq N k hk1 hkN
  dsimp only at htrig
  have hk_r1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have h2k1_pos : 0 < 2 * (k : ℝ) - 1 := by linarith
  have hY_nn : 0 ≤ Y / 2 := by
    dsimp [Y]
    positivity
  have hY_le : Y / 2 ≤ Real.pi / 2 := by
    dsimp [Y]
    rw [div_div, div_le_div_iff₀ (by positivity) two_pos]
    have hk_r : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
    nlinarith [Real.pi_pos]
  have hjordan : (2 * (k : ℝ) - 1) / (2 * (N : ℝ) + 1) ≤ Real.sin (Y / 2) := by
    have h1 := Real.mul_le_sin hY_nn hY_le
    have h2 : (2 / Real.pi) * (Y / 2) = (2 * (k : ℝ) - 1) / (2 * (N : ℝ) + 1) := by
      dsimp [Y]
      field_simp [Real.pi_pos.ne', (by positivity : (2 * (N : ℝ) + 1) ≠ 0)]
    linarith
  have hfrac_pos : 0 < (2 * (k : ℝ) - 1) / (2 * (N : ℝ) + 1) := by positivity
  have hsin_sq_ge :
      ((2 * (k : ℝ) - 1) / (2 * (N : ℝ) + 1)) ^ 2 ≤ Real.sin (Y / 2) ^ 2 := by nlinarith
  have hsin_sq_pos : 0 < 2 * Real.sin (Y / 2) ^ 2 := by nlinarith [sq_pos_of_pos hfrac_pos]
  have habs_sum :
      |∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (n : ℝ) * Real.sin ((n : ℝ) * Y)| ≤
        (2 * (N : ℝ) + 1) ^ 2 / (2 * (2 * (k : ℝ) - 1) ^ 2) := by
    rw [htrig, abs_div, abs_of_pos hsin_sq_pos]
    have hden : 2 * ((2 * (k : ℝ) - 1) / (2 * (N : ℝ) + 1)) ^ 2 ≤ 2 * Real.sin (Y / 2) ^ 2 := by
      linarith
    calc
      |Real.sin ((N : ℝ) * Y)| / (2 * Real.sin (Y / 2) ^ 2)
        ≤ 1 / (2 * Real.sin (Y / 2) ^ 2) :=
          div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hsin_sq_pos.le
      _ ≤ 1 / (2 * ((2 * (k : ℝ) - 1) / (2 * (N : ℝ) + 1)) ^ 2) :=
          one_div_le_one_div_of_le (by positivity) hden
      _ = (2 * (N : ℝ) + 1) ^ 2 / (2 * (2 * (k : ℝ) - 1) ^ 2) := by
          field_simp [(by positivity : (2 * (N : ℝ) + 1) ≠ 0), h2k1_pos.ne']
  have hsum_sq :
      (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (n : ℝ) * Real.sin ((n : ℝ) * Y)) ^ 2 ≤
        (2 * (N : ℝ) + 1) ^ 4 / (4 * (2 * (k : ℝ) - 1) ^ 4) := by
    have habs_nn : 0 ≤ |∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (n : ℝ) * Real.sin ((n : ℝ) * Y)| :=
      abs_nonneg _
    have hsq1 :
        |∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (n : ℝ) * Real.sin ((n : ℝ) * Y)| ^ 2 ≤
          ((2 * (N : ℝ) + 1) ^ 2 / (2 * (2 * (k : ℝ) - 1) ^ 2)) ^ 2 := by
      nlinarith
    rw [sq_abs] at hsq1
    calc
      (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (n : ℝ) * Real.sin ((n : ℝ) * Y)) ^ 2
        ≤ ((2 * (N : ℝ) + 1) ^ 2 / (2 * (2 * (k : ℝ) - 1) ^ 2)) ^ 2 := hsq1
      _ = (2 * (N : ℝ) + 1) ^ 4 / (4 * (2 * (k : ℝ) - 1) ^ 4) := by
          rw [div_pow, mul_pow, ← pow_mul, ← pow_mul]
          norm_num
  rw [driftCoeff1D_of_ne_zero d N hj.ne', hsum_eq]
  have hM_pos : 0 < 2 * (N : ℝ) + 1 := by positivity
  have hpref_sq :
      ((Real.sqrt (1 / (2 * (N : ℝ) + 1))) ^ (1 - (d : ℤ)) *
        Real.sqrt (2 / (2 * (N : ℝ) + 1))) ^ 2 =
      2 * (2 * (N : ℝ) + 1) ^ ((d : ℤ) - 2) := by
    rw [mul_pow, ← zpow_natCast ((Real.sqrt (1 / (2 * (N : ℝ) + 1))) ^ (1 - (d : ℤ))),
      ← zpow_mul, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / (2 * (N : ℝ) + 1))]
    have h1 :
        (Real.sqrt (1 / (2 * (N : ℝ) + 1))) ^ ((1 - (d : ℤ)) * ((2 : ℕ) : ℤ)) =
          (2 * (N : ℝ) + 1) ^ ((d : ℤ) - 1) := by
      have hsq_rt :
          (Real.sqrt (1 / (2 * (N : ℝ) + 1))) ^ ((2 : ℕ) : ℤ) = (2 * (N : ℝ) + 1)⁻¹ := by
        rw [zpow_natCast, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 / (2 * (N : ℝ) + 1)), one_div]
      rw [mul_comm (1 - (d : ℤ)), zpow_mul, hsq_rt, inv_zpow', neg_sub]
    rw [h1]
    have h2 : 2 / (2 * (N : ℝ) + 1) = 2 * (2 * (N : ℝ) + 1) ^ (-1 : ℤ) := by
      rw [zpow_neg_one, div_eq_mul_inv]
    rw [h2, mul_left_comm, ← zpow_add₀ hM_pos.ne']
    congr 2
    omega
  rw [← mul_assoc, mul_pow, hpref_sq, hj_real]
  calc
    2 * (2 * (N : ℝ) + 1) ^ ((d : ℤ) - 2) *
        (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (n : ℝ) * Real.sin ((n : ℝ) * Y)) ^ 2
      ≤ 2 * (2 * (N : ℝ) + 1) ^ ((d : ℤ) - 2) *
          ((2 * (N : ℝ) + 1) ^ 4 / (4 * (2 * (k : ℝ) - 1) ^ 4)) :=
        mul_le_mul_of_nonneg_left hsum_sq (by positivity)
    _ = (2 * (N : ℝ) + 1) ^ (((d : ℤ) - 2) + 4) / (2 * (2 * (k : ℝ) - 1) ^ 4) := by
        rw [zpow_add₀ hM_pos.ne', zpow_ofNat]
        field_simp [h2k1_pos.ne']
        ring
    _ = (2 * (N : ℝ) + 1) ^ (d + 2) / (2 * (2 * (k : ℝ) - 1) ^ 4) := by
        have hexp : ((d : ℤ) - 2) + 4 = ((d + 2 : ℕ) : ℤ) := by omega
        rw [hexp, zpow_natCast]

private lemma sum_inv_sq_le_two (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2)) ≤ 2 := by
  have hle :
      (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2)) ≤
        ∑ k ∈ Finset.Icc 1 N, (2 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    rw [div_le_iff₀ (by positivity)]
    have hrew :
        (2 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) * (k : ℝ) ^ 2 =
          2 * (k : ℝ) / ((k : ℝ) + 1) := by
      field_simp [(by positivity : (k : ℝ) ≠ 0), (by positivity : (k : ℝ) + 1 ≠ 0)]
      ring
    rw [hrew, le_div_iff₀ (by positivity)]
    linarith
  have hbij :
      (∑ k ∈ Finset.Icc 1 N, (2 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1))) =
        2 * ∑ r ∈ Finset.range N, (1 / ((r + 1 : ℕ) : ℝ) - 1 / (((r + 1) + 1 : ℕ) : ℝ)) := by
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro r hr; rw [Finset.mem_range] at hr
      exact ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rw [Finset.mem_Icc] at hk
      have hk_eq : k - 1 + 1 = k := by omega
      rw [hk_eq]
      push_cast
      ring
  rw [hbij, Finset.sum_range_sub' (fun r : ℕ ↦ (1 : ℝ) / ((r + 1 : ℕ) : ℝ)) N] at hle
  have htail : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
  simp only [zero_add, Nat.cast_one, div_one] at hle
  linarith

private def natToCube1D (N k : ℕ) : {j : ℤ // j ∈ cube1D N} :=
  if h : (k : ℤ) ∈ cube1D N then ⟨k, h⟩
  else ⟨0, (mem_cube1D_iff N 0).mpr ⟨by simp, by simp⟩⟩

private lemma natToCube1D_val_of_le {N k : ℕ} (hk : k ≤ N) :
    (natToCube1D N k).1 = (k : ℤ) := by
  have hmem : (k : ℤ) ∈ cube1D N := (mem_cube1D_iff N k).mpr ⟨by omega, by omega⟩
  rw [natToCube1D, dite_eq_left hmem]

/-- Weighted drift coefficient bound (`Lemma \ref{lemma-coef}`):
for `i : Fin d`,
`∑_{j ∈ S_N^1 \ {0}} α_j^2 λ_{j e_i} ≤ π^2 · 3^d · N^d`. -/
theorem sum_driftCoeff1D_sq_mul_eigVal_le {d : ℕ} (N : ℕ) (i : Fin d) :
    (∑ j ∈ Finset.univ.filter (fun j : {j : ℤ // j ∈ cube1D N} ↦ j.1 ≠ 0),
      driftCoeff1D d N j ^ 2 * eigVal (axisMode d N i j)) ≤
    Real.pi ^ 2 * (3 : ℝ) ^ d * (N : ℝ) ^ d := by
  rcases eq_or_ne N 0 with rfl | hN
  · have hemp :
        Finset.univ.filter (fun j : {j : ℤ // j ∈ cube1D 0} ↦ j.1 ≠ 0) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_not]
      have := (mem_cube1D_iff 0 j.1).mp j.2
      omega
    rw [hemp, Finset.sum_empty]
    positivity
  · have hpos_sum :
        (∑ j ∈ Finset.univ.filter (fun j : {j : ℤ // j ∈ cube1D N} ↦ j.1 ≠ 0),
          driftCoeff1D d N j ^ 2 * eigVal (axisMode d N i j)) =
        ∑ k ∈ Finset.Icc 1 N,
          driftCoeff1D d N (natToCube1D N k) ^ 2 * eigVal1D N (natToCube1D N k) := by
      have hneg_zero :
          (∑ j ∈ Finset.univ.filter (fun j : {j : ℤ // j ∈ cube1D N} ↦ j.1 ≠ 0),
            driftCoeff1D d N j ^ 2 * eigVal (axisMode d N i j)) =
          ∑ j ∈ Finset.univ.filter (fun j : {j : ℤ // j ∈ cube1D N} ↦ 0 < j.1),
            driftCoeff1D d N j ^ 2 * eigVal1D N j := by
        rw [← Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter (fun j : {j : ℤ // j ∈ cube1D N} ↦ j.1 ≠ 0))
          (fun j : {j : ℤ // j ∈ cube1D N} ↦ 0 < j.1)]
        have h1 :
            (∑ j ∈ (Finset.univ.filter (fun j : {j : ℤ // j ∈ cube1D N} ↦ j.1 ≠ 0)).filter
              (fun j : {j : ℤ // j ∈ cube1D N} ↦ 0 < j.1),
              driftCoeff1D d N j ^ 2 * eigVal (axisMode d N i j)) =
            ∑ j ∈ Finset.univ.filter (fun j : {j : ℤ // j ∈ cube1D N} ↦ 0 < j.1),
              driftCoeff1D d N j ^ 2 * eigVal1D N j := by
          refine Finset.sum_bij (fun j _ ↦ j) ?_ (fun _ _ _ _ h ↦ h) ?_ ?_
          · intro j hj
            rw [Finset.mem_filter] at hj ⊢
            exact ⟨Finset.mem_univ _, hj.2⟩
          · intro j hj
            have hjpos : 0 < j.1 := (Finset.mem_filter.mp hj).2
            exact ⟨j, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjpos.ne'⟩, hjpos⟩, rfl⟩
          · intro j _; rw [eigVal_axisMode]
        have h2 :
            (∑ j ∈ (Finset.univ.filter (fun j : {j : ℤ // j ∈ cube1D N} ↦ j.1 ≠ 0)).filter
              (fun j : {j : ℤ // j ∈ cube1D N} ↦ ¬ 0 < j.1),
              driftCoeff1D d N j ^ 2 * eigVal (axisMode d N i j)) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_filter, Finset.mem_filter] at hj
          have hjneg : j.1 < 0 := lt_of_le_of_ne (not_lt.mp hj.2) hj.1.2
          rw [driftCoeff1D_of_neg d N hjneg]
          ring
        rw [h1, h2, add_zero]
      rw [hneg_zero]
      refine Finset.sum_bij (fun j _ ↦ j.1.toNat) ?_ ?_ ?_ ?_
      · intro j hj
        have hjpos : 0 < j.1 := (Finset.mem_filter.mp hj).2
        have hjle : j.1 ≤ (N : ℤ) := ((mem_cube1D_iff N j.1).mp j.2).2
        rw [Finset.mem_Icc]
        omega
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 : 0 < j₁.1 := (Finset.mem_filter.mp hj₁).2
        have h2 : 0 < j₂.1 := (Finset.mem_filter.mp hj₂).2
        ext
        omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hval := natToCube1D_val_of_le hk.2
        refine ⟨natToCube1D N k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · omega
        · omega
      · intro j hj
        have hjpos : 0 < j.1 := (Finset.mem_filter.mp hj).2
        have hjle : j.1 ≤ (N : ℤ) := ((mem_cube1D_iff N j.1).mp j.2).2
        have hval := natToCube1D_val_of_le (N := N) (k := j.1.toNat) (by omega)
        have hjeq : natToCube1D N j.1.toNat = j := by ext; omega
        rw [hjeq]
    rw [hpos_sum]
    have hterm_le : ∀ k ∈ Finset.Icc 1 N,
        driftCoeff1D d N (natToCube1D N k) ^ 2 * eigVal1D N (natToCube1D N k) ≤
        (Real.pi ^ 2 / 2) * (2 * (N : ℝ) + 1) ^ d * ((1 : ℝ) / ((k : ℝ) ^ 2)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      let j : {j : ℤ // j ∈ cube1D N} := natToCube1D N k
      have hj_eq : j.1 = (k : ℤ) := natToCube1D_val_of_le hk.2
      have hj_pos : 0 < j.1 := by omega
      have hα := driftCoeff1D_sq_le d N hj_pos
      have heig := eigVal1D_le_sq_of_pos N hj_pos
      have hj_cast : (j.1 : ℝ) = (k : ℝ) := by rw [hj_eq]; norm_cast
      rw [hj_cast] at hα heig
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
      have h2k1 : (k : ℝ) ≤ 2 * (k : ℝ) - 1 := by linarith
      have h2k1_pos : 0 < 2 * (k : ℝ) - 1 := by linarith
      have hk_pos : 0 < (k : ℝ) := by linarith
      have hM_pos : 0 < 2 * (N : ℝ) + 1 := by positivity
      calc
        driftCoeff1D d N j ^ 2 * eigVal1D N j
          ≤ ((2 * (N : ℝ) + 1) ^ (d + 2) / (2 * (2 * (k : ℝ) - 1) ^ 4)) *
              (((2 * (k : ℝ) - 1) * Real.pi) / (2 * (N : ℝ) + 1)) ^ 2 :=
            mul_le_mul hα heig (eigVal1D_nonneg N j) (by positivity)
        _ = (Real.pi ^ 2 / 2) * (2 * (N : ℝ) + 1) ^ d * ((1 : ℝ) / ((2 * (k : ℝ) - 1) ^ 2)) := by
            rw [pow_add, div_pow, mul_pow]
            have h2k1_pow :
                (2 * (k : ℝ) - 1) ^ 4 = (2 * (k : ℝ) - 1) ^ 2 * (2 * (k : ℝ) - 1) ^ 2 := by ring
            rw [h2k1_pow]
            field_simp [hM_pos.ne', h2k1_pos.ne']
        _ ≤ (Real.pi ^ 2 / 2) * (2 * (N : ℝ) + 1) ^ d * ((1 : ℝ) / ((k : ℝ) ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact one_div_le_one_div_of_le (sq_pos_of_pos hk_pos) (by nlinarith)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    have h2N1 : 2 * (N : ℝ) + 1 ≤ 3 * (N : ℝ) := by linarith
    have hpow3 : (2 * (N : ℝ) + 1) ^ d ≤ (3 : ℝ) ^ d * (N : ℝ) ^ d := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h2N1 d
    calc
      (∑ k ∈ Finset.Icc 1 N,
        driftCoeff1D d N (natToCube1D N k) ^ 2 * eigVal1D N (natToCube1D N k))
        ≤ ∑ k ∈ Finset.Icc 1 N,
            (Real.pi ^ 2 / 2) * (2 * (N : ℝ) + 1) ^ d * ((1 : ℝ) / ((k : ℝ) ^ 2)) :=
          Finset.sum_le_sum hterm_le
      _ = (Real.pi ^ 2 / 2) * (2 * (N : ℝ) + 1) ^ d *
            ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2) := by
          rw [← Finset.mul_sum]
      _ ≤ (Real.pi ^ 2 / 2) * (2 * (N : ℝ) + 1) ^ d * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_le_two N) (by positivity)
      _ = Real.pi ^ 2 * (2 * (N : ℝ) + 1) ^ d := by ring
      _ ≤ Real.pi ^ 2 * ((3 : ℝ) ^ d * (N : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_left hpow3 (sq_nonneg _)
      _ = Real.pi ^ 2 * (3 : ℝ) ^ d * (N : ℝ) ^ d := by ring

end DriftCoefficientBounds

end Papers.arxiv_2112_13007
