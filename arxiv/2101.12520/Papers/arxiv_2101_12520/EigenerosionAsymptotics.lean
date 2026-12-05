module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Pandolfi, Kerstin Weinberg, Michael
   Ortiz, "A comparative accuracy and convergence study of eigenerosion and phase-field models
   of fracture", arXiv:2101.12520, https://arxiv.org/abs/2101.12520, DOI:
   https://doi.org/10.1016/j.cma.2021.114078. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_12520.DiscreteEigenerosion
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.NhdsWithin

import Mathlib.Analysis.Asymptotics.Basic

/-!
# Discrete Eigenerosion Asymptotics and Richardson Extrapolation

Formalization of Section 4.1 (second part: Sections 4.1.4--4.1.5) of Pandolfi, Weinberg, and Ortiz
(`arXiv:2101.12520v1`, `eigenphase.tex`, lines 539--590):

1. **Mesh-size asymptotics as $h \to 0^+$ (`\ref{bLcx58}`, `\ref{n4gbEW}`)**:
   pointwise lower and upper bounds on $\epsilon_h - \sqrt{2ah/\pi}$ and the unit-energy residual,
   `eeOptimalEps a h - √(2ah/π) = O(h^(3/2))`, and
   `eeOptimalInelasticEnergy Gc a h - (Gc * 2a + Gc * √(2πah)) = O(h)` along `𝓝[>] 0`, together
   with sharpness `not_isBigO_eeOptimalInelasticEnergy_sub_id` showing the unextrapolated error is
   not `O(h)` when `Gc > 0` and `a > 0`.
2. **Richardson extrapolation (`\ref{PkaeWY}`, `\ref{vkyd5G}`, `\ref{richardson}`)**:
   extrapolation weight `richardsonWeight = √2 / (√2 - 1)`, exact algebraic expansion of
   `eeREInelasticEnergy Gc a h` in terms of `⌈2a/h⌉` and `⌈a/h⌉`, cancellation of the leading
   `O(h^(1/2))` error term, first-order convergence
   `eeREInelasticEnergy Gc a h - Gc * (2 * a) = O(h)` as `h → 0⁺`, and unit-parameter non-vacuity
   witness `eeREInelasticEnergy_unit_witness`.

All results are proved under standard Lean axioms.

## Source correspondence

- `eigenphase.tex`, Section 4.1 (lines 539--590):
  - Eq. `\ref{bLcx58}`: `eeOptimalEps_sub_leading_nonneg`, `eeOptimalEps_sub_leading_le`,
    `isBigO_eeOptimalEps_sub`.
  - Eq. `\ref{n4gbEW}`: `eeOptimalInelasticEnergy_unit_sub_leading_nonneg`,
    `eeOptimalInelasticEnergy_unit_sub_leading_le`, `isBigO_eeOptimalInelasticEnergy_sub`,
    `not_isBigO_eeOptimalInelasticEnergy_sub_id`.
  - Eqs. `\ref{PkaeWY}`, `\ref{vkyd5G}`, and `\ref{richardson}` (and lines 569--574):
    `richardsonWeight`, `richardsonWeight_pos`, `one_sub_richardsonWeight`,
    `richardsonWeight_cancel`, `eeREInelasticEnergy`, `eeREInelasticEnergy_eq`,
    `eeREInelasticEnergy_sub_limit_eq`, `isBigO_eeREInelasticEnergy_sub`,
    `eeREInelasticEnergy_unit_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_12520

open Asymptotics Filter Set
open scoped Topology

/-! ### 4. Mesh-Size Asymptotics as $h \to 0^+$ -/

section MeshAsymptotics

private lemma mul_sqrt_of_nonneg {x y : ℝ} (hx : 0 ≤ x) :
    x * Real.sqrt y = Real.sqrt (x ^ 2 * y) := by
  rw [Real.sqrt_mul (sq_nonneg x) y, Real.sqrt_sq hx]

private lemma eeOptimalEps_eq_sqrt {a h : ℝ} (hh : 0 ≤ h) :
    eeOptimalEps a h = Real.sqrt ((erodedCellCount a h : ℝ) * h ^ 2 / Real.pi) := by
  rw [eeOptimalEps_def, mul_sqrt_of_nonneg hh]
  congr 1
  ring

/-- Nonnegativity of the discretization excess $\epsilon_h - \sqrt{2ah/\pi}$ for $a \ge 0$ and
$h > 0$. -/
theorem eeOptimalEps_sub_leading_nonneg {a h : ℝ} (ha : 0 ≤ a) (hh : 0 < h) :
    0 ≤ eeOptimalEps a h - Real.sqrt (2 * a * h / Real.pi) := by
  rw [sub_nonneg, ← sq_le_sq₀ (Real.sqrt_nonneg _) (eeOptimalEps_nonneg a hh.le),
    Real.sq_sqrt (by positivity), eeOptimalEps_def, mul_pow, Real.sq_sqrt (by positivity)]
  have hceil := two_mul_div_le_erodedCellCount a h
  have hmul : 2 * a * h ≤ h ^ 2 * (erodedCellCount a h : ℝ) := by
    have h1 : (2 * a / h) * h ^ 2 ≤ (erodedCellCount a h : ℝ) * h ^ 2 :=
      mul_le_mul_of_nonneg_right hceil (sq_nonneg h)
    have h2 : (2 * a / h) * h ^ 2 = 2 * a * h := by
      field_simp [hh.ne']
    linarith
  calc
    2 * a * h / Real.pi ≤ h ^ 2 * (erodedCellCount a h : ℝ) / Real.pi :=
      div_le_div_of_nonneg_right hmul Real.pi_nonneg
    _ = h ^ 2 * ((erodedCellCount a h : ℝ) / Real.pi) := by ring

/-- Pointwise upper bound $\epsilon_h - \sqrt{2ah/\pi} \le C_a h^{3/2}$ valid for all $a > 0$
and $h > 0$, with $C_a = (2\pi \sqrt{2a/\pi})^{-1}$. -/
theorem eeOptimalEps_sub_leading_le {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    eeOptimalEps a h - Real.sqrt (2 * a * h / Real.pi) ≤
      (1 / (2 * Real.pi * Real.sqrt (2 * a / Real.pi))) * h ^ ((3 : ℝ) / 2) := by
  let A : ℝ := Real.sqrt ((erodedCellCount a h : ℝ) * h ^ 2 / Real.pi)
  let B : ℝ := Real.sqrt (2 * a * h / Real.pi)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (by positivity)
  have hAB_le : B ≤ A := by
    have h0 := eeOptimalEps_sub_leading_nonneg ha.le hh
    rw [eeOptimalEps_eq_sqrt hh.le] at h0
    linarith
  have hAB_pos : 0 < A + B := by linarith
  have hsqA : A ^ 2 = (erodedCellCount a h : ℝ) * h ^ 2 / Real.pi :=
    Real.sq_sqrt (by positivity)
  have hsqB : B ^ 2 = 2 * a * h / Real.pi :=
    Real.sq_sqrt (by positivity)
  have hnum_le : A ^ 2 - B ^ 2 ≤ h ^ 2 / Real.pi := by
    rw [hsqA, hsqB]
    have hceil := erodedCellCount_lt_two_mul_div_add_one ha.le hh.le
    have hmul : (erodedCellCount a h : ℝ) * h ^ 2 ≤ 2 * a * h + h ^ 2 := by
      have h1 : (erodedCellCount a h : ℝ) * h ^ 2 ≤ (2 * a / h + 1) * h ^ 2 :=
        mul_le_mul_of_nonneg_right hceil.le (sq_nonneg h)
      have h2 : (2 * a / h + 1) * h ^ 2 = 2 * a * h + h ^ 2 := by
        field_simp [hh.ne']
      linarith
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hpi.le
  have hden_ge : 2 * Real.sqrt (2 * a / Real.pi) * Real.sqrt h ≤ A + B := by
    have hB_fac : B = Real.sqrt (2 * a / Real.pi) * Real.sqrt h := by
      dsimp [B]
      rw [show 2 * a * h / Real.pi = (2 * a / Real.pi) * h by ring,
        Real.sqrt_mul (by positivity)]
    linarith
  have hrpow : h ^ ((3 : ℝ) / 2) = h * Real.sqrt h := by
    have hsplit : ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) := by norm_num
    rw [hsplit, Real.rpow_add hh, Real.rpow_one, Real.sqrt_eq_rpow]
  have hquot :
      (h ^ 2 / Real.pi) / (2 * Real.sqrt (2 * a / Real.pi) * Real.sqrt h) =
        (1 / (2 * Real.pi * Real.sqrt (2 * a / Real.pi))) * h ^ ((3 : ℝ) / 2) := by
    have hsqrt_a : Real.sqrt (2 * a / Real.pi) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (by positivity)
    have hsqrt_h : Real.sqrt h ≠ 0 := Real.sqrt_ne_zero'.mpr hh
    have hsq_h : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh.le
    rw [hrpow]
    calc
      (h ^ 2 / Real.pi) / (2 * Real.sqrt (2 * a / Real.pi) * Real.sqrt h)
        = ((Real.sqrt h ^ 2) ^ 2 / Real.pi) /
            (2 * Real.sqrt (2 * a / Real.pi) * Real.sqrt h) := by rw [hsq_h]
      _ = (1 / (2 * Real.pi * Real.sqrt (2 * a / Real.pi))) * (Real.sqrt h ^ 2 * Real.sqrt h) := by
          field_simp [hpi.ne', hsqrt_a, hsqrt_h]
      _ = (1 / (2 * Real.pi * Real.sqrt (2 * a / Real.pi))) * (h * Real.sqrt h) := by rw [hsq_h]
  rw [eeOptimalEps_eq_sqrt hh.le]
  change A - B ≤ _
  calc
    A - B = (A ^ 2 - B ^ 2) / (A + B) := by
      field_simp [hAB_pos.ne']
      ring
    _ ≤ (h ^ 2 / Real.pi) / (A + B) :=
      div_le_div_of_nonneg_right hnum_le hAB_pos.le
    _ ≤ (h ^ 2 / Real.pi) / (2 * Real.sqrt (2 * a / Real.pi) * Real.sqrt h) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    _ = (1 / (2 * Real.pi * Real.sqrt (2 * a / Real.pi))) * h ^ ((3 : ℝ) / 2) := hquot

/-- **Asymptotic expansion of the optimal length parameter $\epsilon_h$ (`\ref{bLcx58}`)**:
for $a > 0$,
$$\epsilon_h - \sqrt{\frac{2 a h}{\pi}} = O(h^{3/2}) \quad (h \to 0^+).$$ -/
theorem isBigO_eeOptimalEps_sub {a : ℝ} (ha : 0 < a) :
    (fun h ↦ eeOptimalEps a h - Real.sqrt (2 * a * h / Real.pi)) =O[𝓝[>] (0 : ℝ)]
      (fun h ↦ h ^ ((3 : ℝ) / 2)) := by
  refine IsBigO.of_bound (1 / (2 * Real.pi * Real.sqrt (2 * a / Real.pi))) ?_
  refine eventually_nhdsWithin_of_forall fun h hh ↦ ?_
  rw [mem_Ioi] at hh
  have h0 := eeOptimalEps_sub_leading_nonneg ha.le hh
  have h1 := eeOptimalEps_sub_leading_le ha hh
  have hrhs : 0 ≤ h ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hh.le _
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg hrhs]
  exact h1

/-- Nonnegativity of the scaled energy residual
$h + \lceil 2a/h \rceil h - 2a + h\sqrt{\pi \lceil 2a/h \rceil} - \sqrt{2\pi a h}$
for $a \ge 0$ and $h > 0$. -/
theorem eeOptimalInelasticEnergy_unit_sub_leading_nonneg {a h : ℝ} (ha : 0 ≤ a) (hh : 0 < h) :
    0 ≤ h * (1 + (erodedCellCount a h : ℝ) + Real.sqrt (Real.pi * (erodedCellCount a h : ℝ))) -
      (2 * a + Real.sqrt (2 * Real.pi * a * h)) := by
  have hceil := two_mul_div_le_erodedCellCount a h
  have hmul : 2 * a ≤ (erodedCellCount a h : ℝ) * h := by
    have h1 : (2 * a / h) * h ≤ (erodedCellCount a h : ℝ) * h :=
      mul_le_mul_of_nonneg_right hceil hh.le
    have h2 : (2 * a / h) * h = 2 * a := div_mul_cancel₀ _ hh.ne'
    linarith
  have hsqrt :
      Real.sqrt (2 * Real.pi * a * h) ≤ h * Real.sqrt (Real.pi * (erodedCellCount a h : ℝ)) := by
    rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity), Real.sq_sqrt (by positivity),
      mul_pow, Real.sq_sqrt (by positivity)]
    calc
      2 * Real.pi * a * h = Real.pi * (2 * a) * h := by ring
      _ ≤ Real.pi * ((erodedCellCount a h : ℝ) * h) * h := by gcongr
      _ = h ^ 2 * (Real.pi * (erodedCellCount a h : ℝ)) := by ring
  linarith

/-- Pointwise upper bound on the unit-fracture-energy residual for $a > 0$ and $0 < h \le 1$:
$$h\bigl(1 + \lceil 2a/h \rceil + \sqrt{\pi \lceil 2a/h \rceil}\bigr) -
\bigl(2a + \sqrt{2\pi a h}\bigr) \le \left(2 + \frac{\pi}{2\sqrt{2\pi a}}\right) h.$$ -/
theorem eeOptimalInelasticEnergy_unit_sub_leading_le {a h : ℝ} (ha : 0 < a) (hh0 : 0 < h)
    (hh1 : h ≤ 1) :
    h * (1 + (erodedCellCount a h : ℝ) + Real.sqrt (Real.pi * (erodedCellCount a h : ℝ))) -
        (2 * a + Real.sqrt (2 * Real.pi * a * h)) ≤
      (2 + Real.pi / (2 * Real.sqrt (2 * Real.pi * a))) * h := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hN : (0 : ℝ) ≤ (erodedCellCount a h : ℝ) := Nat.cast_nonneg _
  have hceil_lt := erodedCellCount_lt_two_mul_div_add_one ha.le hh0.le
  have hceil_le := two_mul_div_le_erodedCellCount a h
  have hlin_upper : (erodedCellCount a h : ℝ) * h ≤ 2 * a + h := by
    have h1 : (erodedCellCount a h : ℝ) * h ≤ (2 * a / h + 1) * h :=
      mul_le_mul_of_nonneg_right hceil_lt.le hh0.le
    have h2 : (2 * a / h + 1) * h = 2 * a + h := by
      field_simp [hh0.ne']
    linarith
  have hlin_lower : 2 * a ≤ (erodedCellCount a h : ℝ) * h := by
    have h1 : (2 * a / h) * h ≤ (erodedCellCount a h : ℝ) * h :=
      mul_le_mul_of_nonneg_right hceil_le hh0.le
    have h2 : (2 * a / h) * h = 2 * a := div_mul_cancel₀ _ hh0.ne'
    linarith
  let U : ℝ := Real.sqrt (h ^ 2 * (Real.pi * (erodedCellCount a h : ℝ)))
  let V : ℝ := Real.sqrt (2 * Real.pi * a * h)
  have hU_eq : h * Real.sqrt (Real.pi * (erodedCellCount a h : ℝ)) = U :=
    mul_sqrt_of_nonneg hh0.le
  have hV_pos : 0 < V := Real.sqrt_pos.mpr (by positivity)
  have hVU_le : V ≤ U := by
    apply Real.sqrt_le_sqrt
    calc
      2 * Real.pi * a * h = Real.pi * (2 * a) * h := by ring
      _ ≤ Real.pi * ((erodedCellCount a h : ℝ) * h) * h := by gcongr
      _ = h ^ 2 * (Real.pi * (erodedCellCount a h : ℝ)) := by ring
  have hUV_pos : 0 < U + V := by linarith
  have hsqU : U ^ 2 = h ^ 2 * (Real.pi * (erodedCellCount a h : ℝ)) :=
    Real.sq_sqrt (by positivity)
  have hsqV : V ^ 2 = 2 * Real.pi * a * h := Real.sq_sqrt (by positivity)
  have hnum_le : U ^ 2 - V ^ 2 ≤ Real.pi * h ^ 2 := by
    rw [hsqU, hsqV]
    have hdiff_eq :
        h ^ 2 * (Real.pi * (erodedCellCount a h : ℝ)) - 2 * Real.pi * a * h =
          Real.pi * h * ((erodedCellCount a h : ℝ) * h - 2 * a) := by ring
    rw [hdiff_eq]
    have h1 : (erodedCellCount a h : ℝ) * h - 2 * a ≤ h := by linarith
    calc
      Real.pi * h * ((erodedCellCount a h : ℝ) * h - 2 * a) ≤ Real.pi * h * h := by gcongr
      _ = Real.pi * h ^ 2 := by ring
  have hV_fac : V = Real.sqrt (2 * Real.pi * a) * Real.sqrt h := by
    dsimp [V]
    rw [Real.sqrt_mul (by positivity)]
  have hsqrt_h_le : Real.sqrt h ≤ 1 := by
    calc
      Real.sqrt h ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hh1
      _ = 1 := Real.sqrt_one
  have hUV_diff :
      U - V ≤ (Real.pi / (2 * Real.sqrt (2 * Real.pi * a))) * h := by
    have hsqrt_a : Real.sqrt (2 * Real.pi * a) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (by positivity)
    have hsqrt_h_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh0
    have hquot_eq :
        (Real.pi * h ^ 2) / (2 * Real.sqrt (2 * Real.pi * a) * Real.sqrt h) =
          (Real.pi / (2 * Real.sqrt (2 * Real.pi * a))) * Real.sqrt h * h := by
      have hsqh : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh0.le
      calc
        (Real.pi * h ^ 2) / (2 * Real.sqrt (2 * Real.pi * a) * Real.sqrt h)
          = (Real.pi * (Real.sqrt h ^ 2) * h) /
              (2 * Real.sqrt (2 * Real.pi * a) * Real.sqrt h) := by
              rw [hsqh]
              ring
        _ = (Real.pi / (2 * Real.sqrt (2 * Real.pi * a))) * Real.sqrt h * h := by
            field_simp [hsqrt_a, hsqrt_h_pos.ne']
    calc
      U - V = (U ^ 2 - V ^ 2) / (U + V) := by
        field_simp [hUV_pos.ne']
        ring
      _ ≤ (Real.pi * h ^ 2) / (U + V) :=
        div_le_div_of_nonneg_right hnum_le hUV_pos.le
      _ ≤ (Real.pi * h ^ 2) / (2 * Real.sqrt (2 * Real.pi * a) * Real.sqrt h) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        linarith
      _ = (Real.pi / (2 * Real.sqrt (2 * Real.pi * a))) * Real.sqrt h * h := hquot_eq
      _ ≤ (Real.pi / (2 * Real.sqrt (2 * Real.pi * a))) * 1 * h := by gcongr
      _ = (Real.pi / (2 * Real.sqrt (2 * Real.pi * a))) * h := by ring
  have hexp :
      h * (1 + (erodedCellCount a h : ℝ) + Real.sqrt (Real.pi * (erodedCellCount a h : ℝ))) =
        h + (erodedCellCount a h : ℝ) * h + U := by
    rw [mul_add, mul_add, hU_eq]
    ring
  rw [hexp]
  change h + (erodedCellCount a h : ℝ) * h + U - (2 * a + V) ≤ _
  linarith

/-- **Asymptotic expansion of the optimal discrete eigenerosion inelastic energy
(`\ref{n4gbEW}`)**: for $a > 0$,
$$E_{\mathrm{EE},h}^i - \bigl(2 G_c a + G_c \sqrt{2\pi a h}\bigr) = O(h)
\quad (h \to 0^+).$$ -/
theorem isBigO_eeOptimalInelasticEnergy_sub (Gc : ℝ) {a : ℝ} (ha : 0 < a) :
    (fun h ↦ eeOptimalInelasticEnergy Gc a h -
      (Gc * (2 * a) + Gc * Real.sqrt (2 * Real.pi * a * h))) =O[𝓝[>] (0 : ℝ)] id := by
  let C : ℝ := |Gc| * (2 + Real.pi / (2 * Real.sqrt (2 * Real.pi * a)))
  refine IsBigO.of_bound C ?_
  have hmem : Metric.ball (0 : ℝ) 1 ∩ Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
    (inter_comm _ _) ▸
      inter_mem_nhdsWithin (Ioi (0 : ℝ)) (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
  refine Filter.Eventually.mono hmem fun h hh ↦ ?_
  rcases hh with ⟨hball, hh0⟩
  rw [mem_Ioi] at hh0
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh0] at hball
  have hfac :
      eeOptimalInelasticEnergy Gc a h -
        (Gc * (2 * a) + Gc * Real.sqrt (2 * Real.pi * a * h)) =
      Gc * (h * (1 + (erodedCellCount a h : ℝ) +
        Real.sqrt (Real.pi * (erodedCellCount a h : ℝ))) -
        (2 * a + Real.sqrt (2 * Real.pi * a * h))) := by
    rw [eeOptimalInelasticEnergy_def]
    ring
  have h0 := eeOptimalInelasticEnergy_unit_sub_leading_nonneg ha.le hh0
  have h1 := eeOptimalInelasticEnergy_unit_sub_leading_le ha hh0 hball.le
  rw [hfac, Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (by simpa using hh0.le),
    abs_of_nonneg h0]
  dsimp [C, id]
  calc
    |Gc| *
        (h * (1 + (erodedCellCount a h : ℝ) + Real.sqrt (Real.pi * (erodedCellCount a h : ℝ))) -
          (2 * a + Real.sqrt (2 * Real.pi * a * h)))
      ≤ |Gc| * ((2 + Real.pi / (2 * Real.sqrt (2 * Real.pi * a))) * h) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg Gc)
    _ = |Gc| * (2 + Real.pi / (2 * Real.sqrt (2 * Real.pi * a))) * h := by ring

/-- **Sharpness of the $O(h^{1/2})$ convergence rate**: for $G_c > 0$ and $a > 0$, the
unextrapolated optimal eigenerosion inelastic energy error
$E_{\mathrm{EE},h}^i - 2 G_c a$ is **not** $O(h)$ as $h \to 0^+$. -/
theorem not_isBigO_eeOptimalInelasticEnergy_sub_id {Gc a : ℝ} (hGc : 0 < Gc) (ha : 0 < a) :
    ¬ ((fun h ↦ eeOptimalInelasticEnergy Gc a h - Gc * (2 * a)) =O[𝓝[>] (0 : ℝ)] id) := by
  intro hO
  rcases hO.bound with ⟨C, hEv⟩
  have hC_pos : 0 < max C 0 + 1 := by linarith [le_max_right C 0]
  rcases (Metric.nhdsWithin_basis_ball).eventually_iff.mp hEv with ⟨δ, hδ_pos, hball⟩
  let K : ℝ := Gc * Real.sqrt (2 * Real.pi * a)
  have hK_pos : 0 < K := by
    dsimp [K]
    exact mul_pos hGc (Real.sqrt_pos.mpr (by positivity))
  let M : ℝ := max C 0 + 1
  let h : ℝ := min (δ / 2) ((K / M) ^ 2 / 2)
  have hh_pos : 0 < h := by
    dsimp [h]
    exact lt_min (by linarith) (by positivity)
  have hh_lt_δ : h < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hh_lt_sq : h < (K / M) ^ 2 :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith [sq_pos_of_pos (div_pos hK_pos hC_pos)])
  have hbound := hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh_pos]
    exact hh_lt_δ, hh_pos⟩
  have hunit_ge :
      Real.sqrt (2 * Real.pi * a * h) ≤
        h * (1 + (erodedCellCount a h : ℝ) + Real.sqrt (Real.pi * (erodedCellCount a h : ℝ))) -
          2 * a := by
    have h0 := eeOptimalInelasticEnergy_unit_sub_leading_nonneg ha.le hh_pos
    linarith
  have herr_ge : K * Real.sqrt h ≤ eeOptimalInelasticEnergy Gc a h - Gc * (2 * a) := by
    have hfac :
        eeOptimalInelasticEnergy Gc a h - Gc * (2 * a) =
          Gc * (h * (1 + (erodedCellCount a h : ℝ) +
            Real.sqrt (Real.pi * (erodedCellCount a h : ℝ))) - 2 * a) := by
      rw [eeOptimalInelasticEnergy_def]
      ring
    have hK_eq : K * Real.sqrt h = Gc * Real.sqrt (2 * Real.pi * a * h) := by
      dsimp [K]
      rw [show 2 * Real.pi * a * h = (2 * Real.pi * a) * h by ring,
        Real.sqrt_mul (show 0 ≤ 2 * Real.pi * a by positivity) h, mul_assoc]
    rw [hfac, hK_eq]
    exact mul_le_mul_of_nonneg_left hunit_ge hGc.le
  have herr_nonneg : 0 ≤ eeOptimalInelasticEnergy Gc a h - Gc * (2 * a) :=
    le_trans (by positivity) herr_ge
  rw [Real.norm_of_nonneg herr_nonneg, id, Real.norm_of_nonneg hh_pos.le] at hbound
  have hsqrt_lt : Real.sqrt h < K / M := by
    rw [← Real.sqrt_sq (div_nonneg hK_pos.le hC_pos.le)]
    exact Real.sqrt_lt_sqrt hh_pos.le hh_lt_sq
  have hM_mul : M * h < K * Real.sqrt h := by
    have h1 : Real.sqrt h * M < K := (lt_div_iff₀ hC_pos).mp hsqrt_lt
    have hsqh : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh_pos.le
    calc
      M * h = (Real.sqrt h * M) * Real.sqrt h := by
        calc
          M * h = M * Real.sqrt h ^ 2 := by rw [hsqh]
          _ = (Real.sqrt h * M) * Real.sqrt h := by ring
      _ < K * Real.sqrt h :=
        mul_lt_mul_of_pos_right h1 (Real.sqrt_pos.mpr hh_pos)
  have hC_le_M : C * h < M * h := by
    dsimp [M]
    nlinarith [le_max_left C 0]
  linarith

end MeshAsymptotics

/-! ### 5. Richardson Extrapolation and First-Order Convergence -/

section RichardsonExtrapolation

private lemma sqrt_two_gt_one : (1 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one one_lt_two

private lemma sqrt_two_sub_one_pos : 0 < Real.sqrt 2 - 1 :=
  sub_pos.mpr sqrt_two_gt_one

private lemma sqrt_two_sub_one_ne_zero : Real.sqrt 2 - 1 ≠ 0 :=
  sqrt_two_sub_one_pos.ne'

/-- Richardson extrapolation weight eliminating the leading $O(h^{1/2})$ error term between
mesh sizes $h$ and $2h$ (`\ref{vkyd5G}`):
$$\lambda = \frac{\sqrt{2}}{\sqrt{2} - 1}.$$ -/
noncomputable def richardsonWeight : ℝ :=
  Real.sqrt 2 / (Real.sqrt 2 - 1)

/-- Definitional unfolding of `richardsonWeight`. -/
theorem richardsonWeight_def : richardsonWeight = Real.sqrt 2 / (Real.sqrt 2 - 1) := by
  rfl

/-- Positivity of `richardsonWeight`. -/
theorem richardsonWeight_pos : 0 < richardsonWeight := by
  rw [richardsonWeight_def]
  exact div_pos (Real.sqrt_pos.mpr two_pos) sqrt_two_sub_one_pos

/-- Complementary Richardson weight $1 - \lambda = -(1 + \sqrt{2})$ appearing in
`\ref{richardson}`. -/
theorem one_sub_richardsonWeight : 1 - richardsonWeight = -(1 + Real.sqrt 2) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  rw [richardsonWeight_def, one_sub_div sqrt_two_sub_one_ne_zero]
  field_simp [sqrt_two_sub_one_ne_zero]
  nlinarith

/-- Exact cancellation identity $\lambda + (1 - \lambda)\sqrt{2} = 0$ eliminating the
$O(h^{1/2})$ leading error term in Richardson extrapolation. -/
theorem richardsonWeight_cancel :
    richardsonWeight + (1 - richardsonWeight) * Real.sqrt 2 = 0 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hs3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc
      Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [hs2]
  rw [one_sub_richardsonWeight, richardsonWeight_def]
  field_simp [sqrt_two_sub_one_ne_zero]
  ring_nf
  nlinarith

/-- Richardson-extrapolated discrete eigenerosion inelastic energy combining mesh sizes $h$ and
$2h$ (`\ref{PkaeWY}`):
$$E_{\mathrm{EE+RE},h}^i = \lambda E_{\mathrm{EE},h}^i + (1 - \lambda) E_{\mathrm{EE},2h}^i.$$ -/
noncomputable def eeREInelasticEnergy (Gc a h : ℝ) : ℝ :=
  richardsonWeight * eeOptimalInelasticEnergy Gc a h +
    (1 - richardsonWeight) * eeOptimalInelasticEnergy Gc a (2 * h)

/-- Definitional unfolding of `eeREInelasticEnergy`. -/
theorem eeREInelasticEnergy_def (Gc a h : ℝ) :
    eeREInelasticEnergy Gc a h =
      richardsonWeight * eeOptimalInelasticEnergy Gc a h +
        (1 - richardsonWeight) * eeOptimalInelasticEnergy Gc a (2 * h) := by
  rfl

/-- Explicit formula for the Richardson-extrapolated inelastic energy (`\ref{richardson}`):
$$E_{\mathrm{EE+RE},h}^i = \frac{\sqrt{2}}{\sqrt{2}-1} G_c h
\bigl(1 + \lceil 2a/h \rceil + \sqrt{\pi \lceil 2a/h \rceil}\bigr) -
(1 + \sqrt{2}) G_c (2h) \bigl(1 + \lceil a/h \rceil + \sqrt{\pi \lceil a/h \rceil}\bigr).$$ -/
theorem eeREInelasticEnergy_eq (Gc a h : ℝ) :
    eeREInelasticEnergy Gc a h =
      (Real.sqrt 2 / (Real.sqrt 2 - 1)) * Gc * h *
          (1 + (erodedCellCount a h : ℝ) + Real.sqrt (Real.pi * (erodedCellCount a h : ℝ))) -
        (1 + Real.sqrt 2) * Gc * (2 * h) *
          (1 + (Nat.ceil (a / h) : ℝ) + Real.sqrt (Real.pi * (Nat.ceil (a / h) : ℝ))) := by
  rw [eeREInelasticEnergy_def, one_sub_richardsonWeight, richardsonWeight_def,
    eeOptimalInelasticEnergy_def, eeOptimalInelasticEnergy_def, erodedCellCount_two_mul]
  ring

/-- Exact decomposition of the Richardson-extrapolated energy error into a linear combination of
the $h$-mesh and $2h$-mesh asymptotic remainders. -/
theorem eeREInelasticEnergy_sub_limit_eq (Gc a h : ℝ) :
    eeREInelasticEnergy Gc a h - Gc * (2 * a) =
      richardsonWeight *
          (eeOptimalInelasticEnergy Gc a h -
            (Gc * (2 * a) + Gc * Real.sqrt (2 * Real.pi * a * h))) +
        (1 - richardsonWeight) *
          (eeOptimalInelasticEnergy Gc a (2 * h) -
            (Gc * (2 * a) + Gc * Real.sqrt (2 * Real.pi * a * (2 * h)))) := by
  have hsqrt2 :
      Real.sqrt (2 * Real.pi * a * (2 * h)) =
        Real.sqrt 2 * Real.sqrt (2 * Real.pi * a * h) := by
    rw [show 2 * Real.pi * a * (2 * h) = 2 * (2 * Real.pi * a * h) by ring,
      Real.sqrt_mul two_pos.le]
  have hcancel :
      richardsonWeight * (Gc * (2 * a) + Gc * Real.sqrt (2 * Real.pi * a * h)) +
        (1 - richardsonWeight) * (Gc * (2 * a) + Gc * Real.sqrt (2 * Real.pi * a * (2 * h))) =
      Gc * (2 * a) := by
    rw [hsqrt2]
    have hgroup :
        richardsonWeight * (Gc * (2 * a) + Gc * Real.sqrt (2 * Real.pi * a * h)) +
          (1 - richardsonWeight) *
            (Gc * (2 * a) + Gc * (Real.sqrt 2 * Real.sqrt (2 * Real.pi * a * h))) =
        Gc * (2 * a) +
          (richardsonWeight + (1 - richardsonWeight) * Real.sqrt 2) *
            (Gc * Real.sqrt (2 * Real.pi * a * h)) := by
      ring
    rw [hgroup, richardsonWeight_cancel]
    ring
  rw [eeREInelasticEnergy_def]
  linarith

/-- **First-order convergence of Richardson-extrapolated discrete eigenerosion**
(`eigenphase.tex`, lines 569--574): for $a > 0$,
$$E_{\mathrm{EE+RE},h}^i - 2 G_c a = O(h) \quad (h \to 0^+).$$ -/
theorem isBigO_eeREInelasticEnergy_sub (Gc : ℝ) {a : ℝ} (ha : 0 < a) :
    (fun h ↦ eeREInelasticEnergy Gc a h - Gc * (2 * a)) =O[𝓝[>] (0 : ℝ)] id := by
  let R : ℝ → ℝ := fun h ↦
    eeOptimalInelasticEnergy Gc a h - (Gc * (2 * a) + Gc * Real.sqrt (2 * Real.pi * a * h))
  have hR1 : R =O[𝓝[>] (0 : ℝ)] id := isBigO_eeOptimalInelasticEnergy_sub Gc ha
  have htend : Tendsto (fun h : ℝ ↦ 2 * h) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun h hh ↦ ?_⟩
    · have hcont : Tendsto (fun h : ℝ ↦ 2 * h) (𝓝 0) (𝓝 (2 * 0)) :=
        ((continuous_id : Continuous (fun x : ℝ ↦ x)).const_smul (2 : ℝ)).tendsto 0
      rw [mul_zero] at hcont
      exact hcont.mono_left nhdsWithin_le_nhds
    · rw [mem_Ioi] at hh ⊢
      linarith
  have hR2_comp : (fun h ↦ R (2 * h)) =O[𝓝[>] (0 : ℝ)] (fun h ↦ 2 * h) :=
    hR1.comp_tendsto htend
  have htwo_id : (fun h : ℝ ↦ 2 * h) =O[𝓝[>] (0 : ℝ)] id :=
    (isBigO_refl id (𝓝[>] (0 : ℝ))).const_mul_left 2
  have hR2 : (fun h ↦ R (2 * h)) =O[𝓝[>] (0 : ℝ)] id := hR2_comp.trans htwo_id
  have hcomb :
      (fun h ↦ richardsonWeight * R h + (1 - richardsonWeight) * R (2 * h)) =O[𝓝[>] (0 : ℝ)]
        id :=
    (hR1.const_mul_left richardsonWeight).add (hR2.const_mul_left (1 - richardsonWeight))
  refine hcomb.congr' ?_ EventuallyEq.rfl
  refine eventually_nhdsWithin_of_forall fun h _ ↦ ?_
  exact (eeREInelasticEnergy_sub_limit_eq Gc a h).symm

/-- Non-vacuity witness at unit parameters $G_c = 1$, $a = 1$, $h = 1$:
`erodedCellCount 1 1 = 2`, $E_{\mathrm{EE},1}^i = 3 + \sqrt{2\pi}$, and
$E_{\mathrm{EE+RE},1}^i = \frac{\sqrt{2}}{\sqrt{2}-1}(3 + \sqrt{2\pi}) -
2(1+\sqrt{2})(2 + \sqrt{\pi})$. -/
theorem eeREInelasticEnergy_unit_witness :
    erodedCellCount 1 1 = 2 ∧
      eeOptimalInelasticEnergy 1 1 1 = 3 + Real.sqrt (2 * Real.pi) ∧
      eeREInelasticEnergy 1 1 1 =
        (Real.sqrt 2 / (Real.sqrt 2 - 1)) * (3 + Real.sqrt (2 * Real.pi)) -
          2 * (1 + Real.sqrt 2) * (2 + Real.sqrt Real.pi) := by
  have hc2 : erodedCellCount 1 1 = 2 := by
    rw [erodedCellCount_def]
    norm_num
  have hc1 : Nat.ceil ((1 : ℝ) / 1) = 1 := by norm_num
  refine ⟨hc2, ?_, ?_⟩
  · rw [eeOptimalInelasticEnergy_def, hc2]
    norm_num
    ring
  · rw [eeREInelasticEnergy_eq, hc2, hc1]
    norm_num
    ring

end RichardsonExtrapolation

end Papers.arxiv_2101_12520
