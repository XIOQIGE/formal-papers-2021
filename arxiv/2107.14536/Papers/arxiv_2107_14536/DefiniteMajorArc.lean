module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantinos Poulias, "Diophantine
   inequalities of fractional degree", arXiv:2107.14536 (v1), https://arxiv.org/abs/2107.14536,
   DOI: https://doi.org/10.1112/mtk.12112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14536.MajorArcAnalysis

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Positive-Definite Height Cutoff, Trapezoid Sandwich, and Major-Arc Singular Asymptotics

Formalization of the Section 8 positive-definite circle-method machinery up to Lemma 8.1 for
Constantinos Poulias, *Diophantine Inequalities of Fractional Degree*, *Mathematika* (2021),
`arXiv:2107.14536v1`, under standard Lean axioms (note that the inhomogeneous phase factor
`CircleMethod.stdExp (-α * ν)` omitted in the displayed text of `(8.5)`/`(8.6)` is included
explicitly throughout):

1. **Height cutoff `(8.1)` (`definiteRepCount_eq_inhomogBoxCount`)**: reduction of the
   unbounded positive-integer count `definiteRepCount θ lam τ ν` to the bounded box count
   `inhomogBoxCount θ lam ν τ (definiteCutoffP θ lam ν)`.
2. **Weighted Fejér integrals and trapezoid sandwich `(8.4)`**: `definiteWeightedIntegral`, its
   Fourier box-sum expansion `definiteWeightedIntegral_eq_sum`, the pointwise tent-trapezoid
   sandwich `boxIndicator_sandwich_tentKernel`, and `inhomogBoxCount_trapezoid_sandwich`.
3. **Orthant Beta/Gamma identity `(8.7)`–`(8.8)`**: Fubini box evaluation
   `definiteSingularIntegral_eq_integral_box`, cutoff extension
   `definiteSingularIntegral_eq_integral_orthant`, the general inductive orthant Beta/Gamma
   formula `integral_Ici_rpow_sum_eq`, and `definiteSingularIntegral_eq_gamma_integral`.
4. **Lemma 8.1**: 1D Fejér moment estimate
   `abs_integral_rpow_mul_tentKernel_sub_le`, the uniform major-arc asymptotic
   `norm_definiteMajorIntegral_sub_le`, its $\tau \in (0, 1]$ specialization
   `norm_definiteMajorIntegral_sub_le_of_le_one`, and the fixed-$\tau$ limit
   `tendsto_definiteMajorIntegral_div_rpow`.

## Main declarations

- `Papers.arxiv_2107_14536.definiteRepCount_eq_inhomogBoxCount`
- `Papers.arxiv_2107_14536.definiteWeightedIntegral`,
  `Papers.arxiv_2107_14536.definiteWeightedIntegral_def`,
  `Papers.arxiv_2107_14536.definiteWeightedIntegral_eq_sum`
- `Papers.arxiv_2107_14536.boxIndicator_sandwich_tentKernel`,
  `Papers.arxiv_2107_14536.inhomogBoxCount_trapezoid_sandwich`
- `Papers.arxiv_2107_14536.definiteSingularIntegral`,
  `Papers.arxiv_2107_14536.definiteSingularIntegral_def`,
  `Papers.arxiv_2107_14536.definiteSingularIntegral_eq_integral_box`,
  `Papers.arxiv_2107_14536.definiteSingularIntegral_eq_integral_orthant`,
  `Papers.arxiv_2107_14536.integral_Ici_rpow_sum_eq`,
  `Papers.arxiv_2107_14536.definiteSingularIntegral_eq_gamma_integral`
- `Papers.arxiv_2107_14536.abs_integral_rpow_mul_tentKernel_sub_le`,
  `Papers.arxiv_2107_14536.norm_definiteMajorIntegral_sub_le`,
  `Papers.arxiv_2107_14536.norm_definiteMajorIntegral_sub_le_of_le_one`,
  `Papers.arxiv_2107_14536.tendsto_definiteMajorIntegral_div_rpow`

## Source correspondence

- `main.tex` (`\label{eq2.8.1}`, `\label{eq2.8.4}`,
  `\label{eq2.8.7}`, `\label{eq2.8.8}`, `\label{lemma2.8.1}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_14536

open MeasureTheory Set Filter
open scoped BigOperators Topology

/-! ### Part 1: Positive-definite height cutoff `(8.1)` -/

/-- Exact height cutoff `(8.1)` for positive-definite generalized polynomials: for
$\theta \ge 1$, $\lambda_i > 0$, and $0 < \tau \le \nu$, every solution
$\mathbf{x} \in \mathbb{N}_{\ge 1}^s$ of
$|\sum_{i=1}^s \lambda_i x_i^\theta - \nu| < \tau$ satisfies $1 \le x_i \le P$ with
$P = \mathrm{definiteCutoffP}(\theta, \boldsymbol{\lambda}, \nu)$, so
`definiteRepCount θ lam τ ν = inhomogBoxCount θ lam ν τ (definiteCutoffP θ lam ν)`. -/
theorem definiteRepCount_eq_inhomogBoxCount {s : ℕ} {θ : ℝ} (hθ : 1 ≤ θ) {lam : Fin s → ℝ}
    (hlam : ∀ i, 0 < lam i) {τ ν : ℝ} (hτ : 0 < τ) (hτν : τ ≤ ν) :
    definiteRepCount θ lam τ ν = inhomogBoxCount θ lam ν τ (definiteCutoffP θ lam ν) := by
  set P : ℝ := definiteCutoffP θ lam ν
  have hθ_pos : 0 < θ := zero_lt_one.trans_le hθ
  have hν_pos : 0 < ν := hτ.trans_le hτν
  let B : Finset (Fin s → ℕ) :=
    (Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 ⌊P⌋₊).filter
      fun x ↦ |fracPoly θ lam x - ν| < τ
  have hset : {x : Fin s → ℕ | (∀ i, 1 ≤ x i) ∧ |fracPoly θ lam x - ν| < τ} = (B : Set _) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, B, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_Icc]
    constructor
    · rintro ⟨hx1, hxlt⟩
      refine ⟨fun i ↦ ⟨hx1 i, ?_⟩, hxlt⟩
      have h1_le : (1 : ℝ) ≤ (x i : ℝ) := by exact_mod_cast hx1 i
      have hsum_lt : fracPoly θ lam x < 2 * ν := by
        linarith [(abs_lt.mp hxlt).2, hτν]
      have hterm_le : lam i * (x i : ℝ) ^ θ ≤ fracPoly θ lam x := by
        rw [fracPoly_def]
        exact Finset.single_le_sum
          (fun j _ ↦ mul_nonneg (hlam j).le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (Finset.mem_univ i)
      have hpow_le : (x i : ℝ) ^ θ ≤ 2 * ν / lam i :=
        (le_div_iff₀' (hlam i)).mpr (hterm_le.trans hsum_lt.le)
      have hx_le : (x i : ℝ) ≤ (2 * ν / lam i) ^ (1 / θ) := by
        have h1 : ((x i : ℝ) ^ θ) ^ (1 / θ) ≤ (2 * ν / lam i) ^ (1 / θ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hpow_le (by positivity)
        rwa [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hθ_pos.ne',
          Real.rpow_one] at h1
      have hli : 0 ≤ (lam i)⁻¹ := inv_nonneg.mpr (hlam i).le
      have hsplit : (2 * ν / lam i) ^ (1 / θ) =
          (2 : ℝ) ^ (1 / θ) * (lam i) ^ (-(1 / θ)) * ν ^ (1 / θ) := by
        rw [div_eq_mul_inv, mul_assoc, Real.mul_rpow (by norm_num) (mul_nonneg hν_pos.le hli),
          Real.mul_rpow hν_pos.le hli, Real.inv_rpow (hlam i).le, ← Real.rpow_neg (hlam i).le]
        ring
      have h2_le : (2 : ℝ) ^ (1 / θ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / θ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one hθ_pos).mpr hθ)
          _ = 2 := Real.rpow_one 2
      have hlam_nn : 0 ≤ (lam i) ^ (-(1 / θ)) := Real.rpow_nonneg (hlam i).le _
      have hlam_le : (lam i) ^ (-(1 / θ)) ≤ (∑ j : Fin s, (lam j) ^ (-(1 / θ))) + 1 :=
        (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (hlam j).le _)
          (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)
      have hxP : (x i : ℝ) ≤ P := by
        calc (x i : ℝ) ≤ (2 : ℝ) ^ (1 / θ) * (lam i) ^ (-(1 / θ)) * ν ^ (1 / θ) :=
              hx_le.trans_eq hsplit
          _ ≤ 2 * ((∑ j : Fin s, (lam j) ^ (-(1 / θ))) + 1) * ν ^ (1 / θ) := by gcongr
          _ = P := (definiteCutoffP_def θ lam ν).symm
      exact (Finset.mem_Icc.mp (mem_Icc_one_floor_iff.mpr ⟨h1_le, hxP⟩)).2
    · rintro ⟨hx, hxlt⟩
      exact ⟨fun i ↦ (hx i).1, hxlt⟩
  rw [definiteRepCount_def, inhomogBoxCount_def, hset, Set.ncard_coe_finset]

/-! ### Part 2: Weighted Fejér integrals and trapezoid sandwich `(8.4)` -/

/-- Weighted Davenport–Heilbronn Fejér integral
$\rho_s^\star(\eta, \nu) = \mathrm{Re} \int_{\mathbb{R}}
\left(\prod_{i=1}^s f(\lambda_i \alpha; P)\right) e(-\alpha \nu) w_\eta(\alpha)\,d\alpha$. -/
noncomputable def definiteWeightedIntegral {s : ℕ} (θ : ℝ) (lam : Fin s → ℝ)
    (P η ν : ℝ) : ℝ :=
  (∫ α : ℝ, (∏ i : Fin s, fracExpSum θ P (lam i * α)) *
    CircleMethod.stdExp (-α * ν) * (scaledFejerKernel η α : ℂ)).re

/-- Definitional unfolding of `definiteWeightedIntegral`. -/
theorem definiteWeightedIntegral_def {s : ℕ} (θ : ℝ) (lam : Fin s → ℝ) (P η ν : ℝ) :
    definiteWeightedIntegral θ lam P η ν =
      (∫ α : ℝ, (∏ i : Fin s, fracExpSum θ P (lam i * α)) *
        CircleMethod.stdExp (-α * ν) * (scaledFejerKernel η α : ℂ)).re := by rfl

/-- Fourier box expansion of `definiteWeightedIntegral` for $\eta > 0$:
$\rho_s^\star(\eta, \nu) = \sum_{\mathbf{x} \in ([1, P] \cap \mathbb{Z})^s}
\Lambda((\mathcal{F}(\mathbf{x}) - \nu) / \eta)$. -/
theorem definiteWeightedIntegral_eq_sum {s : ℕ} (θ : ℝ) (lam : Fin s → ℝ) (P : ℝ)
    {η : ℝ} (hη : 0 < η) (ν : ℝ) :
    definiteWeightedIntegral θ lam P η ν =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin s ↦ Finset.Icc 1 ⌊P⌋₊),
        tentKernel ((fracPoly θ lam x - ν) / η) := by
  rw [definiteWeightedIntegral_def,
    integral_prod_fracExpSum_mul_kernel θ lam ν P (scaledFejerKernel_neg η)
      (integrable_scaledFejerKernel η),
    Complex.ofReal_re]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact realFourier_scaledFejerKernel hη _

/-- Exact pointwise tent-trapezoid sandwich for `boxIndicator τ`: for every $\tau > 0$,
$\Delta > 0$, and $\xi \in \mathbb{R}$,
$\left(1 + \frac{\tau}{\Delta}\right) \Lambda\!\left(\frac{\xi}{\tau + \Delta}\right)
- \frac{\tau}{\Delta} \Lambda\!\left(\frac{\xi}{\tau}\right)
- \Lambda\!\left(\frac{\xi - \tau}{\Delta}\right)
- \Lambda\!\left(\frac{\xi + \tau}{\Delta}\right)
\le \chi_\tau(\xi) \le
\left(1 + \frac{\tau}{\Delta}\right) \Lambda\!\left(\frac{\xi}{\tau + \Delta}\right)
- \frac{\tau}{\Delta} \Lambda\!\left(\frac{\xi}{\tau}\right)$. -/
theorem boxIndicator_sandwich_tentKernel {τ Δ : ℝ} (hτ : 0 < τ) (hΔ : 0 < Δ) (ξ : ℝ) :
    ((1 + τ / Δ) * tentKernel (ξ / (τ + Δ)) - (τ / Δ) * tentKernel (ξ / τ)) -
        (tentKernel ((ξ - τ) / Δ) + tentKernel ((ξ + τ) / Δ)) ≤ boxIndicator τ ξ ∧
      boxIndicator τ ξ ≤
        (1 + τ / Δ) * tentKernel (ξ / (τ + Δ)) - (τ / Δ) * tentKernel (ξ / τ) := by
  have hτΔ : 0 < τ + Δ := add_pos hτ hΔ
  have hEnn : 0 ≤ tentKernel ((ξ - τ) / Δ) + tentKernel ((ξ + τ) / Δ) :=
    add_nonneg (tentKernel_nonneg _) (tentKernel_nonneg _)
  rcases lt_or_ge |ξ| τ with hlt | hge
  · have h1 : |ξ / τ| ≤ 1 := by
      rw [abs_div, abs_of_pos hτ, div_le_one hτ]; exact hlt.le
    have h2 : |ξ / (τ + Δ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hτΔ, div_le_one hτΔ]; linarith
    have hU : (1 + τ / Δ) * tentKernel (ξ / (τ + Δ)) - (τ / Δ) * tentKernel (ξ / τ) = 1 := by
      rw [tentKernel_of_abs_le_one h1, tentKernel_of_abs_le_one h2,
        abs_div, abs_of_pos hτΔ, abs_div, abs_of_pos hτ]
      field_simp [hΔ.ne', hτ.ne', hτΔ.ne']; ring
    rw [hU, boxIndicator_def, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    exact ⟨sub_le_self 1 hEnn, le_rfl⟩
  · rw [boxIndicator_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hge)]
    have h1 : 1 ≤ |ξ / τ| := by
      rw [abs_div, abs_of_pos hτ, one_le_div hτ]; exact hge
    rw [tentKernel_eq_zero_of_one_le_abs h1, mul_zero, sub_zero]
    rcases lt_or_ge |ξ| (τ + Δ) with hmid | hfar
    · have h2 : |ξ / (τ + Δ)| ≤ 1 := by
        rw [abs_div, abs_of_pos hτΔ, div_le_one hτΔ]; exact hmid.le
      have hU : (1 + τ / Δ) * tentKernel (ξ / (τ + Δ)) = 1 - (|ξ| - τ) / Δ := by
        rw [tentKernel_of_abs_le_one h2, abs_div, abs_of_pos hτΔ]
        field_simp [hΔ.ne', hτΔ.ne']; ring
      have hU_nn : 0 ≤ (1 + τ / Δ) * tentKernel (ξ / (τ + Δ)) :=
        mul_nonneg (by positivity) (tentKernel_nonneg _)
      refine ⟨?_, hU_nn⟩
      rw [hU]
      rcases le_or_gt 0 ξ with hξ0 | hξ0
      · have habs : |(ξ - τ) / Δ| ≤ 1 := by
          rw [abs_of_nonneg hξ0] at hge hmid
          rw [abs_div, abs_of_pos hΔ, div_le_one hΔ, abs_of_nonneg (by linarith)]
          linarith
        have hker : tentKernel ((ξ - τ) / Δ) = 1 - (|ξ| - τ) / Δ := by
          rw [tentKernel_of_abs_le_one habs, abs_of_nonneg hξ0,
            abs_div, abs_of_pos hΔ, abs_of_nonneg (by linarith [abs_of_nonneg hξ0])]
        linarith [tentKernel_nonneg ((ξ + τ) / Δ)]
      · have habs : |(ξ + τ) / Δ| ≤ 1 := by
          rw [abs_of_neg hξ0] at hge hmid
          rw [abs_div, abs_of_pos hΔ, div_le_one hΔ,
            show ξ + τ = -(-ξ - τ) by ring, abs_neg, abs_of_nonneg (by linarith)]
          linarith
        have hker : tentKernel ((ξ + τ) / Δ) = 1 - (|ξ| - τ) / Δ := by
          rw [tentKernel_of_abs_le_one habs, abs_of_neg hξ0,
            abs_div, abs_of_pos hΔ, show ξ + τ = -(-ξ - τ) by ring, abs_neg,
            abs_of_nonneg (by linarith [abs_of_neg hξ0])]
        linarith [tentKernel_nonneg ((ξ - τ) / Δ)]
    · have h2 : 1 ≤ |ξ / (τ + Δ)| := by
        rw [abs_div, abs_of_pos hτΔ, one_le_div hτΔ]; exact hfar
      rw [tentKernel_eq_zero_of_one_le_abs h2, mul_zero]
      exact ⟨by linarith, le_rfl⟩

/-- Exact trapezoid sandwich `(8.4)` expressing `inhomogBoxCount θ lam ν τ P` in terms of
`definiteWeightedIntegral` for all $\tau > 0$, $\Delta > 0$, $P, \nu \in \mathbb{R}$. -/
theorem inhomogBoxCount_trapezoid_sandwich {s : ℕ} (θ : ℝ) (lam : Fin s → ℝ) (P ν : ℝ)
    {τ Δ : ℝ} (hτ : 0 < τ) (hΔ : 0 < Δ) :
    ((1 + τ / Δ) * definiteWeightedIntegral θ lam P (τ + Δ) ν -
        (τ / Δ) * definiteWeightedIntegral θ lam P τ ν) -
        (definiteWeightedIntegral θ lam P Δ (ν + τ) +
          definiteWeightedIntegral θ lam P Δ (ν - τ)) ≤
        (inhomogBoxCount θ lam ν τ P : ℝ) ∧
      (inhomogBoxCount θ lam ν τ P : ℝ) ≤
        (1 + τ / Δ) * definiteWeightedIntegral θ lam P (τ + Δ) ν -
          (τ / Δ) * definiteWeightedIntegral θ lam P τ ν := by
  set B := Fintype.piFinset (fun _ : Fin s ↦ Finset.Icc 1 ⌊P⌋₊)
  have hcard : (inhomogBoxCount θ lam ν τ P : ℝ) =
      ∑ x ∈ B, boxIndicator τ (fracPoly θ lam x - ν) := by
    rw [inhomogBoxCount_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [boxIndicator_def]; split_ifs <;> simp
  rw [hcard, definiteWeightedIntegral_eq_sum θ lam P (add_pos hτ hΔ) ν,
    definiteWeightedIntegral_eq_sum θ lam P hτ ν,
    definiteWeightedIntegral_eq_sum θ lam P hΔ (ν + τ),
    definiteWeightedIntegral_eq_sum θ lam P hΔ (ν - τ),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_le_sum fun x _ ↦ ?_, Finset.sum_le_sum fun x _ ↦ ?_⟩
  · have h := (boxIndicator_sandwich_tentKernel hτ hΔ (fracPoly θ lam x - ν)).1
    rwa [show fracPoly θ lam x - ν - τ = fracPoly θ lam x - (ν + τ) by ring,
      show fracPoly θ lam x - ν + τ = fracPoly θ lam x - (ν - τ) by ring] at h
  · exact (boxIndicator_sandwich_tentKernel hτ hΔ (fracPoly θ lam x - ν)).2

/-! ### Part 3: Orthant Beta/Gamma Identity `(8.7)`–`(8.8)` -/

/-- Complete singular integral with Fejér weight `scaledFejerKernel τ` and phase
`CircleMethod.stdExp (-α * ν)`:
$\mathcal{I}_\infty = \int_{\mathbb{R}} (\prod_{i=1}^s \upsilon(\lambda_i \alpha; P))
e(-\alpha \nu) w_\tau(\alpha)\,d\alpha$. -/
noncomputable def definiteSingularIntegral {s : ℕ} (θ : ℝ) (lam : Fin s → ℝ)
    (P τ ν : ℝ) : ℂ :=
  ∫ α : ℝ, (∏ i : Fin s, oscApprox θ P (lam i * α)) *
    CircleMethod.stdExp (-α * ν) * (scaledFejerKernel τ α : ℂ)

/-- Definitional unfolding of `definiteSingularIntegral`. -/
theorem definiteSingularIntegral_def {s : ℕ} (θ : ℝ) (lam : Fin s → ℝ) (P τ ν : ℝ) :
    definiteSingularIntegral θ lam P τ ν =
      ∫ α : ℝ, (∏ i : Fin s, oscApprox θ P (lam i * α)) *
        CircleMethod.stdExp (-α * ν) * (scaledFejerKernel τ α : ℂ) := by rfl

/-- Box Fubini evaluation of `definiteSingularIntegral`: for $P \ge 0$ and $\tau > 0$,
$\mathcal{I}_\infty = \int_{[0, P]^s} \Lambda((\sum_{i=1}^s \lambda_i \gamma_i^\theta - \nu) /
\tau)\,d\boldsymbol{\gamma}$. -/
theorem definiteSingularIntegral_eq_integral_box {s : ℕ} (θ : ℝ) (lam : Fin s → ℝ)
    {P τ : ℝ} (hP : 0 ≤ P) (hτ : 0 < τ) (ν : ℝ) :
    definiteSingularIntegral θ lam P τ ν =
      ((∫ γ in Set.pi Set.univ (fun _ : Fin s ↦ Set.Icc 0 P),
        tentKernel ((∑ i : Fin s, lam i * (γ i) ^ θ - ν) / τ) : ℝ) : ℂ) := by
  let B : Set (Fin s → ℝ) := Set.pi Set.univ (fun _ : Fin s ↦ Set.Icc 0 P)
  have hmB : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  let F : ℝ → (Fin s → ℝ) → ℂ := fun α γ ↦
    B.indicator (fun γ ↦ CircleMethod.stdExp ((∑ i : Fin s, lam i * (γ i) ^ θ - ν) * α)) γ *
      (scaledFejerKernel τ α : ℂ)
  have hosc_prod : ∀ α : ℝ,
      (∏ i : Fin s, oscApprox θ P (lam i * α)) *
          CircleMethod.stdExp (-α * ν) * (scaledFejerKernel τ α : ℂ) =
        ∫ γ : Fin s → ℝ, F α γ := fun α ↦ by
    let g : Fin s → ℝ → ℂ := fun i t ↦
      (Set.Icc 0 P).indicator (fun u ↦ CircleMethod.stdExp (lam i * α * u ^ θ)) t
    have hosc_i : ∀ i : Fin s, oscApprox θ P (lam i * α) = ∫ t : ℝ, g i t := fun i ↦ by
      rw [oscApprox_def, intervalIntegral.integral_of_le hP, ← integral_Icc_eq_integral_Ioc,
        ← integral_indicator measurableSet_Icc]
    simp_rw [hosc_i]
    rw [← MeasureTheory.integral_fintype_prod_volume_eq_prod g, ← integral_mul_const,
      ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun γ ↦ ?_)
    dsimp only [F]
    by_cases hγ : γ ∈ B
    · have hγi : ∀ i, γ i ∈ Set.Icc 0 P := fun i ↦ hγ i (Set.mem_univ i)
      simp only [indicator_of_mem hγ, g, indicator_of_mem (hγi _)]
      congr 1
      have hstd : ∀ (A : Finset (Fin s)) (u : Fin s → ℝ),
          ∏ i ∈ A, CircleMethod.stdExp (u i) = CircleMethod.stdExp (∑ i ∈ A, u i) := by
        classical
        intro A u; induction A using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, CircleMethod.stdExp_add, ih]
      rw [hstd, ← CircleMethod.stdExp_add]
      congr 1; rw [sub_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ by ring
      · ring
    · have hex : ∃ i, γ i ∉ Set.Icc 0 P := by
        by_contra hall; push Not at hall; exact hγ fun i _ ↦ hall i
      obtain ⟨i₀, hi₀⟩ := hex
      have hprod0 : ∏ i : Fin s, g i (γ i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [g, hi₀])
      simp [hγ, hprod0]
  have hF_int : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hmeas_sum : Measurable fun γ : Fin s → ℝ ↦ ∑ i : Fin s, lam i * (γ i) ^ θ :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).pow_const θ).const_mul _
    have hmeas_F : Measurable (Function.uncurry F) := by
      have h1 : Measurable fun p : ℝ × (Fin s → ℝ) ↦
          B.indicator (fun γ ↦
            CircleMethod.stdExp ((∑ i : Fin s, lam i * (γ i) ^ θ - ν) * p.1)) p.2 := by
        have hcomp : (fun p : ℝ × (Fin s → ℝ) ↦
            B.indicator (fun γ ↦
              CircleMethod.stdExp ((∑ i : Fin s, lam i * (γ i) ^ θ - ν) * p.1)) p.2) =
            (Set.univ ×ˢ B).indicator (fun p : ℝ × (Fin s → ℝ) ↦
              CircleMethod.stdExp ((∑ i : Fin s, lam i * (p.2 i) ^ θ - ν) * p.1)) := by
          ext ⟨α, γ⟩; by_cases hγ : γ ∈ B <;> simp [hγ]
        rw [hcomp]
        exact Measurable.indicator
          (CircleMethod.continuous_stdExp.measurable.comp
            (((hmeas_sum.comp measurable_snd).sub_const ν).mul measurable_fst))
          (MeasurableSet.univ.prod hmB)
      exact h1.mul (Complex.continuous_ofReal.measurable.comp
        ((continuous_scaledFejerKernel τ).measurable.comp measurable_fst))
    have hdom1 : Integrable (fun α : ℝ ↦ |scaledFejerKernel τ α|) :=
      (integrable_scaledFejerKernel τ).norm
    have hdom2 : Integrable (B.indicator fun _ : Fin s → ℝ ↦ (1 : ℝ)) := by
      refine (integrable_indicator_iff hmB).mpr (integrableOn_const ?_)
      rw [MeasureTheory.volume_pi_pi]
      exact (ENNReal.prod_lt_top fun _ _ ↦ by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top).ne
    have hdom : Integrable (fun p : ℝ × (Fin s → ℝ) ↦
        |scaledFejerKernel τ p.1| * B.indicator (fun _ ↦ (1 : ℝ)) p.2) (volume.prod volume) := by
      refine ⟨(hdom1.1.comp_fst).mul (hdom2.1.comp_snd), ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      calc ∫⁻ p : ℝ × (Fin s → ℝ), ‖|scaledFejerKernel τ p.1| *
              B.indicator (fun _ ↦ (1 : ℝ)) p.2‖ₑ ∂volume.prod volume
          = ∫⁻ p : ℝ × (Fin s → ℝ), ‖|scaledFejerKernel τ p.1|‖ₑ *
              ‖B.indicator (fun _ ↦ (1 : ℝ)) p.2‖ₑ ∂volume.prod volume :=
            lintegral_congr fun _ ↦ eNorm_mul _ _
        _ = (∫⁻ α : ℝ, ‖|scaledFejerKernel τ α|‖ₑ) *
              (∫⁻ γ : Fin s → ℝ, ‖B.indicator (fun _ ↦ (1 : ℝ)) γ‖ₑ) :=
            MeasureTheory.lintegral_prod_mul hdom1.aemeasurable.eNorm hdom2.aemeasurable.eNorm
        _ < ⊤ := ENNReal.mul_lt_top hdom1.2 hdom2.2
    refine hdom.mono' hmeas_F.aestronglyMeasurable (Filter.Eventually.of_forall fun ⟨α, γ⟩ ↦ ?_)
    dsimp only [Function.uncurry_apply_pair, F]
    by_cases hγ : γ ∈ B
    · simp only [indicator_of_mem hγ, norm_mul, CircleMethod.norm_stdExp, one_mul,
        Complex.norm_real, Real.norm_eq_abs, mul_one, le_rfl]
    · simp [hγ]
  rw [definiteSingularIntegral_def,
    integral_congr_ae (Filter.Eventually.of_forall hosc_prod),
    MeasureTheory.integral_integral_swap hF_int]
  have hinner : ∀ γ : Fin s → ℝ, ∫ α : ℝ, F α γ =
      ((B.indicator (fun γ ↦
        tentKernel ((∑ i : Fin s, lam i * (γ i) ^ θ - ν) / τ)) γ : ℝ) : ℂ) := fun γ ↦ by
    by_cases hγ : γ ∈ B
    · simp only [F, indicator_of_mem hγ]
      have hcomm : (fun α : ℝ ↦
          CircleMethod.stdExp ((∑ i : Fin s, lam i * (γ i) ^ θ - ν) * α) *
            (scaledFejerKernel τ α : ℂ)) =
          fun α : ℝ ↦ (scaledFejerKernel τ α : ℂ) *
            CircleMethod.stdExp (-( -(∑ i : Fin s, lam i * (γ i) ^ θ - ν)) * α) := by
        ext α; rw [neg_neg, mul_comm]
      rw [hcomm, scaledFejerKernel_fourier hτ, neg_div, tentKernel_neg]
    · simp [F, hγ]
  simp_rw [hinner]
  rw [integral_complex_ofReal, integral_indicator hmB]

private lemma integral_fin_comp_mul {s : ℕ} {c : Fin s → ℝ} (hc : ∀ i, 0 < c i)
    {F : (Fin s → ℝ) → ℝ} (hF : Measurable F) :
    ∫ γ : Fin s → ℝ, F (fun i ↦ c i * γ i) =
      (∏ i : Fin s, (c i)⁻¹) * ∫ β : Fin s → ℝ, F β := by
  let M : Matrix (Fin s) (Fin s) ℝ := Matrix.diagonal c
  have hdet_pos : 0 < M.det := by
    rw [Matrix.det_diagonal]; exact Finset.prod_pos fun i _ ↦ hc i
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi (M := M) hdet_pos.ne'
  have hphi_meas : Measurable (M.toLin' : (Fin s → ℝ) → (Fin s → ℝ)) :=
    (M.toLin'.continuous_of_finiteDimensional).measurable
  have hphi_apply : ∀ γ : Fin s → ℝ, M.toLin' γ = fun i ↦ c i * γ i := fun γ ↦ by
    ext i; simp [M, Matrix.diagonal_toLin']
  have hint_map := MeasureTheory.integral_map (μ := (volume : Measure (Fin s → ℝ)))
    hphi_meas.aemeasurable hF.aestronglyMeasurable
  rw [hmap, MeasureTheory.integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.mpr hdet_pos),
    Matrix.det_diagonal, ← Finset.prod_inv_distrib] at hint_map
  simpa only [hphi_apply] using hint_map.symm

private lemma finset_prod_rpow_pos {ι : Type*} (A : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ A, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ A, f i) ^ r = ∏ i ∈ A, f i ^ r := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a S)
    have hS0 : ∀ i ∈ S, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Real.mul_rpow ha0 (Finset.prod_nonneg hS0),
      ih hS0, Finset.prod_insert ha]

/-- Cutoff extension and scaling `(8.7)`: for $\theta \ge 1$, $\lambda_i > 0$,
$0 < \tau \le \nu$, and $P = \mathrm{definiteCutoffP}(\theta, \boldsymbol{\lambda}, \nu)$,
$\mathcal{I}_\infty = (\lambda_1 \cdots \lambda_s)^{-1/\theta}
\int_{[0, \infty)^s} \Lambda((\sum_{i=1}^s \beta_i^\theta - \nu) / \tau)\,d\boldsymbol{\beta}$. -/
theorem definiteSingularIntegral_eq_integral_orthant {s : ℕ} {θ : ℝ} (hθ : 1 ≤ θ)
    {lam : Fin s → ℝ} (hlam : ∀ i, 0 < lam i) {τ ν : ℝ} (hτ : 0 < τ) (hτν : τ ≤ ν) :
    definiteSingularIntegral θ lam (definiteCutoffP θ lam ν) τ ν =
      (((∏ i : Fin s, lam i) ^ (-(1 / θ)) *
        ∫ β in Set.pi Set.univ (fun _ : Fin s ↦ Set.Ici (0 : ℝ)),
          tentKernel ((∑ i : Fin s, (β i) ^ θ - ν) / τ) : ℝ) : ℂ) := by
  set P : ℝ := definiteCutoffP θ lam ν
  have hθ_pos : 0 < θ := zero_lt_one.trans_le hθ
  have hν_pos : 0 < ν := hτ.trans_le hτν
  have hP_nn : 0 ≤ P := by
    dsimp [P]; rw [definiteCutoffP_def]
    exact mul_nonneg (mul_nonneg zero_le_two (add_nonneg
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hlam i).le _) zero_le_one))
      (Real.rpow_nonneg hν_pos.le _)
  let B : Set (Fin s → ℝ) := Set.pi Set.univ (fun _ : Fin s ↦ Set.Icc 0 P)
  let Q : Set (Fin s → ℝ) := Set.pi Set.univ (fun _ : Fin s ↦ Set.Ici (0 : ℝ))
  have hmB : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hmQ : MeasurableSet Q := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici
  have hind_eq : B.indicator (fun γ ↦ tentKernel ((∑ i : Fin s, lam i * (γ i) ^ θ - ν) / τ)) =
      Q.indicator (fun γ ↦ tentKernel ((∑ i : Fin s, lam i * (γ i) ^ θ - ν) / τ)) := by
    ext γ
    by_cases hγQ : γ ∈ Q
    · by_cases hγB : γ ∈ B
      · simp [hγQ, hγB]
      · have hex : ∃ i, P < γ i := by
          by_contra hall; push Not at hall
          exact hγB fun i _ ↦ ⟨hγQ i (Set.mem_univ i), hall i⟩
        obtain ⟨i₀, hi₀⟩ := hex
        have hP_ge : 2 * (lam i₀) ^ (-(1 / θ)) * ν ^ (1 / θ) ≤ P := by
          have hlam_le : (lam i₀) ^ (-(1 / θ)) ≤ (∑ j : Fin s, (lam j) ^ (-(1 / θ))) + 1 :=
            (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (hlam j).le _)
              (Finset.mem_univ i₀)).trans (le_add_of_nonneg_right zero_le_one)
          dsimp [P]; rw [definiteCutoffP_def]; gcongr
        have hP_pow : 2 * ν / lam i₀ ≤ P ^ θ := by
          have hli_nn : 0 ≤ (lam i₀) ^ (-(1 / θ)) := Real.rpow_nonneg (hlam i₀).le _
          have hνr_nn : 0 ≤ ν ^ (1 / θ) := Real.rpow_nonneg hν_pos.le _
          have h1 : (2 * (lam i₀) ^ (-(1 / θ)) * ν ^ (1 / θ)) ^ θ ≤ P ^ θ :=
            Real.rpow_le_rpow (mul_nonneg (mul_nonneg zero_le_two hli_nn) hνr_nn) hP_ge hθ_pos.le
          have h2 : (2 * (lam i₀) ^ (-(1 / θ)) * ν ^ (1 / θ)) ^ θ =
              (2 : ℝ) ^ θ * (lam i₀)⁻¹ * ν := by
            rw [Real.mul_rpow (mul_nonneg zero_le_two hli_nn) hνr_nn,
              Real.mul_rpow zero_le_two hli_nn,
              ← Real.rpow_mul (hlam i₀).le, ← Real.rpow_mul hν_pos.le,
              show -(1 / θ) * θ = -1 by field_simp [hθ_pos.ne'],
              show (1 / θ) * θ = 1 by field_simp [hθ_pos.ne'],
              Real.rpow_neg_one, Real.rpow_one]
          have h2θ : 2 ≤ (2 : ℝ) ^ θ := by
            calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
              _ ≤ (2 : ℝ) ^ θ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ
          have hli_inv_nn : 0 ≤ (lam i₀)⁻¹ := inv_nonneg.mpr (hlam i₀).le
          have h3 : 2 * ν / lam i₀ ≤ (2 : ℝ) ^ θ * (lam i₀)⁻¹ * ν := by
            calc 2 * ν / lam i₀ = (lam i₀)⁻¹ * (ν * 2) := by ring
              _ ≤ (lam i₀)⁻¹ * (ν * (2 : ℝ) ^ θ) := by gcongr
              _ = (2 : ℝ) ^ θ * (lam i₀)⁻¹ * ν := by ring
          exact h3.trans (h2 ▸ h1)
        have hγ_pow : P ^ θ < (γ i₀) ^ θ := Real.rpow_lt_rpow hP_nn hi₀ hθ_pos
        have hterm_gt : 2 * ν < lam i₀ * (γ i₀) ^ θ := by
          have h1 : 2 * ν / lam i₀ < (γ i₀) ^ θ := hP_pow.trans_lt hγ_pow
          exact (div_lt_iff₀' (hlam i₀)).mp h1
        have hsum_gt : ν + τ < ∑ i : Fin s, lam i * (γ i) ^ θ := by
          have hle := Finset.single_le_sum
            (fun j _ ↦ mul_nonneg (hlam j).le (Real.rpow_nonneg (hγQ j (Set.mem_univ j)) θ))
            (Finset.mem_univ i₀)
          linarith
        have habs1 : 1 ≤ |(∑ i : Fin s, lam i * (γ i) ^ θ - ν) / τ| := by
          rw [abs_div, abs_of_pos hτ, one_le_div hτ, abs_of_nonneg (by linarith)]
          linarith
        simp [hγQ, hγB, tentKernel_eq_zero_of_one_le_abs habs1]
    · have hγB : γ ∉ B := fun h ↦ hγQ fun i hi ↦ (h i hi).1
      simp [hγQ, hγB]
  rw [definiteSingularIntegral_eq_integral_box θ lam hP_nn hτ ν]
  congr 1
  rw [← integral_indicator hmB, hind_eq, integral_indicator hmQ]
  let c : Fin s → ℝ := fun i ↦ (lam i) ^ (1 / θ)
  have hc : ∀ i, 0 < c i := fun i ↦ Real.rpow_pos_of_pos (hlam i) _
  let F : (Fin s → ℝ) → ℝ := fun β ↦ Q.indicator (fun β ↦ tentKernel ((∑ i, (β i) ^ θ - ν) / τ)) β
  have hF_meas : Measurable F :=
    Measurable.indicator (continuous_tentKernel.measurable.comp
      (((Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_pi_apply i).pow_const θ).sub_const ν).div_const τ)) hmQ
  have hF_comp : (fun γ : Fin s → ℝ ↦ F (fun i ↦ c i * γ i)) =
      Q.indicator (fun γ ↦ tentKernel ((∑ i : Fin s, lam i * (γ i) ^ θ - ν) / τ)) := by
    ext γ
    have hmem : (fun i ↦ c i * γ i) ∈ Q ↔ γ ∈ Q := by
      constructor
      · intro h i hi; exact nonneg_of_mul_nonneg_right (h i hi) (hc i)
      · intro h i hi; exact mul_nonneg (hc i).le (h i hi)
    by_cases hγ : γ ∈ Q
    · simp only [F, indicator_of_mem (hmem.mpr hγ), indicator_of_mem hγ]
      congr 2; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.mul_rpow (hc i).le (hγ i (Set.mem_univ i))]
      dsimp [c]
      rw [← Real.rpow_mul (hlam i).le, one_div_mul_cancel hθ_pos.ne', Real.rpow_one]
    · simp [F, hγ, mt hmem.mp hγ]
  have hprod_c : (∏ i : Fin s, (c i)⁻¹) = (∏ i : Fin s, lam i) ^ (-(1 / θ)) := by
    rw [finset_prod_rpow_pos Finset.univ (fun i _ ↦ (hlam i).le) (-(1 / θ))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [c]; rw [Real.rpow_neg (hlam i).le]
  rw [← integral_indicator hmQ, ← hF_comp, integral_fin_comp_mul hc hF_meas, hprod_c,
    integral_indicator hmQ]

private lemma integral_Ici_comp_rpow {θ : ℝ} (hθ : 0 < θ) (H : ℝ → ℝ) :
    ∫ x in Set.Ici (0 : ℝ), H (x ^ θ) =
      (1 / θ) * ∫ u in Set.Ici (0 : ℝ), u ^ (1 / θ - 1) * H u := by
  let f : ℝ → ℝ := fun x ↦ x ^ θ
  let f' : ℝ → ℝ := fun x ↦ θ * x ^ (θ - 1)
  have hf_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f (f' x) (Set.Ioi 0) x :=
    fun x hx ↦ (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).hasDerivWithinAt
  have hf_inj : Set.InjOn f (Set.Ioi (0 : ℝ)) := fun x₁ hx₁ x₂ hx₂ h12 ↦ by
    have hp := congrArg (fun z : ℝ ↦ z ^ (1 / θ)) h12
    dsimp [f] at hp
    rwa [← Real.rpow_mul hx₁.le, ← Real.rpow_mul hx₂.le,
      mul_one_div_cancel hθ.ne', Real.rpow_one, Real.rpow_one] at hp
  have hf_img : f '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]; constructor
    · rintro ⟨x, hx, rfl⟩; exact Real.rpow_pos_of_pos hx θ
    · intro hu
      refine ⟨u ^ (1 / θ), Real.rpow_pos_of_pos hu _, ?_⟩
      dsimp [f]; rw [← Real.rpow_mul hu.le, one_div_mul_cancel hθ.ne', Real.rpow_one]
  let G : ℝ → ℝ := fun u ↦ (1 / θ) * (u ^ (1 / θ - 1) * H u)
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hf_deriv hf_inj G
  rw [hf_img] at hjac
  have hcongr : Set.EqOn (fun x : ℝ ↦ |f' x| • G (f x)) (fun x : ℝ ↦ H (x ^ θ))
      (Set.Ioi (0 : ℝ)) := fun x hx ↦ by
    dsimp only [f, f', G]
    have hx_pos : 0 < x := hx
    rw [smul_eq_mul, abs_of_pos (mul_pos hθ (Real.rpow_pos_of_pos hx_pos _)),
      ← Real.rpow_mul hx_pos.le]
    have hexp : x ^ (θ - 1) * x ^ (θ * (1 / θ - 1)) = 1 := by
      rw [← Real.rpow_add hx_pos, show θ - 1 + θ * (1 / θ - 1) = 0 by field_simp [hθ.ne']; ring,
        Real.rpow_zero]
    calc (θ * x ^ (θ - 1)) * ((1 / θ) * (x ^ (θ * (1 / θ - 1)) * H (x ^ θ)))
        = (θ * (1 / θ)) * (x ^ (θ - 1) * x ^ (θ * (1 / θ - 1))) * H (x ^ θ) := by ring
      _ = H (x ^ θ) := by rw [mul_one_div_cancel hθ.ne', hexp, one_mul, one_mul]
  simp_rw [← setIntegral_congr_set (Ioi_ae_eq_Ici (a := (0 : ℝ)))]
  rw [← setIntegral_congr_fun measurableSet_Ioi hcongr, ← hjac]
  dsimp only [G]
  rw [integral_const_mul]

private lemma integrableOn_orthant_comp_rpow_sum (s : ℕ) {θ : ℝ} (hθ : 0 < θ)
    {g : ℝ → ℝ} (hg_cont : Continuous g) {M : ℝ} (hM : 0 ≤ M) (hg_supp : ∀ t, M < t → g t = 0) :
    IntegrableOn (fun β : Fin s → ℝ ↦ g (∑ i : Fin s, (β i) ^ θ))
      (Set.pi Set.univ (fun _ : Fin s ↦ Set.Ici (0 : ℝ))) := by
  let Q : Set (Fin s → ℝ) := Set.pi Set.univ (fun _ : Fin s ↦ Set.Ici (0 : ℝ))
  let R : ℝ := M ^ (1 / θ)
  have hR_nn : 0 ≤ R := Real.rpow_nonneg hM _
  let K : Set (Fin s → ℝ) := Set.pi Set.univ (fun _ : Fin s ↦ Set.Icc 0 R)
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcont : Continuous (fun β : Fin s → ℝ ↦ g (∑ i : Fin s, (β i) ^ θ)) := by
    have : ∀ i : Fin s, Continuous (fun β : Fin s → ℝ ↦ (β i) ^ θ) :=
      fun i ↦ (Real.continuous_rpow_const hθ.le).comp (continuous_apply i)
    fun_prop
  have hK_int : Integrable (K.indicator fun β : Fin s → ℝ ↦ g (∑ i : Fin s, (β i) ^ θ)) :=
    (integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).mpr
      (hcont.continuousOn.integrableOn_compact hK_comp)
  have hind_eq : Q.indicator (fun β : Fin s → ℝ ↦ g (∑ i : Fin s, (β i) ^ θ)) =
      K.indicator (fun β : Fin s → ℝ ↦ g (∑ i : Fin s, (β i) ^ θ)) := by
    ext β
    by_cases hβQ : β ∈ Q
    · by_cases hβK : β ∈ K
      · simp [hβQ, hβK]
      · have hex : ∃ i, R < β i := by
          by_contra hall; push Not at hall
          exact hβK fun i _ ↦ ⟨hβQ i (Set.mem_univ i), hall i⟩
        obtain ⟨i₀, hi₀⟩ := hex
        have hM_lt : M < (β i₀) ^ θ := by
          have h1 : R ^ θ < (β i₀) ^ θ := Real.rpow_lt_rpow hR_nn hi₀ hθ
          rwa [show R ^ θ = M by
            dsimp [R]; rw [← Real.rpow_mul hM, one_div_mul_cancel hθ.ne', Real.rpow_one]] at h1
        have hsum_gt : M < ∑ i : Fin s, (β i) ^ θ :=
          hM_lt.trans_le (Finset.single_le_sum
            (fun i _ ↦ Real.rpow_nonneg (hβQ i (Set.mem_univ i)) θ) (Finset.mem_univ i₀))
        simp [hβQ, hβK, hg_supp _ hsum_gt]
    · have hβK : β ∉ K := fun h ↦ hβQ fun i hi ↦ (h i hi).1
      simp [hβQ, hβK]
  exact (integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici)).mp
    (hind_eq ▸ hK_int)

private lemma beta_integral_real {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {t : ℝ} (ht : 0 < t) :
    ∫ u in Set.Ioo (0 : ℝ) t, u ^ (p - 1) * (t - u) ^ (q - 1) =
      (Real.Gamma p * Real.Gamma q / Real.Gamma (p + q)) * t ^ (p + q - 1) := by
  have hpC : (0 : ℝ) < (p : ℂ).re := by simpa using hp
  have hqC : (0 : ℝ) < (q : ℂ).re := by simpa using hq
  have hc : ∫ u in Set.Ioo (0 : ℝ) t,
      ((u ^ (p - 1) * (t - u) ^ (q - 1) : ℝ) : ℂ) =
      (t : ℂ) ^ ((p : ℂ) + (q : ℂ) - 1) * Complex.betaIntegral (p : ℂ) (q : ℂ) := by
    have hcongr : Set.EqOn
        (fun u : ℝ ↦ ((u ^ (p - 1) * (t - u) ^ (q - 1) : ℝ) : ℂ))
        (fun u : ℝ ↦ (u : ℂ) ^ ((p : ℂ) - 1) * ((t : ℂ) - u) ^ ((q : ℂ) - 1))
        (Set.Ioo 0 t) := fun u hu ↦ by
      dsimp only
      rw [Complex.ofReal_mul, Complex.ofReal_cpow hu.1.le,
        Complex.ofReal_cpow (sub_pos.mpr hu.2).le, Complex.ofReal_sub]
      push_cast; rfl
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
      setIntegral_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := t)),
      ← intervalIntegral.integral_of_le ht.le]
    exact Complex.betaIntegral_scaled (p : ℂ) (q : ℂ) ht
  rw [integral_complex_ofReal, Complex.betaIntegral_eq_Gamma_mul_div (p : ℂ) (q : ℂ) hpC hqC,
    ← Complex.ofReal_add, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_cpow ht.le, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal] at hc
  have hr : ((∫ u in Set.Ioo (0 : ℝ) t, u ^ (p - 1) * (t - u) ^ (q - 1) : ℝ) : ℂ) =
      (((Real.Gamma p * Real.Gamma q / Real.Gamma (p + q)) * t ^ (p + q - 1) : ℝ) : ℂ) := by
    rw [hc]; push_cast; ring
  exact Complex.ofReal_injective hr

/-- General orthant Beta/Gamma identity `(8.8)`: for $s \ge 1$, $\theta > 0$, and any continuous
$g : \mathbb{R} \to \mathbb{R}$ vanishing above some $M \ge 0$,
$\int_{[0, \infty)^s} g(\sum_{i=1}^s \beta_i^\theta)\,d\boldsymbol{\beta} =
\frac{\Gamma(1 + 1/\theta)^s}{\Gamma(s/\theta)} \int_0^\infty t^{s/\theta - 1} g(t)\,dt$. -/
theorem integral_Ici_rpow_sum_eq {s : ℕ} (hs : 1 ≤ s) {θ : ℝ} (hθ : 0 < θ)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_supp : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, M < t → g t = 0) :
    ∫ β in Set.pi Set.univ (fun _ : Fin s ↦ Set.Ici (0 : ℝ)),
        g (∑ i : Fin s, (β i) ^ θ) =
      (Real.Gamma (1 + 1 / θ) ^ s / Real.Gamma ((s : ℝ) / θ)) *
        ∫ t in Set.Ici (0 : ℝ), t ^ ((s : ℝ) / θ - 1) * g t := by
  induction s, hs using Nat.le_induction generalizing g with
  | base =>
    let Q₁ : Set (Fin 1 → ℝ) := Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ici (0 : ℝ))
    let e := MeasurableEquiv.funUnique (Fin 1) ℝ
    have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
    have hrew : (fun β : Fin 1 → ℝ ↦ Q₁.indicator (fun β ↦ g (∑ i : Fin 1, (β i) ^ θ)) β) =
        fun β ↦ (Set.Ici (0 : ℝ)).indicator (fun x ↦ g (x ^ θ)) (e β) := by
      ext β
      have hmem : β ∈ Q₁ ↔ e β ∈ Set.Ici (0 : ℝ) := by
        constructor
        · intro h; exact h 0 (Set.mem_univ 0)
        · intro h i _; rw [Fin.eq_zero i]; exact h
      by_cases hβ : β ∈ Q₁
      · rw [indicator_of_mem hβ, indicator_of_mem (hmem.mp hβ)]
        dsimp [e]; rw [Fin.sum_univ_one]; rfl
      · rw [indicator_of_notMem hβ, indicator_of_notMem (mt hmem.mpr hβ)]
    dsimp only [e] at hrew
    have hcomp :
        (∫ β : Fin 1 → ℝ,
          (Set.Ici (0 : ℝ)).indicator (fun x ↦ g (x ^ θ))
            ((MeasurableEquiv.funUnique (Fin 1) ℝ) β)) =
        ∫ y : ℝ, (Set.Ici (0 : ℝ)).indicator (fun x ↦ g (x ^ θ)) y :=
      hmp.integral_comp' (g := (Set.Ici (0 : ℝ)).indicator fun x ↦ g (x ^ θ))
    rw [← integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici), hrew, hcomp,
      integral_indicator measurableSet_Ici, integral_Ici_comp_rpow hθ g]
    have hgam : Real.Gamma (1 + 1 / θ) ^ 1 / Real.Gamma (((1 : ℕ) : ℝ) / θ) = 1 / θ := by
      have hpos : 0 < 1 / θ := one_div_pos.mpr hθ
      rw [pow_one, Nat.cast_one, add_comm 1 (1 / θ), Real.Gamma_add_one hpos.ne',
        mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hpos).ne']
    rw [hgam, Nat.cast_one]
  | @succ n hn ih =>
    obtain ⟨M, hM, hg_supp_M⟩ := hg_supp
    let Qₙ : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ : Fin n ↦ Set.Ici (0 : ℝ))
    let Q₁ : Set (Fin (n + 1) → ℝ) := Set.pi Set.univ (fun _ : Fin (n + 1) ↦ Set.Ici (0 : ℝ))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hQ_int : IntegrableOn (fun β : Fin (n + 1) → ℝ ↦ g (∑ i : Fin (n + 1), (β i) ^ θ)) Q₁ :=
      integrableOn_orthant_comp_rpow_sum (n + 1) hθ hg_cont hM hg_supp_M
    let G : ℝ × (Fin n → ℝ) → ℝ := fun p ↦ g (p.1 ^ θ + ∑ j : Fin n, (p.2 j) ^ θ)
    have hG_eq : ∀ p : ℝ × (Fin n → ℝ), G p = g (∑ i : Fin (n + 1), (e.symm p i) ^ θ) :=
      fun p ↦ by
        dsimp [G]; congr 1; rw [Fin.sum_univ_succ]
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hprod_int : IntegrableOn G (Set.Ici (0 : ℝ) ×ˢ Qₙ) (volume.prod volume) := by
      have hmS : MeasurableSet (Set.Ici (0 : ℝ) ×ˢ Qₙ) :=
        measurableSet_Ici.prod (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici)
      refine (integrable_indicator_iff hmS).mp ?_
      have h1 : Integrable (Q₁.indicator fun β : Fin (n + 1) → ℝ ↦
          g (∑ i : Fin (n + 1), (β i) ^ θ)) :=
        (integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici)).mpr hQ_int
      have h2 := (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
        (by simpa [Measure.volume_eq_prod] using h1)
      have hind_p : (Set.Ici (0 : ℝ) ×ˢ Qₙ).indicator G =
          fun p ↦ Q₁.indicator (fun β : Fin (n + 1) → ℝ ↦
            g (∑ i : Fin (n + 1), (β i) ^ θ)) (e.symm p) := by
        ext p
        have hmem : p ∈ Set.Ici (0 : ℝ) ×ˢ Qₙ ↔ e.symm p ∈ Q₁ := by
          constructor
          · rintro ⟨hp1, hp2⟩ i _; refine Fin.cases hp1 (fun j ↦ hp2 j (Set.mem_univ j)) i
          · intro h; refine ⟨h 0 (Set.mem_univ 0), fun j _ ↦ h j.succ (Set.mem_univ _)⟩
        by_cases hp : p ∈ Set.Ici (0 : ℝ) ×ˢ Qₙ
        · simp [indicator_of_mem hp, indicator_of_mem (hmem.mp hp), hG_eq p]
        · simp [indicator_of_notMem hp, indicator_of_notMem (mt hmem.mpr hp)]
      rw [Measure.volume_eq_prod] at h2; rwa [hind_p]
    have hsplit_0 : ∫ β in Q₁, g (∑ i : Fin (n + 1), (β i) ^ θ) =
        ∫ x₀ in Set.Ici (0 : ℝ), ∫ β' in Qₙ, g (x₀ ^ θ + ∑ j : Fin n, (β' j) ^ θ) := by
      have hind_p : Q₁.indicator (fun β : Fin (n + 1) → ℝ ↦
            g (∑ i : Fin (n + 1), (β i) ^ θ)) =
          fun β ↦ (Set.Ici (0 : ℝ) ×ˢ Qₙ).indicator G (e β) := by
        ext β
        have hmem : β ∈ Q₁ ↔ e β ∈ Set.Ici (0 : ℝ) ×ˢ Qₙ := by
          constructor
          · intro h; refine ⟨h 0 (Set.mem_univ 0), fun j _ ↦ h j.succ (Set.mem_univ _)⟩
          · rintro ⟨hp1, hp2⟩ i _; refine Fin.cases ?_ ?_ i
            · exact hp1
            · intro j; exact hp2 j (Set.mem_univ j)
        by_cases hβ : β ∈ Q₁
        · rw [indicator_of_mem hβ, indicator_of_mem (hmem.mp hβ)]
          change g (∑ i : Fin (n + 1), (β i) ^ θ) =
            g (β 0 ^ θ + ∑ j : Fin n, (β j.succ) ^ θ)
          rw [Fin.sum_univ_succ]
        · rw [indicator_of_notMem hβ, indicator_of_notMem (mt hmem.mpr hβ)]
      dsimp only [e] at hind_p
      rw [← integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici), hind_p,
        hmp.integral_comp' (g := (Set.Ici (0 : ℝ) ×ˢ Qₙ).indicator G),
        Measure.volume_eq_prod,
        integral_indicator
          (measurableSet_Ici.prod (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici)),
        MeasureTheory.setIntegral_prod G hprod_int]
    have hih_x : Set.EqOn
        (fun x₀ : ℝ ↦ ∫ β' in Qₙ, g (x₀ ^ θ + ∑ j : Fin n, (β' j) ^ θ))
        (fun x₀ : ℝ ↦ (Real.Gamma (1 + 1 / θ) ^ n / Real.Gamma ((n : ℝ) / θ)) *
          ∫ u in Set.Ici (0 : ℝ), u ^ ((n : ℝ) / θ - 1) * g (x₀ ^ θ + u))
        (Set.Ici (0 : ℝ)) := fun x₀ hx₀ ↦ by
      have hx₀_pow : 0 ≤ x₀ ^ θ := Real.rpow_nonneg hx₀ θ
      exact ih (g := fun u ↦ g (x₀ ^ θ + u)) (by fun_prop)
        ⟨M, hM, fun u hu ↦ hg_supp_M _ (by linarith)⟩
    rw [hsplit_0, setIntegral_congr_fun measurableSet_Ici hih_x, integral_const_mul,
      integral_Ici_comp_rpow hθ (fun v ↦
        ∫ u in Set.Ici (0 : ℝ), u ^ ((n : ℝ) / θ - 1) * g (v + u))]
    set Cₙ : ℝ := Real.Gamma (1 + 1 / θ) ^ n / Real.Gamma ((n : ℝ) / θ)
    have hstep1 : ∫ v in Set.Ici (0 : ℝ), v ^ (1 / θ - 1) *
          ∫ u in Set.Ici (0 : ℝ), u ^ ((n : ℝ) / θ - 1) * g (v + u) =
        ∫ v : ℝ, ∫ u : ℝ,
          ((Set.Ioi (0 : ℝ)).indicator (fun v ↦ v ^ (1 / θ - 1)) v *
            (Set.Ioi (0 : ℝ)).indicator (fun u ↦ u ^ ((n : ℝ) / θ - 1)) u * g (v + u)) := by
      rw [← setIntegral_congr_set (Ioi_ae_eq_Ici (a := (0 : ℝ))),
        ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
      dsimp only
      by_cases hv : v ∈ Set.Ioi (0 : ℝ)
      · rw [indicator_of_mem hv, indicator_of_mem hv,
          ← setIntegral_congr_set (Ioi_ae_eq_Ici (a := (0 : ℝ))),
          ← integral_indicator measurableSet_Ioi, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
        by_cases hu : u ∈ Set.Ioi (0 : ℝ) <;> simp [hu, mul_assoc]
      · simp [hv]
    let h : ℝ → ℝ → ℝ := fun v u ↦
      (Set.Ioi (0 : ℝ)).indicator (fun v ↦ v ^ (1 / θ - 1)) v *
        (Set.Ioi (0 : ℝ)).indicator (fun u ↦ u ^ ((n : ℝ) / θ - 1)) u * g (v + u)
    obtain ⟨B_g, hB_g⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hg_cont.continuousOn (s := Set.Icc (0 : ℝ) (2 * M)))
    have hB_nn : 0 ≤ B_g := (norm_nonneg (g 0)).trans (hB_g 0 ⟨le_rfl, by linarith⟩)
    let φ₁ : ℝ → ℝ := (Set.Ioc 0 M).indicator fun v ↦ v ^ (1 / θ - 1)
    let φ₂ : ℝ → ℝ := (Set.Ioc 0 M).indicator fun u ↦ u ^ ((n : ℝ) / θ - 1)
    have hφ₁_int : Integrable φ₁ := (integrable_indicator_iff measurableSet_Ioc).mpr
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := M)
        (by linarith [one_div_pos.mpr hθ] : -1 < 1 / θ - 1)).1
    have hφ₂_int : Integrable φ₂ := (integrable_indicator_iff measurableSet_Ioc).mpr
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := M) (by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        linarith [div_pos hn_pos hθ] : -1 < (n : ℝ) / θ - 1)).1
    have hφ₁_meas : Measurable φ₁ := Measurable.indicator (by fun_prop) measurableSet_Ioc
    have hφ₂_meas : Measurable φ₂ := Measurable.indicator (by fun_prop) measurableSet_Ioc
    have hh_meas : Measurable (Function.uncurry h) :=
      ((Measurable.indicator (by fun_prop) measurableSet_Ioi).comp measurable_fst).mul
        ((Measurable.indicator (by fun_prop) measurableSet_Ioi).comp measurable_snd) |>.mul
        (hg_cont.measurable.comp (measurable_fst.add measurable_snd))
    have hh_bd : ∀ v u : ℝ, ‖h v u‖ ≤ B_g * (‖φ₁ v‖ * ‖φ₂ u‖) := fun v u ↦ by
      have h_rhs_nn : 0 ≤ B_g * (‖φ₁ v‖ * ‖φ₂ u‖) :=
        mul_nonneg hB_nn (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      dsimp only [h]
      by_cases hv : v ∈ Set.Ioi (0 : ℝ)
      · by_cases hu : u ∈ Set.Ioi (0 : ℝ)
        · have hv0 : 0 < v := hv; have hu0 : 0 < u := hu
          by_cases hsum : M < v + u
          · rw [hg_supp_M _ hsum, mul_zero, norm_zero]; exact h_rhs_nn
          · have hvM : v ≤ M := by linarith
            have huM : u ≤ M := by linarith
            have hv_mem : v ∈ Set.Ioc 0 M := ⟨hv0, hvM⟩
            have hu_mem : u ∈ Set.Ioc 0 M := ⟨hu0, huM⟩
            have hg_bd : ‖g (v + u)‖ ≤ B_g :=
              hB_g (v + u) ⟨by linarith, by linarith⟩
            rw [Real.norm_eq_abs] at hg_bd
            simp only [indicator_of_mem hv, indicator_of_mem hu, φ₁, φ₂,
              indicator_of_mem hv_mem, indicator_of_mem hu_mem, Real.norm_eq_abs, abs_mul]
            rw [abs_of_nonneg (Real.rpow_nonneg hv0.le _),
              abs_of_nonneg (Real.rpow_nonneg hu0.le _)]
            calc v ^ (1 / θ - 1) * u ^ ((n : ℝ) / θ - 1) * |g (v + u)|
                ≤ v ^ (1 / θ - 1) * u ^ ((n : ℝ) / θ - 1) * B_g := by gcongr
              _ = B_g * (v ^ (1 / θ - 1) * u ^ ((n : ℝ) / θ - 1)) := by ring
        · rw [indicator_of_notMem hu, mul_zero, zero_mul, norm_zero]; exact h_rhs_nn
      · rw [indicator_of_notMem hv, zero_mul, zero_mul, norm_zero]; exact h_rhs_nn
    have hh_int : Integrable (Function.uncurry h) (volume.prod volume) := by
      have hdom : Integrable (fun p : ℝ × ℝ ↦ B_g * (‖φ₁ p.1‖ * ‖φ₂ p.2‖))
          (volume.prod volume) := by
        refine (Integrable.const_mul ?_ B_g)
        refine ⟨(hφ₁_int.norm.1.comp_fst).mul (hφ₂_int.norm.1.comp_snd), ?_⟩
        rw [hasFiniteIntegral_iff_eNorm]
        calc ∫⁻ p : ℝ × ℝ, ‖‖φ₁ p.1‖ * ‖φ₂ p.2‖‖ₑ ∂volume.prod volume
            = ∫⁻ p : ℝ × ℝ, ‖φ₁ p.1‖ₑ * ‖φ₂ p.2‖ₑ ∂volume.prod volume :=
              lintegral_congr fun p ↦ by rw [eNorm_mul, eNorm_norm, eNorm_norm]
          _ = (∫⁻ v : ℝ, ‖φ₁ v‖ₑ) * (∫⁻ u : ℝ, ‖φ₂ u‖ₑ) :=
              MeasureTheory.lintegral_prod_mul hφ₁_int.aemeasurable.eNorm
                hφ₂_int.aemeasurable.eNorm
          _ < ⊤ := ENNReal.mul_lt_top hφ₁_int.2 hφ₂_int.2
      exact hdom.mono' hh_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ⟨v, u⟩ ↦ by
          simpa only [Function.uncurry_apply_pair, Real.norm_of_nonneg
            (mul_nonneg hB_nn (mul_nonneg (norm_nonneg _) (norm_nonneg _)))] using hh_bd v u)
    let k : ℝ → ℝ → ℝ := fun u t ↦ h (t - u) u
    have hk_meas : Measurable (Function.uncurry k) :=
      hh_meas.comp ((measurable_snd.sub measurable_fst).prodMk measurable_fst)
    have hk_int : Integrable (Function.uncurry k) (volume.prod volume) := by
      refine ⟨hk_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, MeasureTheory.lintegral_prod _ hk_meas.eNorm.aemeasurable]
      have hinner : ∀ u : ℝ, ∫⁻ t : ℝ, ‖k u t‖ₑ ≤
          ENNReal.ofReal B_g * (∫⁻ v : ℝ, ‖φ₁ v‖ₑ) * ‖φ₂ u‖ₑ := fun u ↦ by
        calc ∫⁻ t : ℝ, ‖h (t - u) u‖ₑ
            ≤ ∫⁻ t : ℝ, ENNReal.ofReal B_g * (‖φ₁ (t - u)‖ₑ * ‖φ₂ u‖ₑ) := by
              refine lintegral_mono fun t ↦ ?_
              have h1 := ENNReal.ofReal_le_ofReal (hh_bd (t - u) u)
              rwa [← Real.eNorm_of_nonneg (norm_nonneg _), eNorm_norm,
                ENNReal.ofReal_mul hB_nn,
                ENNReal.ofReal_mul (norm_nonneg (φ₁ (t - u))),
                ← Real.eNorm_of_nonneg (norm_nonneg (φ₁ (t - u))),
                ← Real.eNorm_of_nonneg (norm_nonneg (φ₂ u)),
                eNorm_norm, eNorm_norm] at h1
          _ = ∫⁻ v : ℝ, ENNReal.ofReal B_g * (‖φ₁ v‖ₑ * ‖φ₂ u‖ₑ) :=
              lintegral_sub_right_eq_self (fun v ↦ ENNReal.ofReal B_g * (‖φ₁ v‖ₑ * ‖φ₂ u‖ₑ)) u
          _ = ENNReal.ofReal B_g * (∫⁻ v : ℝ, ‖φ₁ v‖ₑ) * ‖φ₂ u‖ₑ := by
              rw [lintegral_const_mul _ (hφ₁_meas.eNorm.mul_const _),
                lintegral_mul_const _ hφ₁_meas.eNorm, mul_assoc]
      calc ∫⁻ u : ℝ, ∫⁻ t : ℝ, ‖k u t‖ₑ
          ≤ ∫⁻ u : ℝ, ENNReal.ofReal B_g * (∫⁻ v : ℝ, ‖φ₁ v‖ₑ) * ‖φ₂ u‖ₑ :=
            lintegral_mono hinner
        _ = ENNReal.ofReal B_g * (∫⁻ v : ℝ, ‖φ₁ v‖ₑ) * (∫⁻ u : ℝ, ‖φ₂ u‖ₑ) :=
            lintegral_const_mul _ hφ₂_meas.eNorm
        _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ₁_int.2) hφ₂_int.2
    have hstep2 : (∫ v : ℝ, ∫ u : ℝ, h v u) = ∫ t : ℝ, ∫ u : ℝ, h (t - u) u := by
      rw [MeasureTheory.integral_integral_swap hh_int]
      have hshift : ∀ u : ℝ, ∫ v : ℝ, h v u = ∫ t : ℝ, h (t - u) u := fun u ↦
        (integral_sub_right_eq_self (fun v ↦ h v u) u).symm
      simp_rw [hshift]
      exact MeasureTheory.integral_integral_swap hk_int
    have hstep3 : (∫ t : ℝ, ∫ u : ℝ, h (t - u) u) =
        (Real.Gamma ((n : ℝ) / θ) * Real.Gamma (1 / θ) / Real.Gamma (((n + 1 : ℕ) : ℝ) / θ)) *
          ∫ t in Set.Ici (0 : ℝ), t ^ (((n + 1 : ℕ) : ℝ) / θ - 1) * g t := by
      have hinner_t : ∀ t : ℝ, ∫ u : ℝ, h (t - u) u =
          (Set.Ioi (0 : ℝ)).indicator (fun t ↦
            (Real.Gamma ((n : ℝ) / θ) * Real.Gamma (1 / θ) / Real.Gamma (((n + 1 : ℕ) : ℝ) / θ)) *
              (t ^ (((n + 1 : ℕ) : ℝ) / θ - 1) * g t)) t := fun t ↦ by
        by_cases ht : t ∈ Set.Ioi (0 : ℝ)
        · have ht_pos : 0 < t := ht
          have hrew_u : (fun u : ℝ ↦ h (t - u) u) =
              (Set.Ioo (0 : ℝ) t).indicator
                (fun u ↦ (u ^ ((n : ℝ) / θ - 1) * (t - u) ^ (1 / θ - 1)) * g t) := by
            ext u
            by_cases hu : u ∈ Set.Ioo (0 : ℝ) t
            · have hsub : t - u ∈ Set.Ioi (0 : ℝ) := sub_pos.mpr hu.2
              have hu0 : u ∈ Set.Ioi (0 : ℝ) := hu.1
              simp only [h, indicator_of_mem hu, indicator_of_mem hu0, indicator_of_mem hsub,
                sub_add_cancel]
              ring
            · have hnot : ¬ (t - u ∈ Set.Ioi (0 : ℝ) ∧ u ∈ Set.Ioi (0 : ℝ)) := by
                rintro ⟨h1, h2⟩; exact hu ⟨h2, sub_pos.mp h1⟩
              rw [not_and_or] at hnot
              rcases hnot with h1 | h2
              · simp [h, indicator_of_notMem hu, indicator_of_notMem h1]
              · simp [h, indicator_of_notMem hu, indicator_of_notMem h2]
          rw [hrew_u, integral_indicator measurableSet_Ioo, integral_mul_const,
            beta_integral_real (div_pos (by exact_mod_cast hn) hθ) (one_div_pos.mpr hθ) ht_pos,
            indicator_of_mem ht]
          have hsum_exp : (n : ℝ) / θ + 1 / θ = ((n + 1 : ℕ) : ℝ) / θ := by
            push_cast; ring
          rw [hsum_exp]; ring
        · have hzero : ∀ u : ℝ, h (t - u) u = 0 := fun u ↦ by
            by_cases hu : u ∈ Set.Ioi (0 : ℝ)
            · have hu0 : 0 < u := hu
              have ht0 : t ≤ 0 := by simpa using ht
              have hnot : t - u ∉ Set.Ioi (0 : ℝ) := by
                simp only [mem_Ioi, not_lt]; linarith [hu0, ht0]
              simp [h, indicator_of_notMem hnot]
            · simp [h, indicator_of_notMem hu]
          simp [hzero, ht]
      simp_rw [hinner_t]
      rw [integral_indicator measurableSet_Ioi, integral_const_mul,
        setIntegral_congr_set (Ioi_ae_eq_Ici (a := (0 : ℝ)))]
    rw [hstep1, hstep2, hstep3]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hnθ_pos : 0 < (n : ℝ) / θ := div_pos hn_pos hθ
    have h1θ_pos : 0 < 1 / θ := one_div_pos.mpr hθ
    have hcomb : Cₙ * (1 / θ) *
          (Real.Gamma ((n : ℝ) / θ) * Real.Gamma (1 / θ) / Real.Gamma (((n + 1 : ℕ) : ℝ) / θ)) =
        Real.Gamma (1 + 1 / θ) ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) / θ) := by
      dsimp [Cₙ]
      have hG1 : Real.Gamma (1 + 1 / θ) = (1 / θ) * Real.Gamma (1 / θ) := by
        rw [add_comm 1 (1 / θ)]; exact Real.Gamma_add_one h1θ_pos.ne'
      have hGn : Real.Gamma ((n : ℝ) / θ) ≠ 0 := (Real.Gamma_pos_of_pos hnθ_pos).ne'
      rw [pow_succ, hG1]
      field_simp [hGn]
    calc Cₙ * ((1 / θ) *
          ((Real.Gamma ((n : ℝ) / θ) * Real.Gamma (1 / θ) / Real.Gamma (((n + 1 : ℕ) : ℝ) / θ)) *
            ∫ t in Set.Ici (0 : ℝ), t ^ (((n + 1 : ℕ) : ℝ) / θ - 1) * g t))
        = (Cₙ * (1 / θ) *
            (Real.Gamma ((n : ℝ) / θ) * Real.Gamma (1 / θ) /
              Real.Gamma (((n + 1 : ℕ) : ℝ) / θ))) *
            ∫ t in Set.Ici (0 : ℝ), t ^ (((n + 1 : ℕ) : ℝ) / θ - 1) * g t := by ring
      _ = (Real.Gamma (1 + 1 / θ) ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) / θ)) *
            ∫ t in Set.Ici (0 : ℝ), t ^ (((n + 1 : ℕ) : ℝ) / θ - 1) * g t := by rw [hcomb]

/-- Orthant Beta/Gamma evaluation `(8.8)` of `definiteSingularIntegral` at the cutoff
`P = definiteCutoffP θ lam ν`:
$\mathcal{I}_\infty = (\lambda_1 \cdots \lambda_s)^{-1/\theta}
\frac{\Gamma(1 + 1/\theta)^s}{\Gamma(s/\theta)}
\int_0^\infty t^{s/\theta - 1} \Lambda((t - \nu) / \tau)\,dt$. -/
theorem definiteSingularIntegral_eq_gamma_integral {s : ℕ} (hs : 1 ≤ s) {θ : ℝ} (hθ : 1 ≤ θ)
    {lam : Fin s → ℝ} (hlam : ∀ i, 0 < lam i) {τ ν : ℝ} (hτ : 0 < τ) (hτν : τ ≤ ν) :
    definiteSingularIntegral θ lam (definiteCutoffP θ lam ν) τ ν =
      (((∏ i : Fin s, lam i) ^ (-(1 / θ)) *
        (Real.Gamma (1 + 1 / θ) ^ s / Real.Gamma ((s : ℝ) / θ)) *
        ∫ t in Set.Ici (0 : ℝ), t ^ ((s : ℝ) / θ - 1) * tentKernel ((t - ν) / τ) : ℝ) : ℂ) := by
  have hθ_pos : 0 < θ := zero_lt_one.trans_le hθ
  let g : ℝ → ℝ := fun t ↦ tentKernel ((t - ν) / τ)
  have hg_cont : Continuous g := continuous_tentKernel.comp (by fun_prop)
  have hg_supp : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, M < t → g t = 0 :=
    ⟨max 0 (ν + τ), le_max_left _ _, fun t ht ↦ by
      have h1 : 1 ≤ |(t - ν) / τ| := by
        rw [abs_div, abs_of_pos hτ, one_le_div hτ,
          abs_of_nonneg (by linarith [le_max_right 0 (ν + τ)])]
        linarith [le_max_right 0 (ν + τ)]
      exact tentKernel_eq_zero_of_one_le_abs h1⟩
  rw [definiteSingularIntegral_eq_integral_orthant hθ hlam hτ hτν,
    integral_Ici_rpow_sum_eq hs hθ_pos hg_cont hg_supp]
  congr 1; ring

/-! ### Part 4: Asymptotic of `(8.8)` and Lemma 8.1 -/

private lemma integral_Icc_tentKernel_div {τ : ℝ} (hτ : 0 < τ) :
    ∫ u in Set.Icc (-τ) τ, tentKernel (u / τ) = τ := by
  have hcont : Continuous fun u : ℝ ↦ tentKernel (u / τ) :=
    continuous_tentKernel.comp (continuous_id.div_const τ)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
      (hcont.intervalIntegrable (-τ) 0) (hcont.intervalIntegrable 0 τ)]
  have hL : ∫ u in (-τ)..0, tentKernel (u / τ) = τ / 2 := by
    have hcongr : Set.EqOn (fun u : ℝ ↦ tentKernel (u / τ)) (fun u : ℝ ↦ 1 + u / τ)
        (Set.uIcc (-τ) 0) := fun u hu ↦ by
      rw [uIcc_of_le (by linarith)] at hu
      have habs : |u / τ| ≤ 1 := by
        rw [abs_div, abs_of_pos hτ, div_le_one hτ, abs_of_nonpos hu.2]; linarith [hu.1]
      dsimp only
      rw [tentKernel_of_abs_le_one habs, abs_div, abs_of_pos hτ, abs_of_nonpos hu.2]; ring
    have hderiv : ∀ u ∈ Set.uIcc (-τ) 0, HasDerivAt (fun x : ℝ ↦ x + x ^ 2 / (2 * τ))
        (1 + u / τ) u := fun u _ ↦ by
      convert (hasDerivAt_id' u).add (((hasDerivAt_id' u).pow 2).div_const (2 * τ)) using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp [hτ.ne']
    have hint : IntervalIntegrable (fun u : ℝ ↦ 1 + u / τ) volume (-τ) 0 :=
      (by fun_prop : Continuous fun u : ℝ ↦ 1 + u / τ).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    field_simp [hτ.ne']; ring
  have hR : ∫ u in (0 : ℝ)..τ, tentKernel (u / τ) = τ / 2 := by
    have hcongr : Set.EqOn (fun u : ℝ ↦ tentKernel (u / τ)) (fun u : ℝ ↦ 1 - u / τ)
        (Set.uIcc 0 τ) := fun u hu ↦ by
      rw [uIcc_of_le hτ.le] at hu
      have habs : |u / τ| ≤ 1 := by
        rw [abs_div, abs_of_pos hτ, div_le_one hτ, abs_of_nonneg hu.1]; exact hu.2
      dsimp only
      rw [tentKernel_of_abs_le_one habs, abs_div, abs_of_pos hτ, abs_of_nonneg hu.1]
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) τ, HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / (2 * τ))
        (1 - u / τ) u := fun u _ ↦ by
      convert (hasDerivAt_id' u).sub (((hasDerivAt_id' u).pow 2).div_const (2 * τ)) using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp [hτ.ne']
    have hint : IntervalIntegrable (fun u : ℝ ↦ 1 - u / τ) volume 0 τ :=
      (by fun_prop : Continuous fun u : ℝ ↦ 1 - u / τ).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    field_simp [hτ.ne']; ring
  rw [hL, hR, add_halves]

/-- 1D Fejér moment estimate for $s > 2\theta$ and $0 < \tau \le \nu / 2$:
$\left|\int_0^\infty t^{s/\theta - 1} \Lambda((t - \nu)/\tau)\,dt - \tau \nu^{s/\theta - 1}\right|
\le (s/\theta - 1) (3/2)^{s/\theta - 2} \tau^2 \nu^{s/\theta - 2}$. -/
theorem abs_integral_rpow_mul_tentKernel_sub_le {s : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (hs : 2 * θ < (s : ℝ)) {τ ν : ℝ} (hτ : 0 < τ) (hτν : τ ≤ ν / 2) :
    |(∫ t in Set.Ici (0 : ℝ), t ^ ((s : ℝ) / θ - 1) * tentKernel ((t - ν) / τ)) -
        τ * ν ^ ((s : ℝ) / θ - 1)| ≤
      ((s : ℝ) / θ - 1) * ((3 / 2 : ℝ) ^ ((s : ℝ) / θ - 2)) *
        τ ^ 2 * ν ^ ((s : ℝ) / θ - 2) := by
  set r : ℝ := (s : ℝ) / θ - 1
  have hsθ : 2 < (s : ℝ) / θ := (lt_div_iff₀ hθ).mpr hs
  have hr_gt1 : 1 < r := by dsimp [r]; linarith
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  have hr1_pos : 0 < r - 1 := sub_pos.mpr hr_gt1
  have hν_pos : 0 < ν := by linarith
  have hind_eq : (Set.Ici (0 : ℝ)).indicator (fun t ↦ t ^ r * tentKernel ((t - ν) / τ)) =
      (Set.Icc (ν - τ) (ν + τ)).indicator (fun t ↦ t ^ r * tentKernel ((t - ν) / τ)) := by
    ext t
    by_cases ht_icc : t ∈ Set.Icc (ν - τ) (ν + τ)
    · have ht_ici : t ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith [ht_icc.1, hτν, hν_pos])
      simp [ht_icc, ht_ici]
    · have habs : 1 ≤ |(t - ν) / τ| := by
        rw [abs_div, abs_of_pos hτ, one_le_div hτ]
        by_contra hlt; push Not at hlt
        exact ht_icc ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
      simp [ht_icc, tentKernel_eq_zero_of_one_le_abs habs]
  have hshift : ∫ t in Set.Ici (0 : ℝ), t ^ r * tentKernel ((t - ν) / τ) =
      ∫ u in Set.Icc (-τ) τ, (ν + u) ^ r * tentKernel (u / τ) := by
    rw [← integral_indicator measurableSet_Ici, hind_eq,
      ← integral_add_right_eq_self _ ν]
    have hcomp : (fun u : ℝ ↦ (Set.Icc (ν - τ) (ν + τ)).indicator
          (fun t ↦ t ^ r * tentKernel ((t - ν) / τ)) (u + ν)) =
        (Set.Icc (-τ) τ).indicator (fun u ↦ (ν + u) ^ r * tentKernel (u / τ)) := by
      ext u
      have hmem : u + ν ∈ Set.Icc (ν - τ) (ν + τ) ↔ u ∈ Set.Icc (-τ) τ := by
        simp only [mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      by_cases hu : u ∈ Set.Icc (-τ) τ
      · rw [indicator_of_mem hu, indicator_of_mem (hmem.mpr hu), add_comm u ν,
          add_sub_cancel_left]
      · rw [indicator_of_notMem hu, indicator_of_notMem (mt hmem.mp hu)]
    rw [hcomp, integral_indicator measurableSet_Icc]
  have hcont1 : Continuous (fun u : ℝ ↦ (ν + u) ^ r * tentKernel (u / τ)) :=
    ((Real.continuous_rpow_const hr_pos.le).comp (by fun_prop)).mul
      (continuous_tentKernel.comp (by fun_prop))
  have hcont2 : Continuous (fun u : ℝ ↦ ν ^ r * tentKernel (u / τ)) :=
    continuous_const.mul (continuous_tentKernel.comp (by fun_prop))
  have hker_int : ∫ u in Set.Icc (-τ) τ, ν ^ r * tentKernel (u / τ) = τ * ν ^ r := by
    rw [integral_const_mul, integral_Icc_tentKernel_div hτ]; ring
  have hsub_eq : (∫ t in Set.Ici (0 : ℝ), t ^ r * tentKernel ((t - ν) / τ)) - τ * ν ^ r =
      ∫ u in Set.Icc (-τ) τ, ((ν + u) ^ r - ν ^ r) * tentKernel (u / τ) := by
    rw [hshift, ← hker_int, ← integral_sub hcont1.integrableOn_Icc hcont2.integrableOn_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
    ring
  have hmvt : ∀ u ∈ Set.Icc (-τ) τ,
      |(ν + u) ^ r - ν ^ r| ≤ r * (3 / 2 : ℝ) ^ (r - 1) * ν ^ (r - 1) * τ := fun u hu ↦ by
    have hs_deriv : ∀ y ∈ Set.Icc (ν / 2) (3 / 2 * ν),
        HasDerivWithinAt (fun x : ℝ ↦ x ^ r) (r * y ^ (r - 1)) (Set.Icc (ν / 2) (3 / 2 * ν)) y :=
      fun y hy ↦ (Real.hasDerivAt_rpow_const
        (Or.inl (by linarith [hy.1] : y ≠ 0))).hasDerivWithinAt
    have hs_bd : ∀ y ∈ Set.Icc (ν / 2) (3 / 2 * ν),
        ‖r * y ^ (r - 1)‖ ≤ r * (3 / 2 : ℝ) ^ (r - 1) * ν ^ (r - 1) := fun y hy ↦ by
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hr_pos.le (Real.rpow_nonneg (by linarith [hy.1]) _))]
      have hpow : y ^ (r - 1) ≤ (3 / 2 * ν) ^ (r - 1) :=
        Real.rpow_le_rpow (by linarith [hy.1]) hy.2 hr1_pos.le
      rw [Real.mul_rpow (by norm_num) hν_pos.le] at hpow
      calc r * y ^ (r - 1) ≤ r * ((3 / 2 : ℝ) ^ (r - 1) * ν ^ (r - 1)) := by gcongr
        _ = r * (3 / 2 : ℝ) ^ (r - 1) * ν ^ (r - 1) := by ring
    have hν_mem : ν ∈ Set.Icc (ν / 2) (3 / 2 * ν) := ⟨by linarith, by linarith⟩
    have hνu_mem : ν + u ∈ Set.Icc (ν / 2) (3 / 2 * ν) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hs_deriv hs_bd
      (convex_Icc _ _) hν_mem hνu_mem
    rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at hm
    have hu_abs : |u| ≤ τ := abs_le.mpr hu
    exact hm.trans (mul_le_mul_of_nonneg_left hu_abs (by positivity))
  have hcont_sub : Continuous (fun u : ℝ ↦ ((ν + u) ^ r - ν ^ r) * tentKernel (u / τ)) :=
    (((Real.continuous_rpow_const hr_pos.le).comp (by fun_prop)).sub continuous_const).mul
      (continuous_tentKernel.comp (by fun_prop))
  have hdom_cont : Continuous (fun u : ℝ ↦
      (r * (3 / 2 : ℝ) ^ (r - 1) * ν ^ (r - 1) * τ) * tentKernel (u / τ)) :=
    continuous_const.mul (continuous_tentKernel.comp (by fun_prop))
  have hint_bd : |∫ u in Set.Icc (-τ) τ, ((ν + u) ^ r - ν ^ r) * tentKernel (u / τ)| ≤
      ∫ u in Set.Icc (-τ) τ,
        (r * (3 / 2 : ℝ) ^ (r - 1) * ν ^ (r - 1) * τ) * tentKernel (u / τ) := by
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
      hcont_sub.norm.integrableOn_Icc hdom_cont.integrableOn_Icc measurableSet_Icc fun u hu ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tentKernel_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hmvt u hu) (tentKernel_nonneg _)
  rw [hsub_eq]
  refine hint_bd.trans_eq ?_
  rw [integral_const_mul, integral_Icc_tentKernel_div hτ]
  have hr2 : r - 1 = (s : ℝ) / θ - 2 := by dsimp [r]; ring
  rw [hr2]; ring

/-- **Lemma 8.1** (`\label{lemma2.8.1}`): uniform major-arc asymptotic formula with
`scaledFejerKernel τ` and phase `CircleMethod.stdExp (-α * ν)` for $\theta > 2$, $s > 2\theta$,
$\lambda_i > 0$, $0 < \tau \le \nu / 2$, and $\nu \ge \nu_0$:
$I(\mathfrak{M}) = (\lambda_1 \cdots \lambda_s)^{-1/\theta}
\frac{\Gamma(1 + 1/\theta)^s}{\Gamma(s/\theta)} \tau \nu^{s/\theta - 1} +
O\bigl(\tau (P^{s - \theta - 1 + \delta_0} + P^{s - \theta - \delta_0(s/\theta - 1)}) +
\tau^2 \nu^{s/\theta - 2}\bigr)$
with constant independent of $\tau$ and $\nu$. -/
theorem norm_definiteMajorIntegral_sub_le {s : ℕ} {θ : ℝ} (hθ : 2 < θ) (hs : 2 * θ < (s : ℝ))
    {lam : Fin s → ℝ} (hlam : ∀ i, 0 < lam i) :
    ∃ C ν₀ : ℝ, 0 < C ∧ 1 ≤ ν₀ ∧ ∀ {τ ν : ℝ}, 0 < τ → τ ≤ ν / 2 → ν₀ ≤ ν →
      let P : ℝ := definiteCutoffP θ lam ν
      ‖(∫ α in majorArc θ P, (∏ i : Fin s, fracExpSum θ P (lam i * α)) *
            CircleMethod.stdExp (-α * ν) * (scaledFejerKernel τ α : ℂ)) -
          (((∏ i : Fin s, lam i) ^ (-(1 / θ)) *
            (Real.Gamma (1 + 1 / θ) ^ s / Real.Gamma ((s : ℝ) / θ)) *
            τ * ν ^ ((s : ℝ) / θ - 1) : ℝ) : ℂ)‖ ≤
        C * τ * (P ^ ((s : ℝ) - θ - 1 + arcDelta0 θ) +
          P ^ ((s : ℝ) - θ - arcDelta0 θ * ((s : ℝ) / θ - 1))) +
        C * τ ^ 2 * ν ^ ((s : ℝ) / θ - 2) := by
  have hθ1 : 1 < θ := one_lt_two.trans hθ
  have hθ0 : 0 < θ := zero_lt_one.trans hθ1
  have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hs; linarith)
  have hsθ : θ < (s : ℝ) := by linarith
  have hlam_ne : ∀ i, lam i ≠ 0 := fun i ↦ (hlam i).ne'
  obtain ⟨C₁, hC₁, hmaj⟩ := norm_setIntegral_majorArc_prod_sub_sharp_le hθ hs hlam_ne
  obtain ⟨C₂, hC₂, hcompl⟩ := norm_setIntegral_compl_majorArc_prod_le hθ1 hsθ hlam_ne
  set K_gam : ℝ := (∏ i : Fin s, lam i) ^ (-(1 / θ)) *
    (Real.Gamma (1 + 1 / θ) ^ s / Real.Gamma ((s : ℝ) / θ))
  have hK_gam_nn : 0 ≤ K_gam := by
    have hprod_pos : 0 < ∏ i : Fin s, lam i := Finset.prod_pos fun i _ ↦ hlam i
    have hsθ_pos : 0 < (s : ℝ) / θ := div_pos (by exact_mod_cast hs1) hθ0
    exact mul_nonneg (Real.rpow_nonneg hprod_pos.le _)
      (div_nonneg (pow_nonneg (Real.Gamma_pos_of_pos (by positivity)).le _)
        (Real.Gamma_pos_of_pos hsθ_pos).le)
  set C₃ : ℝ := K_gam * (((s : ℝ) / θ - 1) * (3 / 2 : ℝ) ^ ((s : ℝ) / θ - 2))
  set C : ℝ := max (max C₁ C₂) C₃
  refine ⟨C, 1, lt_max_of_lt_left (lt_max_of_lt_left hC₁), le_rfl, fun {τ ν} hτ hτν hν1 ↦ ?_⟩
  intro P
  have hP1 : 1 ≤ P := by
    have hsum_nn : 0 ≤ ∑ i : Fin s, (lam i) ^ (-(1 / θ)) :=
      Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hlam i).le _
    have hν_rpow : 1 ≤ ν ^ (1 / θ) := Real.one_le_rpow hν1 (by positivity)
    dsimp [P]; rw [definiteCutoffP_def]
    nlinarith
  have hP0 : 0 ≤ P := zero_le_one.trans hP1
  let K : ℝ → ℂ := fun α ↦ CircleMethod.stdExp (-α * ν) * (scaledFejerKernel τ α : ℂ)
  have hK_meas : AEStronglyMeasurable K :=
    (CircleMethod.continuous_stdExp.comp (by fun_prop) |>.mul
      (Complex.continuous_ofReal.comp (continuous_scaledFejerKernel τ))).aestronglyMeasurable
  have hK_bd : ∀ α, ‖K α‖ ≤ τ := fun α ↦ by
    dsimp [K]
    rw [norm_mul, CircleMethod.norm_stdExp, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (scaledFejerKernel_nonneg hτ.le α)]
    exact scaledFejerKernel_le hτ.le α
  have h1 := hmaj hP1 hK_meas hK_bd
  have h2 := hcompl hP1 hK_meas hK_bd
  have hF_int : Integrable (fun α : ℝ ↦ (∏ i : Fin s, oscApprox θ P (lam i * α)) * K α) :=
    integrable_prod_oscApprox_mul hθ1 hsθ hlam_ne hP0 hK_meas hK_bd
  have hm_maj : MeasurableSet (majorArc θ P) := by
    rw [majorArc_def]; exact (isOpen_lt continuous_abs continuous_const).measurableSet
  have hsplit : (∫ α in majorArc θ P, (∏ i : Fin s, oscApprox θ P (lam i * α)) * K α) -
      definiteSingularIntegral θ lam P τ ν =
      -(∫ α in (majorArc θ P)ᶜ, (∏ i : Fin s, oscApprox θ P (lam i * α)) * K α) := by
    have hadd := MeasureTheory.integral_add_compl hm_maj hF_int
    have hdef : definiteSingularIntegral θ lam P τ ν =
        ∫ α : ℝ, (∏ i : Fin s, oscApprox θ P (lam i * α)) * K α := by
      rw [definiteSingularIntegral_def]; simp_rw [K, mul_assoc]
    rw [hdef, ← hadd]; ring
  have h2' : ‖(∫ α in majorArc θ P, (∏ i : Fin s, oscApprox θ P (lam i * α)) * K α) -
      definiteSingularIntegral θ lam P τ ν‖ ≤
      C₂ * τ * P ^ ((s : ℝ) - θ - arcDelta0 θ * ((s : ℝ) / θ - 1)) := by
    rw [hsplit, norm_neg]; exact h2
  have h3 : ‖definiteSingularIntegral θ lam P τ ν -
      ((K_gam * τ * ν ^ ((s : ℝ) / θ - 1) : ℝ) : ℂ)‖ ≤
      C₃ * τ ^ 2 * ν ^ ((s : ℝ) / θ - 2) := by
    rw [definiteSingularIntegral_eq_gamma_integral hs1 hθ1.le hlam hτ (by linarith),
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hfact : K_gam * (∫ t in Set.Ici (0 : ℝ),
          t ^ ((s : ℝ) / θ - 1) * tentKernel ((t - ν) / τ)) -
        K_gam * τ * ν ^ ((s : ℝ) / θ - 1) =
        K_gam * ((∫ t in Set.Ici (0 : ℝ),
          t ^ ((s : ℝ) / θ - 1) * tentKernel ((t - ν) / τ)) - τ * ν ^ ((s : ℝ) / θ - 1)) := by
      ring
    rw [hfact, abs_mul, abs_of_nonneg hK_gam_nn]
    exact (mul_le_mul_of_nonneg_left
      (abs_integral_rpow_mul_tentKernel_sub_le hθ0 hs hτ hτν) hK_gam_nn).trans_eq (by
        dsimp [C₃]; ring)
  set A := ∫ α in majorArc θ P, (∏ i : Fin s, fracExpSum θ P (lam i * α)) *
    CircleMethod.stdExp (-α * ν) * (scaledFejerKernel τ α : ℂ)
  set B := ∫ α in majorArc θ P, (∏ i : Fin s, oscApprox θ P (lam i * α)) * K α
  set S := definiteSingularIntegral θ lam P τ ν
  set D : ℂ := ((K_gam * τ * ν ^ ((s : ℝ) / θ - 1) : ℝ) : ℂ)
  have hA_eq : A = ∫ α in majorArc θ P, (∏ i : Fin s, fracExpSum θ P (lam i * α)) * K α := by
    dsimp [A, K]; simp_rw [mul_assoc]
  have htri : ‖A - D‖ ≤ ‖A - B‖ + ‖B - S‖ + ‖S - D‖ := by
    calc ‖A - D‖ = ‖(A - B) + (B - S) + (S - D)‖ := by congr 1; ring
      _ ≤ ‖(A - B) + (B - S)‖ + ‖S - D‖ := norm_add_le _ _
      _ ≤ ‖A - B‖ + ‖B - S‖ + ‖S - D‖ := add_le_add (norm_add_le _ _) le_rfl
  rw [hA_eq] at htri ⊢
  have hC1 : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC2 : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC3 : C₃ ≤ C := le_max_right _ _
  have hν_nn : 0 ≤ ν := zero_le_one.trans hν1
  calc ‖(∫ α in majorArc θ P, (∏ i : Fin s, fracExpSum θ P (lam i * α)) * K α) - D‖
      ≤ C₁ * τ * P ^ ((s : ℝ) - θ - 1 + arcDelta0 θ) +
          C₂ * τ * P ^ ((s : ℝ) - θ - arcDelta0 θ * ((s : ℝ) / θ - 1)) +
          C₃ * τ ^ 2 * ν ^ ((s : ℝ) / θ - 2) :=
        htri.trans (add_le_add (add_le_add h1 h2') h3)
    _ ≤ C * τ * P ^ ((s : ℝ) - θ - 1 + arcDelta0 θ) +
        C * τ * P ^ ((s : ℝ) - θ - arcDelta0 θ * ((s : ℝ) / θ - 1)) +
        C * τ ^ 2 * ν ^ ((s : ℝ) / θ - 2) := by
      gcongr
    _ = C * τ * (P ^ ((s : ℝ) - θ - 1 + arcDelta0 θ) +
          P ^ ((s : ℝ) - θ - arcDelta0 θ * ((s : ℝ) / θ - 1))) +
        C * τ ^ 2 * ν ^ ((s : ℝ) / θ - 2) := by ring

/-- Literal **Lemma 8.1** (`(8.6)`) for $\tau \in (0, 1]$: when
$\theta > 2$, $s > 2\theta$, $\lambda_i > 0$, $\tau \in (0, 1]$, and $\nu \ge \nu_0$, the
$\tau^2 \nu^{s/\theta - 2}$ error term in `norm_definiteMajorIntegral_sub_le` is absorbed into
$\tau P^{s - \theta - 1 + \delta_0}$, yielding the two-term bound uniformly in $\tau$ and $\nu$. -/
theorem norm_definiteMajorIntegral_sub_le_of_le_one {s : ℕ} {θ : ℝ} (hθ : 2 < θ)
    (hs : 2 * θ < (s : ℝ)) {lam : Fin s → ℝ} (hlam : ∀ i, 0 < lam i) :
    ∃ C ν₀ : ℝ, 0 < C ∧ 1 ≤ ν₀ ∧ ∀ {τ ν : ℝ}, τ ∈ Set.Ioc 0 1 → ν₀ ≤ ν →
      let P : ℝ := definiteCutoffP θ lam ν
      ‖(∫ α in majorArc θ P, (∏ i : Fin s, fracExpSum θ P (lam i * α)) *
            CircleMethod.stdExp (-α * ν) * (scaledFejerKernel τ α : ℂ)) -
          (((∏ i : Fin s, lam i) ^ (-(1 / θ)) *
            (Real.Gamma (1 + 1 / θ) ^ s / Real.Gamma ((s : ℝ) / θ)) *
            τ * ν ^ ((s : ℝ) / θ - 1) : ℝ) : ℂ)‖ ≤
        C * τ * (P ^ ((s : ℝ) - θ - 1 + arcDelta0 θ) +
          P ^ ((s : ℝ) - θ - arcDelta0 θ * ((s : ℝ) / θ - 1))) := by
  obtain ⟨C₀, ν₀, hC₀, hν₀, hbd⟩ := norm_definiteMajorIntegral_sub_le hθ hs hlam
  have hθ0 : 0 < θ := zero_lt_two.trans hθ
  refine ⟨2 * C₀, max ν₀ 2, by positivity, le_max_of_le_left hν₀, fun {τ ν} hτ hν ↦ ?_⟩
  intro P
  have hν_ge_ν₀ : ν₀ ≤ ν := (le_max_left _ _).trans hν
  have hν2 : 2 ≤ ν := (le_max_right _ _).trans hν
  have hν_pos : 0 < ν := by linarith
  have hτν : τ ≤ ν / 2 := by linarith [hτ.2]
  have hsub := hbd hτ.1 hτν hν_ge_ν₀
  set K_lam : ℝ := 2 * ((∑ i : Fin s, (lam i) ^ (-(1 / θ))) + 1)
  have hK_ge2 : 2 ≤ K_lam := by
    have hsum_nn : 0 ≤ ∑ i : Fin s, (lam i) ^ (-(1 / θ)) :=
      Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hlam i).le _
    dsimp [K_lam]; linarith
  have hP_eq : P = K_lam * ν ^ (1 / θ) := by dsimp [P]; rw [definiteCutoffP_def]
  have hν_rpow_ge1 : 1 ≤ ν ^ (1 / θ) := Real.one_le_rpow (by linarith) (by positivity)
  have hP1 : 1 ≤ P := by rw [hP_eq]; nlinarith
  have hP0 : 0 ≤ P := zero_le_one.trans hP1
  have hν_rpow_le_P : ν ^ (1 / θ) ≤ P := by
    rw [hP_eq]
    exact le_mul_of_one_le_left (Real.rpow_nonneg hν_pos.le _) (by linarith)
  have h_rpow_eq : ν ^ ((s : ℝ) / θ - 2) = (ν ^ (1 / θ)) ^ ((s : ℝ) - 2 * θ) := by
    rw [← Real.rpow_mul hν_pos.le]
    congr 1; field_simp [hθ0.ne']
  have hν_le_P_pow : ν ^ ((s : ℝ) / θ - 2) ≤ P ^ ((s : ℝ) - 2 * θ) := by
    rw [h_rpow_eq]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hν_pos.le _) hν_rpow_le_P (by linarith)
  have hexp : (s : ℝ) - 2 * θ ≤ (s : ℝ) - θ - 1 + arcDelta0 θ := by
    linarith [arcDelta0_pos θ]
  have hP_mono : P ^ ((s : ℝ) - 2 * θ) ≤ P ^ ((s : ℝ) - θ - 1 + arcDelta0 θ) :=
    Real.rpow_le_rpow_of_exponent_le hP1 hexp
  have hP_sum : P ^ ((s : ℝ) - θ - 1 + arcDelta0 θ) ≤
      P ^ ((s : ℝ) - θ - 1 + arcDelta0 θ) +
        P ^ ((s : ℝ) - θ - arcDelta0 θ * ((s : ℝ) / θ - 1)) :=
    le_add_of_nonneg_right (Real.rpow_nonneg hP0 _)
  have hτ_sq : τ ^ 2 ≤ τ := by nlinarith [hτ.1, hτ.2]
  have h_abs : C₀ * τ ^ 2 * ν ^ ((s : ℝ) / θ - 2) ≤
      C₀ * τ * (P ^ ((s : ℝ) - θ - 1 + arcDelta0 θ) +
        P ^ ((s : ℝ) - θ - arcDelta0 θ * ((s : ℝ) / θ - 1))) := by
    have h1 : τ ^ 2 * ν ^ ((s : ℝ) / θ - 2) ≤
        τ * (P ^ ((s : ℝ) - θ - 1 + arcDelta0 θ) +
          P ^ ((s : ℝ) - θ - arcDelta0 θ * ((s : ℝ) / θ - 1))) :=
      mul_le_mul hτ_sq (hν_le_P_pow.trans (hP_mono.trans hP_sum))
        (Real.rpow_nonneg hν_pos.le _) hτ.1.le
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h1 hC₀.le
  calc ‖(∫ α in majorArc θ P, (∏ i : Fin s, fracExpSum θ P (lam i * α)) *
            CircleMethod.stdExp (-α * ν) * (scaledFejerKernel τ α : ℂ)) -
          (((∏ i : Fin s, lam i) ^ (-(1 / θ)) *
            (Real.Gamma (1 + 1 / θ) ^ s / Real.Gamma ((s : ℝ) / θ)) *
            τ * ν ^ ((s : ℝ) / θ - 1) : ℝ) : ℂ)‖
      ≤ C₀ * τ * (P ^ ((s : ℝ) - θ - 1 + arcDelta0 θ) +
          P ^ ((s : ℝ) - θ - arcDelta0 θ * ((s : ℝ) / θ - 1))) +
          C₀ * τ ^ 2 * ν ^ ((s : ℝ) / θ - 2) := hsub
    _ ≤ 2 * C₀ * τ * (P ^ ((s : ℝ) - θ - 1 + arcDelta0 θ) +
          P ^ ((s : ℝ) - θ - arcDelta0 θ * ((s : ℝ) / θ - 1))) := by
        linarith [h_abs]

/-- Fixed-$\tau$ asymptotic limit of Lemma 8.1 as $\nu \to \infty$:
$\nu^{-(s/\theta - 1)} \int_{\mathfrak{M}} (\prod_{i=1}^s f(\lambda_i \alpha; P))
e(-\alpha \nu) w_\tau(\alpha)\,d\alpha \to
(\lambda_1 \cdots \lambda_s)^{-1/\theta} \frac{\Gamma(1 + 1/\theta)^s}{\Gamma(s/\theta)} \tau$. -/
theorem tendsto_definiteMajorIntegral_div_rpow {s : ℕ} {θ : ℝ} (hθ : 2 < θ)
    (hs : 2 * θ < (s : ℝ)) {lam : Fin s → ℝ} (hlam : ∀ i, 0 < lam i)
    {τ : ℝ} (hτ : 0 < τ) :
    Filter.Tendsto (fun ν : ℝ ↦
      (∫ α in majorArc θ (definiteCutoffP θ lam ν),
        (∏ i : Fin s, fracExpSum θ (definiteCutoffP θ lam ν) (lam i * α)) *
          CircleMethod.stdExp (-α * ν) * (scaledFejerKernel τ α : ℂ)) /
        ((ν ^ ((s : ℝ) / θ - 1) : ℝ) : ℂ))
      Filter.atTop
      (𝓝 (((∏ i : Fin s, lam i) ^ (-(1 / θ)) *
        (Real.Gamma (1 + 1 / θ) ^ s / Real.Gamma ((s : ℝ) / θ)) * τ : ℝ) : ℂ)) := by
  obtain ⟨C, ν₀, hC, hν₀, hbd⟩ := norm_definiteMajorIntegral_sub_le hθ hs hlam
  have hθ0 : 0 < θ := zero_lt_two.trans hθ
  set K_lam : ℝ := 2 * ((∑ i : Fin s, (lam i) ^ (-(1 / θ))) + 1)
  have hK_lam_pos : 0 < K_lam := by
    have hsum : 0 ≤ ∑ i : Fin s, (lam i) ^ (-(1 / θ)) :=
      Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hlam i).le _
    dsimp [K_lam]; linarith
  set δ₁ : ℝ := (1 - arcDelta0 θ) / θ
  have hd_lt : arcDelta0 θ < 1 / 16 := by
    rw [arcDelta0_def, show (1 / 16 : ℝ) = (4 : ℝ) ^ (-2 : ℝ) by norm_num]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg hθ)
  have hδ₁_pos : 0 < δ₁ := div_pos (by linarith) hθ0
  set δ₂ : ℝ := arcDelta0 θ * ((s : ℝ) / θ - 1) / θ
  have hsθ : 2 < (s : ℝ) / θ := (lt_div_iff₀ hθ0).mpr hs
  have hδ₂_pos : 0 < δ₂ := div_pos (mul_pos (arcDelta0_pos θ) (by linarith)) hθ0
  set L : ℝ := (∏ i : Fin s, lam i) ^ (-(1 / θ)) *
    (Real.Gamma (1 + 1 / θ) ^ s / Real.Gamma ((s : ℝ) / θ)) * τ
  set E₁ : ℝ := C * τ * K_lam ^ ((s : ℝ) - θ - 1 + arcDelta0 θ)
  set E₂ : ℝ := C * τ * K_lam ^ ((s : ℝ) - θ - arcDelta0 θ * ((s : ℝ) / θ - 1))
  set E₃ : ℝ := C * τ ^ 2
  have hlim : Filter.Tendsto (fun ν : ℝ ↦
      E₁ * ν ^ (-δ₁) + E₂ * ν ^ (-δ₂) + E₃ * ν ^ (-1 : ℝ)) Filter.atTop (𝓝 0) := by
    have ht1 := tendsto_const_nhds (x := E₁) |>.mul (tendsto_rpow_neg_atTop hδ₁_pos)
    have ht2 := tendsto_const_nhds (x := E₂) |>.mul (tendsto_rpow_neg_atTop hδ₂_pos)
    have ht3 := tendsto_const_nhds (x := E₃) |>.mul (tendsto_rpow_neg_atTop one_pos)
    simpa using (ht1.add ht2).add ht3
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  rw [Filter.eventually_atTop]
  refine ⟨max ν₀ (2 * τ), fun ν hν ↦ ?_⟩
  have hν_ge_ν₀ : ν₀ ≤ ν := (le_max_left _ _).trans hν
  have hν_pos : 0 < ν := lt_of_lt_of_le zero_lt_one (hν₀.trans hν_ge_ν₀)
  have hτν : τ ≤ ν / 2 := by linarith [(le_max_right _ _).trans hν]
  have hν_pow_pos : 0 < ν ^ ((s : ℝ) / θ - 1) := Real.rpow_pos_of_pos hν_pos _
  have hL_real : L = ((∏ i : Fin s, lam i) ^ (-(1 / θ)) *
        (Real.Gamma (1 + 1 / θ) ^ s / Real.Gamma ((s : ℝ) / θ)) *
        τ * ν ^ ((s : ℝ) / θ - 1)) / ν ^ ((s : ℝ) / θ - 1) :=
    (mul_div_cancel_right₀ L hν_pow_pos.ne').symm
  have hL_eq : ((L : ℝ) : ℂ) = (((∏ i : Fin s, lam i) ^ (-(1 / θ)) *
        (Real.Gamma (1 + 1 / θ) ^ s / Real.Gamma ((s : ℝ) / θ)) *
        τ * ν ^ ((s : ℝ) / θ - 1) : ℝ) : ℂ) / ((ν ^ ((s : ℝ) / θ - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, hL_real]
  rw [hL_eq, ← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν_pow_pos]
  have hsub := hbd hτ hτν hν_ge_ν₀
  have hP_eq : definiteCutoffP θ lam ν = K_lam * ν ^ (1 / θ) := by
    rw [definiteCutoffP_def]
  have hpow1 : (definiteCutoffP θ lam ν) ^ ((s : ℝ) - θ - 1 + arcDelta0 θ) /
      ν ^ ((s : ℝ) / θ - 1) =
      K_lam ^ ((s : ℝ) - θ - 1 + arcDelta0 θ) * ν ^ (-δ₁) := by
    rw [hP_eq, Real.mul_rpow hK_lam_pos.le (Real.rpow_nonneg hν_pos.le _),
      ← Real.rpow_mul hν_pos.le, mul_div_assoc, ← Real.rpow_sub hν_pos]
    congr 2; dsimp [δ₁]; field_simp [hθ0.ne']; ring
  have hpow2 : (definiteCutoffP θ lam ν) ^ ((s : ℝ) - θ - arcDelta0 θ * ((s : ℝ) / θ - 1)) /
      ν ^ ((s : ℝ) / θ - 1) =
      K_lam ^ ((s : ℝ) - θ - arcDelta0 θ * ((s : ℝ) / θ - 1)) * ν ^ (-δ₂) := by
    rw [hP_eq, Real.mul_rpow hK_lam_pos.le (Real.rpow_nonneg hν_pos.le _),
      ← Real.rpow_mul hν_pos.le, mul_div_assoc, ← Real.rpow_sub hν_pos]
    congr 2; dsimp [δ₂]; field_simp [hθ0.ne']; ring
  have hpow3 : ν ^ ((s : ℝ) / θ - 2) / ν ^ ((s : ℝ) / θ - 1) = ν ^ (-1 : ℝ) := by
    rw [← Real.rpow_sub hν_pos]; congr 1; ring
  calc ‖_‖ / ν ^ ((s : ℝ) / θ - 1)
      ≤ (C * τ * (definiteCutoffP θ lam ν ^ ((s : ℝ) - θ - 1 + arcDelta0 θ) +
            definiteCutoffP θ lam ν ^ ((s : ℝ) - θ - arcDelta0 θ * ((s : ℝ) / θ - 1))) +
          C * τ ^ 2 * ν ^ ((s : ℝ) / θ - 2)) / ν ^ ((s : ℝ) / θ - 1) :=
        div_le_div_of_nonneg_right hsub hν_pow_pos.le
    _ = E₁ * ν ^ (-δ₁) + E₂ * ν ^ (-δ₂) + E₃ * ν ^ (-1 : ℝ) := by
        rw [add_div, mul_div_assoc, add_div, mul_add, mul_div_assoc (C * τ ^ 2),
          hpow1, hpow2, hpow3]
        dsimp [E₁, E₂, E₃]; ring

end Papers.arxiv_2107_14536
