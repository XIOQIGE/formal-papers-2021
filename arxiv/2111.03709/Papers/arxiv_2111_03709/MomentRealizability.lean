module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica R. Johnson, James A. Rossmanith,
   Christine Vaughan, "Positivity-Preserving Lax–Wendroff Discontinuous Galerkin Schemes for
   Quadrature-Based Moment-Closure Approximations of Kinetic Models", arXiv:2111.03709,
   https://arxiv.org/abs/2111.03709, DOI: https://doi.org/10.1007/s10915-023-02117-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.GaussianMixtureRealization
public import Papers.arxiv_2111_03709.KineticMoments

import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Primitive–Conservative Moment Variables and Truncated Hamburger Realizability

Formalizes Sections 2.2 and 2.3 of Johnson, Rossmanith, and Vaughan (`arXiv:2111.03709`):
1. **Primitive vs. conservative variables & normalized moments** (`momrealize.tex:64-109`):
   distribution and `Fin 5 → ℝ` maps (`densityFromDist`–`kurtosisFromDist`,
   `densityOfCons`–`primToCons`), inverse identities `consToPrim_primToCons` and
   `primToCons_consToPrim`, realizability predicates `IsRealizablePrim` and `IsRealizableCons`,
   normalized observables, binomial conversions, and `normalizedMoment_zero/one/two`.
2. **Truncated Hamburger realizability and `S = 4`** (`momrealize.tex:111-199`):
   `IsRealizableMoments`, `truncatedHamburger_realizable_of_det_pos` (Schmüdgen Theorem 9.27),
   `hankelDet_three_normalized`, `normalizedFour_realizable_iff_det_pos`,
   `normalizedFour_realizable_iff`, `normalizedFour_sub_sq_eq_kurtosis_ratio`, Maxwellian and
   Rademacher boundary witnesses.

## Main declarations

- `Papers.«arxiv-2111.03709».densityFromDist`, `Papers.«arxiv-2111.03709».velocityFromDist`,
  `Papers.«arxiv-2111.03709».pressureFromDist`, `Papers.«arxiv-2111.03709».heatFluxFromDist`,
  `Papers.«arxiv-2111.03709».kurtosisFromDist`, `Papers.«arxiv-2111.03709».temperatureFromDist`,
  `Papers.«arxiv-2111.03709».consToPrim_boltzmannMoment1D_eq`,
  `Papers.«arxiv-2111.03709».densityOfCons`–`Papers.«arxiv-2111.03709».primToCons`,
  `Papers.«arxiv-2111.03709».consToPrim_primToCons`,
  `Papers.«arxiv-2111.03709».primToCons_consToPrim`,
  `Papers.«arxiv-2111.03709».IsRealizablePrim`, `Papers.«arxiv-2111.03709».IsRealizableCons`,
  `Papers.«arxiv-2111.03709».normalizedVelocity`, `Papers.«arxiv-2111.03709».normalizedDensity`,
  `Papers.«arxiv-2111.03709».normalizedMoment`, `Papers.«arxiv-2111.03709».IsRealizableMoments`,
  `Papers.«arxiv-2111.03709».truncatedHamburger_realizable_of_det_pos`,
  `Papers.«arxiv-2111.03709».isRealizableMoments_even_iff_forall_det_pos`,
  `Papers.«arxiv-2111.03709».hankelDet_three_normalized`,
  `Papers.«arxiv-2111.03709».normalizedFour_realizable_iff_det_pos`,
  `Papers.«arxiv-2111.03709».normalizedFour_realizable_iff`,
  `Papers.«arxiv-2111.03709».normalizedFour_sub_sq_eq_kurtosis_ratio`,
  `Papers.«arxiv-2111.03709».isRealizableMoments_four_normalizedMoment_iff`,
  `Papers.«arxiv-2111.03709».maxwellianPDF`,
  `Papers.«arxiv-2111.03709».isRealizableMoments_gaussianPDFReal_zero_one`,
  `Papers.«arxiv-2111.03709».isRealizableMoments_skewed_four`,
  `Papers.«arxiv-2111.03709».not_isRealizableMoments_rademacher`.

## Formalization Notes

- In `momrealize.tex:72` (`\label{eqn:prim_vars_1}`), the modified
  kurtosis formula reads `k := \int_{-\infty}^{\infty} (v - u)^4 f \, dv -
  \left(\frac{p^3 + \rho q^2}{\rho\,p}\right)` with an undefined relic symbol $q$ from an earlier
  symbol convention for $h$. Consistency with `\label{eqn:prim_vars_2}` (`momrealize.tex:85`)
  and `equation_intro.tex:182` fixes $q = h$; `kurtosisFromDist` uses `heatFluxFromDist`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2111_03709

private lemma integrable_pow_mul_gaussianPDFReal' (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * gaussianPDFReal μ v x) := by
  have hint := TauCeti.integrable_pow_gaussianReal μ v k
  rw [gaussianReal_of_var_ne_zero μ hv, integrable_withDensity_iff (measurable_gaussianPDF μ v)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint
  simp only [toReal_gaussianPDF] at hint
  exact (show (fun x ↦ x ^ k * gaussianPDFReal μ v x) =
    fun x ↦ gaussianPDFReal μ v x • x ^ k from funext fun x ↦ by rw [smul_eq_mul, mul_comm]) ▸
    hint

private lemma integral_pow_mul_gaussianPDFReal' (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (k : ℕ) :
    ∫ x : ℝ, x ^ k * gaussianPDFReal μ v x = ∫ x : ℝ, x ^ k ∂gaussianReal μ v := by
  rw [integral_gaussianReal_eq_integral_smul hv]; congr with x; rw [smul_eq_mul, mul_comm]


/-! ### 2. Primitive vs. Conservative Variables and Normalized Moments -/

section PrimitiveConservative

/-- Mass density $\rho = \int_{-\infty}^{\infty} f(v)\,dv$ (`momrealize.tex:67`). -/
noncomputable def densityFromDist (f : ℝ → ℝ) : ℝ := ∫ v : ℝ, f v
lemma densityFromDist_def (f : ℝ → ℝ) : densityFromDist f = ∫ v : ℝ, f v := rfl
/-- Bulk velocity $u = \rho^{-1} \int_{-\infty}^{\infty} v f(v)\,dv$ (`momrealize.tex:68`). -/
noncomputable def velocityFromDist (f : ℝ → ℝ) : ℝ :=
  (densityFromDist f)⁻¹ * ∫ v : ℝ, v * f v
lemma velocityFromDist_def (f : ℝ → ℝ) :
    velocityFromDist f = (densityFromDist f)⁻¹ * ∫ v : ℝ, v * f v := rfl
/-- Pressure $p = \int_{-\infty}^{\infty} (v - u)^2 f(v)\,dv$ (`momrealize.tex:69`). -/
noncomputable def pressureFromDist (f : ℝ → ℝ) : ℝ :=
  ∫ v : ℝ, (v - velocityFromDist f) ^ 2 * f v
lemma pressureFromDist_def (f : ℝ → ℝ) :
    pressureFromDist f = ∫ v : ℝ, (v - velocityFromDist f) ^ 2 * f v := rfl
/-- Temperature $T = p / \rho$ (`momrealize.tex:97`). -/
noncomputable def temperatureFromDist (f : ℝ → ℝ) : ℝ := pressureFromDist f / densityFromDist f
lemma temperatureFromDist_def (f : ℝ → ℝ) :
    temperatureFromDist f = pressureFromDist f / densityFromDist f := rfl
/-- Heat flux $h = \int_{-\infty}^{\infty} (v - u)^3 f(v)\,dv$ (`momrealize.tex:71`). -/
noncomputable def heatFluxFromDist (f : ℝ → ℝ) : ℝ :=
  ∫ v : ℝ, (v - velocityFromDist f) ^ 3 * f v
lemma heatFluxFromDist_def (f : ℝ → ℝ) :
    heatFluxFromDist f = ∫ v : ℝ, (v - velocityFromDist f) ^ 3 * f v := rfl
/-- Modified kurtosis $k = \int_{-\infty}^{\infty} (v - u)^4 f(v)\,dv -
\frac{p^3 + \rho h^2}{\rho p}$ (`momrealize.tex:72`, using `heatFluxFromDist`). -/
noncomputable def kurtosisFromDist (f : ℝ → ℝ) : ℝ :=
  (∫ v : ℝ, (v - velocityFromDist f) ^ 4 * f v) -
    (pressureFromDist f ^ 3 + densityFromDist f * heatFluxFromDist f ^ 2) /
      (densityFromDist f * pressureFromDist f)
lemma kurtosisFromDist_def (f : ℝ → ℝ) :
    kurtosisFromDist f = (∫ v : ℝ, (v - velocityFromDist f) ^ 4 * f v) -
      (pressureFromDist f ^ 3 + densityFromDist f * heatFluxFromDist f ^ 2) /
        (densityFromDist f * pressureFromDist f) := rfl

/-- Density $\rho(\vec{q}) = q_0$ (`momrealize.tex:80`). -/
noncomputable def densityOfCons (q : Fin 5 → ℝ) : ℝ := q 0
lemma densityOfCons_def : densityOfCons = fun q : Fin 5 → ℝ ↦ q 0 := rfl
@[simp, grind =] theorem densityOfCons_apply (q : Fin 5 → ℝ) : densityOfCons q = q 0 := rfl
/-- Velocity $u(\vec{q}) = q_1 / q_0$ (`momrealize.tex:80`). -/
noncomputable def velocityOfCons (q : Fin 5 → ℝ) : ℝ := q 1 / q 0
lemma velocityOfCons_def : velocityOfCons = fun q : Fin 5 → ℝ ↦ q 1 / q 0 := rfl
@[simp, grind =] theorem velocityOfCons_apply (q : Fin 5 → ℝ) : velocityOfCons q = q 1 / q 0 := rfl
/-- Pressure $p(\vec{q}) = q_2 - q_1^2 / q_0$ (`momrealize.tex:81`). -/
noncomputable def pressureOfCons (q : Fin 5 → ℝ) : ℝ := q 2 - q 1 ^ 2 / q 0
lemma pressureOfCons_def : pressureOfCons = fun q : Fin 5 → ℝ ↦ q 2 - q 1 ^ 2 / q 0 := rfl
@[simp, grind =]
theorem pressureOfCons_apply (q : Fin 5 → ℝ) : pressureOfCons q = q 2 - q 1 ^ 2 / q 0 := rfl
/-- Heat flux $h(\vec{q}) = q_3 - 3 q_1 q_2 / q_0 + 2 q_1^3 / q_0^2$ (`momrealize.tex:83`). -/
noncomputable def heatFluxOfCons (q : Fin 5 → ℝ) : ℝ :=
  q 3 - 3 * q 1 * q 2 / q 0 + 2 * q 1 ^ 3 / q 0 ^ 2
lemma heatFluxOfCons_def : heatFluxOfCons = fun q : Fin 5 → ℝ ↦
    q 3 - 3 * q 1 * q 2 / q 0 + 2 * q 1 ^ 3 / q 0 ^ 2 := rfl
@[simp, grind =] theorem heatFluxOfCons_apply (q : Fin 5 → ℝ) :
    heatFluxOfCons q = q 3 - 3 * q 1 * q 2 / q 0 + 2 * q 1 ^ 3 / q 0 ^ 2 := rfl
/-- Modified kurtosis $k(\vec{q})$ from conservative moments (`momrealize.tex:85`). -/
noncomputable def kurtosisOfCons (q : Fin 5 → ℝ) : ℝ :=
  (q 2 ^ 3 - 2 * q 1 * q 2 * q 3 + q 0 * q 3 ^ 2 + q 1 ^ 2 * q 4 - q 0 * q 2 * q 4) /
    (q 1 ^ 2 - q 0 * q 2)
lemma kurtosisOfCons_def : kurtosisOfCons = fun q : Fin 5 → ℝ ↦
    (q 2 ^ 3 - 2 * q 1 * q 2 * q 3 + q 0 * q 3 ^ 2 + q 1 ^ 2 * q 4 - q 0 * q 2 * q 4) /
      (q 1 ^ 2 - q 0 * q 2) := rfl
@[simp, grind =] theorem kurtosisOfCons_apply (q : Fin 5 → ℝ) : kurtosisOfCons q =
    (q 2 ^ 3 - 2 * q 1 * q 2 * q 3 + q 0 * q 3 ^ 2 + q 1 ^ 2 * q 4 - q 0 * q 2 * q 4) /
      (q 1 ^ 2 - q 0 * q 2) := rfl
/-- Fourth central moment $r = p^2/\rho + h^2/p + k$ on conservative state `q`. -/
noncomputable def fourthCentralOfCons (q : Fin 5 → ℝ) : ℝ :=
  q 4 - 4 * (q 1 / q 0) * q 3 + 6 * (q 1 / q 0) ^ 2 * q 2 - 3 * (q 1 / q 0) ^ 4 * q 0
lemma fourthCentralOfCons_def : fourthCentralOfCons = fun q : Fin 5 → ℝ ↦
    q 4 - 4 * (q 1 / q 0) * q 3 + 6 * (q 1 / q 0) ^ 2 * q 2 - 3 * (q 1 / q 0) ^ 4 * q 0 := rfl
@[simp, grind =] theorem fourthCentralOfCons_apply (q : Fin 5 → ℝ) : fourthCentralOfCons q =
    q 4 - 4 * (q 1 / q 0) * q 3 + 6 * (q 1 / q 0) ^ 2 * q 2 - 3 * (q 1 / q 0) ^ 4 * q 0 := rfl
/-- Fourth central moment $r(\vec{\alpha}) = p^2/\rho + h^2/p + k$ on primitive state `α`. -/
noncomputable def fourthCentralOfPrim (α : Fin 5 → ℝ) : ℝ := α 2 ^ 2 / α 0 + α 3 ^ 2 / α 2 + α 4
lemma fourthCentralOfPrim_def :
    fourthCentralOfPrim = fun α : Fin 5 → ℝ ↦ α 2 ^ 2 / α 0 + α 3 ^ 2 / α 2 + α 4 := rfl
@[simp, grind =] theorem fourthCentralOfPrim_apply (α : Fin 5 → ℝ) :
    fourthCentralOfPrim α = α 2 ^ 2 / α 0 + α 3 ^ 2 / α 2 + α 4 := rfl
/-- Map from conservative moments to primitive variables `![ρ, u, p, h, k]`. -/
noncomputable def consToPrim (q : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![densityOfCons q, velocityOfCons q, pressureOfCons q, heatFluxOfCons q, kurtosisOfCons q]
lemma consToPrim_def (q : Fin 5 → ℝ) : consToPrim q =
    ![densityOfCons q, velocityOfCons q, pressureOfCons q, heatFluxOfCons q, kurtosisOfCons q] :=
  rfl
@[simp, grind =] theorem consToPrim_apply (q : Fin 5 → ℝ) (i : Fin 5) :
    consToPrim q i = ![q 0, q 1 / q 0, q 2 - q 1 ^ 2 / q 0,
      q 3 - 3 * q 1 * q 2 / q 0 + 2 * q 1 ^ 3 / q 0 ^ 2,
      (q 2 ^ 3 - 2 * q 1 * q 2 * q 3 + q 0 * q 3 ^ 2 + q 1 ^ 2 * q 4 - q 0 * q 2 * q 4) /
        (q 1 ^ 2 - q 0 * q 2)] i := by fin_cases i <;> rfl
/-- Map from primitive variables `![ρ, u, p, h, k]` to conservative moments. -/
noncomputable def primToCons (α : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![α 0, α 0 * α 1, α 0 * α 1 ^ 2 + α 2, α 0 * α 1 ^ 3 + 3 * α 2 * α 1 + α 3,
    α 0 * α 1 ^ 4 + 6 * α 2 * α 1 ^ 2 + 4 * α 3 * α 1 + fourthCentralOfPrim α]
lemma primToCons_def (α : Fin 5 → ℝ) :
    primToCons α = ![α 0, α 0 * α 1, α 0 * α 1 ^ 2 + α 2, α 0 * α 1 ^ 3 + 3 * α 2 * α 1 + α 3,
      α 0 * α 1 ^ 4 + 6 * α 2 * α 1 ^ 2 + 4 * α 3 * α 1 + fourthCentralOfPrim α] := rfl
@[simp, grind =] theorem primToCons_apply (α : Fin 5 → ℝ) (i : Fin 5) :
    primToCons α i = ![α 0, α 0 * α 1, α 0 * α 1 ^ 2 + α 2, α 0 * α 1 ^ 3 + 3 * α 2 * α 1 + α 3,
      α 0 * α 1 ^ 4 + 6 * α 2 * α 1 ^ 2 + 4 * α 3 * α 1 +
        (α 2 ^ 2 / α 0 + α 3 ^ 2 / α 2 + α 4)] i := by fin_cases i <;> rfl

private lemma cons_den_ne_zero {q : Fin 5 → ℝ} (hρ : q 0 ≠ 0)
    (hp : q 2 - q 1 ^ 2 / q 0 ≠ 0) : q 1 ^ 2 - q 0 * q 2 ≠ 0 := by
  intro h0; apply hp; field_simp [hρ]; linarith

/-- `fourthCentralOfCons q` equals `p^2 / ρ + h^2 / p + k` whenever `ρ ≠ 0` and `p ≠ 0`. -/
theorem fourthCentralOfCons_eq_fourthCentralOfPrim {q : Fin 5 → ℝ}
    (hρ : densityOfCons q ≠ 0) (hp : pressureOfCons q ≠ 0) :
    fourthCentralOfCons q = fourthCentralOfPrim (consToPrim q) := by
  rw [densityOfCons_apply] at hρ; rw [pressureOfCons_apply] at hp
  have hden := cons_den_ne_zero hρ hp
  have hden' : q 0 * q 2 - q 1 ^ 2 ≠ 0 := fun h ↦ hden (by linarith)
  dsimp [fourthCentralOfCons, fourthCentralOfPrim, consToPrim, densityOfCons,
    velocityOfCons, pressureOfCons, heatFluxOfCons, kurtosisOfCons]
  field_simp [hρ, hp, hden, hden']; ring

/-- `fourthCentralOfCons (primToCons α)` equals `fourthCentralOfPrim α` whenever `α 0 ≠ 0`. -/
theorem fourthCentralOfCons_primToCons {α : Fin 5 → ℝ} (hρ : α 0 ≠ 0) :
    fourthCentralOfCons (primToCons α) = fourthCentralOfPrim α := by
  dsimp [fourthCentralOfCons, primToCons, fourthCentralOfPrim]; field_simp [hρ]; ring

/-- Exact left inverse identity `consToPrim (primToCons α) = α` when `ρ ≠ 0` and `p ≠ 0`. -/
theorem consToPrim_primToCons {α : Fin 5 → ℝ} (hρ : α 0 ≠ 0) (hp : α 2 ≠ 0) :
    consToPrim (primToCons α) = α := by
  have hden : (α 0 * α 1) ^ 2 - α 0 * (α 0 * α 1 ^ 2 + α 2) ≠ 0 := by
    have hne : -(α 0 * α 2) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hρ hp)
    convert hne using 1; ring
  ext i; fin_cases i
  · rfl
  · dsimp [consToPrim, primToCons, velocityOfCons]; field_simp [hρ]
  · dsimp [consToPrim, primToCons, pressureOfCons]; field_simp [hρ]; ring
  · dsimp [consToPrim, primToCons, heatFluxOfCons]; field_simp [hρ]; ring
  · dsimp [consToPrim, primToCons, kurtosisOfCons, fourthCentralOfPrim]
    field_simp [hρ, hp, hden]; ring

/-- Exact right inverse identity `primToCons (consToPrim q) = q` when `ρ ≠ 0` and `p ≠ 0`. -/
theorem primToCons_consToPrim {q : Fin 5 → ℝ} (hρ : densityOfCons q ≠ 0)
    (hp : pressureOfCons q ≠ 0) : primToCons (consToPrim q) = q := by
  rw [densityOfCons_apply] at hρ; rw [pressureOfCons_apply] at hp
  have hden := cons_den_ne_zero hρ hp
  have hden' : q 0 * q 2 - q 1 ^ 2 ≠ 0 := fun h ↦ hden (by linarith)
  ext i; fin_cases i
  · rfl
  · dsimp [primToCons, consToPrim, velocityOfCons]; field_simp [hρ]
  · dsimp [primToCons, consToPrim, velocityOfCons, pressureOfCons]; field_simp [hρ]; ring
  · dsimp [primToCons, consToPrim, velocityOfCons, pressureOfCons, heatFluxOfCons]
    field_simp [hρ]; ring
  · dsimp [primToCons, consToPrim, densityOfCons, velocityOfCons, pressureOfCons,
      heatFluxOfCons, kurtosisOfCons, fourthCentralOfPrim]
    field_simp [hρ, hp, hden, hden']; ring

private lemma integral_sub_pow_mul_eq_sum {f : ℝ → ℝ} (u : ℝ) (k : ℕ)
    (hf_int : ∀ j ≤ k, Integrable (fun v ↦ v ^ j * f v)) :
    Integrable (fun v ↦ (v - u) ^ k * f v) ∧
      ∫ v : ℝ, (v - u) ^ k * f v =
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (-u) ^ (k - j) * boltzmannMoment1D j f := by
  have hexp : (fun v : ℝ ↦ (v - u) ^ k * f v) = fun v ↦ ∑ j ∈ Finset.range (k + 1),
      ((k.choose j : ℝ) * (-u) ^ (k - j)) * (v ^ j * f v) := by
    ext v; rw [sub_eq_add_neg, add_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_j : ∀ j ∈ Finset.range (k + 1),
      Integrable (fun v ↦ ((k.choose j : ℝ) * (-u) ^ (k - j)) * (v ^ j * f v)) := fun j hj ↦
    (hf_int j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).const_mul _
  rw [hexp]
  refine ⟨integrable_finsetSum _ hint_j, ?_⟩
  rw [integral_finsetSum _ hint_j]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, boltzmannMoment1D_def]

private lemma boltzmannMoment1D_zero_eq_density (f : ℝ → ℝ) :
    boltzmannMoment1D 0 f = densityFromDist f := by simp [densityFromDist_def]

private lemma boltzmannMoment1D_one_eq_density_mul_velocity {f : ℝ → ℝ}
    (hρ : 0 < densityFromDist f) :
    boltzmannMoment1D 1 f = densityFromDist f * velocityFromDist f := by
  rw [velocityFromDist_def, boltzmannMoment1D_def]; simp_rw [pow_one]; field_simp [hρ.ne']

/-- `densityOfCons` on moments `0..4` of `f` equals `densityFromDist f`. -/
theorem densityOfCons_boltzmannMoment1D (f : ℝ → ℝ) :
    densityOfCons (fun i : Fin 5 ↦ boltzmannMoment1D i f) = densityFromDist f := by
  simp [densityFromDist_def]

/-- `velocityOfCons` on moments `0..4` of `f` equals `velocityFromDist f`. -/
theorem velocityOfCons_boltzmannMoment1D (f : ℝ → ℝ) :
    velocityOfCons (fun i : Fin 5 ↦ boltzmannMoment1D i f) = velocityFromDist f := by
  simp only [velocityOfCons_apply, Fin.coe_ofNat_eq_mod, Nat.one_mod, Nat.zero_mod,
    boltzmannMoment1D_def, pow_one, pow_zero, one_mul, velocityFromDist_def, densityFromDist_def]
  ring

/-- `pressureOfCons` on moments `0..4` of `f` equals `pressureFromDist f`. -/
theorem pressureOfCons_boltzmannMoment1D {f : ℝ → ℝ}
    (hf_int : ∀ j ≤ 2, Integrable (fun v ↦ v ^ j * f v)) (hρ : 0 < densityFromDist f) :
    pressureOfCons (fun i : Fin 5 ↦ boltzmannMoment1D i f) = pressureFromDist f := by
  have hp_exp := (integral_sub_pow_mul_eq_sum (velocityFromDist f) 2 hf_int).2
  rw [pressureFromDist_def, hp_exp, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, tsub_zero, Nat.cast_ofNat,
    Nat.choose_self, tsub_self, pow_zero, mul_one, show (2 : ℕ).choose 1 = 2 by decide]
  rw [pressureOfCons_apply, Fin.val_two, Fin.val_one, Fin.val_zero,
    boltzmannMoment1D_zero_eq_density, boltzmannMoment1D_one_eq_density_mul_velocity hρ]
  field_simp [hρ.ne']; ring

/-- `heatFluxOfCons` on moments `0..4` of `f` equals `heatFluxFromDist f`. -/
theorem heatFluxOfCons_boltzmannMoment1D {f : ℝ → ℝ}
    (hf_int : ∀ j ≤ 3, Integrable (fun v ↦ v ^ j * f v)) (hρ : 0 < densityFromDist f) :
    heatFluxOfCons (fun i : Fin 5 ↦ boltzmannMoment1D i f) = heatFluxFromDist f := by
  have hh_exp := (integral_sub_pow_mul_eq_sum (velocityFromDist f) 3 hf_int).2
  rw [heatFluxFromDist_def, hh_exp, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [show (3 : ℕ).choose 0 = 1 by decide, show (3 : ℕ).choose 1 = 3 by decide,
    show (3 : ℕ).choose 2 = 3 by decide, show (3 : ℕ).choose 3 = 1 by decide,
    Nat.cast_one, Nat.cast_ofNat, one_mul]
  dsimp [heatFluxOfCons]
  rw [boltzmannMoment1D_zero_eq_density, boltzmannMoment1D_one_eq_density_mul_velocity hρ]
  field_simp [hρ.ne']; ring

/-- `kurtosisOfCons` on moments `0..4` of `f` equals `kurtosisFromDist f`. -/
theorem kurtosisOfCons_boltzmannMoment1D {f : ℝ → ℝ}
    (hf_int : ∀ j ≤ 4, Integrable (fun v ↦ v ^ j * f v))
    (hρ : 0 < densityFromDist f) (hp : 0 < pressureFromDist f) :
    kurtosisOfCons (fun i : Fin 5 ↦ boltzmannMoment1D i f) = kurtosisFromDist f := by
  have hk_exp := (integral_sub_pow_mul_eq_sum (velocityFromDist f) 4 hf_int).2
  have hp_eq := (pressureOfCons_boltzmannMoment1D (fun j hj ↦ hf_int j (by omega)) hρ).symm
  have hh_eq := (heatFluxOfCons_boltzmannMoment1D (fun j hj ↦ hf_int j (by omega)) hρ).symm
  rw [kurtosisFromDist_def, hk_exp, hp_eq, hh_eq, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [show (4 : ℕ).choose 0 = 1 by decide, show (4 : ℕ).choose 1 = 4 by decide,
    show (4 : ℕ).choose 2 = 6 by decide, show (4 : ℕ).choose 3 = 4 by decide,
    show (4 : ℕ).choose 4 = 1 by decide, Nat.cast_one, Nat.cast_ofNat, one_mul]
  dsimp [kurtosisOfCons, pressureOfCons, heatFluxOfCons]
  have hp' : boltzmannMoment1D 2 f - boltzmannMoment1D 1 f ^ 2 / boltzmannMoment1D 0 f ≠ 0 := by
    dsimp [pressureOfCons] at hp_eq; rw [← hp_eq]; exact hp.ne'
  rw [boltzmannMoment1D_zero_eq_density, boltzmannMoment1D_one_eq_density_mul_velocity hρ] at hp' ⊢
  have hp_simp : boltzmannMoment1D 2 f -
      (densityFromDist f * velocityFromDist f) ^ 2 / densityFromDist f =
      boltzmannMoment1D 2 f - densityFromDist f * velocityFromDist f ^ 2 := by
    field_simp [hρ.ne']
  have hne : boltzmannMoment1D 2 f - densityFromDist f * velocityFromDist f ^ 2 ≠ 0 :=
    hp_simp ▸ hp'
  have hden_simp : (densityFromDist f * velocityFromDist f) ^ 2 -
      densityFromDist f * boltzmannMoment1D 2 f =
      -(densityFromDist f * (boltzmannMoment1D 2 f - densityFromDist f * velocityFromDist f ^ 2)) :=
    by ring
  rw [hp_simp, hden_simp]
  field_simp [hρ.ne', hne]; ring

/-- `consToPrim` of moments `(∫ v^0 f, ..., ∫ v^4 f)` equals distribution primitives. -/
theorem consToPrim_boltzmannMoment1D_eq {f : ℝ → ℝ}
    (hf_int : ∀ j ≤ 4, Integrable (fun v ↦ v ^ j * f v))
    (hρ : 0 < densityFromDist f) (hp : 0 < pressureFromDist f) :
    consToPrim (fun i : Fin 5 ↦ boltzmannMoment1D i f) =
      ![densityFromDist f, velocityFromDist f, pressureFromDist f,
        heatFluxFromDist f, kurtosisFromDist f] := by
  ext i; rw [consToPrim_def]; fin_cases i
  · simpa using densityOfCons_boltzmannMoment1D f
  · simpa using velocityOfCons_boltzmannMoment1D f
  · simpa using pressureOfCons_boltzmannMoment1D (fun j hj ↦ hf_int j (by omega)) hρ
  · simpa using heatFluxOfCons_boltzmannMoment1D (fun j hj ↦ hf_int j (by omega)) hρ
  · simpa using kurtosisOfCons_boltzmannMoment1D hf_int hρ hp

/-- Primitive realizability predicate $\rho > 0 \wedge p > 0 \wedge k > 0$
(`momrealize.tex:182`). -/
def IsRealizablePrim (α : Fin 5 → ℝ) : Prop := 0 < α 0 ∧ 0 < α 2 ∧ 0 < α 4
lemma isRealizablePrim_def (α : Fin 5 → ℝ) :
    IsRealizablePrim α = (0 < α 0 ∧ 0 < α 2 ∧ 0 < α 4) := rfl
@[simp, grind =] theorem isRealizablePrim_iff (α : Fin 5 → ℝ) :
    IsRealizablePrim α ↔ 0 < α 0 ∧ 0 < α 2 ∧ 0 < α 4 := Iff.rfl

/-- Conservative realizability predicate $\rho(q) > 0 \wedge p(q) > 0 \wedge k(q) > 0$. -/
def IsRealizableCons (q : Fin 5 → ℝ) : Prop :=
  0 < densityOfCons q ∧ 0 < pressureOfCons q ∧ 0 < kurtosisOfCons q
lemma isRealizableCons_def (q : Fin 5 → ℝ) :
    IsRealizableCons q = (0 < densityOfCons q ∧ 0 < pressureOfCons q ∧ 0 < kurtosisOfCons q) := rfl
theorem isRealizableCons_iff (q : Fin 5 → ℝ) :
    IsRealizableCons q ↔ 0 < densityOfCons q ∧ 0 < pressureOfCons q ∧ 0 < kurtosisOfCons q :=
  Iff.rfl

/-- `primToCons α` is conservative-realizable iff `α` is primitive-realizable. -/
theorem isRealizableCons_primToCons_iff (α : Fin 5 → ℝ) :
    IsRealizableCons (primToCons α) ↔ IsRealizablePrim α := by
  constructor
  · rintro ⟨h0, h2, h4⟩
    have hα0 : 0 < α 0 := by simpa [densityOfCons_apply] using h0
    have hp_eq : pressureOfCons (primToCons α) = α 2 := by
      dsimp [pressureOfCons, primToCons]; field_simp [hα0.ne']; ring
    have hα2 : 0 < α 2 := hp_eq ▸ h2
    have h4' := congrFun (consToPrim_primToCons hα0.ne' hα2.ne') 4
    have hk_eq : kurtosisOfCons (primToCons α) = α 4 := by simpa [consToPrim_def] using h4'
    exact ⟨hα0, hα2, hk_eq ▸ h4⟩
  · rintro ⟨hα0, hα2, hα4⟩
    have hcp := consToPrim_primToCons hα0.ne' hα2.ne'
    have h2 := congrFun hcp 2; have h4 := congrFun hcp 4
    refine ⟨by simpa [densityOfCons_apply] using hα0, ?_, ?_⟩
    · rw [← h2] at hα2; simpa [consToPrim_def] using hα2
    · rw [← h4] at hα4; simpa [consToPrim_def] using hα4

/-- Conservative realizability of `q` implies primitive realizability of `consToPrim q`. -/
theorem isRealizablePrim_consToPrim_of_isRealizableCons {q : Fin 5 → ℝ}
    (hq : IsRealizableCons q) : IsRealizablePrim (consToPrim q) := by
  rcases hq with ⟨h0, h2, h4⟩
  exact ⟨by simpa [consToPrim_def] using h0, by simpa [consToPrim_def] using h2,
    by simpa [consToPrim_def] using h4⟩

/-- `consToPrim q` is primitive-realizable iff `q` is conservative-realizable. -/
theorem isRealizablePrim_consToPrim_iff (q : Fin 5 → ℝ) :
    IsRealizablePrim (consToPrim q) ↔ IsRealizableCons q := by
  simp [isRealizablePrim_iff, isRealizableCons_iff, consToPrim_def]

/-- Under `0 < q 0` and `0 < pressureOfCons q`, `IsRealizableCons q ↔ 0 < kurtosisOfCons q`. -/
theorem isRealizableCons_iff_kurtosis_pos {q : Fin 5 → ℝ} (hρ : 0 < q 0)
    (hp : 0 < pressureOfCons q) : IsRealizableCons q ↔ 0 < kurtosisOfCons q :=
  ⟨fun h ↦ h.2.2, fun hk ↦ ⟨by simpa [densityOfCons_apply] using hρ, hp, hk⟩⟩

/-- Normalized velocity variable $s = (v - u) / \sqrt{T}$ (`momrealize.tex:92`). -/
noncomputable def normalizedVelocity (u T v : ℝ) : ℝ := (v - u) / Real.sqrt T
lemma normalizedVelocity_def (u T v : ℝ) :
    normalizedVelocity u T v = (v - u) / Real.sqrt T := rfl
@[simp, grind =] theorem normalizedVelocity_apply (u T v : ℝ) :
    normalizedVelocity u T v = (v - u) / Real.sqrt T := rfl

/-- Normalized density $\widetilde{f}(s) = \frac{\sqrt{T}}{\rho} f(u + \sqrt{T}\,s)$. -/
noncomputable def normalizedDensity (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  (Real.sqrt (temperatureFromDist f) / densityFromDist f) *
    f (velocityFromDist f + Real.sqrt (temperatureFromDist f) * s)
lemma normalizedDensity_def (f : ℝ → ℝ) (s : ℝ) : normalizedDensity f s =
    (Real.sqrt (temperatureFromDist f) / densityFromDist f) *
      f (velocityFromDist f + Real.sqrt (temperatureFromDist f) * s) := rfl
@[simp, grind =] theorem normalizedDensity_apply (f : ℝ → ℝ) (s : ℝ) : normalizedDensity f s =
    (Real.sqrt (temperatureFromDist f) / densityFromDist f) *
      f (velocityFromDist f + Real.sqrt (temperatureFromDist f) * s) := rfl

/-- Normalized $j$-th moment $\widetilde{\mathsf{M}}_j(f) = \int_{-\infty}^{\infty} s^j
\widetilde{f}(s)\,ds$. -/
noncomputable def normalizedMoment (f : ℝ → ℝ) (j : ℕ) : ℝ :=
  ∫ s : ℝ, s ^ j * normalizedDensity f s
lemma normalizedMoment_def (f : ℝ → ℝ) (j : ℕ) :
    normalizedMoment f j = ∫ s : ℝ, s ^ j * normalizedDensity f s := rfl

/-- Change-of-variables formula for `normalizedMoment f j`. -/
theorem normalizedMoment_eq_central (f : ℝ → ℝ) (j : ℕ)
    (hρ : 0 < densityFromDist f) (hp : 0 < pressureFromDist f) :
    normalizedMoment f j = (densityFromDist f)⁻¹ * (Real.sqrt (temperatureFromDist f))⁻¹ ^ j *
      ∫ v : ℝ, (v - velocityFromDist f) ^ j * f v := by
  have ha_pos : 0 < Real.sqrt (temperatureFromDist f) := Real.sqrt_pos.mpr (div_pos hp hρ)
  have ha_ne : Real.sqrt (temperatureFromDist f) ≠ 0 := ha_pos.ne'
  rw [normalizedMoment_def]
  have hpow : (Real.sqrt (temperatureFromDist f))⁻¹ ^ j *
      Real.sqrt (temperatureFromDist f) ^ j = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ ha_ne, one_pow]
  have hrew : (fun s : ℝ ↦ s ^ j * normalizedDensity f s) = fun s ↦
      (Real.sqrt (temperatureFromDist f) / densityFromDist f *
        (Real.sqrt (temperatureFromDist f))⁻¹ ^ j) * ((Real.sqrt (temperatureFromDist f) * s) ^ j *
          f (velocityFromDist f + Real.sqrt (temperatureFromDist f) * s)) := funext fun s ↦ by
    rw [normalizedDensity_apply, mul_pow]
    calc _ = (Real.sqrt (temperatureFromDist f) / densityFromDist f) *
          ((Real.sqrt (temperatureFromDist f))⁻¹ ^ j * Real.sqrt (temperatureFromDist f) ^ j) *
          (s ^ j * f (velocityFromDist f + Real.sqrt (temperatureFromDist f) * s)) := by
          rw [hpow]; ring
      _ = _ := by ring
  rw [hrew, integral_const_mul, Measure.integral_comp_mul_left
      (fun w : ℝ ↦ w ^ j * f (velocityFromDist f + w)) (Real.sqrt (temperatureFromDist f)),
    smul_eq_mul, abs_of_pos (inv_pos.mpr ha_pos)]
  have hshift : (∫ w : ℝ, w ^ j * f (velocityFromDist f + w)) =
      ∫ v : ℝ, (v - velocityFromDist f) ^ j * f v := by
    simpa [add_sub_cancel_left] using integral_add_left_eq_self (μ := volume)
      (fun v : ℝ ↦ (v - velocityFromDist f) ^ j * f v) (velocityFromDist f)
  rw [hshift]; field_simp [ha_ne, hρ.ne']

private lemma sqrt_inv_pow_eq_rpow_neg_half {T : ℝ} (hT : 0 < T) (j : ℕ) :
    (Real.sqrt T)⁻¹ ^ j = T ^ (-(j : ℝ) / 2) := by
  rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hT.le, ← Real.rpow_neg hT.le]
  ring_nf

/-- **Backward binomial conversion** (`momrealize.tex:103`). -/
theorem normalizedMoment_eq_sum_boltzmannMoment1D {f : ℝ → ℝ} (j : ℕ)
    (hf_int : ∀ k ≤ j, Integrable (fun v ↦ v ^ k * f v))
    (hρ : 0 < densityFromDist f) (hp : 0 < pressureFromDist f) :
    normalizedMoment f j = (densityFromDist f)⁻¹ * (temperatureFromDist f) ^ (-(j : ℝ) / 2) *
      ∑ l ∈ Finset.range (j + 1),
        (j.choose l : ℝ) * (-velocityFromDist f) ^ (j - l) * boltzmannMoment1D l f := by
  have hT_pos : 0 < temperatureFromDist f := div_pos hp hρ
  rw [normalizedMoment_eq_central f j hρ hp,
    (integral_sub_pow_mul_eq_sum (velocityFromDist f) j hf_int).2,
    sqrt_inv_pow_eq_rpow_neg_half hT_pos j]

/-- **Forward binomial conversion** (`momrealize.tex:100`). -/
theorem boltzmannMoment1D_eq_sum_normalizedMoment {f : ℝ → ℝ} (l : ℕ)
    (hf_int : ∀ k ≤ l, Integrable (fun v ↦ v ^ k * f v))
    (hρ : 0 < densityFromDist f) (hp : 0 < pressureFromDist f) :
    boltzmannMoment1D l f = densityFromDist f * ∑ j ∈ Finset.range (l + 1),
      (l.choose j : ℝ) * (temperatureFromDist f) ^ ((j : ℝ) / 2) *
        (velocityFromDist f) ^ (l - j) * normalizedMoment f j := by
  have hT_pos : 0 < temperatureFromDist f := div_pos hp hρ
  have hexp : (fun v : ℝ ↦ v ^ l * f v) = fun v ↦ ∑ j ∈ Finset.range (l + 1),
      ((l.choose j : ℝ) * velocityFromDist f ^ (l - j)) * ((v - velocityFromDist f) ^ j * f v) := by
    ext v; conv_lhs =>
      rw [show v ^ l = ((v - velocityFromDist f) + velocityFromDist f) ^ l by congr 1; ring,
        add_pow]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_j : ∀ j ∈ Finset.range (l + 1), Integrable (fun v : ℝ ↦
      ((l.choose j : ℝ) * velocityFromDist f ^ (l - j)) *
        ((v - velocityFromDist f) ^ j * f v)) := fun j hj ↦
    ((integral_sub_pow_mul_eq_sum (velocityFromDist f) j (fun k hk ↦
      hf_int k (hk.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))).1).const_mul _
  rw [boltzmannMoment1D_def, hexp, integral_finsetSum _ hint_j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, normalizedMoment_eq_central f j hρ hp,
    sqrt_inv_pow_eq_rpow_neg_half hT_pos j]
  have hrpow : temperatureFromDist f ^ ((j : ℝ) / 2) *
      temperatureFromDist f ^ (-(j : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hT_pos, show (j : ℝ) / 2 + -(j : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  calc _ = densityFromDist f * ((l.choose j : ℝ) *
          (temperatureFromDist f ^ ((j : ℝ) / 2) * temperatureFromDist f ^ (-(j : ℝ) / 2)) *
          velocityFromDist f ^ (l - j) *
          ((densityFromDist f)⁻¹ * ∫ v : ℝ, (v - velocityFromDist f) ^ j * f v)) := by
        rw [hrpow]; field_simp [hρ.ne']
    _ = _ := by ring

@[simp] theorem normalizedMoment_zero {f : ℝ → ℝ} (hρ : 0 < densityFromDist f)
    (hp : 0 < pressureFromDist f) : normalizedMoment f 0 = 1 := by
  rw [normalizedMoment_eq_central f 0 hρ hp]
  simp only [pow_zero, mul_one, one_mul, ← densityFromDist_def]; exact inv_mul_cancel₀ hρ.ne'

@[simp] theorem normalizedMoment_one {f : ℝ → ℝ}
    (hf_int : ∀ j ≤ 1, Integrable (fun v ↦ v ^ j * f v))
    (hρ : 0 < densityFromDist f) (hp : 0 < pressureFromDist f) : normalizedMoment f 1 = 0 := by
  rw [normalizedMoment_eq_sum_boltzmannMoment1D 1 hf_int hρ hp, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, tsub_zero, pow_one, Nat.choose_self,
    tsub_self, pow_zero, boltzmannMoment1D_zero_eq_density,
    boltzmannMoment1D_one_eq_density_mul_velocity hρ]; ring

@[simp] theorem normalizedMoment_two {f : ℝ → ℝ} (hρ : 0 < densityFromDist f)
    (hp : 0 < pressureFromDist f) : normalizedMoment f 2 = 1 := by
  have hT_pos : 0 < temperatureFromDist f := div_pos hp hρ
  rw [normalizedMoment_eq_central f 2 hρ hp, ← pressureFromDist_def,
    inv_pow, Real.sq_sqrt hT_pos.le, temperatureFromDist_def]
  field_simp [hρ.ne', hp.ne']

end PrimitiveConservative

/-! ### 3. Truncated Hamburger Realizability and the $S = 4$ Case -/

section TruncatedHamburgerRealizability

/-- Realizability of truncated moments `m 0..S` (`momrealize.tex:111-125`): existence of a
continuous probability density `f ≥ 0` with `∫ s, f s = 1` matching `m j` for `j ≤ S`. -/
def IsRealizableMoments (S : ℕ) (m : ℕ → ℝ) : Prop :=
  ∃ f : ℝ → ℝ, Continuous f ∧ (∀ s : ℝ, 0 ≤ f s) ∧ ∫ s : ℝ, f s = 1 ∧
    ∀ j ≤ S, Integrable (fun s : ℝ ↦ s ^ j * f s) ∧ ∫ s : ℝ, s ^ j * f s = m j
lemma isRealizableMoments_def (S : ℕ) (m : ℕ → ℝ) :
    IsRealizableMoments S m =
      (∃ f : ℝ → ℝ, Continuous f ∧ (∀ s : ℝ, 0 ≤ f s) ∧ ∫ s : ℝ, f s = 1 ∧
        ∀ j ≤ S, Integrable (fun s : ℝ ↦ s ^ j * f s) ∧ ∫ s : ℝ, s ^ j * f s = m j) := rfl
@[simp, grind =]
theorem isRealizableMoments_iff (S : ℕ) (m : ℕ → ℝ) :
    IsRealizableMoments S m ↔
      ∃ f : ℝ → ℝ, Continuous f ∧ (∀ s : ℝ, 0 ≤ f s) ∧ ∫ s : ℝ, f s = 1 ∧
        ∀ j ≤ S, Integrable (fun s : ℝ ↦ s ^ j * f s) ∧ ∫ s : ℝ, s ^ j * f s = m j := Iff.rfl

/-- For normalized sequences ($m_0 = 1$), $D_0 = \det H_1(m) = 1$ (`momrealize.tex:156`). -/
theorem hankelDet_one_normalized {m : ℕ → ℝ} (hm0 : m 0 = 1) :
    (MeasureTheory.hankelMatrix m 1).det = 1 := by
  rw [Matrix.det_fin_one, MeasureTheory.hankelMatrix_apply]; simpa using hm0

/-- For normalized sequences ($m_0 = 1, m_1 = 0, m_2 = 1$), $D_1 = \det H_2(m) = 1$
(`momrealize.tex:157`). -/
theorem hankelDet_two_normalized {m : ℕ → ℝ} (hm0 : m 0 = 1) (hm1 : m 1 = 0) (hm2 : m 2 = 1) :
    (MeasureTheory.hankelMatrix m 2).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [MeasureTheory.hankelMatrix_apply, Fin.val_zero, Fin.val_one, zero_add, add_zero,
    Nat.reduceAdd, hm0, hm1, hm2]; ring

/-- For normalized sequences ($m_0 = 1, m_1 = 0, m_2 = 1$),
$D_2 = \det H_3(m) = m_4 - m_3^2 - 1$ (`momrealize.tex:158-162`). -/
theorem hankelDet_three_normalized {m : ℕ → ℝ} (hm0 : m 0 = 1) (hm1 : m 1 = 0) (hm2 : m 2 = 1) :
    (MeasureTheory.hankelMatrix m 3).det = m 4 - m 3 ^ 2 - 1 := by
  rw [Matrix.det_fin_three]
  simp only [MeasureTheory.hankelMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add,
    add_zero, Nat.reduceAdd, hm0, hm1, hm2]; ring

/-- **Truncated Hamburger realizability theorem (Schmüdgen Theorem 9.27, even $S > 3$)**
(`momrealize.tex:131-150`). -/
theorem truncatedHamburger_realizable_of_det_pos {S : ℕ} (hS_gt : 3 < S) (hS_even : Even S)
    {m : ℕ → ℝ} (hm0 : m 0 = 1) (hm1 : m 1 = 0) (hm2 : m 2 = 1)
    (hdet : ∀ j ≤ S / 2, 0 < (MeasureTheory.hankelMatrix m (j + 1)).det) :
    IsRealizableMoments S m := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, S = 2 * (k + 2) := by
    obtain ⟨N, hN⟩ := even_iff_two_dvd.mp hS_even; exact ⟨N - 2, by omega⟩
  have hdet' : ∀ j ≤ k + 2, 0 < (MeasureTheory.hankelMatrix m (j + 1)).det
    | 0, _ => by rw [hankelDet_one_normalized hm0]; norm_num
    | 1, _ => by rw [hankelDet_two_normalized hm0 hm1 hm2]; norm_num
    | j + 2, hj => hdet (j + 2) (by omega)
  obtain ⟨v, p, μ, -, -, hf_pos, hf_smooth, hf_one, hf_int, hf_mom⟩ :=
    ProbabilityTheory.exists_smooth_pos_prob_density_of_forall_hankel_det_pos hm0 hdet'
  exact ⟨TauCeti.Probability.gaussianMixturePDFReal p μ (fun _ ↦ v),
    hf_smooth.continuous, fun s ↦ (hf_pos s).le, hf_one,
    fun j hj ↦ ⟨hf_int j, hf_mom j (by omega)⟩⟩

/-- Full equivalence for even truncated Hamburger realizability (`S = 2 * N`, `m 0 = 1`). -/
theorem isRealizableMoments_even_iff_forall_det_pos {N : ℕ} {m : ℕ → ℝ} (hm0 : m 0 = 1) :
    IsRealizableMoments (2 * N) m ↔
      ∀ j ≤ N, 0 < (MeasureTheory.hankelMatrix m (j + 1)).det := by
  rw [← ProbabilityTheory.exists_pos_density_represents_truncated_hamburger_iff_of_continuous hm0]
  refine ⟨fun ⟨f, hf_cont, hf_nn, hf_one, hf_mom⟩ ↦ ⟨f, hf_cont, hf_nn, ?_,
    fun k hk ↦ (hf_mom k hk).1, fun k hk ↦ (hf_mom k hk).2⟩, fun hdet ↦ ?_⟩
  · by_contra hno; push Not at hno
    have hf0 : ∀ x : ℝ, f x = 0 := fun x ↦ le_antisymm (hno x) (hf_nn x)
    have h0 : ∫ x : ℝ, f x = 0 := by simp [hf0]
    linarith
  · obtain ⟨v, p, μ, -, -, hf_pos, hf_smooth, hf_one, hf_int, hf_mom⟩ :=
      ProbabilityTheory.exists_smooth_pos_prob_density_of_forall_hankel_det_pos hm0
        ((ProbabilityTheory.exists_pos_density_represents_truncated_hamburger_iff_of_continuous
          hm0).mp hdet)
    exact ⟨TauCeti.Probability.gaussianMixturePDFReal p μ (fun _ ↦ v), hf_smooth.continuous,
      fun s ↦ (hf_pos s).le, hf_one, fun j hj ↦ ⟨hf_int j, hf_mom j hj⟩⟩

/-- Normalized $S = 4$ realizability is equivalent to $\det H_3(m) > 0$. -/
theorem normalizedFour_realizable_iff_det_pos {m : ℕ → ℝ}
    (hm0 : m 0 = 1) (hm1 : m 1 = 0) (hm2 : m 2 = 1) :
    IsRealizableMoments 4 m ↔ 0 < (MeasureTheory.hankelMatrix m 3).det := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, isRealizableMoments_even_iff_forall_det_pos hm0]
  refine ⟨fun h ↦ h 2 le_rfl, fun h2 j hj ↦ ?_⟩
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · rw [hankelDet_one_normalized hm0]; norm_num
  · rw [hankelDet_two_normalized hm0 hm1 hm2]; norm_num
  · exact h2

/-- Normalized $S = 4$ realizability is equivalent to $m_4 > m_3^2 + 1$
(`\label{eqn:realizability}`). -/
theorem normalizedFour_realizable_iff {m : ℕ → ℝ}
    (hm0 : m 0 = 1) (hm1 : m 1 = 0) (hm2 : m 2 = 1) :
    IsRealizableMoments 4 m ↔ m 3 ^ 2 + 1 < m 4 := by
  rw [normalizedFour_realizable_iff_det_pos hm0 hm1 hm2, hankelDet_three_normalized hm0 hm1 hm2]
  constructor <;> intro h <;> linarith

/-- Link between the $S = 4$ Hankel determinant and modified kurtosis
(`\label{eqn:realizability_prim}`):
$\widetilde{\mathsf{M}}_4 - \widetilde{\mathsf{M}}_3^2 - 1 = \frac{\rho\,k}{p^2}$. -/
theorem normalizedFour_sub_sq_eq_kurtosis_ratio {f : ℝ → ℝ}
    (hρ : 0 < densityFromDist f) (hp : 0 < pressureFromDist f) :
    normalizedMoment f 4 - normalizedMoment f 3 ^ 2 - 1 =
      densityFromDist f * kurtosisFromDist f / pressureFromDist f ^ 2 := by
  have hT_pos : 0 < temperatureFromDist f := div_pos hp hρ
  have hm3_sq : normalizedMoment f 3 ^ 2 =
      densityFromDist f * heatFluxFromDist f ^ 2 / pressureFromDist f ^ 3 := by
    rw [normalizedMoment_eq_central f 3 hρ hp, sqrt_inv_pow_eq_rpow_neg_half hT_pos 3,
      ← heatFluxFromDist_def]
    have hrpow : (temperatureFromDist f ^ (-(3 : ℝ) / 2)) ^ 2 =
        temperatureFromDist f ^ (-((3 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num
    rw [show (-(3 : ℕ) : ℝ) / 2 = -(3 : ℝ) / 2 by norm_num, mul_pow, mul_pow, hrpow,
      Real.rpow_neg hT_pos.le, Real.rpow_natCast, temperatureFromDist_def]
    field_simp [hρ.ne', hp.ne']
  have hm4 : normalizedMoment f 4 =
      densityFromDist f * kurtosisFromDist f / pressureFromDist f ^ 2 + 1 +
        densityFromDist f * heatFluxFromDist f ^ 2 / pressureFromDist f ^ 3 := by
    rw [normalizedMoment_eq_central f 4 hρ hp, sqrt_inv_pow_eq_rpow_neg_half hT_pos 4]
    have hk : ∫ v : ℝ, (v - velocityFromDist f) ^ 4 * f v = kurtosisFromDist f +
        (pressureFromDist f ^ 3 + densityFromDist f * heatFluxFromDist f ^ 2) /
          (densityFromDist f * pressureFromDist f) := by rw [kurtosisFromDist_def]; ring
    have hrpow : temperatureFromDist f ^ (-((4 : ℕ) : ℝ) / 2) = (temperatureFromDist f ^ 2)⁻¹ := by
      rw [show (-((4 : ℕ) : ℝ) / 2) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hT_pos.le,
        Real.rpow_natCast]
    rw [hk, hrpow, temperatureFromDist_def]; field_simp [hρ.ne', hp.ne']; ring
  rw [hm4, hm3_sq]; ring

/-- For `f` with integrable moments through order `4` and `ρ, p > 0`, `normalizedMoment f` is
realizable up to order `4` iff `0 < kurtosisFromDist f`. -/
theorem isRealizableMoments_four_normalizedMoment_iff {f : ℝ → ℝ}
    (hf_int : ∀ j ≤ 4, Integrable (fun v ↦ v ^ j * f v))
    (hρ : 0 < densityFromDist f) (hp : 0 < pressureFromDist f) :
    IsRealizableMoments 4 (normalizedMoment f) ↔ 0 < kurtosisFromDist f := by
  have hm0 : normalizedMoment f 0 = 1 := normalizedMoment_zero hρ hp
  have hm1 : normalizedMoment f 1 = 0 :=
    normalizedMoment_one (fun j hj ↦ hf_int j (by omega)) hρ hp
  have hm2 : normalizedMoment f 2 = 1 := normalizedMoment_two hρ hp
  rw [normalizedFour_realizable_iff_det_pos hm0 hm1 hm2, hankelDet_three_normalized hm0 hm1 hm2,
    normalizedFour_sub_sq_eq_kurtosis_ratio hρ hp, lt_div_iff₀ (sq_pos_of_pos hp), zero_mul]
  exact ⟨fun h ↦ pos_of_mul_pos_right h hρ.le, fun hk ↦ mul_pos hρ hk⟩

/-- General Maxwellian density $f(v) = \rho\,\varphi_{u, T}(v)$ (`momrealize.tex:171`). -/
noncomputable def maxwellianPDF (ρ u T v : ℝ) : ℝ := ρ * gaussianPDFReal u T.toNNReal v
lemma maxwellianPDF_def (ρ u T v : ℝ) :
    maxwellianPDF ρ u T v = ρ * gaussianPDFReal u T.toNNReal v := rfl

private lemma maxwellianPDF_primitives {ρ T : ℝ} (u : ℝ) (hρ : 0 < ρ) (hT : 0 < T) :
    densityFromDist (maxwellianPDF ρ u T) = ρ ∧
      velocityFromDist (maxwellianPDF ρ u T) = u ∧
      pressureFromDist (maxwellianPDF ρ u T) = ρ * T := by
  have hv_ne : T.toNNReal ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; exact not_le_of_gt hT
  have hv_coe : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT.le
  have hdens : densityFromDist (maxwellianPDF ρ u T) = ρ := by
    rw [densityFromDist_def]; simp only [maxwellianPDF_def]
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one u hv_ne, mul_one]
  have hvel : velocityFromDist (maxwellianPDF ρ u T) = u := by
    rw [velocityFromDist_def, hdens]; simp only [maxwellianPDF_def]
    have heq : (fun v : ℝ ↦ v * (ρ * gaussianPDFReal u T.toNNReal v)) =
        fun v ↦ ρ * (v ^ 1 * gaussianPDFReal u T.toNNReal v) := funext fun v ↦ by ring
    rw [heq, integral_const_mul, integral_pow_mul_gaussianPDFReal' u hv_ne 1]
    simp_rw [pow_one, integral_id_gaussianReal]; field_simp [hρ.ne']
  have hpres : pressureFromDist (maxwellianPDF ρ u T) = ρ * T := by
    rw [pressureFromDist_def, hvel]; simp only [maxwellianPDF_def]
    have heq : (fun v : ℝ ↦ (v - u) ^ 2 * (ρ * gaussianPDFReal u T.toNNReal v)) =
        fun v ↦ ρ * (gaussianPDFReal u T.toNNReal v • (v - u) ^ 2) :=
      funext fun v ↦ by rw [smul_eq_mul]; ring
    rw [heq, integral_const_mul, ← integral_gaussianReal_eq_integral_smul hv_ne]
    have hcm2 := TauCeti.Probability.centralMoment_id_two_mul_gaussianReal u T.toNNReal 1
    simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
      pow_one, Nat.reduceSub, mul_one, hv_coe] at hcm2
    norm_num [Nat.doubleFactorial] at hcm2; exact congrArg (ρ * ·) hcm2
  exact ⟨hdens, hvel, hpres⟩

/-- General Maxwellian normalization invariance (`momrealize.tex:171-175`):
`normalizedDensity (maxwellianPDF ρ u T) = gaussianPDFReal 0 1` for $\rho > 0, T > 0$. -/
theorem normalizedDensity_maxwellianPDF {ρ T : ℝ} (u : ℝ) (hρ : 0 < ρ) (hT : 0 < T) :
    normalizedDensity (maxwellianPDF ρ u T) = gaussianPDFReal 0 1 := by
  obtain ⟨hdens, hvel, hpres⟩ := maxwellianPDF_primitives u hρ hT
  have htemp : temperatureFromDist (maxwellianPDF ρ u T) = T := by
    rw [temperatureFromDist_def, hpres, hdens]; field_simp [hρ.ne']
  have hv_coe : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT.le
  ext s
  rw [normalizedDensity_apply, hdens, hvel, htemp, maxwellianPDF_def,
    TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one u T.toNNReal, hv_coe]
  have hsqrt_ne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
  rw [add_sub_cancel_left, mul_div_cancel_left₀ s hsqrt_ne]; field_simp [hρ.ne', hsqrt_ne]

/-- For the standard Maxwellian `gaussianPDFReal 0 1`, `normalizedDensity` is itself. -/
theorem normalizedDensity_gaussianPDFReal_zero_one :
    normalizedDensity (gaussianPDFReal 0 1) = gaussianPDFReal 0 1 := by
  have heq : gaussianPDFReal 0 1 = maxwellianPDF 1 0 1 := funext fun v ↦ by simp [maxwellianPDF_def]
  conv_lhs => rw [heq]
  exact normalizedDensity_maxwellianPDF 0 one_pos one_pos

private lemma boltzmannMoment1D_gaussianPDFReal_zero_one (k : ℕ) :
    boltzmannMoment1D k (gaussianPDFReal 0 1) = ∫ v : ℝ, v ^ k ∂gaussianReal 0 1 := by
  rw [boltzmannMoment1D_def, integral_pow_mul_gaussianPDFReal' 0 one_ne_zero k]

@[simp] theorem normalizedMoment_gaussianPDFReal_zero_one_three :
    normalizedMoment (gaussianPDFReal 0 1) 3 = 0 := by
  rw [normalizedMoment_def, normalizedDensity_gaussianPDFReal_zero_one,
    ← boltzmannMoment1D_def, boltzmannMoment1D_gaussianPDFReal_zero_one]
  simpa [centralMoment, integral_id_gaussianReal] using
    TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 1

@[simp] theorem normalizedMoment_gaussianPDFReal_zero_one_four :
    normalizedMoment (gaussianPDFReal 0 1) 4 = 3 := by
  rw [normalizedMoment_def, normalizedDensity_gaussianPDFReal_zero_one,
    ← boltzmannMoment1D_def, boltzmannMoment1D_gaussianPDFReal_zero_one]
  simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1

private lemma normalizedMoment_gaussianPDFReal_zero_one_base :
    normalizedMoment (gaussianPDFReal 0 1) 0 = 1 ∧
      normalizedMoment (gaussianPDFReal 0 1) 1 = 0 ∧
      normalizedMoment (gaussianPDFReal 0 1) 2 = 1 := by
  have heq : gaussianPDFReal 0 1 = maxwellianPDF 1 0 1 := funext fun v ↦ by simp [maxwellianPDF_def]
  obtain ⟨hd1, -, hp1⟩ := maxwellianPDF_primitives (ρ := 1) (T := 1) 0 one_pos one_pos
  have hd : 0 < densityFromDist (gaussianPDFReal 0 1) := by rw [heq, hd1]; norm_num
  have hp : 0 < pressureFromDist (gaussianPDFReal 0 1) := by rw [heq, hp1]; norm_num
  exact ⟨normalizedMoment_zero hd hp,
    normalizedMoment_one (fun j _ ↦ integrable_pow_mul_gaussianPDFReal' 0 one_ne_zero j) hd hp,
    normalizedMoment_two hd hp⟩

/-- Standard Maxwellian third Hankel determinant equals $D_2 = 2 > 0$ (`momrealize.tex:171-176`). -/
theorem hankelDet_three_gaussianPDFReal_zero_one :
    (MeasureTheory.hankelMatrix (normalizedMoment (gaussianPDFReal 0 1)) 3).det = 2 := by
  obtain ⟨hm0, hm1, hm2⟩ := normalizedMoment_gaussianPDFReal_zero_one_base
  rw [hankelDet_three_normalized hm0 hm1 hm2, normalizedMoment_gaussianPDFReal_zero_one_three,
    normalizedMoment_gaussianPDFReal_zero_one_four]; norm_num

/-- **Maxwellian equilibrium witness**: `gaussianPDFReal 0 1` satisfies `IsRealizableMoments 4`
with $D_2 = 2 > 0$. -/
theorem isRealizableMoments_gaussianPDFReal_zero_one :
    IsRealizableMoments 4 (normalizedMoment (gaussianPDFReal 0 1)) := by
  obtain ⟨hm0, hm1, hm2⟩ := normalizedMoment_gaussianPDFReal_zero_one_base
  rw [normalizedFour_realizable_iff_det_pos hm0 hm1 hm2,
    hankelDet_three_gaussianPDFReal_zero_one]; norm_num

/-- General Maxwellian third normalized moment vanishes (`momrealize.tex:173`). -/
theorem normalizedMoment_maxwellianPDF_three {ρ T : ℝ} (u : ℝ) (hρ : 0 < ρ) (hT : 0 < T) :
    normalizedMoment (maxwellianPDF ρ u T) 3 = 0 := by
  rw [normalizedMoment_def, normalizedDensity_maxwellianPDF u hρ hT,
    ← normalizedDensity_gaussianPDFReal_zero_one, ← normalizedMoment_def,
    normalizedMoment_gaussianPDFReal_zero_one_three]

/-- General Maxwellian fourth normalized moment equals three (`momrealize.tex:174`). -/
theorem normalizedMoment_maxwellianPDF_four {ρ T : ℝ} (u : ℝ) (hρ : 0 < ρ) (hT : 0 < T) :
    normalizedMoment (maxwellianPDF ρ u T) 4 = 3 := by
  rw [normalizedMoment_def, normalizedDensity_maxwellianPDF u hρ hT,
    ← normalizedDensity_gaussianPDFReal_zero_one, ← normalizedMoment_def,
    normalizedMoment_gaussianPDFReal_zero_one_four]

/-- Conservative moments of any Maxwellian ($\rho > 0, T > 0$) lie in `IsRealizableCons`. -/
theorem isRealizableCons_maxwellianPDF {ρ T : ℝ} (u : ℝ) (hρ : 0 < ρ) (hT : 0 < T) :
    IsRealizableCons (primToCons ![ρ, u, ρ * T, 0, 2 * ρ * T ^ 2]) := by
  rw [isRealizableCons_primToCons_iff, isRealizablePrim_iff]
  exact ⟨hρ, mul_pos hρ hT, mul_pos (mul_pos two_pos hρ) (sq_pos_of_pos hT)⟩

/-- Skewed non-equilibrium $S = 4$ witness `(1, 0, 1, 1, 3)` satisfying `IsRealizableMoments 4`
and `IsRealizableCons`. -/
theorem isRealizableMoments_skewed_four :
    IsRealizableMoments 4 (ProbabilityTheory.truncatedMomentFiveSeq 1 3) ∧
      IsRealizableCons ![1, 0, 1, 1, 3] := by
  refine ⟨?_, by rw [isRealizableCons_iff]; simp only [densityOfCons_apply, pressureOfCons_apply,
    kurtosisOfCons_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num⟩
  obtain ⟨f, hf_pos, hf_smooth, hf_one, hf_int, hf_mom⟩ :=
    ProbabilityTheory.exists_smooth_pos_density_skewed_four
  exact ⟨f, hf_smooth.continuous, fun s ↦ (hf_pos s).le, hf_one,
    fun j hj ↦ ⟨hf_int j, hf_mom j hj⟩⟩

/-- Rademacher boundary witness `(1, 0, 1, 0, 1)`: has $D_2 = 0$, fails
`IsRealizableMoments 4`, and fails `IsRealizableCons`. -/
theorem not_isRealizableMoments_rademacher :
    ¬ IsRealizableMoments 4 (ProbabilityTheory.truncatedMomentFiveSeq 0 1) ∧
      ¬ IsRealizableCons ![1, 0, 1, 0, 1] := by
  refine ⟨?_, by rw [isRealizableCons_iff]; simp only [densityOfCons_apply, pressureOfCons_apply,
    kurtosisOfCons_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num⟩
  rintro ⟨f, hf_cont, hf_nonneg, -, hf_mom⟩
  exact ProbabilityTheory.not_exists_continuous_density_rademacher_four.2.2.2
    ⟨f, hf_cont, hf_nonneg, fun k hk ↦ (hf_mom k hk).1, fun k hk ↦ (hf_mom k hk).2⟩

end TruncatedHamburgerRealizability

end Papers.arxiv_2111_03709
