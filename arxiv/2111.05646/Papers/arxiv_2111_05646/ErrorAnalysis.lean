module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João H. Romeiro, Frederico Brito, "Quantum
   amplitude damping for solving homogeneous linear differential equations: A noninterferometric
   algorithm", arXiv:2111.05646, https://arxiv.org/abs/2111.05646, DOI:
   https://doi.org/10.1103/PhysRevA.107.012431. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05646.GeneralizedHermitian
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity and End-to-End Error Analysis

Formalizes Section 5 (Eqs. 9–10, lines 308–351) and Appendix C (Eqs. 15–18, lines 451–563) of
Romeiro and Brito (`arXiv:2111.05646`), including the exact Hilbert-space Parseval error identity
for the unapproximated 3-register quantum circuit and sharp end-to-end phase-register bounds in both
the positive-definite and generalized Hermitian formulations:

* **Section 5.1–5.2:** `totalSimulatedTime_eq`, `simAD_twoQubit_gateCount`,
  `exp_diff_le_of_abs_sub_le`, `inv_log_one_add_bounds`, `isTheta_inv_log_one_add_exp`,
  `simple_global_error_le`, `simple_L_sufficient`, `simple_L_lower_bound_scaling_t`,
  `polylog_complexity_speedup`.
* **Appendix C:** `circuit_error_sq_eq_parseval`, `circuit_error_sq_le_norm_sq_mul_max`,
  `mode_error_sq_split`, `qpe_tail_error_sq_le`, `qpe_register_size_sufficient`,
  `precision_error_sq_le`, `precision_error_split_le`,
  `phase_register_size_end_to_end_posDef`, `phase_register_size_end_to_end_generalized`.
-/

public section

namespace Papers.arxiv_2111_05646

open scoped ComplexOrder Kronecker Matrix
open Asymptotics Filter Matrix NormedSpace

section Section5Complexity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Section 5.1 (line 318):** total simulated Hamiltonian evolution time across all `l`
controlled-`ℳ^{2^j}` gates in QPE equals `(2^l - 1) * (2π / ‖A‖₂)`. -/
theorem totalSimulatedTime_eq (aNorm : ℝ) (l : ℕ) :
    ∑ j ∈ Finset.range l, ((2 ^ j : ℕ) : ℝ) * (2 * Real.pi / aNorm) =
      (((2 ^ l : ℕ) : ℝ) - 1) * (2 * Real.pi / aNorm) := by
  rw [← Finset.sum_mul]
  congr 1
  induction l with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast
    ring

/-- **Section 5.1 (line 318) & Fig. 2:** the `l`-module `sim`-AD stage uses `2 l` elementary
two-qubit controlled gates (`ctrlRotY` + `CNOT` per module). -/
theorem simAD_twoQubit_gateCount (l : ℕ) :
    ∑ _k ∈ Finset.range l, (2 : ℕ) = 2 * l := by
  simp [mul_comm]

/-- **Section 5.1 (line 328) & Appendix C (lines 524, 542):** sharp propagation of an additive
eigenvalue error `|b - a| ≤ δ` into the exponential `|exp(b t) - exp(a t)|` for `t ≥ 0`. -/
theorem exp_diff_le_of_abs_sub_le {a b δ M t : ℝ} (ht : 0 ≤ t) (hδ : |b - a| ≤ δ) (haM : a ≤ M) :
    |Real.exp (b * t) - Real.exp (a * t)| ≤ Real.exp (a * t) * (Real.exp (δ * t) - 1) ∧
    Real.exp (a * t) * (Real.exp (δ * t) - 1) ≤ Real.exp (M * t) * (Real.exp (δ * t) - 1) := by
  have hδ_nn : 0 ≤ δ := le_trans (abs_nonneg _) hδ
  have hexp_δ_ge : 1 ≤ Real.exp (δ * t) := Real.one_le_exp (mul_nonneg hδ_nn ht)
  have hfirst : |Real.exp (b * t) - Real.exp (a * t)| ≤
      Real.exp (a * t) * (Real.exp (δ * t) - 1) := by
    rcases le_or_gt a b with hab | hba
    · have hdiff_le : (b - a) * t ≤ δ * t := by
        have hba_le : b - a ≤ δ := by rwa [abs_of_nonneg (by linarith)] at hδ
        exact mul_le_mul_of_nonneg_right hba_le ht
      have hexp_ge : Real.exp (a * t) ≤ Real.exp (b * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab ht)
      rw [abs_of_nonneg (by linarith)]
      have hfac : Real.exp (b * t) - Real.exp (a * t) =
          Real.exp (a * t) * (Real.exp ((b - a) * t) - 1) := by
        rw [mul_sub, mul_one, ← Real.exp_add]
        have harg : a * t + (b - a) * t = b * t := by ring
        rw [harg]
      rw [hfac]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_le_exp.mpr hdiff_le])
        (Real.exp_pos _).le
    · have hdiff_le : (a - b) * t ≤ δ * t := by
        have hab_le : a - b ≤ δ := by
          have := abs_of_neg (show b - a < 0 by linarith)
          linarith
        exact mul_le_mul_of_nonneg_right hab_le ht
      have hexp_le : Real.exp (b * t) ≤ Real.exp (a * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hba.le ht)
      rw [abs_of_nonpos (by linarith)]
      have hfac : -(Real.exp (b * t) - Real.exp (a * t)) =
          Real.exp (a * t) * (1 - Real.exp (-((a - b) * t))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]
        have harg : a * t + -((a - b) * t) = b * t := by ring
        rw [harg]; ring
      rw [hfac]
      have hsym : 1 - Real.exp (-((a - b) * t)) ≤ Real.exp ((a - b) * t) - 1 := by
        set u := (a - b) * t
        have heu : 0 < Real.exp u := Real.exp_pos u
        rw [Real.exp_neg]
        have hsq : 0 ≤ (Real.exp u - 1) ^ 2 := sq_nonneg _
        have hmul : (Real.exp u)⁻¹ * Real.exp u = 1 := inv_mul_cancel₀ heu.ne'
        have h2 : 2 ≤ Real.exp u + (Real.exp u)⁻¹ := by
          have : 2 * Real.exp u ≤ Real.exp u * Real.exp u + 1 := by nlinarith
          have hdiv := div_le_div_of_nonneg_right this heu.le
          have hl : 2 * Real.exp u / Real.exp u = 2 := by field_simp [heu.ne']
          have hr : (Real.exp u * Real.exp u + 1) / Real.exp u =
              Real.exp u + (Real.exp u)⁻¹ := by field_simp [heu.ne']
          linarith
        linarith
      exact mul_le_mul_of_nonneg_left
        (le_trans hsym (by linarith [Real.exp_le_exp.mpr hdiff_le])) (Real.exp_pos _).le
  refine ⟨hfirst, ?_⟩
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right haM ht)) (by linarith)

/-- **Section 5.1 (line 331) & Appendix C (line 532):** explicit two-sided bounds
`1 / y ≤ 1 / log(1 + y) ≤ 1 / y + 1` for every `y > 0`. -/
theorem inv_log_one_add_bounds {y : ℝ} (hy : 0 < y) :
    1 / y ≤ 1 / Real.log (1 + y) ∧ 1 / Real.log (1 + y) ≤ 1 / y + 1 := by
  have h1y_pos : 0 < 1 + y := by linarith
  have hlog_pos : 0 < Real.log (1 + y) := Real.log_pos (by linarith)
  have hlog_le : Real.log (1 + y) ≤ y := by
    have h := Real.log_le_sub_one_of_pos h1y_pos
    linarith
  have hlog_ge : y / (1 + y) ≤ Real.log (1 + y) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1y_pos)
    rw [Real.log_inv] at h
    have hrew : (1 + y)⁻¹ - 1 = -(y / (1 + y)) := by field_simp [h1y_pos.ne']; ring
    linarith
  constructor
  · exact one_div_le_one_div_of_le hlog_pos hlog_le
  · have hstep : 1 / Real.log (1 + y) ≤ 1 / (y / (1 + y)) :=
      one_div_le_one_div_of_le (div_pos hy h1y_pos) hlog_ge
    have hrew : 1 / (y / (1 + y)) = 1 / y + 1 := by field_simp [hy.ne', h1y_pos.ne']
    rwa [hrew] at hstep

/-- **Section 5.1 (line 331) & Appendix C (line 532):** asymptotic equivalence
`1 / log(1 + a exp(-b x)) =Θ[atTop] exp(b x) / a` for `a > 0, b > 0`. -/
theorem isTheta_inv_log_one_add_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (fun x : ℝ ↦ 1 / Real.log (1 + a * Real.exp (-b * x))) =Θ[atTop]
      (fun x : ℝ ↦ Real.exp (b * x) / a) := by
  refine ⟨?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2, Filter.eventually_atTop.mpr ⟨Real.log a / b, fun x hx ↦ ?_⟩⟩
    have hy_pos : 0 < a * Real.exp (-b * x) := mul_pos ha (Real.exp_pos _)
    have hlog_pos : 0 < Real.log (1 + a * Real.exp (-b * x)) := Real.log_pos (by linarith)
    have hbx : Real.log a ≤ b * x := by
      have := (div_le_iff₀ hb).mp hx
      linarith
    have hy_le1 : a * Real.exp (-b * x) ≤ 1 := by
      have h1 : Real.exp (Real.log a) ≤ Real.exp (b * x) := Real.exp_le_exp.mpr hbx
      rw [Real.exp_log ha] at h1
      rw [show -b * x = -(b * x) by ring, Real.exp_neg]
      have h2 := mul_le_mul_of_nonneg_right h1 (inv_pos.mpr (Real.exp_pos (b * x))).le
      rwa [mul_inv_cancel₀ (Real.exp_pos (b * x)).ne'] at h2
    have hbd := (inv_log_one_add_bounds hy_pos).2
    have hinv_eq : 1 / (a * Real.exp (-b * x)) = Real.exp (b * x) / a := by
      rw [show -b * x = -(b * x) by ring, Real.exp_neg]
      field_simp [ha.ne', (Real.exp_pos (b * x)).ne']
    have hge1 : 1 ≤ Real.exp (b * x) / a := by
      rw [← hinv_eq]
      exact (one_le_div hy_pos).mpr hy_le1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    linarith
  · rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.Eventually.of_forall fun x ↦ ?_⟩
    have hy_pos : 0 < a * Real.exp (-b * x) := mul_pos ha (Real.exp_pos _)
    have hlog_pos : 0 < Real.log (1 + a * Real.exp (-b * x)) := Real.log_pos (by linarith)
    have hbd := (inv_log_one_add_bounds hy_pos).1
    have hinv_eq : 1 / (a * Real.exp (-b * x)) = Real.exp (b * x) / a := by
      rw [show -b * x = -(b * x) by ring, Real.exp_neg]
      field_simp [ha.ne', (Real.exp_pos (b * x)).ne']
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    linarith

/-- **Section 5.1 (lines 326–336):** simple eigenvalue-approximation global error bound for
approximating `x(t)` by `∑_i c̃_i exp(b_i t) v_i` whenever `|b_i - a_i| ≤ ‖A‖₂ / L`. -/
theorem simple_global_error_le {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (x₀ : EuclideanSpace ℂ ι)
    {t : ℝ} (ht : 0 ≤ t) {L : ℕ} (hL : 1 ≤ L) (b : ι → ℝ)
    (hb : ∀ i : ι, |b i - hA.eigenvalues i| ≤ spectralOpNorm A / (L : ℝ)) :
    ‖(∑ i : ι, ((Real.exp (b i * t) : ℝ) : ℂ) • (eigenCoeff hA x₀ i • hA.eigenvectorBasis i)) -
        exactSolution A x₀ t‖ ≤
      ‖x₀‖ * Real.exp (spectralOpNorm A * t) * (Real.exp (spectralOpNorm A * t / (L : ℝ)) - 1) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hAnorm_nn : 0 ≤ spectralOpNorm A := spectralOpNorm_nonneg A
  have hrhs_nn : 0 ≤ Real.exp (spectralOpNorm A * t) *
      (Real.exp (spectralOpNorm A * t / (L : ℝ)) - 1) := by
    have : 1 ≤ Real.exp (spectralOpNorm A * t / (L : ℝ)) :=
      Real.one_le_exp (by positivity)
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  set diff : EuclideanSpace ℂ ι :=
    (∑ i : ι, ((Real.exp (b i * t) : ℝ) : ℂ) • (eigenCoeff hA x₀ i • hA.eigenvectorBasis i)) -
      exactSolution A x₀ t
  have hdiff_eq : diff = ∑ i : ι,
      (((Real.exp (b i * t) - Real.exp (hA.eigenvalues i * t) : ℝ) : ℂ) * eigenCoeff hA x₀ i) •
        hA.eigenvectorBasis i := by
    simp only [diff, exactSolution_eq_sum_eigenbasis hA x₀ t, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, smul_smul, ← sub_smul, ← sub_mul, Complex.ofReal_sub]
  have hsq : ‖diff‖ ^ 2 ≤
      (‖x₀‖ * (Real.exp (spectralOpNorm A * t) *
        (Real.exp (spectralOpNorm A * t / (L : ℝ)) - 1))) ^ 2 := by
    rw [← hA.eigenvectorBasis.repr.norm_map diff, EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ i : ι,
        ‖(hA.eigenvectorBasis.repr diff).ofLp i‖ ^ 2 =
          |Real.exp (b i * t) - Real.exp (hA.eigenvalues i * t)| ^ 2 *
            ‖eigenCoeff hA x₀ i‖ ^ 2 := by
      intro i
      have hrepr : (hA.eigenvectorBasis.repr diff).ofLp i =
          (((Real.exp (b i * t) - Real.exp (hA.eigenvalues i * t) : ℝ) : ℂ) *
            eigenCoeff hA x₀ i) := by
        rw [hdiff_eq]
        simp [map_sum, map_smul, OrthonormalBasis.repr_self, Pi.single_apply]
      rw [hrepr, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    simp_rw [hcoord]
    calc ∑ i : ι, |Real.exp (b i * t) - Real.exp (hA.eigenvalues i * t)| ^ 2 *
            ‖eigenCoeff hA x₀ i‖ ^ 2
        ≤ ∑ i : ι, (Real.exp (spectralOpNorm A * t) *
              (Real.exp (spectralOpNorm A * t / (L : ℝ)) - 1)) ^ 2 *
            ‖eigenCoeff hA x₀ i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hbd := exp_diff_le_of_abs_sub_le ht (hb i) (eigenvalue_le_spectralOpNorm hA i)
          have hle : |Real.exp (b i * t) - Real.exp (hA.eigenvalues i * t)| ≤
              Real.exp (spectralOpNorm A * t) *
                (Real.exp (spectralOpNorm A * t / (L : ℝ)) - 1) := by
            have hmul : spectralOpNorm A / (L : ℝ) * t = spectralOpNorm A * t / (L : ℝ) := by ring
            rw [hmul] at hbd
            exact le_trans hbd.1 hbd.2
          have hsq_i := sq_le_sq' (by linarith [abs_nonneg (Real.exp (b i * t) -
            Real.exp (hA.eigenvalues i * t))]) hle
          exact mul_le_mul_of_nonneg_right hsq_i (sq_nonneg _)
      _ = (Real.exp (spectralOpNorm A * t) *
              (Real.exp (spectralOpNorm A * t / (L : ℝ)) - 1)) ^ 2 *
            ∑ i : ι, ‖eigenCoeff hA x₀ i‖ ^ 2 := (Finset.mul_sum ..).symm
      _ = (‖x₀‖ * (Real.exp (spectralOpNorm A * t) *
            (Real.exp (spectralOpNorm A * t / (L : ℝ)) - 1))) ^ 2 := by
          rw [sum_norm_sq_eigenCoeff hA x₀, mul_pow]
          ring
  have hlin : ‖diff‖ ≤ ‖x₀‖ * (Real.exp (spectralOpNorm A * t) *
      (Real.exp (spectralOpNorm A * t / (L : ℝ)) - 1)) := by
    nlinarith [norm_nonneg diff, mul_nonneg (norm_nonneg x₀) hrhs_nn]
  simpa [mul_assoc] using hlin

/-- **Section 5.1 Eq. 10 (`Eq:bigL`, lines 336–340):** choosing
`L ≥ ‖A‖₂ t (‖x₀‖ exp(‖A‖₂ t) / ε + 1)` guarantees global error `≤ ε` in the simple model. -/
theorem simple_L_sufficient {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {x₀ : EuclideanSpace ℂ ι}
    (hx₀ : x₀ ≠ 0) {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) {L : ℕ} (hL : 1 ≤ L)
    (hL_ge : spectralOpNorm A * t *
        (‖x₀‖ * Real.exp (spectralOpNorm A * t) / ε + 1) ≤ (L : ℝ))
    (b : ι → ℝ) (hb : ∀ i : ι, |b i - hA.eigenvalues i| ≤ spectralOpNorm A / (L : ℝ)) :
    ‖(∑ i : ι, ((Real.exp (b i * t) : ℝ) : ℂ) • (eigenCoeff hA x₀ i • hA.eigenvectorBasis i)) -
        exactSolution A x₀ t‖ ≤ ε := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnx : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  set y : ℝ := ε / (‖x₀‖ * Real.exp (spectralOpNorm A * t))
  have hy_pos : 0 < y := div_pos hε (mul_pos hnx (Real.exp_pos _))
  have hlog_pos : 0 < Real.log (1 + y) := Real.log_pos (by linarith)
  have hinv_eq : 1 / y + 1 = ‖x₀‖ * Real.exp (spectralOpNorm A * t) / ε + 1 := by
    simp only [y]
    field_simp [hε.ne', hnx.ne', (Real.exp_pos (spectralOpNorm A * t)).ne']
  have hL_ge_log : spectralOpNorm A * t / Real.log (1 + y) ≤ (L : ℝ) := by
    calc spectralOpNorm A * t / Real.log (1 + y)
        = spectralOpNorm A * t * (1 / Real.log (1 + y)) := by ring
      _ ≤ spectralOpNorm A * t * (1 / y + 1) :=
          mul_le_mul_of_nonneg_left (inv_log_one_add_bounds hy_pos).2
            (mul_nonneg (spectralOpNorm_nonneg A) ht)
      _ ≤ (L : ℝ) := by rwa [hinv_eq]
  have hdiv_le : spectralOpNorm A * t / (L : ℝ) ≤ Real.log (1 + y) := by
    rw [div_le_iff₀ hLpos]
    have hmul := (div_le_iff₀ hlog_pos).mp hL_ge_log
    linarith
  have hexp_le : Real.exp (spectralOpNorm A * t / (L : ℝ)) - 1 ≤ y := by
    have h1 := Real.exp_le_exp.mpr hdiv_le
    rw [Real.exp_log (by linarith)] at h1
    linarith
  calc ‖(∑ i : ι, ((Real.exp (b i * t) : ℝ) : ℂ) • (eigenCoeff hA x₀ i • hA.eigenvectorBasis i)) -
          exactSolution A x₀ t‖
      ≤ ‖x₀‖ * Real.exp (spectralOpNorm A * t) *
          (Real.exp (spectralOpNorm A * t / (L : ℝ)) - 1) :=
        simple_global_error_le hA x₀ ht hL b hb
    _ ≤ ‖x₀‖ * Real.exp (spectralOpNorm A * t) * y :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = ε := by
        simp only [y]
        field_simp [hnx.ne', (Real.exp_pos (spectralOpNorm A * t)).ne']

/-- **Section 5.2 (line 348):** exponential lower bound on `L` in `a t`. Keeping an additive
eigenvalue error `a / (2 L)` within exponential error `ε` requires
`L ≥ a t exp(a t) / (2 ε)`. -/
theorem simple_L_lower_bound_scaling_t {a t ε : ℝ} (hε : 0 < ε)
    {L : ℕ} (hL : 1 ≤ L)
    (herr : Real.exp ((a + a / (2 * (L : ℝ))) * t) - Real.exp (a * t) ≤ ε) :
    a * t * Real.exp (a * t) / (2 * ε) ≤ (L : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac : Real.exp ((a + a / (2 * (L : ℝ))) * t) - Real.exp (a * t) =
      Real.exp (a * t) * (Real.exp (a * t / (2 * (L : ℝ))) - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    have harg : a * t + a * t / (2 * (L : ℝ)) = (a + a / (2 * (L : ℝ))) * t := by ring
    rw [harg]
  rw [hfac] at herr
  set y : ℝ := ε * Real.exp (-(a * t))
  have hy_pos : 0 < y := mul_pos hε (Real.exp_pos _)
  have hexp_le : Real.exp (a * t / (2 * (L : ℝ))) ≤ 1 + y := by
    have hdiv := div_le_div_of_nonneg_right herr (Real.exp_pos (a * t)).le
    have hl : Real.exp (a * t) * (Real.exp (a * t / (2 * (L : ℝ))) - 1) / Real.exp (a * t) =
        Real.exp (a * t / (2 * (L : ℝ))) - 1 := by
      field_simp [(Real.exp_pos (a * t)).ne']
    have hr : ε / Real.exp (a * t) = y := by
      simp only [y, Real.exp_neg, div_eq_mul_inv]
    linarith
  have harg_le : a * t / (2 * (L : ℝ)) ≤ y := by
    have hlog : a * t / (2 * (L : ℝ)) ≤ Real.log (1 + y) := by
      rw [← Real.log_exp (a * t / (2 * (L : ℝ)))]
      exact Real.log_le_log (Real.exp_pos _) hexp_le
    exact le_trans hlog (by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + y by linarith)])
  rw [div_le_iff₀ (by positivity)] at harg_le ⊢
  have hmul : y * (2 * (L : ℝ)) * Real.exp (a * t) = 2 * ε * (L : ℝ) := by
    simp only [y, Real.exp_neg]
    have hcan : (Real.exp (a * t))⁻¹ * Real.exp (a * t) = 1 :=
      inv_mul_cancel₀ (Real.exp_pos _).ne'
    calc ε * (Real.exp (a * t))⁻¹ * (2 * (L : ℝ)) * Real.exp (a * t)
        = 2 * ε * (L : ℝ) * ((Real.exp (a * t))⁻¹ * Real.exp (a * t)) := by ring
      _ = 2 * ε * (L : ℝ) := by rw [hcan, mul_one]
  have hstep := mul_le_mul_of_nonneg_right harg_le (Real.exp_pos (a * t)).le
  linarith

/-- **Section 5.1 Eq. 9 (`Eq:Complex`, line 342):** when `s`, `‖x₀‖`, and `1/ε` grow
polylogarithmically in `N` and `‖A‖₂ t = O(1)`, the circuit run-time cost
`log N + s L + (log L)² + log L` is polylogarithmic in `N`. -/
theorem polylog_complexity_speedup {C_s C_x C_ε M : ℝ} {k_s k_x k_ε : ℕ}
    (hCs : 1 ≤ C_s) (hCx : 1 ≤ C_x) (hCε : 1 ≤ C_ε) (hM : 0 ≤ M)
    {N s nx invε aNorm t L : ℝ} (hN : Real.exp 1 ≤ N)
    (hs : 0 ≤ s ∧ s ≤ C_s * Real.log N ^ k_s)
    (hnx : 0 ≤ nx ∧ nx ≤ C_x * Real.log N ^ k_x)
    (hinvε : 0 ≤ invε ∧ invε ≤ C_ε * Real.log N ^ k_ε)
    (hat : 0 ≤ aNorm * t ∧ aNorm * t ≤ M)
    (hL_pos : 1 ≤ L)
    (hL_le : L ≤ (aNorm * t + 1) * (nx * Real.exp (aNorm * t) * invε + 1)) :
    Real.log N + s * L + Real.log L ^ 2 + Real.log L ≤
      (1 + 4 * C_s * (M + 1) * (C_x * Real.exp M * C_ε + 1) ^ 2) *
        Real.log N ^ (k_s + 2 * (k_x + k_ε) + 1) := by
  have hlogN : 1 ≤ Real.log N := by
    have h := Real.log_le_log (Real.exp_pos 1) hN
    rwa [Real.log_exp] at h
  have hpow_ge1 : ∀ k : ℕ, 1 ≤ Real.log N ^ k := fun k ↦ one_le_pow₀ hlogN
  have hpow_mono : ∀ {a b : ℕ}, a ≤ b → Real.log N ^ a ≤ Real.log N ^ b := fun hab ↦
    pow_le_pow_right₀ hlogN hab
  set K : ℝ := (M + 1) * (C_x * Real.exp M * C_ε + 1)
  have hK_ge1 : 1 ≤ K := by
    have h1 : 1 ≤ M + 1 := by linarith
    have h2 : 1 ≤ C_x * Real.exp M * C_ε + 1 := by
      have : 0 ≤ C_x * Real.exp M * C_ε := by positivity
      linarith
    nlinarith
  have hL_poly : L ≤ K * Real.log N ^ (k_x + k_ε) := by
    have hexp_le : Real.exp (aNorm * t) ≤ Real.exp M := Real.exp_le_exp.mpr hat.2
    have hterm1 : nx * Real.exp (aNorm * t) * invε ≤
        C_x * Real.exp M * C_ε * Real.log N ^ (k_x + k_ε) := by
      rw [pow_add]
      have h1 : nx * Real.exp (aNorm * t) ≤ (C_x * Real.log N ^ k_x) * Real.exp M :=
        mul_le_mul hnx.2 hexp_le (Real.exp_pos _).le
          (mul_nonneg (by linarith) (by linarith [hpow_ge1 k_x]))
      have h2 := mul_le_mul h1 hinvε.2 hinvε.1
        (mul_nonneg (mul_nonneg (by linarith) (by linarith [hpow_ge1 k_x])) (Real.exp_pos _).le)
      linarith
    have hterm2 : nx * Real.exp (aNorm * t) * invε + 1 ≤
        (C_x * Real.exp M * C_ε + 1) * Real.log N ^ (k_x + k_ε) := by
      have hge1 := hpow_ge1 (k_x + k_ε)
      linarith
    have hnn2 : 0 ≤ nx * Real.exp (aNorm * t) * invε + 1 := by
      have h0 : 0 ≤ nx * Real.exp (aNorm * t) * invε :=
        mul_nonneg (mul_nonneg hnx.1 (Real.exp_pos _).le) hinvε.1
      linarith
    have hmul := mul_le_mul (show aNorm * t + 1 ≤ M + 1 by linarith) hterm2 hnn2 (by linarith)
    calc L ≤ (aNorm * t + 1) * (nx * Real.exp (aNorm * t) * invε + 1) := hL_le
      _ ≤ (M + 1) * ((C_x * Real.exp M * C_ε + 1) * Real.log N ^ (k_x + k_ε)) := hmul
      _ = K * Real.log N ^ (k_x + k_ε) := by ring
  have hlogL_le_L : Real.log L ≤ L := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < L)
    linarith
  have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg hL_pos
  have hsL : s * L ≤ C_s * K * Real.log N ^ (k_s + (k_x + k_ε)) := by
    rw [pow_add]
    have h := mul_le_mul hs.2 hL_poly (by linarith)
      (mul_nonneg (by linarith) (by linarith [hpow_ge1 k_s]))
    linarith
  set deg : ℕ := k_s + 2 * (k_x + k_ε) + 1
  have hdeg1 : Real.log N ≤ Real.log N ^ deg := by
    simpa [pow_one] using hpow_mono (show 1 ≤ deg by omega)
  have hdeg2 : Real.log N ^ (k_s + (k_x + k_ε)) ≤ Real.log N ^ deg :=
    hpow_mono (by omega)
  have hdeg4 : Real.log N ^ (k_x + k_ε) ≤ Real.log N ^ deg :=
    hpow_mono (by omega)
  have hlogL_sq_le_4L : Real.log L ^ 2 ≤ 4 * L := by
    have hsqrt_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr (by linarith)
    have hhalf : Real.log L = 2 * Real.log (Real.sqrt L) := by
      have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt (by linarith)
      conv_lhs => rw [← hsq, Real.log_pow]
      push_cast; ring
    have hle : Real.log (Real.sqrt L) ≤ Real.sqrt L := by
      linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
    have hlog_le : Real.log L ≤ 2 * Real.sqrt L := by linarith
    have hsq := sq_le_sq' (by linarith) hlog_le
    have h4 : (2 * Real.sqrt L) ^ 2 = 4 * L := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num
    linarith
  have hCK_le : C_s * K + 4 * K + K ≤
      4 * C_s * (M + 1) * (C_x * Real.exp M * C_ε + 1) ^ 2 := by
    set R : ℝ := C_x * Real.exp M * C_ε + 1
    have hR2 : 2 ≤ R := by
      have h1 : 1 ≤ Real.exp M := Real.one_le_exp hM
      have h2 : 1 ≤ C_x * Real.exp M := one_le_mul_of_one_le_of_one_le hCx h1
      have h3 : 1 ≤ C_x * Real.exp M * C_ε := one_le_mul_of_one_le_of_one_le h2 hCε
      simp only [R]; linarith
    have hK_2 : 2 * K ≤ (M + 1) * R ^ 2 := by
      have hsq : 2 * R ≤ R ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hR2 (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ M + 1)
      simp only [K, R] at hmul ⊢
      linarith
    have h5K : 5 * K ≤ 5 * (C_s * K) := by
      have : K ≤ C_s * K := le_mul_of_one_le_left (by linarith) hCs
      linarith
    have h8 : 6 * (C_s * K) ≤ 4 * C_s * (2 * K) := by
      have hCK_nn : 0 ≤ C_s * K := by positivity
      linarith
    have hfin : 4 * C_s * (2 * K) ≤ 4 * C_s * ((M + 1) * R ^ 2) :=
      mul_le_mul_of_nonneg_left hK_2 (by linarith)
    linarith
  have hsum : Real.log N + s * L + Real.log L ^ 2 + Real.log L ≤
      Real.log N ^ deg + C_s * K * Real.log N ^ deg +
        4 * K * Real.log N ^ deg + K * Real.log N ^ deg := by
    have h1 : s * L ≤ C_s * K * Real.log N ^ deg :=
      le_trans hsL (mul_le_mul_of_nonneg_left hdeg2 (by positivity))
    have h2 : Real.log L ^ 2 ≤ 4 * K * Real.log N ^ deg := by
      calc Real.log L ^ 2 ≤ 4 * L := hlogL_sq_le_4L
        _ ≤ 4 * (K * Real.log N ^ (k_x + k_ε)) := by linarith
        _ = 4 * K * Real.log N ^ (k_x + k_ε) := by ring
        _ ≤ 4 * K * Real.log N ^ deg := mul_le_mul_of_nonneg_left hdeg4 (by positivity)
    have h3 : Real.log L ≤ K * Real.log N ^ deg :=
      le_trans (le_trans hlogL_le_L hL_poly) (mul_le_mul_of_nonneg_left hdeg4 (by positivity))
    linarith
  have hlast : Real.log N ^ deg + C_s * K * Real.log N ^ deg +
      4 * K * Real.log N ^ deg + K * Real.log N ^ deg =
      (1 + (C_s * K + 4 * K + K)) * Real.log N ^ deg := by ring
  rw [hlast] at hsum
  exact le_trans hsum (mul_le_mul_of_nonneg_right (by linarith) (by linarith [hpow_ge1 deg]))

end Section5Complexity

section AppendixCCircuitError

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Linearity of `unnormalizedCircuitOutput` in scalar multiplication on the work state. -/
theorem unnormalizedCircuitOutput_smul (U : Matrix.unitaryGroup ι ℂ) {l : ℕ}
    (G : Matrix (ZMod (2 ^ l)) (ZMod (2 ^ l)) ℂ) (c : ℂ) (ψ : EuclideanSpace ℂ ι) :
    unnormalizedCircuitOutput U G (c • ψ) = c • unnormalizedCircuitOutput U G ψ := by
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  rw [unnormalizedCircuitOutput_eq, unnormalizedCircuitOutput_eq, dampedPhaseWork_eq,
    dampedPhaseWork_eq, prodState_smul_right, map_smul, map_smul, map_smul]

/-- Scaling the normalized-input circuit output by `‖x₀‖ * exp(‖A‖₂ t)` agrees with scaling the
unnormalized-input circuit output by `exp(‖A‖₂ t)`. -/
theorem rescaled_circuitOutput_eq (U : Matrix.unitaryGroup ι ℂ) {l : ℕ}
    (G : Matrix (ZMod (2 ^ l)) (ZMod (2 ^ l)) ℂ) (aNorm t : ℝ) (x₀ : EuclideanSpace ℂ ι) :
    ((‖x₀‖ * Real.exp (aNorm * t) : ℝ) : ℂ) • unnormalizedCircuitOutput U G (normalizedState x₀) =
      ((Real.exp (aNorm * t) : ℝ) : ℂ) • unnormalizedCircuitOutput U G x₀ := by
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    have h0 : unnormalizedCircuitOutput U G (0 : EuclideanSpace ℂ ι) = 0 := by
      simpa using unnormalizedCircuitOutput_smul U G 0 (0 : EuclideanSpace ℂ ι)
    simp [normalizedState_eq, h0]
  · rw [normalizedState_eq, unnormalizedCircuitOutput_smul, smul_smul]
    congr 1
    push_cast
    have hnx : (‖x₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx₀)
    field_simp [hnx]

/-- **Appendix C exact Hilbert-space Parseval identity (unapproximated circuit):**
for any Hermitian `A`, unitary `U` with `U v_i = exp(2πi φ_i) v_i`, and diagonal damping
`G = diagonal (fun j ↦ exp(-(‖A‖₂ - b_j) t))`, the squared Hilbert-space error between the
rescaled unnormalized circuit output `exp(‖A‖₂ t) U_QPE† (G ⊗ I) U_QPE (|0⟩ ⊗ x₀)` and the exact
target `|0⟩ ⊗ x(t)` equals
`∑_i |c̃_i|² ∑_j |β_{i;j}|² (exp(b_j t) - exp(a_i t))²`. -/
theorem circuit_error_sq_eq_parseval {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (U : Matrix.unitaryGroup ι ℂ) (φ : ι → ℝ)
    (hU : ∀ i : ι, Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix ι ι ℂ) (hA.eigenvectorBasis i) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (φ i : ℂ)) • hA.eigenvectorBasis i)
    (l : ℕ) (b : ZMod (2 ^ l) → ℝ) (x₀ : EuclideanSpace ℂ ι) (t : ℝ) :
    let g : ZMod (2 ^ l) → ℂ := fun j ↦
      ((Real.exp (-(spectralOpNorm A - b j) * t) : ℝ) : ℂ)
    ‖((Real.exp (spectralOpNorm A * t) : ℝ) : ℂ) •
        unnormalizedCircuitOutput U (Matrix.diagonal g) x₀ -
      Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l))) (exactSolution A x₀ t)‖ ^ 2 =
      ∑ i : ι, ‖eigenCoeff hA x₀ i‖ ^ 2 *
        ∑ j : ZMod (2 ^ l), ‖qpeAmp (2 ^ l) (φ i) j‖ ^ 2 *
          (Real.exp (b j * t) - Real.exp (hA.eigenvalues i * t)) ^ 2 := by
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  set g : ZMod (2 ^ l) → ℂ := fun j ↦ ((Real.exp (-(spectralOpNorm A - b j) * t) : ℝ) : ℂ)
  -- Apply the unitary `qpeUnitary U l` inside the norm to remove `star (qpeUnitary U l)`.
  have hunit_norm :
      ‖((Real.exp (spectralOpNorm A * t) : ℝ) : ℂ) •
          unnormalizedCircuitOutput U (Matrix.diagonal g) x₀ -
        Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l))) (exactSolution A x₀ t)‖ =
      ‖((Real.exp (spectralOpNorm A * t) : ℝ) : ℂ) • dampedPhaseWork U (Matrix.diagonal g) x₀ -
        Matrix.toEuclideanCLM (𝕜 := ℂ) (qpeUnitary U l : Matrix _ _ ℂ)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l)))
            (exactSolution A x₀ t))‖ := by
    rw [← norm_toEuclideanCLM_unitary (qpeUnitary U l), map_sub, map_smul,
      unnormalizedCircuitOutput_eq]
    congr 2
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      ← Unitary.coe_star, Unitary.coe_mul_star_self, map_one]
    rfl
  dsimp only
  rw [hunit_norm]
  have hx₀ : x₀ = ∑ i : ι, eigenCoeff hA x₀ i • hA.eigenvectorBasis i := by
    simpa [eigenCoeff_eq_repr] using (hA.eigenvectorBasis.sum_repr x₀).symm
  have hterm1 : ((Real.exp (spectralOpNorm A * t) : ℝ) : ℂ) •
        dampedPhaseWork U (Matrix.diagonal g) x₀ =
      ∑ i : ι, eigenCoeff hA x₀ i •
        Cslib.Quantum.prodState
          (WithLp.toLp 2 fun j : ZMod (2 ^ l) ↦
            ((Real.exp (b j * t) : ℝ) : ℂ) * qpeAmp (2 ^ l) (φ i) j)
          (hA.eigenvectorBasis i) := by
    rw [dampedPhaseWork_eq]
    conv_lhs => rw [hx₀]
    rw [prodState_sum_right, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, qpeUnitary_apply_eigenstate U l (hU i),
      diagonal_kronecker_one_prodState, smul_comm, ← Cslib.Quantum.prodState_smul_left]
    congr 2
    apply PiLp.ext
    intro j
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, qpePhaseState_ofLp, g]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    have harg : spectralOpNorm A * t + -(spectralOpNorm A - b j) * t = b j * t := by ring
    rw [harg]
  have hterm2 : Matrix.toEuclideanCLM (𝕜 := ℂ) (qpeUnitary U l : Matrix _ _ ℂ)
        (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l))) (exactSolution A x₀ t)) =
      ∑ i : ι, eigenCoeff hA x₀ i •
        Cslib.Quantum.prodState
          (WithLp.toLp 2 fun j : ZMod (2 ^ l) ↦
            ((Real.exp (hA.eigenvalues i * t) : ℝ) : ℂ) * qpeAmp (2 ^ l) (φ i) j)
          (hA.eigenvectorBasis i) := by
    rw [exactSolution_eq_sum_eigenbasis hA x₀ t, prodState_sum_right, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [prodState_smul_right, map_smul, map_smul, qpeUnitary_apply_eigenstate U l (hU i),
      smul_comm, ← Cslib.Quantum.prodState_smul_left]
    congr 2
    apply PiLp.ext
    intro j
    simp [smul_eq_mul]
  have hdiff : ((Real.exp (spectralOpNorm A * t) : ℝ) : ℂ) •
        dampedPhaseWork U (Matrix.diagonal g) x₀ -
      Matrix.toEuclideanCLM (𝕜 := ℂ) (qpeUnitary U l : Matrix _ _ ℂ)
        (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l))) (exactSolution A x₀ t)) =
      ∑ i : ι, eigenCoeff hA x₀ i •
        Cslib.Quantum.prodState
          (WithLp.toLp 2 fun j : ZMod (2 ^ l) ↦
            ((Real.exp (b j * t) - Real.exp (hA.eigenvalues i * t) : ℝ) : ℂ) *
              qpeAmp (2 ^ l) (φ i) j)
          (hA.eigenvectorBasis i) := by
    rw [hterm1, hterm2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_sub]
    congr 1
    apply PiLp.ext
    rintro ⟨j, a⟩
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Cslib.Quantum.prodState_apply, Complex.ofReal_sub]
    ring
  rw [hdiff, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hcoord : ∀ j : ZMod (2 ^ l),
      ∑ a : ι,
        ‖(∑ i : ι, eigenCoeff hA x₀ i •
            Cslib.Quantum.prodState
              (WithLp.toLp 2 fun k : ZMod (2 ^ l) ↦
                ((Real.exp (b k * t) - Real.exp (hA.eigenvalues i * t) : ℝ) : ℂ) *
                  qpeAmp (2 ^ l) (φ i) k)
              (hA.eigenvectorBasis i)).ofLp (j, a)‖ ^ 2 =
      ∑ i : ι, ‖eigenCoeff hA x₀ i *
          (((Real.exp (b j * t) - Real.exp (hA.eigenvalues i * t) : ℝ) : ℂ) *
            qpeAmp (2 ^ l) (φ i) j)‖ ^ 2 := by
    intro j
    let vec : EuclideanSpace ℂ ι :=
      ∑ i : ι, (eigenCoeff hA x₀ i *
        (((Real.exp (b j * t) - Real.exp (hA.eigenvalues i * t) : ℝ) : ℂ) *
          qpeAmp (2 ^ l) (φ i) j)) • hA.eigenvectorBasis i
    have hEq : ∀ a : ι,
        (∑ i : ι, eigenCoeff hA x₀ i •
          Cslib.Quantum.prodState
            (WithLp.toLp 2 fun k : ZMod (2 ^ l) ↦
              ((Real.exp (b k * t) - Real.exp (hA.eigenvalues i * t) : ℝ) : ℂ) *
                qpeAmp (2 ^ l) (φ i) k)
            (hA.eigenvectorBasis i)).ofLp (j, a) = vec.ofLp a := by
      intro a
      simp only [vec, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Cslib.Quantum.prodState_apply]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hEq]
    have hnorm : ∑ a : ι, ‖vec.ofLp a‖ ^ 2 = ‖vec‖ ^ 2 := (EuclideanSpace.norm_sq_eq vec).symm
    rw [hnorm, ← hA.eigenvectorBasis.repr.norm_map vec, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrepr : hA.eigenvectorBasis.repr vec i =
        eigenCoeff hA x₀ i *
          (((Real.exp (b j * t) - Real.exp (hA.eigenvalues i * t) : ℝ) : ℂ) *
            qpeAmp (2 ^ l) (φ i) j) := by
      simp [vec, map_sum, map_smul, OrthonormalBasis.repr_self, Pi.single_apply]
    rw [hrepr]
  simp_rw [hcoord]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

/-- **Appendix C (line 558):** lifting a uniform per-mode squared error bound `E` to any initial
condition `x₀`: `∑_i |c̃_i|² e_i² ≤ ‖x₀‖² E`. -/
theorem circuit_error_sq_le_norm_sq_mul_max {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (x₀ : EuclideanSpace ℂ ι) (modeErrSq : ι → ℝ) {E : ℝ}
    (hE : ∀ i : ι, modeErrSq i ≤ E) :
    ∑ i : ι, ‖eigenCoeff hA x₀ i‖ ^ 2 * modeErrSq i ≤ ‖x₀‖ ^ 2 * E := by
  calc ∑ i : ι, ‖eigenCoeff hA x₀ i‖ ^ 2 * modeErrSq i
      ≤ ∑ i : ι, ‖eigenCoeff hA x₀ i‖ ^ 2 * E :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hE i) (sq_nonneg _)
    _ = (∑ i : ι, ‖eigenCoeff hA x₀ i‖ ^ 2) * E := (Finset.sum_mul ..).symm
    _ = ‖x₀‖ ^ 2 * E := by rw [sum_norm_sq_eigenCoeff hA x₀]

/-- **Appendix C (repaired line 481):** exact splitting of the squared mode error into QPE tail
(`qpeTailSet l d p`) and precision core (`Finset.univ \ qpeTailSet l d p`). -/
theorem mode_error_sq_split (l : ℕ) (d : ZMod (2 ^ l)) (p : ℕ) (φ : ℝ)
    (b : ZMod (2 ^ l) → ℝ) (a t : ℝ) :
    have : NeZero (2 ^ l) := ⟨by positivity⟩
    ∑ m : ZMod (2 ^ l), ‖qpeAmp (2 ^ l) φ m‖ ^ 2 * (Real.exp (b m * t) - Real.exp (a * t)) ^ 2 =
      (∑ m ∈ qpeTailSet l d p,
          ‖qpeAmp (2 ^ l) φ m‖ ^ 2 * (Real.exp (b m * t) - Real.exp (a * t)) ^ 2) +
      (∑ m ∈ Finset.univ \ qpeTailSet l d p,
          ‖qpeAmp (2 ^ l) φ m‖ ^ 2 * (Real.exp (b m * t) - Real.exp (a * t)) ^ 2) := by
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  exact (Finset.sum_sdiff (Finset.subset_univ (qpeTailSet l d p))).symm.trans (add_comm _ _)

/-- **Appendix C QPE tail error bound (repaired lines 493–499):**
for `l ≥ 2`, `1 ≤ p`, `t ≥ 0`, and `b m ≤ M`, `a ≤ M`, the QPE tail squared error is bounded by
`exp(2 M t) / (2 p)` (and `exp(2 M t) / (2 (p - 1))` for `p ≥ 2`). -/
theorem qpe_tail_error_sq_le {l : ℕ} (hl : 2 ≤ l) (φ : ℝ) {p : ℕ} (hp : 1 ≤ p)
    (b : ZMod (2 ^ l) → ℝ) {a M t : ℝ} (ht : 0 ≤ t) (haM : a ≤ M) (hbM : ∀ m, b m ≤ M) :
    have : NeZero (2 ^ l) := ⟨by positivity⟩
    ∑ m ∈ qpeTailSet l (nearestPhaseIndex (2 ^ l) φ) p,
        ‖qpeAmp (2 ^ l) φ m‖ ^ 2 * (Real.exp (b m * t) - Real.exp (a * t)) ^ 2 ≤
      Real.exp (2 * M * t) / (2 * (p : ℝ)) := by
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  have hsq_bound : ∀ m : ZMod (2 ^ l),
      (Real.exp (b m * t) - Real.exp (a * t)) ^ 2 ≤ Real.exp (2 * M * t) := by
    intro m
    have h1 : 0 < Real.exp (b m * t) := Real.exp_pos _
    have h2 : 0 < Real.exp (a * t) := Real.exp_pos _
    have h3 : Real.exp (b m * t) ≤ Real.exp (M * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hbM m) ht)
    have h4 : Real.exp (a * t) ≤ Real.exp (M * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right haM ht)
    have habs : |Real.exp (b m * t) - Real.exp (a * t)| ≤ Real.exp (M * t) := by
      rw [abs_le]; constructor <;> linarith
    have hsq := sq_le_sq' (by linarith [abs_nonneg (Real.exp (b m * t) - Real.exp (a * t))]) habs
    rw [sq_abs, ← Real.exp_nat_mul] at hsq
    have h2Mt : (2 : ℕ) * (M * t) = 2 * M * t := by push_cast; ring
    rwa [h2Mt] at hsq
  calc ∑ m ∈ qpeTailSet l (nearestPhaseIndex (2 ^ l) φ) p,
          ‖qpeAmp (2 ^ l) φ m‖ ^ 2 * (Real.exp (b m * t) - Real.exp (a * t)) ^ 2
      ≤ ∑ m ∈ qpeTailSet l (nearestPhaseIndex (2 ^ l) φ) p,
          ‖qpeAmp (2 ^ l) φ m‖ ^ 2 * Real.exp (2 * M * t) :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hsq_bound m) (sq_nonneg _)
    _ = (∑ m ∈ qpeTailSet l (nearestPhaseIndex (2 ^ l) φ) p,
          ‖qpeAmp (2 ^ l) φ m‖ ^ 2) * Real.exp (2 * M * t) := (Finset.sum_mul ..).symm
    _ ≤ (1 / (2 * (p : ℝ))) * Real.exp (2 * M * t) :=
        mul_le_mul_of_nonneg_right (qpe_tail_prob_le_inv_two_mul hl φ hp) (Real.exp_pos _).le
    _ = Real.exp (2 * M * t) / (2 * (p : ℝ)) := by ring

/-- **Appendix C QPE register size (repaired line 504, Eq. 15 `bigO_QPE`):**
with the inequality direction corrected (`l ≥ log₂(...)` instead of `≤`), choosing
`l ≥ Real.logb 2 (exp(2 M t) / (2 ε_QPE²) + 1) + Real.logb 2 (1 / P)` (with `l ≥ 2`) ensures
`2^l P ≥ 1` and `exp(2 M t) / (2 * ⌈2^l P⌉) ≤ ε_QPE²`. -/
theorem qpe_register_size_sufficient {M t ε_QPE P : ℝ} (hε : 0 < ε_QPE) (hP : 0 < P)
    {l : ℕ} (hl : Real.logb 2 (Real.exp (2 * M * t) / (2 * ε_QPE ^ 2) + 1) +
        Real.logb 2 (1 / P) ≤ (l : ℝ)) :
    1 ≤ Nat.ceil (((2 ^ l : ℕ) : ℝ) * P) ∧
    Real.exp (2 * M * t) / (2 * (Nat.ceil (((2 ^ l : ℕ) : ℝ) * P) : ℝ)) ≤ ε_QPE ^ 2 := by
  have harg1 : 0 < Real.exp (2 * M * t) / (2 * ε_QPE ^ 2) + 1 := by positivity
  have harg2 : 0 < 1 / P := by positivity
  have hlog_sum :
      Real.logb 2 ((Real.exp (2 * M * t) / (2 * ε_QPE ^ 2) + 1) * (1 / P)) ≤ (l : ℝ) := by
    rwa [Real.logb_mul harg1.ne' harg2.ne']
  have hpow : (Real.exp (2 * M * t) / (2 * ε_QPE ^ 2) + 1) * (1 / P) ≤ ((2 ^ l : ℕ) : ℝ) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.logb, div_le_iff₀ hlog2] at hlog_sum
    have hexp := Real.exp_le_exp.mpr hlog_sum
    rw [Real.exp_log (mul_pos harg1 harg2), ← Real.log_pow,
      Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ l)] at hexp
    exact_mod_cast hexp
  have hLP : Real.exp (2 * M * t) / (2 * ε_QPE ^ 2) + 1 ≤ ((2 ^ l : ℕ) : ℝ) * P := by
    have h1 := mul_le_mul_of_nonneg_right hpow hP.le
    have hsimp : (Real.exp (2 * M * t) / (2 * ε_QPE ^ 2) + 1) * (1 / P) * P =
        Real.exp (2 * M * t) / (2 * ε_QPE ^ 2) + 1 := by field_simp [hP.ne']
    linarith
  have hceil_ge : ((2 ^ l : ℕ) : ℝ) * P ≤ (Nat.ceil (((2 ^ l : ℕ) : ℝ) * P) : ℝ) :=
    Nat.le_ceil _
  have h1 : 1 ≤ Nat.ceil (((2 ^ l : ℕ) : ℝ) * P) := by
    have hpos : (0 : ℝ) < ((2 ^ l : ℕ) : ℝ) * P := by positivity
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
  refine ⟨h1, ?_⟩
  have hceil_pos : (0 : ℝ) < (Nat.ceil (((2 ^ l : ℕ) : ℝ) * P) : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hbound : Real.exp (2 * M * t) / (2 * ε_QPE ^ 2) ≤
      (Nat.ceil (((2 ^ l : ℕ) : ℝ) * P) : ℝ) := by linarith
  rw [div_le_iff₀ (by positivity)]
  have h2 := (div_le_iff₀ (by positivity : 0 < 2 * ε_QPE ^ 2)).mp hbound
  linarith

/-- **Appendix C precision core error bound (repaired lines 515–549):**
if every core phase index `m ∉ qpeTailSet l d p` satisfies `|b m - a| ≤ δ`, with `a ≤ M` and
`t ≥ 0`, then the core squared error is bounded by `exp(2 M t) (exp(δ t) - 1)²`. -/
theorem precision_error_sq_le (l : ℕ) (d : ZMod (2 ^ l)) (p : ℕ) (φ : ℝ)
    (b : ZMod (2 ^ l) → ℝ) {a δ M t : ℝ} (ht : 0 ≤ t) (haM : a ≤ M)
    (hcore : ∀ m ∈ Finset.univ \ qpeTailSet l d p, |b m - a| ≤ δ) :
    have : NeZero (2 ^ l) := ⟨by positivity⟩
    ∑ m ∈ Finset.univ \ qpeTailSet l d p,
        ‖qpeAmp (2 ^ l) φ m‖ ^ 2 * (Real.exp (b m * t) - Real.exp (a * t)) ^ 2 ≤
      Real.exp (2 * M * t) * (Real.exp (δ * t) - 1) ^ 2 := by
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  have hterm : ∀ m ∈ Finset.univ \ qpeTailSet l d p,
      (Real.exp (b m * t) - Real.exp (a * t)) ^ 2 ≤
        Real.exp (2 * M * t) * (Real.exp (δ * t) - 1) ^ 2 := by
    intro m hm
    have hbd := exp_diff_le_of_abs_sub_le ht (hcore m hm) haM
    have hle := le_trans hbd.1 hbd.2
    have hsq := sq_le_sq' (by linarith [abs_nonneg (Real.exp (b m * t) - Real.exp (a * t))]) hle
    rw [sq_abs, mul_pow, ← Real.exp_nat_mul] at hsq
    have h2Mt : (2 : ℕ) * (M * t) = 2 * M * t := by push_cast; ring
    rwa [h2Mt] at hsq
  calc ∑ m ∈ Finset.univ \ qpeTailSet l d p,
          ‖qpeAmp (2 ^ l) φ m‖ ^ 2 * (Real.exp (b m * t) - Real.exp (a * t)) ^ 2
      ≤ ∑ m ∈ Finset.univ \ qpeTailSet l d p,
          ‖qpeAmp (2 ^ l) φ m‖ ^ 2 * (Real.exp (2 * M * t) * (Real.exp (δ * t) - 1) ^ 2) :=
        Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left (hterm m hm) (sq_nonneg _)
    _ = (∑ m ∈ Finset.univ \ qpeTailSet l d p, ‖qpeAmp (2 ^ l) φ m‖ ^ 2) *
          (Real.exp (2 * M * t) * (Real.exp (δ * t) - 1) ^ 2) := (Finset.sum_mul ..).symm
    _ ≤ (∑ m : ZMod (2 ^ l), ‖qpeAmp (2 ^ l) φ m‖ ^ 2) *
          (Real.exp (2 * M * t) * (Real.exp (δ * t) - 1) ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    _ = Real.exp (2 * M * t) * (Real.exp (δ * t) - 1) ^ 2 := by
        rw [sum_norm_sq_qpeAmp, one_mul]

/-- **Appendix C repaired two-term precision triangle split (lines 520–544):**
with the missing factor of `2` and restored `‖A‖₂ t` exponent factors, splitting at `b d` gives
`(exp(b m t) - exp(a t))² ≤ 2 exp(2 M t) (exp(δ₁ t) - 1)² + 2 exp(2 M t) (exp(δ₂ t) - 1)²`. -/
theorem precision_error_split_le {b_m b_d a δ₁ δ₂ M t : ℝ} (ht : 0 ≤ t)
    (h1 : |b_m - b_d| ≤ δ₁) (h2 : |b_d - a| ≤ δ₂) (hbdM : b_d ≤ M) (haM : a ≤ M) :
    (Real.exp (b_m * t) - Real.exp (a * t)) ^ 2 ≤
      2 * Real.exp (2 * M * t) * (Real.exp (δ₁ * t) - 1) ^ 2 +
      2 * Real.exp (2 * M * t) * (Real.exp (δ₂ * t) - 1) ^ 2 := by
  have htri : (Real.exp (b_m * t) - Real.exp (a * t)) ^ 2 ≤
      2 * (Real.exp (b_m * t) - Real.exp (b_d * t)) ^ 2 +
      2 * (Real.exp (b_d * t) - Real.exp (a * t)) ^ 2 := by
    have : 0 ≤ ((Real.exp (b_m * t) - Real.exp (b_d * t)) -
        (Real.exp (b_d * t) - Real.exp (a * t))) ^ 2 := sq_nonneg _
    nlinarith
  have hstep1 : (Real.exp (b_m * t) - Real.exp (b_d * t)) ^ 2 ≤
      Real.exp (2 * M * t) * (Real.exp (δ₁ * t) - 1) ^ 2 := by
    have hbd := exp_diff_le_of_abs_sub_le ht h1 hbdM
    have hsq := sq_le_sq'
      (by linarith [abs_nonneg (Real.exp (b_m * t) - Real.exp (b_d * t))]) (le_trans hbd.1 hbd.2)
    rw [sq_abs, mul_pow, ← Real.exp_nat_mul] at hsq
    have h2Mt : (2 : ℕ) * (M * t) = 2 * M * t := by push_cast; ring
    rwa [h2Mt] at hsq
  have hstep2 : (Real.exp (b_d * t) - Real.exp (a * t)) ^ 2 ≤
      Real.exp (2 * M * t) * (Real.exp (δ₂ * t) - 1) ^ 2 := by
    have hbd := exp_diff_le_of_abs_sub_le ht h2 haM
    have hsq := sq_le_sq'
      (by linarith [abs_nonneg (Real.exp (b_d * t) - Real.exp (a * t))]) (le_trans hbd.1 hbd.2)
    rw [sq_abs, mul_pow, ← Real.exp_nat_mul] at hsq
    have h2Mt : (2 : ℕ) * (M * t) = 2 * M * t := by push_cast; ring
    rwa [h2Mt] at hsq
  linarith

/-- Core no-wraparound approximation bound: if `L φ` lies at distance `> p + 1/2` from both `0`
and `L`, then every core index `m ∈ univ \ qpeTailSet l (nearestPhaseIndex L φ) p` has
`|(m.val : ℝ) - L φ| ≤ p + 1/2`. -/
private theorem core_val_sub_le_of_no_wrap {l p : ℕ} {φ : ℝ}
    (hlo : (p : ℝ) + 1 / 2 < ((2 ^ l : ℕ) : ℝ) * φ)
    (hhi : ((2 ^ l : ℕ) : ℝ) * φ + ((p : ℝ) + 1 / 2) < ((2 ^ l : ℕ) : ℝ))
    {m : ZMod (2 ^ l)}
    (hm : m ∈ Finset.univ \ qpeTailSet l (nearestPhaseIndex (2 ^ l) φ) p) :
    |(m.val : ℝ) - ((2 ^ l : ℕ) : ℝ) * φ| ≤ (p : ℝ) + 1 / 2 := by
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  set d₀ : ℤ := round (((2 ^ l : ℕ) : ℝ) * φ)
  have hnot : m ∉ qpeTailSet l (nearestPhaseIndex (2 ^ l) φ) p := (Finset.mem_sdiff.mp hm).2
  rw [mem_qpeTailSet_iff] at hnot
  push Not at hnot
  obtain ⟨j, hj_abs, hmj⟩ := hnot
  have hround := abs_sub_round (((2 ^ l : ℕ) : ℝ) * φ)
  have hj_bounds : -((p : ℝ)) ≤ (j : ℝ) ∧ (j : ℝ) ≤ (p : ℝ) := by
    have := abs_le.mp hj_abs
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  have hsum_pos : (0 : ℝ) < ((d₀ + j : ℤ) : ℝ) := by
    push_cast
    linarith [(abs_le.mp hround).2]
  have hsum_lt : ((d₀ + j : ℤ) : ℝ) < ((2 ^ l : ℕ) : ℝ) := by
    rw [Int.cast_add]
    linarith [(abs_le.mp hround).1]
  have hsum_nn : (0 : ℤ) ≤ d₀ + j := by
    have : (0 : ℤ) < d₀ + j := by exact_mod_cast hsum_pos
    omega
  have hsum_lt_Z : d₀ + j < ((2 ^ l : ℕ) : ℤ) := by exact_mod_cast hsum_lt
  set r : ℕ := (d₀ + j).toNat
  have hr_eq : (r : ℤ) = d₀ + j := Int.toNat_of_nonneg hsum_nn
  have hr_lt : r < 2 ^ l := by omega
  have hm_eq : m = (r : ZMod (2 ^ l)) := by
    rw [hmj, nearestPhaseIndex_eq, ← Int.cast_add, ← hr_eq, Int.cast_natCast]
  have hm_val : (m.val : ℝ) = (d₀ : ℝ) + (j : ℝ) := by
    rw [hm_eq, ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt]
    exact_mod_cast hr_eq
  rw [hm_val]
  calc |(d₀ : ℝ) + (j : ℝ) - ((2 ^ l : ℕ) : ℝ) * φ|
      = |((d₀ : ℝ) - ((2 ^ l : ℕ) : ℝ) * φ) + (j : ℝ)| := by ring_nf
    _ ≤ |(d₀ : ℝ) - ((2 ^ l : ℕ) : ℝ) * φ| + |(j : ℝ)| := abs_add_le _ _
    _ ≤ 1 / 2 + (p : ℝ) := by
        rw [abs_sub_comm]
        have hj_abs_R : |(j : ℝ)| ≤ (p : ℝ) := by exact_mod_cast hj_abs
        linarith
    _ = (p : ℝ) + 1 / 2 := by ring

/-- **Appendix C end-to-end phase-register bound (positive-definite formulation, repaired Eq. 18):**
for any positive-definite `A`, nonzero `x₀`, `t ≥ 0`, `ε > 0`, lower spectral ratio
`δ_lo ≤ a_i / ‖A‖₂` (e.g. `1 / κ`), and upper spectral gap `δ_hi ≤ 1 - a_i / ‖A‖₂` over all
sub-maximal eigenvalues `a_i < ‖A‖₂`, if `l ≥ 2` and `2^l` exceeds the explicit logarithmic-in-`l`
threshold (matching `l = O(‖A‖₂ t + log(‖x₀‖/ε) + log(1/δ_lo) + log(1/δ_hi))`), then the
**unapproximated 3-register quantum circuit** (`fullCircuitUnitary`) produces an output within
Hilbert-space distance `ε` of `|0⟩ ⊗ x(t)`. -/
theorem phase_register_size_end_to_end_posDef {A : Matrix ι ι ℂ} (hA : A.PosDef) (hAne : A ≠ 0)
    {x₀ : EuclideanSpace ℂ ι} (hx₀ : x₀ ≠ 0) {t ε δ_lo δ_hi : ℝ}
    (ht : 0 ≤ t) (hε : 0 < ε) (hδlo : 0 < δ_lo) (hδhi : 0 < δ_hi)
    (hspec_lo : ∀ i : ι, δ_lo ≤ hA.1.eigenvalues i / spectralOpNorm A)
    (hspec_hi : ∀ i : ι, hA.1.eigenvalues i < spectralOpNorm A →
      δ_hi ≤ 1 - hA.1.eigenvalues i / spectralOpNorm A)
    {l : ℕ} (hl2 : 2 ≤ l)
    (hL_wrap :
      let r : ℝ := ε / (‖x₀‖ * Real.exp (spectralOpNorm A * t))
      let p : ℕ := Nat.ceil (1 / r ^ 2)
      ((p : ℝ) + 1 / 2) / min δ_lo δ_hi < ((2 ^ l : ℕ) : ℝ))
    (hL_prec :
      let r : ℝ := ε / (‖x₀‖ * Real.exp (spectralOpNorm A * t))
      let p : ℕ := Nat.ceil (1 / r ^ 2)
      spectralOpNorm A * t * ((p : ℝ) + 1 / 2) /
        Real.log (1 + r / Real.sqrt 2) ≤ ((2 ^ l : ℕ) : ℝ)) :
    let U : Matrix.unitaryGroup ι ℂ := ⟨posDefUnitary A, posDefUnitary_mem_unitaryGroup hA.1⟩
    let θ : Fin l → ℝ := fun k ↦ adAngle (spectralOpNorm A) t l k.val
    let init : EuclideanSpace ℂ ((Fin l → Bool) × (ZMod (2 ^ l) × ι)) :=
      Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin l ↦ false))
        (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l))) (normalizedState x₀))
    let out : EuclideanSpace ℂ ((Fin l → Bool) × (ZMod (2 ^ l) × ι)) :=
      Matrix.toEuclideanCLM (𝕜 := ℂ) (fullCircuitUnitary U θ).1 init
    ‖((‖x₀‖ * Real.exp (spectralOpNorm A * t) : ℝ) : ℂ) •
        Cslib.Quantum.condState (fun _ : Fin l ↦ false) out -
      Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l)))
        (exactSolution A x₀ t)‖ ≤ ε := by
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  set L : ℕ := 2 ^ l
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hAnorm_pos : 0 < spectralOpNorm A := spectralOpNorm_pos_of_ne_zero hAne
  have hnx_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  set r : ℝ := ε / (‖x₀‖ * Real.exp (spectralOpNorm A * t))
  have hr_pos : 0 < r := div_pos hε (mul_pos hnx_pos (Real.exp_pos _))
  set p : ℕ := Nat.ceil (1 / r ^ 2)
  have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hp_ge : 1 / r ^ 2 ≤ (p : ℝ) := Nat.le_ceil _
  set U : Matrix.unitaryGroup ι ℂ := ⟨posDefUnitary A, posDefUnitary_mem_unitaryGroup hA.1⟩
  set θ : Fin l → ℝ := fun k ↦ adAngle (spectralOpNorm A) t l k.val
  have hG : ∀ x y : Fin l → Bool,
      tensorKrausE0 θ x y =
        dampingOp (spectralOpNorm A) t l (bitsEquivZMod l x) (bitsEquivZMod l y) :=
    fun x y ↦ tensorKrausE0_eq_dampingOp hAnorm_pos.le ht l x y
  let b : ZMod L → ℝ := fun j ↦ spectralOpNorm A * (1 - (j.val : ℝ) / (L : ℝ))
  have hdamp_eq : dampingOp (spectralOpNorm A) t l =
      Matrix.diagonal (fun j : ZMod L ↦ ((Real.exp (-(spectralOpNorm A - b j) * t) : ℝ) : ℂ)) := by
    rw [dampingOp_eq_diagonal]
    congr 1; funext j
    have harg : -spectralOpNorm A * (j.val : ℝ) * t / (L : ℝ) =
        -(spectralOpNorm A - b j) * t := by
      simp only [b]; field_simp [hLpos.ne']; ring
    rw [harg]
  -- Reduce to the squared Parseval identity.
  suffices hsq :
      ‖((‖x₀‖ * Real.exp (spectralOpNorm A * t) : ℝ) : ℂ) •
          Cslib.Quantum.condState (fun _ : Fin l ↦ false)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (fullCircuitUnitary U θ).1
              (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin l ↦ false))
                (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod L))
                  (normalizedState x₀)))) -
        Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod L)) (exactSolution A x₀ t)‖ ^ 2 ≤
        ε ^ 2 by
    nlinarith [norm_nonneg (((‖x₀‖ * Real.exp (spectralOpNorm A * t) : ℝ) : ℂ) •
      Cslib.Quantum.condState (fun _ : Fin l ↦ false)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (fullCircuitUnitary U θ).1
          (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin l ↦ false))
            (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod L))
              (normalizedState x₀)))) -
      Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod L)) (exactSolution A x₀ t))]
  rw [fullCircuitUnitary_condState_zero U θ (dampingOp (spectralOpNorm A) t l) hG,
    rescaled_circuitOutput_eq, hdamp_eq,
    circuit_error_sq_eq_parseval hA.1 U (posDefPhase hA.1)
      (posDefUnitary_toEuclideanCLM_eigenvectorBasis hA.1) l b x₀ t]
  have hmode : ∀ i : ι,
      ∑ j : ZMod L, ‖qpeAmp L (posDefPhase hA.1 i) j‖ ^ 2 *
          (Real.exp (b j * t) - Real.exp (hA.1.eigenvalues i * t)) ^ 2 ≤
        (ε / ‖x₀‖) ^ 2 := by
    intro i
    have hai_le := eigenvalue_le_spectralOpNorm hA.1 i
    rcases eq_or_lt_of_le hai_le with hai_eq | hai_lt
    · -- Top eigenvalue `a_i = ‖A‖₂`: exact phase `0`, mode error is identically `0`!
      have hφ0 : posDefPhase hA.1 i = 0 := by
        rw [posDefPhase_eq, hai_eq, div_self hAnorm_pos.ne', sub_self]
      have hzero : ∑ j : ZMod L, ‖qpeAmp L (posDefPhase hA.1 i) j‖ ^ 2 *
          (Real.exp (b j * t) - Real.exp (hA.1.eigenvalues i * t)) ^ 2 = 0 := by
        rw [hφ0, Finset.sum_eq_single (0 : ZMod L)]
        · simp [b, hai_eq]
        · intro j _ hj0
          have hamp := congrArg (fun v : EuclideanSpace ℂ (ZMod L) ↦ v.ofLp j)
            (qpePhaseState_exact (L := L) (φ := 0) (d := (0 : ZMod L)) ⟨0, by simp⟩)
          simp only [qpePhaseState_ofLp, Cslib.Quantum.ket_apply, hj0, ↓reduceIte] at hamp
          simp [hamp]
        · intro h; exact absurd (Finset.mem_univ 0) h
      rw [hzero]
      positivity
    · -- Sub-maximal eigenvalue `a_i < ‖A‖₂`: split into QPE tail + precision core.
      have hδmin_pos : 0 < min δ_lo δ_hi := lt_min hδlo hδhi
      have hwrap_mul : (p : ℝ) + 1 / 2 < (L : ℝ) * min δ_lo δ_hi := by
        have h1 := (div_lt_iff₀ hδmin_pos).mp hL_wrap
        linarith
      have hφ_lo : δ_hi ≤ posDefPhase hA.1 i := by
        rw [posDefPhase_eq]; exact hspec_hi i hai_lt
      have hφ_hi : posDefPhase hA.1 i ≤ 1 - δ_lo := by
        rw [posDefPhase_eq]; linarith [hspec_lo i]
      have hlo : (p : ℝ) + 1 / 2 < (L : ℝ) * posDefPhase hA.1 i := by
        have h1 : (L : ℝ) * min δ_lo δ_hi ≤ (L : ℝ) * posDefPhase hA.1 i :=
          mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) hφ_lo) hLpos.le
        linarith
      have hhi : (L : ℝ) * posDefPhase hA.1 i + ((p : ℝ) + 1 / 2) < (L : ℝ) := by
        have h1 : (L : ℝ) * posDefPhase hA.1 i ≤ (L : ℝ) * (1 - δ_lo) :=
          mul_le_mul_of_nonneg_left hφ_hi hLpos.le
        have h2 : (L : ℝ) * min δ_lo δ_hi ≤ (L : ℝ) * δ_lo :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hLpos.le
        linarith
      set d := nearestPhaseIndex L (posDefPhase hA.1 i)
      rw [mode_error_sq_split l d p (posDefPhase hA.1 i) b (hA.1.eigenvalues i) t]
      have hbM : ∀ m : ZMod L, b m ≤ spectralOpNorm A := by
        intro m
        simp only [b]
        have hnn : 0 ≤ (m.val : ℝ) / (L : ℝ) := by positivity
        nlinarith
      have htail : ∑ m ∈ qpeTailSet l d p,
          ‖qpeAmp L (posDefPhase hA.1 i) m‖ ^ 2 *
            (Real.exp (b m * t) - Real.exp (hA.1.eigenvalues i * t)) ^ 2 ≤
          Real.exp (2 * spectralOpNorm A * t) * (r ^ 2 / 2) := by
        have h1 := qpe_tail_error_sq_le hl2 (posDefPhase hA.1 i) hp1 b ht hai_le hbM
        have h2 : 1 / (2 * (p : ℝ)) ≤ r ^ 2 / 2 := by
          have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have := (div_le_iff₀ (by positivity : 0 < r ^ 2)).mp hp_ge
          linarith
        calc ∑ m ∈ qpeTailSet l d p, _
            ≤ Real.exp (2 * spectralOpNorm A * t) / (2 * (p : ℝ)) := h1
          _ = Real.exp (2 * spectralOpNorm A * t) * (1 / (2 * (p : ℝ))) := by ring
          _ ≤ Real.exp (2 * spectralOpNorm A * t) * (r ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      set δ : ℝ := spectralOpNorm A * ((p : ℝ) + 1 / 2) / (L : ℝ)
      have hcore_err : ∀ m ∈ Finset.univ \ qpeTailSet l d p,
          |b m - hA.1.eigenvalues i| ≤ δ := by
        intro m hm
        have hval := core_val_sub_le_of_no_wrap hlo hhi hm
        have hrew : b m - hA.1.eigenvalues i =
            -(spectralOpNorm A / (L : ℝ)) * ((m.val : ℝ) - (L : ℝ) * posDefPhase hA.1 i) := by
          simp only [b, posDefPhase_eq]
          field_simp [hLpos.ne', hAnorm_pos.ne']
          ring
        rw [hrew, abs_mul, abs_neg, abs_of_pos (div_pos hAnorm_pos hLpos)]
        calc spectralOpNorm A / (L : ℝ) * |(m.val : ℝ) - (L : ℝ) * posDefPhase hA.1 i|
            ≤ spectralOpNorm A / (L : ℝ) * ((p : ℝ) + 1 / 2) :=
              mul_le_mul_of_nonneg_left hval (by positivity)
          _ = δ := by simp only [δ]; ring
      have hcore : ∑ m ∈ Finset.univ \ qpeTailSet l d p,
          ‖qpeAmp L (posDefPhase hA.1 i) m‖ ^ 2 *
            (Real.exp (b m * t) - Real.exp (hA.1.eigenvalues i * t)) ^ 2 ≤
          Real.exp (2 * spectralOpNorm A * t) * (r ^ 2 / 2) := by
        have h1 := precision_error_sq_le l d p (posDefPhase hA.1 i) b ht hai_le hcore_err
        have hlog_pos : 0 < Real.log (1 + r / Real.sqrt 2) :=
          Real.log_pos (by linarith [div_pos hr_pos (Real.sqrt_pos.mpr two_pos)])
        have hδt_le : δ * t ≤ Real.log (1 + r / Real.sqrt 2) := by
          have hrew : δ * t = spectralOpNorm A * t * ((p : ℝ) + 1 / 2) / (L : ℝ) := by
            simp only [δ]; ring
          rw [hrew, div_le_iff₀ hLpos]
          have := (div_le_iff₀ hlog_pos).mp hL_prec
          linarith
        have hexp_sub : Real.exp (δ * t) - 1 ≤ r / Real.sqrt 2 := by
          have h2 := Real.exp_le_exp.mpr hδt_le
          rw [Real.exp_log (by positivity)] at h2
          linarith
        have hexp_sub_nn : 0 ≤ Real.exp (δ * t) - 1 := by
          have : 0 ≤ δ * t := by positivity
          linarith [Real.one_le_exp this]
        have hsq_exp : (Real.exp (δ * t) - 1) ^ 2 ≤ r ^ 2 / 2 := by
          have hsq1 := sq_le_sq' (by linarith) hexp_sub
          rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq1
          exact hsq1
        exact le_trans h1 (mul_le_mul_of_nonneg_left hsq_exp (Real.exp_pos _).le)
      have hsum_eq : Real.exp (2 * spectralOpNorm A * t) * (r ^ 2 / 2) +
          Real.exp (2 * spectralOpNorm A * t) * (r ^ 2 / 2) = (ε / ‖x₀‖) ^ 2 := by
        simp only [r, div_pow, mul_pow, ← Real.exp_nat_mul]
        have h2 : (2 : ℕ) * (spectralOpNorm A * t) = 2 * spectralOpNorm A * t := by
          push_cast; ring
        rw [h2]
        field_simp [hnx_pos.ne', (Real.exp_pos (2 * spectralOpNorm A * t)).ne']
        ring
      linarith
  have htot := circuit_error_sq_le_norm_sq_mul_max hA.1 x₀
    (fun i ↦ ∑ j : ZMod L, ‖qpeAmp L (posDefPhase hA.1 i) j‖ ^ 2 *
      (Real.exp (b j * t) - Real.exp (hA.1.eigenvalues i * t)) ^ 2) hmode
  have hcancel : ‖x₀‖ ^ 2 * (ε / ‖x₀‖) ^ 2 = ε ^ 2 := by
    rw [div_pow]; field_simp [hnx_pos.ne']
  linarith

/-- **Appendix B + C end-to-end phase-register bound (generalized Hermitian formulation):**
for **any** nonzero Hermitian matrix `A` (possibly indefinite or negative definite), nonzero `x₀`,
`t ≥ 0`, `ε > 0`, and spectral gaps `δ_hi ≤ 1 - a_i / ‖A‖₂` (for `a_i < ‖A‖₂`) and
`δ_lo ≤ 1 + a_i / ‖A‖₂` (for `-‖A‖₂ < a_i`), any `l ≥ 2` exceeding the explicit threshold yields
Hilbert-space error `≤ ε` for the **unapproximated 3-register generalized quantum circuit**. -/
theorem phase_register_size_end_to_end_generalized {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hAne : A ≠ 0) {x₀ : EuclideanSpace ℂ ι} (hx₀ : x₀ ≠ 0) {t ε δ_lo δ_hi : ℝ}
    (ht : 0 ≤ t) (hε : 0 < ε) (hδlo : 0 < δ_lo) (hδhi : 0 < δ_hi)
    (hspec_hi : ∀ i : ι, hA.eigenvalues i < spectralOpNorm A →
      δ_hi ≤ 1 - hA.eigenvalues i / spectralOpNorm A)
    (hspec_lo : ∀ i : ι, -spectralOpNorm A < hA.eigenvalues i →
      δ_lo ≤ 1 + hA.eigenvalues i / spectralOpNorm A)
    {l : ℕ} (hl2 : 2 ≤ l)
    (hL_wrap :
      let r : ℝ := ε / (‖x₀‖ * Real.exp (spectralOpNorm A * t))
      let p : ℕ := Nat.ceil (1 / r ^ 2)
      2 * ((p : ℝ) + 1 / 2) / min δ_lo δ_hi < ((2 ^ l : ℕ) : ℝ) - 1)
    (hL_prec :
      let r : ℝ := ε / (‖x₀‖ * Real.exp (spectralOpNorm A * t))
      let p : ℕ := Nat.ceil (1 / r ^ 2)
      2 * spectralOpNorm A * t * ((p : ℝ) + 1 / 2) /
        Real.log (1 + r / Real.sqrt 2) ≤ ((2 ^ l : ℕ) : ℝ) - 1) :
    let U : Matrix.unitaryGroup ι ℂ :=
      ⟨genUnitary A (2 ^ l), genUnitary_mem_unitaryGroup hA (2 ^ l)⟩
    let θ : Fin l → ℝ := fun k ↦ genADAngle (spectralOpNorm A) t l k.val
    let init : EuclideanSpace ℂ ((Fin l → Bool) × (ZMod (2 ^ l) × ι)) :=
      Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin l ↦ false))
        (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l))) (normalizedState x₀))
    let out : EuclideanSpace ℂ ((Fin l → Bool) × (ZMod (2 ^ l) × ι)) :=
      Matrix.toEuclideanCLM (𝕜 := ℂ) (fullCircuitUnitary U θ).1 init
    ‖((‖x₀‖ * Real.exp (spectralOpNorm A * t) : ℝ) : ℂ) •
        Cslib.Quantum.condState (fun _ : Fin l ↦ false) out -
      Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l)))
        (exactSolution A x₀ t)‖ ≤ ε := by
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  set L : ℕ := 2 ^ l
  have hLge4 : 4 ≤ L :=
    le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hl2)
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hLm1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLge4
    linarith
  have hAnorm_pos : 0 < spectralOpNorm A := spectralOpNorm_pos_of_ne_zero hAne
  have hnx_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  set r : ℝ := ε / (‖x₀‖ * Real.exp (spectralOpNorm A * t))
  have hr_pos : 0 < r := div_pos hε (mul_pos hnx_pos (Real.exp_pos _))
  set p : ℕ := Nat.ceil (1 / r ^ 2)
  have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hp_ge : 1 / r ^ 2 ≤ (p : ℝ) := Nat.le_ceil _
  set U : Matrix.unitaryGroup ι ℂ := ⟨genUnitary A L, genUnitary_mem_unitaryGroup hA L⟩
  set θ : Fin l → ℝ := fun k ↦ genADAngle (spectralOpNorm A) t l k.val
  have hG : ∀ x y : Fin l → Bool,
      tensorKrausE0 θ x y =
        genDampingOp (spectralOpNorm A) t l (bitsEquivZMod l x) (bitsEquivZMod l y) :=
    fun x y ↦ tensorKrausE0_eq_genDampingOp hAnorm_pos.le ht (by omega) x y
  let b : ZMod L → ℝ := fun j ↦ spectralOpNorm A * (1 - 2 * (j.val : ℝ) / ((L : ℝ) - 1))
  have hdamp_eq : genDampingOp (spectralOpNorm A) t l =
      Matrix.diagonal (fun j : ZMod L ↦ ((Real.exp (-(spectralOpNorm A - b j) * t) : ℝ) : ℂ)) := by
    rw [genDampingOp_eq_diagonal]
    congr 1; funext j
    have harg : -2 * spectralOpNorm A * (j.val : ℝ) * t / ((L : ℝ) - 1) =
        -(spectralOpNorm A - b j) * t := by
      simp only [b]; field_simp [hLm1_pos.ne']; ring
    rw [harg]
  suffices hsq :
      ‖((‖x₀‖ * Real.exp (spectralOpNorm A * t) : ℝ) : ℂ) •
          Cslib.Quantum.condState (fun _ : Fin l ↦ false)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (fullCircuitUnitary U θ).1
              (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin l ↦ false))
                (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod L))
                  (normalizedState x₀)))) -
        Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod L)) (exactSolution A x₀ t)‖ ^ 2 ≤
        ε ^ 2 by
    nlinarith [norm_nonneg (((‖x₀‖ * Real.exp (spectralOpNorm A * t) : ℝ) : ℂ) •
      Cslib.Quantum.condState (fun _ : Fin l ↦ false)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (fullCircuitUnitary U θ).1
          (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin l ↦ false))
            (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod L))
              (normalizedState x₀)))) -
      Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod L)) (exactSolution A x₀ t))]
  rw [fullCircuitUnitary_condState_zero U θ (genDampingOp (spectralOpNorm A) t l) hG,
    rescaled_circuitOutput_eq, hdamp_eq,
    circuit_error_sq_eq_parseval hA U (genPhase hA L)
      (genUnitary_toEuclideanCLM_eigenvectorBasis hA (by omega)) l b x₀ t]
  have hmode : ∀ i : ι,
      ∑ j : ZMod L, ‖qpeAmp L (genPhase hA L i) j‖ ^ 2 *
          (Real.exp (b j * t) - Real.exp (hA.eigenvalues i * t)) ^ 2 ≤
        (ε / ‖x₀‖) ^ 2 := by
    intro i
    have hai_le := eigenvalue_le_spectralOpNorm hA i
    have hai_ge := neg_spectralOpNorm_le_eigenvalue hA i
    rcases eq_or_lt_of_le hai_le with hai_eq | hai_lt
    · -- Top endpoint `a_i = +‖A‖₂`: exact phase `0`, mode error is `0`.
      have hφ0 : genPhase hA L i = 0 := by
        rw [genPhase_eq, hai_eq, div_self hAnorm_pos.ne', sub_self, mul_zero]
      have hzero : ∑ j : ZMod L, ‖qpeAmp L (genPhase hA L i) j‖ ^ 2 *
          (Real.exp (b j * t) - Real.exp (hA.eigenvalues i * t)) ^ 2 = 0 := by
        rw [hφ0, Finset.sum_eq_single (0 : ZMod L)]
        · simp [b, hai_eq]
        · intro j _ hj0
          have hamp := congrArg (fun v : EuclideanSpace ℂ (ZMod L) ↦ v.ofLp j)
            (qpePhaseState_exact (L := L) (φ := 0) (d := (0 : ZMod L)) ⟨0, by simp⟩)
          simp only [qpePhaseState_ofLp, Cslib.Quantum.ket_apply, hj0, ↓reduceIte] at hamp
          simp [hamp]
        · intro h; exact absurd (Finset.mem_univ 0) h
      rw [hzero]; positivity
    · rcases eq_or_lt_of_le hai_ge with hai_neg | hai_gt
      · -- Bottom endpoint `a_i = -‖A‖₂`: exact phase `(L - 1) / L`, mode error is `0`.
        set dEnd : ZMod L := ((L - 1 : ℕ) : ZMod L)
        have hdEnd_val : dEnd.val = L - 1 := by
          simp [dEnd, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
        have hLφ_eq : (L : ℝ) * genPhase hA L i = (dEnd.val : ℝ) := by
          rw [genPhase_eq, ← hai_neg, neg_div, div_self hAnorm_pos.ne', hdEnd_val,
            Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
          field_simp [hLpos.ne']
          ring
        have hzero : ∑ j : ZMod L, ‖qpeAmp L (genPhase hA L i) j‖ ^ 2 *
            (Real.exp (b j * t) - Real.exp (hA.eigenvalues i * t)) ^ 2 = 0 := by
          rw [Finset.sum_eq_single dEnd]
          · have hbdEnd : b dEnd = hA.eigenvalues i := by
              simp only [b, hdEnd_val, Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
              rw [← hai_neg]
              field_simp [hLm1_pos.ne']
              ring
            simp [hbdEnd]
          · intro j _ hjd
            have hamp := congrArg (fun v : EuclideanSpace ℂ (ZMod L) ↦ v.ofLp j)
              (qpePhaseState_exact (L := L) (φ := genPhase hA L i) ⟨0, by simpa using hLφ_eq⟩)
            simp only [qpePhaseState_ofLp, Cslib.Quantum.ket_apply, hjd, ↓reduceIte] at hamp
            simp [hamp]
          · intro h; exact absurd (Finset.mem_univ dEnd) h
        rw [hzero]; positivity
      · -- Interior eigenvalue `-‖A‖₂ < a_i < ‖A‖₂`.
        have hδmin_pos : 0 < min δ_lo δ_hi := lt_min hδlo hδhi
        have hwrap_mul : 2 * ((p : ℝ) + 1 / 2) < ((L : ℝ) - 1) * min δ_lo δ_hi := by
          have h1 := (div_lt_iff₀ hδmin_pos).mp hL_wrap
          linarith
        have hLφ_eq : (L : ℝ) * genPhase hA L i =
            ((L : ℝ) - 1) / 2 * (1 - hA.eigenvalues i / spectralOpNorm A) := by
          rw [genPhase_eq]; field_simp [hLpos.ne']
        have hlo : (p : ℝ) + 1 / 2 < (L : ℝ) * genPhase hA L i := by
          rw [hLφ_eq]
          have h1 : min δ_lo δ_hi ≤ 1 - hA.eigenvalues i / spectralOpNorm A :=
            le_trans (min_le_right _ _) (hspec_hi i hai_lt)
          have h2 : ((L : ℝ) - 1) * min δ_lo δ_hi ≤
              ((L : ℝ) - 1) * (1 - hA.eigenvalues i / spectralOpNorm A) :=
            mul_le_mul_of_nonneg_left h1 hLm1_pos.le
          linarith
        have hhi : (L : ℝ) * genPhase hA L i + ((p : ℝ) + 1 / 2) < (L : ℝ) := by
          rw [hLφ_eq]
          have h1 : min δ_lo δ_hi ≤ 1 + hA.eigenvalues i / spectralOpNorm A :=
            le_trans (min_le_left _ _) (hspec_lo i hai_gt)
          have h2 : 1 - hA.eigenvalues i / spectralOpNorm A ≤ 2 - min δ_lo δ_hi := by linarith
          have h3 : ((L : ℝ) - 1) / 2 * (1 - hA.eigenvalues i / spectralOpNorm A) ≤
              ((L : ℝ) - 1) / 2 * (2 - min δ_lo δ_hi) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          linarith
        set d := nearestPhaseIndex L (genPhase hA L i)
        rw [mode_error_sq_split l d p (genPhase hA L i) b (hA.eigenvalues i) t]
        have hbM : ∀ m : ZMod L, b m ≤ spectralOpNorm A := by
          intro m
          simp only [b]
          have hnn : 0 ≤ 2 * (m.val : ℝ) / ((L : ℝ) - 1) := by positivity
          nlinarith
        have htail : ∑ m ∈ qpeTailSet l d p,
            ‖qpeAmp L (genPhase hA L i) m‖ ^ 2 *
              (Real.exp (b m * t) - Real.exp (hA.eigenvalues i * t)) ^ 2 ≤
            Real.exp (2 * spectralOpNorm A * t) * (r ^ 2 / 2) := by
          have h1 := qpe_tail_error_sq_le hl2 (genPhase hA L i) hp1 b ht hai_le hbM
          have h2 : 1 / (2 * (p : ℝ)) ≤ r ^ 2 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have := (div_le_iff₀ (by positivity : 0 < r ^ 2)).mp hp_ge
            linarith
          calc ∑ m ∈ qpeTailSet l d p, _
              ≤ Real.exp (2 * spectralOpNorm A * t) / (2 * (p : ℝ)) := h1
            _ = Real.exp (2 * spectralOpNorm A * t) * (1 / (2 * (p : ℝ))) := by ring
            _ ≤ Real.exp (2 * spectralOpNorm A * t) * (r ^ 2 / 2) :=
                mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        set δ : ℝ := 2 * spectralOpNorm A * ((p : ℝ) + 1 / 2) / ((L : ℝ) - 1)
        have hcore_err : ∀ m ∈ Finset.univ \ qpeTailSet l d p,
            |b m - hA.eigenvalues i| ≤ δ := by
          intro m hm
          have hval := core_val_sub_le_of_no_wrap hlo hhi hm
          have hrew : b m - hA.eigenvalues i =
              -(2 * spectralOpNorm A / ((L : ℝ) - 1)) *
                ((m.val : ℝ) - (L : ℝ) * genPhase hA L i) := by
            rw [hLφ_eq]
            simp only [b]
            field_simp [hLm1_pos.ne', hAnorm_pos.ne']
            ring
          rw [hrew, abs_mul, abs_neg, abs_of_pos (by positivity)]
          calc 2 * spectralOpNorm A / ((L : ℝ) - 1) * |(m.val : ℝ) - (L : ℝ) * genPhase hA L i|
              ≤ 2 * spectralOpNorm A / ((L : ℝ) - 1) * ((p : ℝ) + 1 / 2) :=
                mul_le_mul_of_nonneg_left hval (by positivity)
            _ = δ := by simp only [δ]; ring
        have hcore : ∑ m ∈ Finset.univ \ qpeTailSet l d p,
            ‖qpeAmp L (genPhase hA L i) m‖ ^ 2 *
              (Real.exp (b m * t) - Real.exp (hA.eigenvalues i * t)) ^ 2 ≤
            Real.exp (2 * spectralOpNorm A * t) * (r ^ 2 / 2) := by
          have h1 := precision_error_sq_le l d p (genPhase hA L i) b ht hai_le hcore_err
          have hlog_pos : 0 < Real.log (1 + r / Real.sqrt 2) :=
            Real.log_pos (by linarith [div_pos hr_pos (Real.sqrt_pos.mpr two_pos)])
          have hδt_le : δ * t ≤ Real.log (1 + r / Real.sqrt 2) := by
            have hrew : δ * t = 2 * spectralOpNorm A * t * ((p : ℝ) + 1 / 2) / ((L : ℝ) - 1) := by
              simp only [δ]; ring
            rw [hrew, div_le_iff₀ hLm1_pos]
            have := (div_le_iff₀ hlog_pos).mp hL_prec
            linarith
          have hexp_sub : Real.exp (δ * t) - 1 ≤ r / Real.sqrt 2 := by
            have h2 := Real.exp_le_exp.mpr hδt_le
            rw [Real.exp_log (by positivity)] at h2
            linarith
          have hexp_sub_nn : 0 ≤ Real.exp (δ * t) - 1 := by
            have : 0 ≤ δ * t := by positivity
            linarith [Real.one_le_exp this]
          have hsq_exp : (Real.exp (δ * t) - 1) ^ 2 ≤ r ^ 2 / 2 := by
            have hsq1 := sq_le_sq' (by linarith) hexp_sub
            rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq1
            exact hsq1
          exact le_trans h1 (mul_le_mul_of_nonneg_left hsq_exp (Real.exp_pos _).le)
        have hsum_eq : Real.exp (2 * spectralOpNorm A * t) * (r ^ 2 / 2) +
            Real.exp (2 * spectralOpNorm A * t) * (r ^ 2 / 2) = (ε / ‖x₀‖) ^ 2 := by
          simp only [r, div_pow, mul_pow, ← Real.exp_nat_mul]
          have h2 : (2 : ℕ) * (spectralOpNorm A * t) = 2 * spectralOpNorm A * t := by
            push_cast; ring
          rw [h2]
          field_simp [hnx_pos.ne', (Real.exp_pos (2 * spectralOpNorm A * t)).ne']
          ring
        linarith
  have htot := circuit_error_sq_le_norm_sq_mul_max hA x₀
    (fun i ↦ ∑ j : ZMod L, ‖qpeAmp L (genPhase hA L i) j‖ ^ 2 *
      (Real.exp (b j * t) - Real.exp (hA.eigenvalues i * t)) ^ 2) hmode
  have hcancel : ‖x₀‖ ^ 2 * (ε / ‖x₀‖) ^ 2 = ε ^ 2 := by
    rw [div_pow]; field_simp [hnx_pos.ne']
  linarith

end AppendixCCircuitError

end Papers.arxiv_2111_05646

end
