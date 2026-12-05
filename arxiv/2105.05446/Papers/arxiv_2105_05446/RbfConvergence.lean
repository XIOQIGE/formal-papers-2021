module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samala Rathan, Deepit Shah, "Construction
   and comparative study of Euler method with adaptive IQ and IMQ-RBFs", arXiv:2105.05446,
   https://arxiv.org/abs/2105.05446, DOI: https://doi.org/10.1007/s40819-022-01423-0. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05446.DiscreteGronwall
public import Papers.arxiv_2105_05446.LocalTruncationErrors

/-!
# Adaptive IMQ-RBF and IQ-RBF Euler Global Convergence (`arXiv:2105.05446`)

This module formalizes the one-step amplification factors, inductive global error recursions,
fixed-step exponential global error bounds, uniform-grid bounds, and $h \to 0^+$ global convergence
theorems for the adaptive IMQ-RBF Euler method (Section 4.1, ``) and adaptive
IQ-RBF Euler method (Section 4.2, ``) from Samala Rathan and Deepit Shah,
*Construction and comparative study of Euler method with adaptive IQ and IMQ-RBFs*
(`arXiv:2105.05446`, `Adaptive-Euler.tex`).

## Main declarations

* **Section 4.1 — Adaptive IMQ-RBF Euler convergence**:
  `Papers.arxiv_2105_05446.imqAmpFactor`,
  `Papers.arxiv_2105_05446.imqAmpFactor_nonneg`,
  `Papers.arxiv_2105_05446.imqAmpFactor_le_of_nonneg`,
  `Papers.arxiv_2105_05446.imqAmpFactor_le_of_bound`,
  `Papers.arxiv_2105_05446.imq_error_step_le`,
  `Papers.arxiv_2105_05446.imq_global_error_prod_le`,
  `Papers.arxiv_2105_05446.imq_global_error_le_exp_of_nonneg_init`,
  `Papers.arxiv_2105_05446.imq_global_error_le_exp_of_nonneg`,
  `Papers.arxiv_2105_05446.imq_global_error_le_exp_of_bound_init`,
  `Papers.arxiv_2105_05446.imq_global_error_le_exp_of_bound`,
  `Papers.arxiv_2105_05446.imq_paramEulerSeq_uniformGrid_global_error_le`,
  `Papers.arxiv_2105_05446.tendsto_imq_global_error_zero`.
* **Section 4.2 — Adaptive IQ-RBF Euler convergence**:
  `Papers.arxiv_2105_05446.iqAmpFactor`,
  `Papers.arxiv_2105_05446.iqAmpFactor_nonneg`,
  `Papers.arxiv_2105_05446.iqAmpFactor_le_of_nonneg`,
  `Papers.arxiv_2105_05446.iqAmpFactor_le_of_bound`,
  `Papers.arxiv_2105_05446.iq_error_step_le`,
  `Papers.arxiv_2105_05446.iq_global_error_prod_le`,
  `Papers.arxiv_2105_05446.iq_global_error_le_exp_of_nonneg_init`,
  `Papers.arxiv_2105_05446.iq_global_error_le_exp_of_nonneg`,
  `Papers.arxiv_2105_05446.iq_global_error_le_exp_of_bound_init`,
  `Papers.arxiv_2105_05446.iq_global_error_le_exp_of_bound`,
  `Papers.arxiv_2105_05446.iq_paramEulerSeq_uniformGrid_global_error_le`,
  `Papers.arxiv_2105_05446.tendsto_iq_global_error_zero`.
* **Sanity check**: `Papers.arxiv_2105_05446.rbf_amp_convergence_sanity`.

## Source correspondence

`Adaptive-Euler.tex`:
* Section 4.1 (``): `imqAmpFactor`, `imq_error_step_le`,
  `imq_global_error_prod_le`, `imq_global_error_le_exp_of_nonneg`,
  `imq_global_error_le_exp_of_bound`, `imq_paramEulerSeq_uniformGrid_global_error_le`,
  `tendsto_imq_global_error_zero`.
* Section 4.2 (``): `iqAmpFactor`, `iq_error_step_le`,
  `iq_global_error_prod_le`, `iq_global_error_le_exp_of_nonneg`,
  `iq_global_error_le_exp_of_bound`, `iq_paramEulerSeq_uniformGrid_global_error_le`,
  `tendsto_iq_global_error_zero`.

## Formalization Notes

* Line 485 (IMQ-RBF Euler inductive global error sum, `arXiv:2105.05446`): the sum term prints
  an extraneous exponent `^{n-j}` on `(1 + h (1 + \epsilon_m^2 h^2) L_f)^{n-j}` inside
  `\prod_{m=j}^{n-1}` (causing the printed sum to diverge to `+\infty` as `N \to \infty` on
  smooth IVPs with nonzero local truncation error, whereas parenthesizing the whole factor
  `A_m^{n-j}` falls below `E_n` when `A_m < 1`), and writes `+ h |\tau_{n-1}|` implicitly
  assuming `n ≥ 1`. Dropping `^{n-j}` and indexing over `Finset.range n` yields
  `Papers.arxiv_2105_05446.imq_global_error_prod_le`.
* Lines 533–534 (IQ-RBF Euler inductive global error, `arXiv:2105.05446`): the first product
  prints `\epsilon_n^2` instead of `\epsilon_j^2` inside `\prod_{j=0}^{n-1}`, and the sum term
  carries an extraneous `^{n-j}` exponent on
  `(2 + h (1 + \epsilon_m^2 h^2) (2 + \epsilon_m^2 h^2) L_f)^{n-j}` inside `\prod_{m=j}^{n-1}`
  (with `+ h |\tau_{n-1}|` assuming `n ≥ 1`). Restoring `\epsilon_j^2` and omitting `^{n-j}` gives
  `Papers.arxiv_2105_05446.iq_global_error_prod_le`.
* Lines 492–495 and 537–541 (`arXiv:2105.05446`): `E_n ≤ e^{L_f T} T \|\tau\|_\infty` holds
  literally when `\epsilon_j^2 ≥ 0` and `h L_f (1 + \epsilon_j^2 h^2) ≤ 1` (IMQ) or `≤ 2` (IQ).
  When `\epsilon_j^2 < 0` (as produced by C1/C2), `(1 + \epsilon_j^2 h^2)^{-1/2}` or
  `(1 + \epsilon_j^2 h^2)^{-1}` exceeds `1` by `O(|\epsilon_j^2| h^2)`, so `E_N` can strictly
  exceed `e^{L_f T} T \|\tau\|_\infty` for every `N ≥ 2` (`h = T / N → 0^+`), while satisfying an
  `O(M h)` exponential-rate shift that vanishes as `h → 0^+` (`imq_global_error_le_exp_of_bound`,
  `iq_global_error_le_exp_of_bound`, `tendsto_imq_global_error_zero`,
  `tendsto_iq_global_error_zero`).
-/

public section

namespace Papers.arxiv_2105_05446

open Filter
open scoped Topology

/-! ### 1. Convergence of Adaptive IMQ-RBF Euler (``) -/

/-- One-step amplification factor
$A_{\mathrm{IMQ}}(\varepsilon^2, h, L_f) =
\frac{1 + h (1 + \varepsilon^2 h^2) L_f}{\sqrt{1 + \varepsilon^2 h^2}}$
for the adaptive IMQ-RBF Euler method (Section 4.1). -/
noncomputable def imqAmpFactor (epsSq h Lf : ℝ) : ℝ :=
  (1 + h * (1 + epsSq * h ^ 2) * Lf) / Real.sqrt (1 + epsSq * h ^ 2)

/-- Definitional unfolding of `imqAmpFactor`. -/
theorem imqAmpFactor_def :
    imqAmpFactor = fun epsSq h Lf ↦
      (1 + h * (1 + epsSq * h ^ 2) * Lf) / Real.sqrt (1 + epsSq * h ^ 2) := by rfl

/-- Evaluation formula for `imqAmpFactor`. -/
@[simp, grind =]
theorem imqAmpFactor_apply (epsSq h Lf : ℝ) :
    imqAmpFactor epsSq h Lf =
      (1 + h * (1 + epsSq * h ^ 2) * Lf) / Real.sqrt (1 + epsSq * h ^ 2) := by rfl

/-- `imqAmpFactor` is nonnegative whenever `0 ≤ h`, `0 ≤ Lf`, and `0 ≤ 1 + epsSq * h ^ 2`. -/
theorem imqAmpFactor_nonneg {epsSq h Lf : ℝ} (hh : 0 ≤ h) (hLf : 0 ≤ Lf)
    (hnonneg : 0 ≤ 1 + epsSq * h ^ 2) : 0 ≤ imqAmpFactor epsSq h Lf := by
  rw [imqAmpFactor_apply]
  exact div_nonneg (by positivity) (Real.sqrt_nonneg _)

/-- When $0 \le \varepsilon^2$, $0 \le h$, $0 \le L_f$, and $h L_f (1 + \varepsilon^2 h^2) \le 1$,
the IMQ amplification factor satisfies $A_{\mathrm{IMQ}}(\varepsilon^2, h, L_f) \le 1 + h L_f$. -/
theorem imqAmpFactor_le_of_nonneg {epsSq h Lf : ℝ} (heps : 0 ≤ epsSq) (hh : 0 ≤ h) (hLf : 0 ≤ Lf)
    (hle : h * Lf * (1 + epsSq * h ^ 2) ≤ 1) : imqAmpFactor epsSq h Lf ≤ 1 + h * Lf := by
  have hy_ge : 1 ≤ 1 + epsSq * h ^ 2 := by nlinarith [sq_nonneg h]
  have hs_ge : 1 ≤ Real.sqrt (1 + epsSq * h ^ 2) := by simpa using Real.sqrt_le_sqrt hy_ge
  have hs_pos : 0 < Real.sqrt (1 + epsSq * h ^ 2) := lt_of_lt_of_le zero_lt_one hs_ge
  have hs_sq : Real.sqrt (1 + epsSq * h ^ 2) ^ 2 = 1 + epsSq * h ^ 2 :=
    Real.sq_sqrt (by linarith)
  have h1 : h * Lf * Real.sqrt (1 + epsSq * h ^ 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left
      (by nlinarith : Real.sqrt (1 + epsSq * h ^ 2) ≤ 1 + epsSq * h ^ 2)
      (mul_nonneg hh hLf)).trans hle
  rw [imqAmpFactor_apply, div_le_iff₀ hs_pos]
  have hdiff :
      (1 + h * Lf) * Real.sqrt (1 + epsSq * h ^ 2) - (1 + h * (1 + epsSq * h ^ 2) * Lf) =
        (Real.sqrt (1 + epsSq * h ^ 2) - 1) * (1 - h * Lf * Real.sqrt (1 + epsSq * h ^ 2)) := by
    nlinarith [hs_sq]
  linarith [mul_nonneg (sub_nonneg.mpr hs_ge) (sub_nonneg.mpr h1)]

/-- When $0 \le L_f$, $0 \le h$, $\lvert \varepsilon^2 \rvert \le M$, and $M h^2 \le 1/2$,
the IMQ amplification factor satisfies
$A_{\mathrm{IMQ}}(\varepsilon^2, h, L_f) \le 1 + h (L_f + M h + L_f M h^2 / 2)$. -/
theorem imqAmpFactor_le_of_bound {epsSq h Lf M : ℝ} (hLf : 0 ≤ Lf) (hh : 0 ≤ h)
    (hM : |epsSq| ≤ M) (hMh : M * h ^ 2 ≤ 1 / 2) :
    imqAmpFactor epsSq h Lf ≤ 1 + h * (Lf + M * h + Lf * M * h ^ 2 / 2) := by
  have hy_pos : 0 < 1 + epsSq * h ^ 2 := one_add_mul_sq_pos_of_bound hM hMh
  set m : ℝ := M * h ^ 2
  have hm_nn : 0 ≤ m := mul_nonneg (le_trans (abs_nonneg epsSq) hM) (sq_nonneg h)
  obtain ⟨hx_lo, hx_hi⟩ := abs_mul_sq_bound (h := h) hM
  set s : ℝ := Real.sqrt (1 + epsSq * h ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hy_pos
  have hs_sq : s ^ 2 = 1 + epsSq * h ^ 2 := Real.sq_sqrt hy_pos.le
  have hinv_le : 1 / s ≤ 1 + m := by
    rw [div_le_iff₀ hs_pos]
    have hsq_ge : 1 ≤ ((1 + m) * s) ^ 2 := by
      have hfac : ((1 + m) * s) ^ 2 = (1 + m) ^ 2 * (1 + epsSq * h ^ 2) := by
        rw [mul_pow, hs_sq]
      have hlow : (1 + m) ^ 2 * (1 - m) ≤ (1 + m) ^ 2 * (1 + epsSq * h ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      have hrem : (1 + m) ^ 2 * (1 - m) - 1 = m * (1 - m - m ^ 2) := by ring
      have hm2 : m ^ 2 ≤ m * (1 / 2) := (sq m).symm ▸ mul_le_mul_of_nonneg_left hMh hm_nn
      nlinarith [mul_nonneg hm_nn (show 0 ≤ 1 - m - m ^ 2 by linarith)]
    nlinarith [mul_pos (by linarith : 0 < 1 + m) hs_pos]
  have hs_le : s ≤ 1 + m / 2 := by
    have hsq : s ^ 2 ≤ (1 + m / 2) ^ 2 := by rw [hs_sq]; nlinarith [sq_nonneg m]
    nlinarith [show 0 ≤ 1 + m / 2 by linarith]
  have hsplit : imqAmpFactor epsSq h Lf = 1 / s + h * Lf * s := by
    rw [imqAmpFactor_apply]
    change (1 + h * (1 + epsSq * h ^ 2) * Lf) / s = 1 / s + h * Lf * s
    rw [← hs_sq]
    field_simp [hs_pos.ne']
  rw [hsplit]
  have hmul_le := mul_le_mul_of_nonneg_left hs_le (mul_nonneg hh hLf)
  calc
    1 / s + h * Lf * s ≤ (1 + m) + h * Lf * (1 + m / 2) := add_le_add hinv_le hmul_le
    _ = 1 + h * (Lf + M * h + Lf * M * h ^ 2 / 2) := by dsimp only [m]; ring

/-- One-step error recursion for `imqEulerStep`: under $0 \le h$, $0 < 1 + \varepsilon^2 h^2$,
$\lvert f(t, v_0) - f(t, u_0) \rvert \le L_f \lvert v_0 - u_0 \rvert$,
$u_1 = \mathrm{imqEulerStep}\ f\ \varepsilon^2\ h\ t\ u_0$, and
$v_1 = \mathrm{imqEulerStep}\ f\ \varepsilon^2\ h\ t\ v_0 + h \tau$, we have
$\lvert v_1 - u_1 \rvert \le A_{\mathrm{IMQ}}(\varepsilon^2, h, L_f) \lvert v_0 - u_0 \rvert +
h \lvert \tau \rvert$. -/
theorem imq_error_step_le {f : ℝ → ℝ → ℝ} {epsSq h t Lf u₀ u₁ v₀ v₁ τ : ℝ}
    (hh : 0 ≤ h) (hpos : 0 < 1 + epsSq * h ^ 2)
    (hf : |f t v₀ - f t u₀| ≤ Lf * |v₀ - u₀|)
    (hu : u₁ = imqEulerStep f epsSq h t u₀) (hv : v₁ = imqEulerStep f epsSq h t v₀ + h * τ) :
    |v₁ - u₁| ≤ imqAmpFactor epsSq h Lf * |v₀ - u₀| + h * |τ| := by
  set s : ℝ := Real.sqrt (1 + epsSq * h ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hs_sq : s ^ 2 = 1 + epsSq * h ^ 2 := Real.sq_sqrt hpos.le
  rw [hv, hu, imqEulerStep_eq_add_sqrt f hpos t v₀, imqEulerStep_eq_add_sqrt f hpos t u₀]
  rw [show (s * h * f t v₀ + v₀ / s + h * τ) - (s * h * f t u₀ + u₀ / s) =
      (v₀ - u₀) / s + h * s * (f t v₀ - f t u₀) + h * τ by ring]
  have htri :
      |(v₀ - u₀) / s + h * s * (f t v₀ - f t u₀) + h * τ| ≤
        |v₀ - u₀| / s + h * s * |f t v₀ - f t u₀| + h * |τ| := by
    have h1 := (abs_add_le ((v₀ - u₀) / s + h * s * (f t v₀ - f t u₀)) (h * τ)).trans
      (add_le_add (abs_add_le ((v₀ - u₀) / s) (h * s * (f t v₀ - f t u₀))) le_rfl)
    rwa [abs_div, abs_of_pos hs_pos, abs_mul, abs_of_nonneg (mul_nonneg hh hs_pos.le),
      abs_mul, abs_of_nonneg hh] at h1
  have hlip := mul_le_mul_of_nonneg_left hf (mul_nonneg hh hs_pos.le)
  have hcoeff :
      |v₀ - u₀| / s + h * s * (Lf * |v₀ - u₀|) = imqAmpFactor epsSq h Lf * |v₀ - u₀| := by
    rw [imqAmpFactor_apply]
    change |v₀ - u₀| / s + h * s * (Lf * |v₀ - u₀|) =
      (1 + h * (1 + epsSq * h ^ 2) * Lf) / s * |v₀ - u₀|
    rw [← hs_sq]
    field_simp [hs_pos.ne']
  linarith

/-- Inductive global error bound for the adaptive IMQ-RBF Euler method (repaired form of
Section 4.1 without the extraneous `^{n-j}` exponent in the truncation-error sum). -/
theorem imq_global_error_prod_le {f : ℝ → ℝ → ℝ} {epsSeq t u v τ : ℕ → ℝ} {h Lf : ℝ} {n : ℕ}
    (hh : 0 ≤ h) (hLf : 0 ≤ Lf) (hpos : ∀ j < n, 0 < 1 + epsSeq j * h ^ 2)
    (hf : ∀ j < n, |f (t j) (v j) - f (t j) (u j)| ≤ Lf * |v j - u j|)
    (hu : ∀ j < n, u (j + 1) = imqEulerStep f (epsSeq j) h (t j) (u j))
    (hv : ∀ j < n, v (j + 1) = imqEulerStep f (epsSeq j) h (t j) (v j) + h * τ j) :
    |v n - u n| ≤
      (∏ j ∈ Finset.range n, imqAmpFactor (epsSeq j) h Lf) * |v 0 - u 0| +
        h * ∑ j ∈ Finset.range n,
          (∏ m ∈ Finset.Ico (j + 1) n, imqAmpFactor (epsSeq m) h Lf) * |τ j| :=
  discreteGronwall_prod_le (E := fun j ↦ |v j - u j|)
    (fun j hj ↦ imqAmpFactor_nonneg hh hLf (hpos j hj).le)
    (fun j hj ↦ imq_error_step_le hh (hpos j hj) (hf j hj) (hu j hj) (hv j hj))

/-- Exponential global error bound for adaptive IMQ-RBF Euler with general initial error when
$0 \le \varepsilon_j^2$ and $h L_f (1 + \varepsilon_j^2 h^2) \le 1$ for all $j < n$. -/
theorem imq_global_error_le_exp_of_nonneg_init {f : ℝ → ℝ → ℝ} {epsSeq t u v τ : ℕ → ℝ}
    {h Lf T τMax : ℝ} {n : ℕ} (hh : 0 ≤ h) (hLf : 0 ≤ Lf) (hτMax : 0 ≤ τMax)
    (heps : ∀ j < n, 0 ≤ epsSeq j) (hstep_le : ∀ j < n, h * Lf * (1 + epsSeq j * h ^ 2) ≤ 1)
    (hf : ∀ j < n, |f (t j) (v j) - f (t j) (u j)| ≤ Lf * |v j - u j|)
    (hu : ∀ j < n, u (j + 1) = imqEulerStep f (epsSeq j) h (t j) (u j))
    (hv : ∀ j < n, v (j + 1) = imqEulerStep f (epsSeq j) h (t j) (v j) + h * τ j)
    (hτ : ∀ j < n, |τ j| ≤ τMax) (hnT : (n : ℝ) * h ≤ T) :
    |v n - u n| ≤ Real.exp (Lf * T) * |v 0 - u 0| + Real.exp (Lf * T) * T * τMax := by
  have hpos : ∀ j < n, 0 < 1 + epsSeq j * h ^ 2 :=
    fun j hj ↦ by nlinarith [heps j hj, sq_nonneg h]
  exact discreteGronwall_le_exp (E := fun j ↦ |v j - u j|) hh hLf (abs_nonneg _) hτMax
    (fun j hj ↦ imqAmpFactor_nonneg hh hLf (hpos j hj).le)
    (fun j hj ↦ imqAmpFactor_le_of_nonneg (heps j hj) hh hLf (hstep_le j hj))
    (fun j hj ↦ imq_error_step_le hh (hpos j hj) (hf j hj) (hu j hj) (hv j hj)) hτ hnT

/-- Exact-initial-value exponential global error bound $E_n \le e^{L_f T} T \tau_{\max}$ for
adaptive IMQ-RBF Euler when $0 \le \varepsilon_j^2$ and $h L_f (1 + \varepsilon_j^2 h^2) \le 1$
for all $j < n$ (Section 4.1). -/
theorem imq_global_error_le_exp_of_nonneg {f : ℝ → ℝ → ℝ} {epsSeq t u v τ : ℕ → ℝ}
    {h Lf T τMax : ℝ} {n : ℕ} (hh : 0 ≤ h) (hLf : 0 ≤ Lf) (hτMax : 0 ≤ τMax) (hinit : v 0 = u 0)
    (heps : ∀ j < n, 0 ≤ epsSeq j) (hstep_le : ∀ j < n, h * Lf * (1 + epsSeq j * h ^ 2) ≤ 1)
    (hf : ∀ j < n, |f (t j) (v j) - f (t j) (u j)| ≤ Lf * |v j - u j|)
    (hu : ∀ j < n, u (j + 1) = imqEulerStep f (epsSeq j) h (t j) (u j))
    (hv : ∀ j < n, v (j + 1) = imqEulerStep f (epsSeq j) h (t j) (v j) + h * τ j)
    (hτ : ∀ j < n, |τ j| ≤ τMax) (hnT : (n : ℝ) * h ≤ T) :
    |v n - u n| ≤ Real.exp (Lf * T) * T * τMax := by
  simpa [hinit] using
    imq_global_error_le_exp_of_nonneg_init hh hLf hτMax heps hstep_le hf hu hv hτ hnT

/-- Exponential global error bound for adaptive IMQ-RBF Euler with general initial error and
bounded shape parameters $\lvert \varepsilon_j^2 \rvert \le M$ ($0 \le M$, $M h^2 \le 1/2$). -/
theorem imq_global_error_le_exp_of_bound_init {f : ℝ → ℝ → ℝ} {epsSeq t u v τ : ℕ → ℝ}
    {h Lf M T τMax : ℝ} {n : ℕ} (hh : 0 ≤ h) (hLf : 0 ≤ Lf) (hM : 0 ≤ M) (hτMax : 0 ≤ τMax)
    (heps : ∀ j < n, |epsSeq j| ≤ M) (hMh : M * h ^ 2 ≤ 1 / 2)
    (hf : ∀ j < n, |f (t j) (v j) - f (t j) (u j)| ≤ Lf * |v j - u j|)
    (hu : ∀ j < n, u (j + 1) = imqEulerStep f (epsSeq j) h (t j) (u j))
    (hv : ∀ j < n, v (j + 1) = imqEulerStep f (epsSeq j) h (t j) (v j) + h * τ j)
    (hτ : ∀ j < n, |τ j| ≤ τMax) (hnT : (n : ℝ) * h ≤ T) :
    let Λ : ℝ := Lf + M * h + Lf * M * h ^ 2 / 2
    |v n - u n| ≤ Real.exp (Λ * T) * |v 0 - u 0| + Real.exp (Λ * T) * T * τMax := by
  intro Λ
  have hΛ : 0 ≤ Λ := by dsimp only [Λ]; positivity
  have hpos : ∀ j < n, 0 < 1 + epsSeq j * h ^ 2 :=
    fun j hj ↦ one_add_mul_sq_pos_of_bound (heps j hj) hMh
  exact discreteGronwall_le_exp (E := fun j ↦ |v j - u j|) hh hΛ (abs_nonneg _) hτMax
    (fun j hj ↦ imqAmpFactor_nonneg hh hLf (hpos j hj).le)
    (fun j hj ↦ imqAmpFactor_le_of_bound hLf hh (heps j hj) hMh)
    (fun j hj ↦ imq_error_step_le hh (hpos j hj) (hf j hj) (hu j hj) (hv j hj)) hτ hnT

/-- Exact-initial-value exponential global error bound for adaptive IMQ-RBF Euler under bounded
shape parameters $\lvert \varepsilon_j^2 \rvert \le M$ ($0 \le M$, $M h^2 \le 1/2$). -/
theorem imq_global_error_le_exp_of_bound {f : ℝ → ℝ → ℝ} {epsSeq t u v τ : ℕ → ℝ}
    {h Lf M T τMax : ℝ} {n : ℕ}
    (hh : 0 ≤ h) (hLf : 0 ≤ Lf) (hM : 0 ≤ M) (hτMax : 0 ≤ τMax) (hinit : v 0 = u 0)
    (heps : ∀ j < n, |epsSeq j| ≤ M) (hMh : M * h ^ 2 ≤ 1 / 2)
    (hf : ∀ j < n, |f (t j) (v j) - f (t j) (u j)| ≤ Lf * |v j - u j|)
    (hu : ∀ j < n, u (j + 1) = imqEulerStep f (epsSeq j) h (t j) (u j))
    (hv : ∀ j < n, v (j + 1) = imqEulerStep f (epsSeq j) h (t j) (v j) + h * τ j)
    (hτ : ∀ j < n, |τ j| ≤ τMax) (hnT : (n : ℝ) * h ≤ T) :
    let Λ : ℝ := Lf + M * h + Lf * M * h ^ 2 / 2
    |v n - u n| ≤ Real.exp (Λ * T) * T * τMax := by
  simpa [hinit] using
    imq_global_error_le_exp_of_bound_init hh hLf hM hτMax heps hMh hf hu hv hτ hnT

/-- Uniform-grid global error bound connecting `paramEulerSeq (imqEulerStep f)` and
`imqLocalTruncError` along `uniformGrid a b N` for $n \le N$ ($a < b$, $N \ne 0$). -/
theorem imq_paramEulerSeq_uniformGrid_global_error_le {f : ℝ → ℝ → ℝ} {vExact : ℝ → ℝ}
    {epsSeq : ℕ → ℝ} {a b u₀ Lf M τMax : ℝ} {N n : ℕ}
    (hab : a < b) (hN : N ≠ 0) (hn : n ≤ N) (hLf : 0 ≤ Lf) (hM : 0 ≤ M) (hτMax : 0 ≤ τMax)
    (hinit : vExact a = u₀) (heps : ∀ j < n, |epsSeq j| ≤ M)
    (hMh : M * ((b - a) / (N : ℝ)) ^ 2 ≤ 1 / 2)
    (hf : ∀ t x y, |f t x - f t y| ≤ Lf * |x - y|)
    (hτ : ∀ j < n,
      |imqLocalTruncError vExact f (epsSeq j) ((b - a) / (N : ℝ)) (uniformGrid a b N j)| ≤
        τMax) :
    let h : ℝ := (b - a) / (N : ℝ)
    let Λ : ℝ := Lf + M * h + Lf * M * h ^ 2 / 2
    |vExact (uniformGrid a b N n) - paramEulerSeq (imqEulerStep f) epsSeq a h u₀ n| ≤
      Real.exp (Λ * (b - a)) * (b - a) * τMax :=
  uniformGrid_global_error_le_of_step hab hN hn hinit
    (fun epsSq _ t hh ↦ eq_add_mul_imqLocalTruncError vExact f epsSq hh t) hτ
    (fun _ _ _ _ hh0 h0 hnT hu hv hτ' ↦
      imq_global_error_le_exp_of_bound hh0 hLf hM hτMax h0 heps hMh
        (fun _ _ ↦ hf _ _ _) hu hv hτ' hnT)

/-- Convergence as $h \to 0^+$ for the adaptive IMQ-RBF Euler method under bounded shape
parameters $\lvert \varepsilon_{h,j}^2 \rvert \le M$ and vanishing local truncation and initial
errors. -/
theorem tendsto_imq_global_error_zero {f : ℝ → ℝ → ℝ}
    {epsSeq u v τ : ℝ → ℕ → ℝ} {t : ℝ → ℕ → ℝ} {n : ℝ → ℕ} {τMax : ℝ → ℝ}
    {Lf M T : ℝ} (hLf : 0 ≤ Lf) (hM : 0 ≤ M)
    (heps : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ j < n h, |epsSeq h j| ≤ M)
    (hτMax_nn : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ τMax h)
    (hf : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∀ j < n h, |f (t h j) (v h j) - f (t h j) (u h j)| ≤ Lf * |v h j - u h j|)
    (hu : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∀ j < n h, u h (j + 1) = imqEulerStep f (epsSeq h j) h (t h j) (u h j))
    (hv : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∀ j < n h, v h (j + 1) = imqEulerStep f (epsSeq h j) h (t h j) (v h j) + h * τ h j)
    (hτ : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ j < n h, |τ h j| ≤ τMax h)
    (hnT : ∀ᶠ h in 𝓝[>] (0 : ℝ), (n h : ℝ) * h ≤ T)
    (hinit : Tendsto (fun h ↦ |v h 0 - u h 0|) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hτ_tendsto : Tendsto τMax (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun h ↦ |v h (n h) - u h (n h)|) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_global_error_zero_of_step (c := 1) heps hτMax_nn hf hu hv hτ hnT
    (fun _ hh h1 h2 h3 h4 h5 h6 h7 h8 ↦ by
      simpa [one_mul] using
        imq_global_error_le_exp_of_bound_init hh hLf hM h3 h1 h2 h4 h5 h6 h7 h8)
    hinit hτ_tendsto

/-! ### 2. Convergence of Adaptive IQ-RBF Euler (``) -/

/-- One-step amplification factor
$A_{\mathrm{IQ}}(\varepsilon^2, h, L_f) =
\frac{2 + h (2 + \varepsilon^2 h^2)(1 + \varepsilon^2 h^2) L_f}{2 (1 + \varepsilon^2 h^2)}$
for the adaptive IQ-RBF Euler method (Section 4.2). -/
noncomputable def iqAmpFactor (epsSq h Lf : ℝ) : ℝ :=
  (2 + h * (2 + epsSq * h ^ 2) * (1 + epsSq * h ^ 2) * Lf) / (2 * (1 + epsSq * h ^ 2))

/-- Definitional unfolding of `iqAmpFactor`. -/
theorem iqAmpFactor_def :
    iqAmpFactor = fun epsSq h Lf ↦
      (2 + h * (2 + epsSq * h ^ 2) * (1 + epsSq * h ^ 2) * Lf) /
        (2 * (1 + epsSq * h ^ 2)) := by rfl

/-- Evaluation formula for `iqAmpFactor`. -/
@[simp, grind =]
theorem iqAmpFactor_apply (epsSq h Lf : ℝ) :
    iqAmpFactor epsSq h Lf =
      (2 + h * (2 + epsSq * h ^ 2) * (1 + epsSq * h ^ 2) * Lf) /
        (2 * (1 + epsSq * h ^ 2)) := by rfl

/-- `iqAmpFactor` is nonnegative whenever `0 ≤ h`, `0 ≤ Lf`, and `0 ≤ 1 + epsSq * h ^ 2`. -/
theorem iqAmpFactor_nonneg {epsSq h Lf : ℝ} (hh : 0 ≤ h) (hLf : 0 ≤ Lf)
    (hnonneg : 0 ≤ 1 + epsSq * h ^ 2) : 0 ≤ iqAmpFactor epsSq h Lf := by
  rw [iqAmpFactor_apply]
  have h2 : 0 ≤ 2 + epsSq * h ^ 2 := by linarith
  exact div_nonneg (by positivity) (by positivity)

/-- When $0 \le \varepsilon^2$ and $h L_f (1 + \varepsilon^2 h^2) \le 2$,
the IQ amplification factor satisfies $A_{\mathrm{IQ}}(\varepsilon^2, h, L_f) \le 1 + h L_f$. -/
theorem iqAmpFactor_le_of_nonneg {epsSq h Lf : ℝ} (heps : 0 ≤ epsSq)
    (hle : h * Lf * (1 + epsSq * h ^ 2) ≤ 2) : iqAmpFactor epsSq h Lf ≤ 1 + h * Lf := by
  have hy_pos : 0 < 1 + epsSq * h ^ 2 := by nlinarith [sq_nonneg h]
  rw [iqAmpFactor_apply, div_le_iff₀ (by positivity)]
  have hx_nn : 0 ≤ epsSq * h ^ 2 := mul_nonneg heps (sq_nonneg h)
  have hdiff : (1 + h * Lf) * (2 * (1 + epsSq * h ^ 2)) -
        (2 + h * (2 + epsSq * h ^ 2) * (1 + epsSq * h ^ 2) * Lf) =
      (epsSq * h ^ 2) * (2 - h * Lf * (1 + epsSq * h ^ 2)) := by ring
  linarith [mul_nonneg hx_nn (sub_nonneg.mpr hle)]

/-- When $0 \le L_f$, $0 \le h$, $\lvert \varepsilon^2 \rvert \le M$, and $M h^2 \le 1/2$,
the IQ amplification factor satisfies
$A_{\mathrm{IQ}}(\varepsilon^2, h, L_f) \le 1 + h (L_f + 2 M h + L_f M h^2 / 2)$. -/
theorem iqAmpFactor_le_of_bound {epsSq h Lf M : ℝ} (hLf : 0 ≤ Lf) (hh : 0 ≤ h)
    (hM : |epsSq| ≤ M) (hMh : M * h ^ 2 ≤ 1 / 2) :
    iqAmpFactor epsSq h Lf ≤ 1 + h * (Lf + 2 * M * h + Lf * M * h ^ 2 / 2) := by
  have hy_pos : 0 < 1 + epsSq * h ^ 2 := one_add_mul_sq_pos_of_bound hM hMh
  set m : ℝ := M * h ^ 2
  have hm_nn : 0 ≤ m := mul_nonneg (le_trans (abs_nonneg epsSq) hM) (sq_nonneg h)
  obtain ⟨hx_lo, hx_hi⟩ := abs_mul_sq_bound (h := h) hM
  have hinv_le : 1 / (1 + epsSq * h ^ 2) ≤ 1 + 2 * m :=
    inv_one_add_le_of_bound hm_nn hx_lo hMh
  have hsplit : iqAmpFactor epsSq h Lf =
      1 / (1 + epsSq * h ^ 2) + (2 + epsSq * h ^ 2) * h * Lf / 2 := by
    rw [iqAmpFactor_apply]
    have hy_ne : 1 + epsSq * h ^ 2 ≠ 0 := hy_pos.ne'
    calc
      (2 + h * (2 + epsSq * h ^ 2) * (1 + epsSq * h ^ 2) * Lf) / (2 * (1 + epsSq * h ^ 2))
          = 2 / (2 * (1 + epsSq * h ^ 2)) +
              (h * (2 + epsSq * h ^ 2) * (1 + epsSq * h ^ 2) * Lf) /
                (2 * (1 + epsSq * h ^ 2)) :=
            add_div _ _ _
      _ = 1 / (1 + epsSq * h ^ 2) + (2 + epsSq * h ^ 2) * h * Lf / 2 := by
            field_simp [hy_ne]
  rw [hsplit]
  have hlin_le : (2 + epsSq * h ^ 2) * h * Lf / 2 ≤ (2 + m) * h * Lf / 2 := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : 2 + epsSq * h ^ 2 ≤ 2 + m)
      (mul_nonneg hh hLf)]
  calc
    1 / (1 + epsSq * h ^ 2) + (2 + epsSq * h ^ 2) * h * Lf / 2
        ≤ (1 + 2 * m) + (2 + m) * h * Lf / 2 := add_le_add hinv_le hlin_le
    _ = 1 + h * (Lf + 2 * M * h + Lf * M * h ^ 2 / 2) := by dsimp only [m]; ring

/-- One-step error recursion for `iqEulerStep`: under $0 \le h$, $0 < 1 + \varepsilon^2 h^2$,
$\lvert f(t, v_0) - f(t, u_0) \rvert \le L_f \lvert v_0 - u_0 \rvert$,
$u_1 = \mathrm{iqEulerStep}\ f\ \varepsilon^2\ h\ t\ u_0$, and
$v_1 = \mathrm{iqEulerStep}\ f\ \varepsilon^2\ h\ t\ v_0 + h \tau$, we have
$\lvert v_1 - u_1 \rvert \le A_{\mathrm{IQ}}(\varepsilon^2, h, L_f) \lvert v_0 - u_0 \rvert +
h \lvert \tau \rvert$. -/
theorem iq_error_step_le {f : ℝ → ℝ → ℝ} {epsSq h t Lf u₀ u₁ v₀ v₁ τ : ℝ}
    (hh : 0 ≤ h) (hpos : 0 < 1 + epsSq * h ^ 2)
    (hf : |f t v₀ - f t u₀| ≤ Lf * |v₀ - u₀|)
    (hu : u₁ = iqEulerStep f epsSq h t u₀) (hv : v₁ = iqEulerStep f epsSq h t v₀ + h * τ) :
    |v₁ - u₁| ≤ iqAmpFactor epsSq h Lf * |v₀ - u₀| + h * |τ| := by
  have hc_nn : 0 ≤ (2 + epsSq * h ^ 2) * h / 2 := by
    have h2pos : 0 < 2 + epsSq * h ^ 2 := by linarith
    positivity
  rw [hv, hu, iqEulerStep_eq_add f hpos.ne' t v₀, iqEulerStep_eq_add f hpos.ne' t u₀]
  rw [show ((2 + epsSq * h ^ 2) * h * f t v₀ / 2 + v₀ / (1 + epsSq * h ^ 2) + h * τ) -
        ((2 + epsSq * h ^ 2) * h * f t u₀ / 2 + u₀ / (1 + epsSq * h ^ 2)) =
      (v₀ - u₀) / (1 + epsSq * h ^ 2) +
        (2 + epsSq * h ^ 2) * h / 2 * (f t v₀ - f t u₀) + h * τ by ring]
  have htri :
      |(v₀ - u₀) / (1 + epsSq * h ^ 2) +
          (2 + epsSq * h ^ 2) * h / 2 * (f t v₀ - f t u₀) + h * τ| ≤
        |v₀ - u₀| / (1 + epsSq * h ^ 2) +
          (2 + epsSq * h ^ 2) * h / 2 * |f t v₀ - f t u₀| + h * |τ| := by
    have h1 := (abs_add_le ((v₀ - u₀) / (1 + epsSq * h ^ 2) +
        (2 + epsSq * h ^ 2) * h / 2 * (f t v₀ - f t u₀)) (h * τ)).trans
      (add_le_add (abs_add_le ((v₀ - u₀) / (1 + epsSq * h ^ 2))
        ((2 + epsSq * h ^ 2) * h / 2 * (f t v₀ - f t u₀))) le_rfl)
    rwa [abs_div, abs_of_pos hpos, abs_mul, abs_of_nonneg hc_nn, abs_mul,
      abs_of_nonneg hh] at h1
  have hlip := mul_le_mul_of_nonneg_left hf hc_nn
  have hcoeff :
      |v₀ - u₀| / (1 + epsSq * h ^ 2) + (2 + epsSq * h ^ 2) * h / 2 * (Lf * |v₀ - u₀|) =
        iqAmpFactor epsSq h Lf * |v₀ - u₀| := by
    rw [iqAmpFactor_apply]
    field_simp [hpos.ne']
  linarith

/-- Inductive global error bound for the adaptive IQ-RBF Euler method (repaired form of
Section 4.2 restoring the `\epsilon_j^2` index in the first product and omitting the extraneous
`^{n-j}` exponent in the truncation-error sum). -/
theorem iq_global_error_prod_le {f : ℝ → ℝ → ℝ} {epsSeq t u v τ : ℕ → ℝ} {h Lf : ℝ} {n : ℕ}
    (hh : 0 ≤ h) (hLf : 0 ≤ Lf) (hpos : ∀ j < n, 0 < 1 + epsSeq j * h ^ 2)
    (hf : ∀ j < n, |f (t j) (v j) - f (t j) (u j)| ≤ Lf * |v j - u j|)
    (hu : ∀ j < n, u (j + 1) = iqEulerStep f (epsSeq j) h (t j) (u j))
    (hv : ∀ j < n, v (j + 1) = iqEulerStep f (epsSeq j) h (t j) (v j) + h * τ j) :
    |v n - u n| ≤
      (∏ j ∈ Finset.range n, iqAmpFactor (epsSeq j) h Lf) * |v 0 - u 0| +
        h * ∑ j ∈ Finset.range n,
          (∏ m ∈ Finset.Ico (j + 1) n, iqAmpFactor (epsSeq m) h Lf) * |τ j| :=
  discreteGronwall_prod_le (E := fun j ↦ |v j - u j|)
    (fun j hj ↦ iqAmpFactor_nonneg hh hLf (hpos j hj).le)
    (fun j hj ↦ iq_error_step_le hh (hpos j hj) (hf j hj) (hu j hj) (hv j hj))

/-- Exponential global error bound for adaptive IQ-RBF Euler with general initial error when
$0 \le \varepsilon_j^2$ and $h L_f (1 + \varepsilon_j^2 h^2) \le 2$ for all $j < n$. -/
theorem iq_global_error_le_exp_of_nonneg_init {f : ℝ → ℝ → ℝ} {epsSeq t u v τ : ℕ → ℝ}
    {h Lf T τMax : ℝ} {n : ℕ} (hh : 0 ≤ h) (hLf : 0 ≤ Lf) (hτMax : 0 ≤ τMax)
    (heps : ∀ j < n, 0 ≤ epsSeq j) (hstep_le : ∀ j < n, h * Lf * (1 + epsSeq j * h ^ 2) ≤ 2)
    (hf : ∀ j < n, |f (t j) (v j) - f (t j) (u j)| ≤ Lf * |v j - u j|)
    (hu : ∀ j < n, u (j + 1) = iqEulerStep f (epsSeq j) h (t j) (u j))
    (hv : ∀ j < n, v (j + 1) = iqEulerStep f (epsSeq j) h (t j) (v j) + h * τ j)
    (hτ : ∀ j < n, |τ j| ≤ τMax) (hnT : (n : ℝ) * h ≤ T) :
    |v n - u n| ≤ Real.exp (Lf * T) * |v 0 - u 0| + Real.exp (Lf * T) * T * τMax := by
  have hpos : ∀ j < n, 0 < 1 + epsSeq j * h ^ 2 :=
    fun j hj ↦ by nlinarith [heps j hj, sq_nonneg h]
  exact discreteGronwall_le_exp (E := fun j ↦ |v j - u j|) hh hLf (abs_nonneg _) hτMax
    (fun j hj ↦ iqAmpFactor_nonneg hh hLf (hpos j hj).le)
    (fun j hj ↦ iqAmpFactor_le_of_nonneg (heps j hj) (hstep_le j hj))
    (fun j hj ↦ iq_error_step_le hh (hpos j hj) (hf j hj) (hu j hj) (hv j hj)) hτ hnT

/-- Exact-initial-value exponential global error bound $E_n \le e^{L_f T} T \tau_{\max}$ for
adaptive IQ-RBF Euler when $0 \le \varepsilon_j^2$ and $h L_f (1 + \varepsilon_j^2 h^2) \le 2$
for all $j < n$ (Section 4.2). -/
theorem iq_global_error_le_exp_of_nonneg {f : ℝ → ℝ → ℝ} {epsSeq t u v τ : ℕ → ℝ}
    {h Lf T τMax : ℝ} {n : ℕ} (hh : 0 ≤ h) (hLf : 0 ≤ Lf) (hτMax : 0 ≤ τMax) (hinit : v 0 = u 0)
    (heps : ∀ j < n, 0 ≤ epsSeq j) (hstep_le : ∀ j < n, h * Lf * (1 + epsSeq j * h ^ 2) ≤ 2)
    (hf : ∀ j < n, |f (t j) (v j) - f (t j) (u j)| ≤ Lf * |v j - u j|)
    (hu : ∀ j < n, u (j + 1) = iqEulerStep f (epsSeq j) h (t j) (u j))
    (hv : ∀ j < n, v (j + 1) = iqEulerStep f (epsSeq j) h (t j) (v j) + h * τ j)
    (hτ : ∀ j < n, |τ j| ≤ τMax) (hnT : (n : ℝ) * h ≤ T) :
    |v n - u n| ≤ Real.exp (Lf * T) * T * τMax := by
  simpa [hinit] using
    iq_global_error_le_exp_of_nonneg_init hh hLf hτMax heps hstep_le hf hu hv hτ hnT

/-- Exponential global error bound for adaptive IQ-RBF Euler with general initial error and
bounded shape parameters $\lvert \varepsilon_j^2 \rvert \le M$ ($0 \le M$, $M h^2 \le 1/2$). -/
theorem iq_global_error_le_exp_of_bound_init {f : ℝ → ℝ → ℝ} {epsSeq t u v τ : ℕ → ℝ}
    {h Lf M T τMax : ℝ} {n : ℕ} (hh : 0 ≤ h) (hLf : 0 ≤ Lf) (hM : 0 ≤ M) (hτMax : 0 ≤ τMax)
    (heps : ∀ j < n, |epsSeq j| ≤ M) (hMh : M * h ^ 2 ≤ 1 / 2)
    (hf : ∀ j < n, |f (t j) (v j) - f (t j) (u j)| ≤ Lf * |v j - u j|)
    (hu : ∀ j < n, u (j + 1) = iqEulerStep f (epsSeq j) h (t j) (u j))
    (hv : ∀ j < n, v (j + 1) = iqEulerStep f (epsSeq j) h (t j) (v j) + h * τ j)
    (hτ : ∀ j < n, |τ j| ≤ τMax) (hnT : (n : ℝ) * h ≤ T) :
    let Λ : ℝ := Lf + 2 * M * h + Lf * M * h ^ 2 / 2
    |v n - u n| ≤ Real.exp (Λ * T) * |v 0 - u 0| + Real.exp (Λ * T) * T * τMax := by
  intro Λ
  have hΛ : 0 ≤ Λ := by dsimp only [Λ]; positivity
  have hpos : ∀ j < n, 0 < 1 + epsSeq j * h ^ 2 :=
    fun j hj ↦ one_add_mul_sq_pos_of_bound (heps j hj) hMh
  exact discreteGronwall_le_exp (E := fun j ↦ |v j - u j|) hh hΛ (abs_nonneg _) hτMax
    (fun j hj ↦ iqAmpFactor_nonneg hh hLf (hpos j hj).le)
    (fun j hj ↦ iqAmpFactor_le_of_bound hLf hh (heps j hj) hMh)
    (fun j hj ↦ iq_error_step_le hh (hpos j hj) (hf j hj) (hu j hj) (hv j hj)) hτ hnT

/-- Exact-initial-value exponential global error bound for adaptive IQ-RBF Euler under bounded
shape parameters $\lvert \varepsilon_j^2 \rvert \le M$ ($0 \le M$, $M h^2 \le 1/2$). -/
theorem iq_global_error_le_exp_of_bound {f : ℝ → ℝ → ℝ} {epsSeq t u v τ : ℕ → ℝ}
    {h Lf M T τMax : ℝ} {n : ℕ}
    (hh : 0 ≤ h) (hLf : 0 ≤ Lf) (hM : 0 ≤ M) (hτMax : 0 ≤ τMax) (hinit : v 0 = u 0)
    (heps : ∀ j < n, |epsSeq j| ≤ M) (hMh : M * h ^ 2 ≤ 1 / 2)
    (hf : ∀ j < n, |f (t j) (v j) - f (t j) (u j)| ≤ Lf * |v j - u j|)
    (hu : ∀ j < n, u (j + 1) = iqEulerStep f (epsSeq j) h (t j) (u j))
    (hv : ∀ j < n, v (j + 1) = iqEulerStep f (epsSeq j) h (t j) (v j) + h * τ j)
    (hτ : ∀ j < n, |τ j| ≤ τMax) (hnT : (n : ℝ) * h ≤ T) :
    let Λ : ℝ := Lf + 2 * M * h + Lf * M * h ^ 2 / 2
    |v n - u n| ≤ Real.exp (Λ * T) * T * τMax := by
  simpa [hinit] using
    iq_global_error_le_exp_of_bound_init hh hLf hM hτMax heps hMh hf hu hv hτ hnT

/-- Uniform-grid global error bound connecting `paramEulerSeq (iqEulerStep f)` and
`iqLocalTruncError` along `uniformGrid a b N` for $n \le N$ ($a < b$, $N \ne 0$). -/
theorem iq_paramEulerSeq_uniformGrid_global_error_le {f : ℝ → ℝ → ℝ} {vExact : ℝ → ℝ}
    {epsSeq : ℕ → ℝ} {a b u₀ Lf M τMax : ℝ} {N n : ℕ}
    (hab : a < b) (hN : N ≠ 0) (hn : n ≤ N) (hLf : 0 ≤ Lf) (hM : 0 ≤ M) (hτMax : 0 ≤ τMax)
    (hinit : vExact a = u₀) (heps : ∀ j < n, |epsSeq j| ≤ M)
    (hMh : M * ((b - a) / (N : ℝ)) ^ 2 ≤ 1 / 2)
    (hf : ∀ t x y, |f t x - f t y| ≤ Lf * |x - y|)
    (hτ : ∀ j < n,
      |iqLocalTruncError vExact f (epsSeq j) ((b - a) / (N : ℝ)) (uniformGrid a b N j)| ≤
        τMax) :
    let h : ℝ := (b - a) / (N : ℝ)
    let Λ : ℝ := Lf + 2 * M * h + Lf * M * h ^ 2 / 2
    |vExact (uniformGrid a b N n) - paramEulerSeq (iqEulerStep f) epsSeq a h u₀ n| ≤
      Real.exp (Λ * (b - a)) * (b - a) * τMax :=
  uniformGrid_global_error_le_of_step hab hN hn hinit
    (fun epsSq _ t hh ↦ eq_add_mul_iqLocalTruncError vExact f epsSq hh t) hτ
    (fun _ _ _ _ hh0 h0 hnT hu hv hτ' ↦
      iq_global_error_le_exp_of_bound hh0 hLf hM hτMax h0 heps hMh
        (fun _ _ ↦ hf _ _ _) hu hv hτ' hnT)

/-- Convergence as $h \to 0^+$ for the adaptive IQ-RBF Euler method under bounded shape
parameters $\lvert \varepsilon_{h,j}^2 \rvert \le M$ and vanishing local truncation and initial
errors. -/
theorem tendsto_iq_global_error_zero {f : ℝ → ℝ → ℝ}
    {epsSeq u v τ : ℝ → ℕ → ℝ} {t : ℝ → ℕ → ℝ} {n : ℝ → ℕ} {τMax : ℝ → ℝ}
    {Lf M T : ℝ} (hLf : 0 ≤ Lf) (hM : 0 ≤ M)
    (heps : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ j < n h, |epsSeq h j| ≤ M)
    (hτMax_nn : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ τMax h)
    (hf : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∀ j < n h, |f (t h j) (v h j) - f (t h j) (u h j)| ≤ Lf * |v h j - u h j|)
    (hu : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∀ j < n h, u h (j + 1) = iqEulerStep f (epsSeq h j) h (t h j) (u h j))
    (hv : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∀ j < n h, v h (j + 1) = iqEulerStep f (epsSeq h j) h (t h j) (v h j) + h * τ h j)
    (hτ : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ j < n h, |τ h j| ≤ τMax h)
    (hnT : ∀ᶠ h in 𝓝[>] (0 : ℝ), (n h : ℝ) * h ≤ T)
    (hinit : Tendsto (fun h ↦ |v h 0 - u h 0|) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hτ_tendsto : Tendsto τMax (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun h ↦ |v h (n h) - u h (n h)|) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_global_error_zero_of_step (c := 2) heps hτMax_nn hf hu hv hτ hnT
    (fun _ hh h1 h2 h3 h4 h5 h6 h7 h8 ↦
      iq_global_error_le_exp_of_bound_init hh hLf hM h3 h1 h2 h4 h5 h6 h7 h8)
    hinit hτ_tendsto

/-! ### 3. Non-Vacuity Sanity Check -/

/-- Non-vacuity witness showing the nonnegative and bounded-shape-parameter amplification
hypotheses hold for both `imqAmpFactor` and `iqAmpFactor` at $h = 1/4$ and $L_f = 1$. -/
theorem rbf_amp_convergence_sanity :
    imqAmpFactor 1 (1 / 4) 1 ≤ 1 + (1 / 4 : ℝ) * 1 ∧
      iqAmpFactor 1 (1 / 4) 1 ≤ 1 + (1 / 4 : ℝ) * 1 ∧
      imqAmpFactor (-1) (1 / 4) 1 ≤
        1 + (1 / 4 : ℝ) * (1 + 1 * (1 / 4) + 1 * 1 * (1 / 4) ^ 2 / 2) ∧
      iqAmpFactor (-1) (1 / 4) 1 ≤
        1 + (1 / 4 : ℝ) * (1 + 2 * 1 * (1 / 4) + 1 * 1 * (1 / 4) ^ 2 / 2) := by
  refine ⟨imqAmpFactor_le_of_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    iqAmpFactor_le_of_nonneg (by norm_num) (by norm_num), ?_, ?_⟩
  · exact imqAmpFactor_le_of_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact iqAmpFactor_le_of_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2105_05446
