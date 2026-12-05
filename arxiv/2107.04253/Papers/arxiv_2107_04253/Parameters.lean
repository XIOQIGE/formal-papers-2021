module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jurgen Aliaj, Michael Molloy, "Adaptable
   and conflict colouring multigraphs with no cycles of length three or four", arXiv:2107.04253
   (v1), https://arxiv.org/abs/2107.04253, DOI: https://doi.org/10.1002/jgt.22956. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Parameters, Recursive Sequences, and Degree Thresholds (`arXiv:2107.04253v1`)

Defines the quantitative parameters, guarded recursive sequences $(L_i, T_i)$ and linearized
comparison sequences $(L'_i, T'_i)$, real-analytic Taylor and convexity inequalities, and the
unified asymptotic degree threshold $\Delta_0(\varepsilon)$ for the wasteful colouring analysis of
Aliaj and Molloy (`arXiv:2107.04253v1`).

## Main declarations

- **Parameters & sequences**: `beta`, `constK`, `thresh`, `dBound`, `L₀`, `L₀_def`, `T₀`,
  `T₀_def`, `keepStep`, `LTSeq`, `LSeq`, `TSeq`, `keepSeq`, `LPrimeSeq`, `TPrimeSeq`.
- **Analytic & convexity helpers**: `dBound_le_rpow_half_sub_beta`,
  `exp_neg_le_one_sub_add_sq_div_two`, `one_sub_le_exp_neg`, `exp_constK_bound_eq`,
  `half_le_exp_constK_bound`, `key_exponent_gap`, `rpow_one_sub_sub_self_antitone`,
  `one_sub_rpow_one_sub_sub_ge`.
- **Unified threshold & step bounds**: `deltaThreshold`, `thresh_lt_L₀_and_T₀_of_deltaThreshold_lt`,
  `deltaThreshold_procedure_bounds`, `deltaThreshold_aux_bounds`, `keepStep_valid_of_thresh_le`,
  `keepStep_ge_exp_of_thresh_le`, `keepClaim_and_inv_bounds`, `keepClaim_forty_bound`.

## Source correspondence

- `arXiv:2107.04253v1`, ``, ``, ``: `beta`,
  `thresh`, `dBound`, `dBound_le_rpow_half_sub_beta`.
- `arXiv:2107.04253v1`, ``, ``,
  ``: `keepStep`, `keepSeq`, `exp_neg_le_one_sub_add_sq_div_two`,
  `one_sub_le_exp_neg`.
- `arXiv:2107.04253v1`, ``, ``, ``,
  ``: `L₀`, `T₀`, `LTSeq`, `LSeq`, `TSeq`, `LPrimeSeq`, `TPrimeSeq`.
- `arXiv:2107.04253v1`, ``, ``, ``: `constK`,
  `exp_constK_bound_eq`, `half_le_exp_constK_bound`, `key_exponent_gap`, `deltaThreshold`,
  `keepStep_ge_exp_of_thresh_le`, `keepClaim_and_inv_bounds`, `keepClaim_forty_bound`.

## Source notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2107_04253

/-! ### 1. Parameters and Guarded Recursive Sequences -/

/-- Exponent slack parameter $\beta(\varepsilon) = \frac{1}{2} - \frac{1}{2}\left(\frac{\varepsilon
+ 4}{\varepsilon + 5}\right)^2$. -/
@[expose] def beta (ε : ℝ) : ℝ := 1 / 2 - 1 / 2 * ((ε + 4) / (ε + 5)) ^ 2
theorem beta_def (ε : ℝ) : beta ε = 1 / 2 - 1 / 2 * ((ε + 4) / (ε + 5)) ^ 2 := rfl

/-- Positivity of `beta ε` for `0 < ε`. -/
theorem beta_pos {ε : ℝ} (hε : 0 < ε) : 0 < beta ε := by
  rw [beta_def]; have := (div_lt_one (by linarith : 0 < ε + 5)).2 (by linarith : ε + 4 < ε + 5)
  have := div_pos (by linarith : 0 < ε + 4) (by linarith : 0 < ε + 5); nlinarith

/-- Upper bound `beta ε < 1 / 2` for `0 < ε`. -/
theorem beta_lt_half {ε : ℝ} (hε : 0 < ε) : beta ε < 1 / 2 := by
  rw [beta_def]
  linarith [sq_pos_of_pos (div_pos (by linarith : 0 < ε + 4) (by linarith : 0 < ε + 5))]

/-- Activation scaling constant $K(\varepsilon)$. -/
@[expose] def constK (ε : ℝ) : ℝ := ((Real.sqrt 2 + ε / 2) ^ 2 /
  (1 + ε * Real.exp (-ε) / 20)) * Real.log (1 + ε * Real.exp (-ε) / 10)
theorem constK_def (ε : ℝ) : constK ε = ((Real.sqrt 2 + ε / 2) ^ 2 /
    (1 + ε * Real.exp (-ε) / 20)) * Real.log (1 + ε * Real.exp (-ε) / 10) := rfl

/-- Positivity of `constK ε` for `0 < ε`. -/
theorem constK_pos {ε : ℝ} (hε : 0 < ε) : 0 < constK ε := by
  rw [constK_def]; have : 0 < ε * Real.exp (-ε) := mul_pos hε (Real.exp_pos _)
  have : 0 < Real.log (1 + ε * Real.exp (-ε) / 10) := Real.log_pos (by linarith); positivity

/-- List-size lower threshold $\Delta^{\frac{1}{2}\varepsilon^2 / (\varepsilon + 4)^2}$. -/
@[expose] def thresh (ε : ℝ) (Δ : ℕ) : ℝ := (Δ : ℝ) ^ ((1 / 2 : ℝ) * ε ^ 2 / (ε + 4) ^ 2)
theorem thresh_def (ε : ℝ) (Δ : ℕ) :
    thresh ε Δ = (Δ : ℝ) ^ ((1 / 2 : ℝ) * ε ^ 2 / (ε + 4) ^ 2) := rfl

/-- Positivity of `thresh ε Δ` for `2 ≤ Δ`. -/
theorem thresh_pos (ε : ℝ) {Δ : ℕ} (hΔ : 2 ≤ Δ) : 0 < thresh ε Δ := by
  rw [thresh_def]; exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < Δ)) _

/-- Strict lower bound `1 < thresh ε Δ` for `0 < ε` and `2 ≤ Δ`. -/
theorem one_lt_thresh {ε : ℝ} (hε : 0 < ε) {Δ : ℕ} (hΔ : 2 ≤ Δ) : 1 < thresh ε Δ := by
  rw [thresh_def]; exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < Δ)) (by positivity)

/-- Conflict-degree upper bound $\Delta^{\frac{1}{4}\varepsilon^2 / (\varepsilon + 5)^2}$. -/
@[expose] def dBound (ε : ℝ) (Δ : ℕ) : ℝ := (Δ : ℝ) ^ ((1 / 4 : ℝ) * ε ^ 2 / (ε + 5) ^ 2)
theorem dBound_def (ε : ℝ) (Δ : ℕ) :
    dBound ε Δ = (Δ : ℝ) ^ ((1 / 4 : ℝ) * ε ^ 2 / (ε + 5) ^ 2) := rfl

/-- Nonnegativity of `dBound ε Δ`. -/
theorem dBound_nonneg (ε : ℝ) (Δ : ℕ) : 0 ≤ dBound ε Δ := by
  rw [dBound_def]; exact Real.rpow_nonneg (Nat.cast_nonneg Δ) _

/-- Whenever `0 < ε`, `2 ≤ Δ`, and `thresh ε Δ ≤ x`, `dBound ε Δ ≤ x ^ (1 / 2 - beta ε)`. -/
theorem dBound_le_rpow_half_sub_beta {ε : ℝ} (hε : 0 < ε) {Δ : ℕ} (hΔ : 2 ≤ Δ)
    {x : ℝ} (hx : thresh ε Δ ≤ x) : dBound ε Δ ≤ x ^ (1 / 2 - beta ε) := by
  have hexp : (1 / 4 : ℝ) * ε ^ 2 / (ε + 5) ^ 2 =
      ((1 / 2 : ℝ) * ε ^ 2 / (ε + 4) ^ 2) * (1 / 2 - beta ε) := by
    rw [beta_def]; have : ε + 4 ≠ 0 := by linarith
    have : ε + 5 ≠ 0 := by linarith
    field_simp; ring
  rw [dBound_def, hexp, Real.rpow_mul (Nat.cast_nonneg Δ), ← thresh_def]
  exact Real.rpow_le_rpow (thresh_pos ε hΔ).le hx (by linarith [beta_lt_half hε])

/-- Initial list-size threshold $L_0 = (\sqrt{2} + \varepsilon / 2)\sqrt{\Delta / \ln \Delta}$. -/
@[expose] def L₀ (ε : ℝ) (Δ : ℕ) : ℝ :=
  (Real.sqrt 2 + ε / 2) * Real.sqrt ((Δ : ℝ) / Real.log (Δ : ℝ))
theorem L₀_def (ε : ℝ) (Δ : ℕ) :
    L₀ ε Δ = (Real.sqrt 2 + ε / 2) * Real.sqrt ((Δ : ℝ) / Real.log (Δ : ℝ)) := rfl

/-- Initial conflict-sum threshold
$T_0 = \frac{1}{\sqrt{2} + \varepsilon / 2}\sqrt{\Delta \ln \Delta}$. -/
@[expose] def T₀ (ε : ℝ) (Δ : ℕ) : ℝ :=
  (1 / (Real.sqrt 2 + ε / 2)) * Real.sqrt ((Δ : ℝ) * Real.log (Δ : ℝ))
theorem T₀_def (ε : ℝ) (Δ : ℕ) :
    T₀ ε Δ = (1 / (Real.sqrt 2 + ε / 2)) * Real.sqrt ((Δ : ℝ) * Real.log (Δ : ℝ)) := rfl

private lemma log_nat_pos {Δ : ℕ} (hΔ : 2 ≤ Δ) : 0 < Real.log (Δ : ℝ) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < Δ))

/-- Positivity of `L₀ ε Δ` for `0 < ε` and `2 ≤ Δ`. -/
theorem L₀_pos {ε : ℝ} (hε : 0 < ε) {Δ : ℕ} (hΔ : 2 ≤ Δ) : 0 < L₀ ε Δ := by
  have : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have := log_nat_pos hΔ; rw [L₀_def]; positivity

/-- Positivity of `T₀ ε Δ` for `0 < ε` and `2 ≤ Δ`. -/
theorem T₀_pos {ε : ℝ} (hε : 0 < ε) {Δ : ℕ} (hΔ : 2 ≤ Δ) : 0 < T₀ ε Δ := by
  have : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have := log_nat_pos hΔ; rw [T₀_def]; positivity

/-- Product identity `L₀ ε Δ * T₀ ε Δ = Δ` for `0 < ε` and `2 ≤ Δ`. -/
theorem L₀_mul_T₀ {ε : ℝ} (hε : 0 < ε) {Δ : ℕ} (hΔ : 2 ≤ Δ) : L₀ ε Δ * T₀ ε Δ = (Δ : ℝ) := by
  have hs : Real.sqrt 2 + ε / 2 ≠ 0 := by positivity
  have hlog := log_nat_pos hΔ
  rw [L₀_def, T₀_def, mul_mul_mul_comm, mul_one_div_cancel hs, one_mul, ← Real.sqrt_mul (div_nonneg
    (Nat.cast_nonneg Δ) hlog.le), show ((Δ : ℝ) / Real.log (Δ : ℝ)) *
      ((Δ : ℝ) * Real.log (Δ : ℝ)) = (Δ : ℝ) ^ 2 by field_simp [hlog.ne'],
    Real.sqrt_sq (Nat.cast_nonneg Δ)]

/-- Initial ratio identity `T₀ ε Δ / L₀ ε Δ = log Δ / (√2 + ε / 2) ^ 2` for `0 < ε` and `2 ≤ Δ`. -/
theorem T₀_div_L₀ {ε : ℝ} (hε : 0 < ε) {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    T₀ ε Δ / L₀ ε Δ = Real.log (Δ : ℝ) / (Real.sqrt 2 + ε / 2) ^ 2 := by
  have hs : Real.sqrt 2 + ε / 2 ≠ 0 := by positivity
  have hΔp : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hlog := log_nat_pos hΔ; rw [T₀_def, L₀_def, Real.sqrt_mul hΔp.le, Real.sqrt_div hΔp.le]
  have : Real.sqrt (Δ : ℝ) ≠ 0 := (Real.sqrt_pos.2 hΔp).ne'
  have : Real.sqrt (Real.log (Δ : ℝ)) ≠ 0 := (Real.sqrt_pos.2 hlog).ne'
  field_simp; rw [Real.sq_sqrt hlog.le]

/-- Strict upper bound `T₀ ε Δ / L₀ ε Δ < log Δ` for `0 < ε` and `2 ≤ Δ`. -/
theorem T₀_div_L₀_lt_log {ε : ℝ} (hε : 0 < ε) {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    T₀ ε Δ / L₀ ε Δ < Real.log (Δ : ℝ) := by
  rw [T₀_div_L₀ hε hΔ]; have h1 : 1 < Real.sqrt 2 := (Real.lt_sqrt (by positivity)).2 (by norm_num)
  exact (div_lt_iff₀ (by positivity)).2 (lt_mul_of_one_lt_right (log_nat_pos hΔ) (by nlinarith))

/-- Guarded one-step keep-probability function $\mathrm{Keep}(L, T)$. -/
@[expose] def keepStep (ε : ℝ) (Δ : ℕ) (L T : ℝ) : ℝ :=
  (max 0 (1 - constK ε * (1 + ε * Real.exp (-ε) / 30) / (L * Real.log (Δ : ℝ)))) ^ T
theorem keepStep_def (ε : ℝ) (Δ : ℕ) (L T : ℝ) : keepStep ε Δ L T =
    (max 0 (1 - constK ε * (1 + ε * Real.exp (-ε) / 30) / (L * Real.log (Δ : ℝ)))) ^ T := rfl

/-- Nonnegativity of `keepStep ε Δ L T`. -/
theorem keepStep_nonneg (ε : ℝ) (Δ : ℕ) (L T : ℝ) : 0 ≤ keepStep ε Δ L T := by
  rw [keepStep_def]; exact Real.rpow_nonneg (le_max_left _ _) _

/-- Agreement of `keepStep` with the unguarded formula when the base is nonnegative. -/
theorem keepStep_eq_of_nonneg (ε : ℝ) (Δ : ℕ) {L T : ℝ}
    (h : 0 ≤ 1 - constK ε * (1 + ε * Real.exp (-ε) / 30) / (L * Real.log (Δ : ℝ))) :
    keepStep ε Δ L T = (1 - constK ε * (1 + ε * Real.exp (-ε) / 30) /
      (L * Real.log (Δ : ℝ))) ^ T := by rw [keepStep_def, max_eq_right h]

/-- Guarded joint recursion generating $(L_i, T_i)$. -/
@[expose] def LTSeq (ε : ℝ) (Δ : ℕ) : ℕ → ℝ × ℝ
  | 0 => (L₀ ε Δ, T₀ ε Δ)
  | i + 1 => let (L, T) := LTSeq ε Δ i; let k := keepStep ε Δ L T
    (L * k - (max 0 L) ^ (1 - beta ε / 2),
      T * (1 - constK ε / Real.log (Δ : ℝ) * k) * k + (max 0 T) ^ (1 - beta ε / 2))

/-- Guarded list-size lower bound sequence $L_i$. -/
@[expose] def LSeq (ε : ℝ) (Δ : ℕ) (i : ℕ) : ℝ := (LTSeq ε Δ i).1

/-- Guarded conflict-degree upper bound sequence $T_i$. -/
@[expose] def TSeq (ε : ℝ) (Δ : ℕ) (i : ℕ) : ℝ := (LTSeq ε Δ i).2

/-- Guarded iteration keep-probability sequence $\mathrm{Keep}_i$. -/
@[expose] def keepSeq (ε : ℝ) (Δ : ℕ) (i : ℕ) : ℝ := keepStep ε Δ (LSeq ε Δ i) (TSeq ε Δ i)

/-- Linearized comparison list-size sequence $L'_i$. -/
@[expose] def LPrimeSeq (ε : ℝ) (Δ : ℕ) : ℕ → ℝ
  | 0 => L₀ ε Δ | i + 1 => LPrimeSeq ε Δ i * keepSeq ε Δ i

/-- Linearized comparison conflict-degree sequence $T'_i$. -/
@[expose] def TPrimeSeq (ε : ℝ) (Δ : ℕ) : ℕ → ℝ
  | 0 => T₀ ε Δ | i + 1 => TPrimeSeq ε Δ i * (1 - constK ε / Real.log (Δ : ℝ) * keepSeq ε Δ i) *
      keepSeq ε Δ i

theorem LSeq_def (ε : ℝ) (Δ : ℕ) (i : ℕ) : LSeq ε Δ i = (LTSeq ε Δ i).1 := rfl
theorem TSeq_def (ε : ℝ) (Δ : ℕ) (i : ℕ) : TSeq ε Δ i = (LTSeq ε Δ i).2 := rfl
theorem keepSeq_def (ε : ℝ) (Δ : ℕ) (i : ℕ) :
    keepSeq ε Δ i = keepStep ε Δ (LSeq ε Δ i) (TSeq ε Δ i) := rfl
@[simp, grind =] theorem LSeq_zero (ε : ℝ) (Δ : ℕ) : LSeq ε Δ 0 = L₀ ε Δ := rfl
@[simp, grind =] theorem TSeq_zero (ε : ℝ) (Δ : ℕ) : TSeq ε Δ 0 = T₀ ε Δ := rfl
/-- Guarded successor step equation for `LSeq ε Δ (i + 1)`. -/
theorem LSeq_succ_eq (ε : ℝ) (Δ i : ℕ) : LSeq ε Δ (i + 1) =
    LSeq ε Δ i * keepSeq ε Δ i - (max 0 (LSeq ε Δ i)) ^ (1 - beta ε / 2) := rfl

/-- Guarded successor step equation for `TSeq ε Δ (i + 1)`. -/
theorem TSeq_succ_eq (ε : ℝ) (Δ i : ℕ) : TSeq ε Δ (i + 1) =
    TSeq ε Δ i * (1 - constK ε / Real.log (Δ : ℝ) * keepSeq ε Δ i) * keepSeq ε Δ i +
      (max 0 (TSeq ε Δ i)) ^ (1 - beta ε / 2) := rfl

/-- Nonnegativity of `keepSeq ε Δ i`. -/
theorem keepSeq_nonneg (ε : ℝ) (Δ i : ℕ) : 0 ≤ keepSeq ε Δ i := keepStep_nonneg ε Δ _ _

/-- Agreement of `keepSeq` with the unguarded formula when its base is nonnegative. -/
theorem keepSeq_eq_of_nonneg (ε : ℝ) (Δ i : ℕ)
    (h : 0 ≤ 1 - constK ε * (1 + ε * Real.exp (-ε) / 30) / (LSeq ε Δ i * Real.log (Δ : ℝ))) :
    keepSeq ε Δ i = (1 - constK ε * (1 + ε * Real.exp (-ε) / 30) /
      (LSeq ε Δ i * Real.log (Δ : ℝ))) ^ TSeq ε Δ i := keepStep_eq_of_nonneg ε Δ h

/-- Unguarded recurrence step for `LSeq` when `0 ≤ LSeq ε Δ i`. -/
theorem LSeq_succ_eq_of_nonneg {ε : ℝ} {Δ i : ℕ} (hL : 0 ≤ LSeq ε Δ i) :
    LSeq ε Δ (i + 1) = LSeq ε Δ i * keepSeq ε Δ i - (LSeq ε Δ i) ^ (1 - beta ε / 2) := by
  rw [LSeq_succ_eq, max_eq_right hL]

/-- Unguarded recurrence step for `TSeq` when `0 ≤ TSeq ε Δ i`. -/
theorem TSeq_succ_eq_of_nonneg {ε : ℝ} {Δ i : ℕ} (hT : 0 ≤ TSeq ε Δ i) :
    TSeq ε Δ (i + 1) = TSeq ε Δ i * (1 - constK ε / Real.log (Δ : ℝ) * keepSeq ε Δ i) *
      keepSeq ε Δ i + (TSeq ε Δ i) ^ (1 - beta ε / 2) := by
  rw [TSeq_succ_eq, max_eq_right hT]

@[simp, grind =] theorem LPrimeSeq_zero (ε : ℝ) (Δ : ℕ) : LPrimeSeq ε Δ 0 = L₀ ε Δ := rfl
@[simp, grind =] theorem LPrimeSeq_succ (ε : ℝ) (Δ i : ℕ) :
    LPrimeSeq ε Δ (i + 1) = LPrimeSeq ε Δ i * keepSeq ε Δ i := rfl
@[simp, grind =] theorem TPrimeSeq_zero (ε : ℝ) (Δ : ℕ) : TPrimeSeq ε Δ 0 = T₀ ε Δ := rfl
@[simp, grind =] theorem TPrimeSeq_succ (ε : ℝ) (Δ i : ℕ) : TPrimeSeq ε Δ (i + 1) =
    TPrimeSeq ε Δ i * (1 - constK ε / Real.log (Δ : ℝ) * keepSeq ε Δ i) * keepSeq ε Δ i := rfl

/-! ### 2. Analytic and Taylor Helpers and the Constant $K(\varepsilon)$ -/

private lemma mul_exp_neg_le_one (ε : ℝ) : ε * Real.exp (-ε) ≤ 1 := by
  have h := Real.add_one_le_exp ε
  exact (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])

/-- Quadratic Taylor upper bound `exp (-x) ≤ 1 - x + x ^ 2 / 2` for `0 ≤ x`. -/
theorem exp_neg_le_one_sub_add_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hf : ∀ t : ℝ, HasDerivAt f (Real.exp (-t) - (1 - t)) t := fun t ↦ by
    convert (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).fun_add
      (((hasDerivAt_id t).fun_pow 2).div_const 2)).fun_sub (hasDerivAt_id t).fun_neg.exp using 1
    · ext i; simp [f]
    · simp; ring
  have := (monotone_of_hasDerivAt_nonneg hf fun t ↦ sub_nonneg.2 (Real.one_sub_le_exp_neg t)) hx
  dsimp [f] at this; norm_num at this; linarith

/-- Linear Taylor lower bound `1 - x ≤ exp (-x)` for all real `x`. -/
theorem one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := Real.one_sub_le_exp_neg x

private lemma one_add_add_sq_div_two_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  let f : ℝ → ℝ := fun t ↦ Real.exp t - (1 + t + t ^ 2 / 2)
  have hf : ∀ t : ℝ, HasDerivAt f (Real.exp t - (1 + t)) t := fun t ↦ by
    convert (Real.hasDerivAt_exp t).fun_sub (((hasDerivAt_const t (1 : ℝ)).fun_add
      (hasDerivAt_id t)).fun_add (((hasDerivAt_id t).fun_pow 2).div_const 2)) using 1
    · ext i; simp [f]
    · simp
  have := (monotone_of_hasDerivAt_nonneg hf fun t ↦
    sub_nonneg.2 (by linarith [Real.add_one_le_exp t])) hx
  dsimp [f] at this; norm_num at this; linarith

/-- Exact identity evaluating the exponential keep-probability expression at `constK ε`. -/
theorem exp_constK_bound_eq {ε : ℝ} (hε : 0 < ε) :
    Real.exp (-constK ε * (1 + ε * Real.exp (-ε) / 20) / (Real.sqrt 2 + ε / 2) ^ 2) =
      (1 + ε * Real.exp (-ε) / 10)⁻¹ := by
  have : Real.sqrt 2 + ε / 2 ≠ 0 := by positivity
  have : 0 ≤ ε * Real.exp (-ε) := mul_nonneg hε.le (Real.exp_pos _).le
  have : 1 + ε * Real.exp (-ε) / 20 ≠ 0 := by positivity
  have h10 : 0 < 1 + ε * Real.exp (-ε) / 10 := by positivity
  rw [constK_def, show -((Real.sqrt 2 + ε / 2) ^ 2 / (1 + ε * Real.exp (-ε) / 20) *
      Real.log (1 + ε * Real.exp (-ε) / 10)) * (1 + ε * Real.exp (-ε) / 20) /
      (Real.sqrt 2 + ε / 2) ^ 2 = -Real.log (1 + ε * Real.exp (-ε) / 10) by field_simp,
    Real.exp_neg, Real.exp_log h10]

/-- Lower bound `1 / 2` on the exponential keep-probability expression at `constK ε`. -/
theorem half_le_exp_constK_bound {ε : ℝ} (hε : 0 < ε) : (1 / 2 : ℝ) ≤
    Real.exp (-constK ε * (1 + ε * Real.exp (-ε) / 20) / (Real.sqrt 2 + ε / 2) ^ 2) := by
  rw [exp_constK_bound_eq hε, one_div]; have := mul_exp_neg_le_one ε
  exact (inv_le_inv₀ (by positivity) (by
    linarith [mul_nonneg hε.le (Real.exp_pos (-ε)).le])).2 (by linarith)

/-- Strict inequality separating $\frac{1}{2}(\varepsilon / (\varepsilon + 3))^2$ from
$\frac{1}{2} - ((1 + \varepsilon e^{-\varepsilon} / 10) / (\sqrt{2} + \varepsilon / 2))^2$ for all
$\varepsilon > 0$. -/
theorem key_exponent_gap {ε : ℝ} (hε : 0 < ε) : 1 / 2 * (ε / (ε + 3)) ^ 2 <
    1 / 2 - ((1 + ε * Real.exp (-ε) / 10) / (Real.sqrt 2 + ε / 2)) ^ 2 := by
  let P : ℝ := 1 + ε + ε ^ 2 / 2; have hPpos : 0 < P := by dsimp [P]; positivity
  have hPexp := one_add_add_sq_div_two_le_exp hε.le
  have hu : ε * Real.exp (-ε) ≤ ε / P := by
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
    exact (show ε = (ε / P) * P by field_simp).trans_le (by gcongr)
  have hnum : 1 + ε * Real.exp (-ε) / 10 ≤ (10 * P + ε) / (10 * P) := by
    calc _ ≤ 1 + (ε / P) / 10 := by gcongr
      _ = _ := by field_simp
  have hsqrt1 : 1 < Real.sqrt 2 := (Real.lt_sqrt (by positivity)).2 (by norm_num)
  have hden : 2 + ε + ε ^ 2 / 4 < (Real.sqrt 2 + ε / 2) ^ 2 := by
    have : (Real.sqrt 2 + ε / 2) ^ 2 = 2 + Real.sqrt 2 * ε + ε ^ 2 / 4 := by
      ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring_nf
    rw [this]; nlinarith
  have hpoly : 2 * (10 * P + ε) ^ 2 * (ε + 3) ^ 2 <
      100 * P ^ 2 * (6 * ε + 9) * (2 + ε + ε ^ 2 / 4) := by
    dsimp [P]; linarith [show 0 < 540 * ε + 1807 * ε ^ 2 + 2728 * ε ^ 3 + 2288 * ε ^ 4 +
      1130 * ε ^ 5 + 1225 / 4 * ε ^ 6 + 75 / 2 * ε ^ 7 by positivity,
      show 100 * (1 + ε + ε ^ 2 / 2) ^ 2 * (6 * ε + 9) * (2 + ε + ε ^ 2 / 4) -
        2 * (10 * (1 + ε + ε ^ 2 / 2) + ε) ^ 2 * (ε + 3) ^ 2 = 540 * ε + 1807 * ε ^ 2 +
        2728 * ε ^ 3 + 2288 * ε ^ 4 + 1130 * ε ^ 5 + 1225 / 4 * ε ^ 6 + 75 / 2 * ε ^ 7 by ring]
  have : 0 ≤ 1 + ε * Real.exp (-ε) / 10 := by linarith [mul_nonneg hε.le (Real.exp_pos (-ε)).le]
  have : 0 < Real.sqrt 2 + ε / 2 := by positivity
  have hmain : ((1 + ε * Real.exp (-ε) / 10) / (Real.sqrt 2 + ε / 2)) ^ 2 <
      (6 * ε + 9) / (2 * (ε + 3) ^ 2) := calc
    _ ≤ ((10 * P + ε) / (10 * P)) ^ 2 / (Real.sqrt 2 + ε / 2) ^ 2 := by rw [div_pow]; gcongr
    _ < ((10 * P + ε) / (10 * P)) ^ 2 / (2 + ε + ε ^ 2 / 4) := by gcongr
    _ < _ := by rw [div_pow, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  have : 1 / 2 - 1 / 2 * (ε / (ε + 3)) ^ 2 = (6 * ε + 9) / (2 * (ε + 3) ^ 2) := by
    have : ε + 3 ≠ 0 := by linarith
    field_simp; ring
  linarith

/-- For $0 \le q \le 1$, $x \mapsto x^{1 - q} - x$ is antitone on $[e^{-1}, 1]$. -/
theorem rpow_one_sub_sub_self_antitone {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    AntitoneOn (fun x : ℝ ↦ x ^ (1 - q) - x) (Set.Icc (Real.exp (-1)) 1) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x ↦ (1 - q) * x ^ (-q) - 1)
    (convex_Icc _ _) ((continuous_id.rpow_const fun _ ↦ Or.inr (sub_nonneg.2 hq1)).sub
      continuous_id).continuousOn ?_ ?_
  · intro x hx; rw [interior_Icc] at hx
    convert (((hasDerivAt_id x).rpow_const (p := 1 - q) (Or.inl (lt_trans (Real.exp_pos _)
      hx.1).ne')).fun_sub (hasDerivAt_id x)).hasDerivWithinAt using 1
    · ext i; simp
    · simp [show 1 - q - 1 = -q by ring]
  · intro x hx; rw [interior_Icc] at hx; have hxpos : 0 < x := lt_trans (Real.exp_pos _) hx.1
    have hlog : -1 ≤ Real.log x := by
      rw [← Real.log_exp (-1)]; exact Real.log_le_log (Real.exp_pos _) hx.1.le
    have hpow : x ^ (-q) ≤ Real.exp q := by
      rw [Real.rpow_def_of_pos hxpos, Real.exp_le_exp]; nlinarith
    have := mul_le_mul (Real.one_sub_le_exp_neg q) hpow (Real.rpow_nonneg hxpos.le _)
      (Real.exp_pos _).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this; linarith

private lemma one_add_rpow_le_one_add_mul {q u : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hu : 0 ≤ u) :
    (1 + u) ^ q ≤ 1 + q * u := by
  let g : ℝ → ℝ := fun t ↦ 1 + q * t - (1 + t) ^ q
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ q - q * (1 + t) ^ (q - 1))
      (convex_Ici 0) (((continuous_const.add (continuous_const.mul continuous_id)).sub
        ((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr hq0)).continuousOn) ?_ ?_
    · intro t ht; rw [interior_Ici] at ht; have ht0 : 1 + t ≠ 0 := by linarith [ht.out]
      convert (((hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id t).const_mul q)).fun_sub
        (((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)).rpow_const (p := q)
          (Or.inl ht0))).hasDerivWithinAt using 1; · ext i; simp [g]
      · simp
    · intro t ht; rw [interior_Ici] at ht
      have := Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [ht.out] : 1 ≤ 1 + t) (sub_nonpos.2 hq1); nlinarith
  have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hu) hu
  dsimp [g] at this; simp only [mul_zero, add_zero, Real.one_rpow, sub_self] at this; linarith

/-- For $0 \le q \le 1$ and $0 \le x \le 1 / 3$, $1 - (1 - q / 2) x \le (1 - x)^{1 - q}$. -/
theorem one_sub_rpow_one_sub_sub_ge {q x : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 3) : 1 - (1 - q / 2) * x ≤ (1 - x) ^ (1 - q) := by
  let h : ℝ → ℝ := fun t ↦ (1 - t) ^ (1 - q) - (1 - (1 - q / 2) * t)
  have hmono : MonotoneOn h (Set.Icc 0 (1 / 3)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t ↦ 1 - q / 2 - (1 - q) * (1 - t) ^ (-q))
      (convex_Icc 0 (1 / 3)) ((((continuous_const.sub continuous_id).rpow_const fun _ ↦
        Or.inr (sub_nonneg.2 hq1)).sub (continuous_const.sub (continuous_const.mul
        continuous_id))).continuousOn) ?_ ?_
    · intro t ht; rw [interior_Icc] at ht; have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
      convert ((((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).rpow_const
        (p := 1 - q) (Or.inl ht1)).fun_sub ((hasDerivAt_const t (1 : ℝ)).fun_sub
        ((hasDerivAt_id t).const_mul (1 - q / 2)))).hasDerivWithinAt using 1; · ext i; simp [h]
      · simp [show 1 - q - 1 = -q by ring]; ring
    · intro t ht; rw [interior_Icc] at ht; have hpos : 0 < 1 - t := by linarith [ht.2]
      have hule : t / (1 - t) ≤ 1 / 2 := (div_le_iff₀ hpos).2 (by linarith [ht.2])
      have hbound : (1 - t) ^ (-q) ≤ 1 + q / 2 := by
        rw [Real.rpow_neg hpos.le, ← Real.inv_rpow hpos.le,
          show (1 - t)⁻¹ = 1 + t / (1 - t) by field_simp [hpos.ne']; ring]
        exact (one_add_rpow_le_one_add_mul hq0 hq1 (div_nonneg ht.1.le hpos.le)).trans
          (by linarith [mul_le_mul_of_nonneg_left hule hq0])
      have := mul_le_mul_of_nonneg_left hbound (sub_nonneg.2 hq1); nlinarith
  have := hmono (Set.mem_Icc.2 ⟨le_rfl, by norm_num⟩) (Set.mem_Icc.2 ⟨hx0, hx1⟩) hx0
  dsimp [h] at this; simp only [sub_zero, Real.one_rpow, mul_zero] at this; linarith

/-! ### 3. Unified Asymptotic Threshold `deltaThreshold` -/

private lemma eventually_mul_log_pow_le_rpow (A : ℝ) (k : ℕ) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ Δ : ℕ in Filter.atTop, A * Real.log (Δ : ℝ) ^ k ≤ (Δ : ℝ) ^ p := by
  have hev : ∀ᶠ x : ℝ in Filter.atTop, |A| * |Real.log x ^ (k : ℝ)| ≤ 1 * |x ^ p| := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop (k : ℝ) hp).bound
      (inv_pos.2 (by positivity : 0 < |A| + 1))] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hx
    calc |A| * |Real.log x ^ (k : ℝ)| ≤ |A| * ((|A| + 1)⁻¹ * |x ^ p|) := by gcongr
      _ = (|A| / (|A| + 1)) * |x ^ p| := by ring
      _ ≤ 1 * |x ^ p| := by gcongr; exact (div_le_one (by positivity)).2 (by linarith)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hev, Filter.eventually_ge_atTop 2]
    with Δ hΔ h2
  have hΔp : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  rw [Real.rpow_natCast, abs_of_nonneg (pow_nonneg (log_nat_pos h2).le k),
    abs_of_nonneg (Real.rpow_nonneg hΔp.le p), one_mul] at hΔ
  exact (mul_le_mul_of_nonneg_right (le_abs_self A) (pow_nonneg (log_nat_pos h2).le k)).trans hΔ

private def GoodDelta (ε : ℝ) (Δ : ℕ) : Prop :=
  10 ≤ Δ ∧
  (2 * Real.sqrt 2 + ε) ^ 2 ≤ (Δ : ℝ) ∧
  10 * max 1 (constK ε) ≤ Real.log (Δ : ℝ) ∧
  (1 / 8 : ℝ) * (Real.sqrt 2 + ε / 2) ^ 2 ≤ Real.log (Δ : ℝ) ∧
  Real.log (Δ : ℝ) ^ 4 ≤ thresh ε Δ ∧
  1000 ≤ thresh ε Δ ∧
  (2 : ℝ) ^ (4 / beta ε) ≤ thresh ε Δ ∧
  17 ^ 2 * Real.log (Δ : ℝ) ≤ (Real.sqrt 2 + ε / 2) ^ 2 *
    (Δ : ℝ) ^ (2 * ((1 / 2 : ℝ) * (ε / (ε + 3)) ^ 2 - (1 / 2 : ℝ) * ε ^ 2 / (ε + 4) ^ 2)) ∧
  30 * constK ε * (1 + ε * Real.exp (-ε) / 20) ^ 2 ≤ ε * Real.exp (-ε) * thresh ε Δ ∧
  constK ε * (1 + ε * Real.exp (-ε) / 30) ^ 2 ≤
    (ε * Real.exp (-ε) / 30) * thresh ε Δ ^ (1 / 2 + beta ε) ∧
  1 + ε * Real.exp (-ε) / 40 ≤ (ε * Real.exp (-ε) / 40) * thresh ε Δ ^ (1 / 2 : ℝ) ∧
  (Real.log (Δ : ℝ) ≤ constK ε * thresh ε Δ ^ (beta ε / 8) ∧
    6944 ≤ thresh ε Δ ^ (beta ε / 8) ∧
    147456 * Real.log (Δ : ℝ) ^ 2 ≤ thresh ε Δ ^ beta ε ∧
    320 * (2 : ℝ) ^ (beta ε / 4) * Real.log (Δ : ℝ) ≤
      beta ε * constK ε * thresh ε Δ ^ (beta ε / 4) ∧
    (2 + ε * Real.exp (-ε) / 30) * (2 : ℝ) ^ (beta ε / 4) ≤
      (ε * Real.exp (-ε) / 30) * thresh ε Δ ^ (beta ε / 4) ∧
    max 1 (constK ε) * 24 ≤ thresh ε Δ ^ beta ε ∧
    6 * Real.log (Δ : ℝ) ^ 2 ≤ thresh ε Δ ^ (1 / 2 : ℝ) ∧
    2 ≤ thresh ε Δ ^ (1 / 4 - beta ε / 2))

private lemma ev_thresh {ε : ℝ} (hε : 0 < ε) (A B : ℝ) (hB : 0 < B) (k : ℕ) {q : ℝ}
    (hq : 0 < q) : ∀ᶠ Δ : ℕ in Filter.atTop, A * Real.log (Δ : ℝ) ^ k ≤ B * thresh ε Δ ^ q := by
  filter_upwards [eventually_mul_log_pow_le_rpow (A / B) k
    (mul_pos (by positivity : 0 < (1 / 2 : ℝ) * ε ^ 2 / (ε + 4) ^ 2) hq)] with Δ hΔ
  rw [show A / B * Real.log (Δ : ℝ) ^ k = A * Real.log (Δ : ℝ) ^ k / B by ring, div_le_iff₀ hB]
    at hΔ
  rw [thresh_def, ← Real.rpow_mul (Nat.cast_nonneg Δ)]; exact hΔ.trans_eq (mul_comm _ _)

private lemma exists_good_delta_aux {ε : ℝ} (hε : 0 < ε) :
    ∃ Δ₀ : ℕ, ∀ Δ : ℕ, Δ₀ < Δ → GoodDelta ε Δ := by
  let u := ε * Real.exp (-ε); let cK := constK ε; let β := beta ε
  let δexp := (1 / 2 : ℝ) * (ε / (ε + 3)) ^ 2 - (1 / 2 : ℝ) * ε ^ 2 / (ε + 4) ^ 2
  have hu : 0 < u := mul_pos hε (Real.exp_pos _); have hcK := constK_pos hε
  have hβ0 := beta_pos hε; have hβ2 := beta_lt_half hε
  have hδexp : 0 < δexp := by
    have := div_lt_div_of_pos_left hε (by linarith : 0 < ε + 3) (by linarith : ε + 3 < ε + 4)
    have : (ε / (ε + 4)) ^ 2 < (ε / (ε + 3)) ^ 2 := by
      have := div_pos hε (by linarith : 0 < ε + 4); nlinarith
    have : (1 / 2 : ℝ) * ε ^ 2 / (ε + 4) ^ 2 = (1 / 2 : ℝ) * (ε / (ε + 4)) ^ 2 := by field_simp
    dsimp [δexp]; linarith
  have f8 : ∀ᶠ Δ : ℕ in Filter.atTop,
      17 ^ 2 * Real.log (Δ : ℝ) ≤ (Real.sqrt 2 + ε / 2) ^ 2 * (Δ : ℝ) ^ (2 * δexp) := by
    filter_upwards [eventually_mul_log_pow_le_rpow (17 ^ 2 / (Real.sqrt 2 + ε / 2) ^ 2) 1
      (by positivity : 0 < 2 * δexp)] with Δ hΔ
    have hs : 0 < (Real.sqrt 2 + ε / 2) ^ 2 := by positivity
    rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hs] at hΔ; exact hΔ.trans_eq (mul_comm _ _)
  have hev : ∀ᶠ Δ : ℕ in Filter.atTop, GoodDelta ε Δ := by
    filter_upwards [Filter.eventually_ge_atTop 10,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop ((2 * Real.sqrt 2 + ε) ^ 2),
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (10 * max 1 cK),
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
        ((1 / 8 : ℝ) * (Real.sqrt 2 + ε / 2) ^ 2),
      ev_thresh hε 1 1 one_pos 4 one_pos, ev_thresh hε 1000 1 one_pos 0 one_pos,
      ev_thresh hε ((2 : ℝ) ^ (4 / β)) 1 one_pos 0 one_pos, f8,
      ev_thresh hε (30 * cK * (1 + u / 20) ^ 2) u hu 0 one_pos,
      ev_thresh hε (cK * (1 + u / 30) ^ 2) (u / 30) (by positivity) 0
        (by positivity : 0 < 1 / 2 + β),
      ev_thresh hε (1 + u / 40) (u / 40) (by positivity) 0 (by norm_num : (0 : ℝ) < 1 / 2),
      ev_thresh hε 1 cK hcK 1 (by positivity : 0 < β / 8),
      ev_thresh hε 6944 1 one_pos 0 (by positivity : 0 < β / 8),
      ev_thresh hε 147456 1 one_pos 2 hβ0,
      ev_thresh hε (320 * (2 : ℝ) ^ (β / 4)) (β * cK) (mul_pos hβ0 hcK) 1
        (by positivity : 0 < β / 4),
      ev_thresh hε ((2 + u / 30) * (2 : ℝ) ^ (β / 4)) (u / 30) (by positivity) 0
        (by positivity : 0 < β / 4),
      ev_thresh hε (max 1 cK * 24) 1 one_pos 0 hβ0,
      ev_thresh hε 6 1 one_pos 2 (by norm_num : (0 : ℝ) < 1 / 2),
      ev_thresh hε 2 1 one_pos 0 (by linarith : 0 < 1 / 4 - β / 2)] with
      Δ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
    simp only [one_mul, Real.rpow_one, pow_zero, mul_one, pow_one] at *
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      ⟨h12, h13, h14, h15, h16, h17, h18, h19⟩⟩
  obtain ⟨Δ₀, hΔ₀⟩ := Filter.eventually_atTop.1 hev; exact ⟨Δ₀, fun Δ hΔ ↦ hΔ₀ Δ hΔ.le⟩

/-- Unified asymptotic degree threshold $\Delta_0(\varepsilon)$ above which all analytical growth
inequalities hold. -/
def deltaThreshold (ε : ℝ) : ℕ := by
  classical
  exact if hε : 0 < ε then Classical.choose (exists_good_delta_aux hε) else 0

private lemma goodDelta_of_deltaThreshold_lt {ε : ℝ} (hε : 0 < ε) {Δ : ℕ}
    (hΔ : deltaThreshold ε < Δ) : GoodDelta ε Δ := by
  classical
  rw [show deltaThreshold ε = Classical.choose (exists_good_delta_aux hε) by
    simp [deltaThreshold, hε]] at hΔ
  exact Classical.choose_spec (exists_good_delta_aux hε) Δ hΔ

/-- Above `deltaThreshold ε`, we have `2 ≤ Δ`. -/
theorem two_le_of_deltaThreshold_lt {ε : ℝ} (hε : 0 < ε) {Δ : ℕ} (hΔ : deltaThreshold ε < Δ) :
    2 ≤ Δ := by have := (goodDelta_of_deltaThreshold_lt hε hΔ).1; omega

/-- Above `deltaThreshold ε`, we have `10 ≤ log Δ`. -/
theorem ten_le_log_of_deltaThreshold_lt {ε : ℝ} (hε : 0 < ε) {Δ : ℕ} (hΔ : deltaThreshold ε < Δ) :
    10 ≤ Real.log (Δ : ℝ) := by
  linarith [(goodDelta_of_deltaThreshold_lt hε hΔ).2.2.1, le_max_left (1 : ℝ) (constK ε)]

/-- Above `deltaThreshold ε`, we have `constK ε / log Δ ≤ 1 / 10`. -/
theorem constK_div_log_le_of_deltaThreshold_lt {ε : ℝ} (hε : 0 < ε) {Δ : ℕ}
    (hΔ : deltaThreshold ε < Δ) : constK ε / Real.log (Δ : ℝ) ≤ 1 / 10 := by
  have h := (goodDelta_of_deltaThreshold_lt hε hΔ).2.2.1; have := le_max_right (1 : ℝ) (constK ε)
  exact (div_le_iff₀ (log_nat_pos (two_le_of_deltaThreshold_lt hε hΔ))).2 (by linarith)

/-- Above `deltaThreshold ε`, the initial parameters satisfy `(1 / 8) * L₀ ε Δ ≤ T₀ ε Δ`. -/
theorem one_eighth_L₀_le_T₀_of_deltaThreshold_lt {ε : ℝ} (hε : 0 < ε) {Δ : ℕ}
    (hΔ : deltaThreshold ε < Δ) : (1 / 8 : ℝ) * L₀ ε Δ ≤ T₀ ε Δ := by
  have h2 := two_le_of_deltaThreshold_lt hε hΔ
  rw [← le_div_iff₀ (L₀_pos hε h2), T₀_div_L₀ hε h2, le_div_iff₀ (by positivity)]
  linarith [(goodDelta_of_deltaThreshold_lt hε hΔ).2.2.2.1]

/-- Above `deltaThreshold ε`, we have `1000 ≤ thresh ε Δ`. -/
theorem one_thousand_le_thresh_of_deltaThreshold_lt {ε : ℝ} (hε : 0 < ε) {Δ : ℕ}
    (hΔ : deltaThreshold ε < Δ) : 1000 ≤ thresh ε Δ :=
  (goodDelta_of_deltaThreshold_lt hε hΔ).2.2.2.2.2.1

/-- Above `deltaThreshold ε`, we have `(log Δ) ^ 4 ≤ thresh ε Δ`. -/
theorem log_pow_four_le_thresh_of_deltaThreshold_lt {ε : ℝ} (hε : 0 < ε) {Δ : ℕ}
    (hΔ : deltaThreshold ε < Δ) : Real.log (Δ : ℝ) ^ 4 ≤ thresh ε Δ :=
  (goodDelta_of_deltaThreshold_lt hε hΔ).2.2.2.2.1

/-- Above `deltaThreshold ε`, we have `2 ^ (4 / beta ε) ≤ thresh ε Δ`. -/
theorem two_rpow_four_div_beta_le_thresh {ε : ℝ} (hε : 0 < ε) {Δ : ℕ}
    (hΔ : deltaThreshold ε < Δ) : (2 : ℝ) ^ (4 / beta ε) ≤ thresh ε Δ :=
  (goodDelta_of_deltaThreshold_lt hε hΔ).2.2.2.2.2.2.1

/-- Auxiliary asymptotic power bounds on `thresh ε Δ` holding above `deltaThreshold ε`. -/
theorem deltaThreshold_aux_bounds {ε : ℝ} (hε : 0 < ε) {Δ : ℕ} (hΔ : deltaThreshold ε < Δ) :
    Real.log (Δ : ℝ) ≤ constK ε * thresh ε Δ ^ (beta ε / 8) ∧
    6944 ≤ thresh ε Δ ^ (beta ε / 8) ∧
    147456 * Real.log (Δ : ℝ) ^ 2 ≤ thresh ε Δ ^ beta ε ∧
    320 * (2 : ℝ) ^ (beta ε / 4) * Real.log (Δ : ℝ) ≤
      beta ε * constK ε * thresh ε Δ ^ (beta ε / 4) ∧
    (2 + ε * Real.exp (-ε) / 30) * (2 : ℝ) ^ (beta ε / 4) ≤
      (ε * Real.exp (-ε) / 30) * thresh ε Δ ^ (beta ε / 4) ∧
    max 1 (constK ε) * 24 ≤ thresh ε Δ ^ beta ε ∧
    6 * Real.log (Δ : ℝ) ^ 2 ≤ thresh ε Δ ^ (1 / 2 : ℝ) ∧
    2 ≤ thresh ε Δ ^ (1 / 4 - beta ε / 2) :=
  (goodDelta_of_deltaThreshold_lt hε hΔ).2.2.2.2.2.2.2.2.2.2.2

/-- Above `deltaThreshold ε`, `17 * thresh ε Δ` is bounded by `L₀ ε Δ` times the product-decay
power of `Δ`. -/
theorem L₀_mul_exp_gap_ge_seventeen_thresh {ε : ℝ} (hε : 0 < ε) {Δ : ℕ}
    (hΔ : deltaThreshold ε < Δ) : 17 * thresh ε Δ ≤
      L₀ ε Δ * (Δ : ℝ) ^ (-((1 + ε * Real.exp (-ε) / 10) / (Real.sqrt 2 + ε / 2)) ^ 2) := by
  have h2 := two_le_of_deltaThreshold_lt hε hΔ; have hlog := log_nat_pos h2
  have hΔp : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  let eT := (1 / 2 : ℝ) * ε ^ 2 / (ε + 4) ^ 2
  let E := ((1 + ε * Real.exp (-ε) / 10) / (Real.sqrt 2 + ε / 2)) ^ 2
  let δexp := (1 / 2 : ℝ) * (ε / (ε + 3)) ^ 2 - eT
  have h17 : 17 ≤ (Real.sqrt 2 + ε / 2) / Real.sqrt (Real.log (Δ : ℝ)) * (Δ : ℝ) ^ δexp := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17), show (Real.sqrt 2 + ε / 2) /
        Real.sqrt (Real.log (Δ : ℝ)) * (Δ : ℝ) ^ δexp = Real.sqrt (((Real.sqrt 2 + ε / 2) ^ 2 /
        Real.log (Δ : ℝ)) * (Δ : ℝ) ^ (2 * δexp)) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
        Real.sqrt_sq (by positivity), show 2 * δexp = δexp + δexp by ring, Real.rpow_add hΔp,
        Real.sqrt_mul_self (Real.rpow_nonneg hΔp.le _)]]
    exact Real.sqrt_le_sqrt (by rw [← mul_div_right_comm, le_div_iff₀ hlog]; exact
      (goodDelta_of_deltaThreshold_lt hε hΔ).2.2.2.2.2.2.2.1)
  have hgap : δexp < 1 / 2 - E - eT := by dsimp [δexp, E]; linarith [key_exponent_gap hε]
  have hrpow1 := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ Δ) :
    (1 : ℝ) ≤ (Δ : ℝ)) hgap.le
  rw [show L₀ ε Δ * (Δ : ℝ) ^ (-E) = ((Real.sqrt 2 + ε / 2) / Real.sqrt (Real.log (Δ : ℝ))) *
      (Δ : ℝ) ^ (1 / 2 - E - eT) * thresh ε Δ by
    rw [L₀_def, Real.sqrt_div hΔp.le, Real.sqrt_eq_rpow (Δ : ℝ), thresh_def]
    have hmul : (Δ : ℝ) ^ (1 / 2 : ℝ) * (Δ : ℝ) ^ (-E) =
        (Δ : ℝ) ^ (1 / 2 - E - eT) * (Δ : ℝ) ^ eT := by
      rw [← Real.rpow_add hΔp, ← Real.rpow_add hΔp]; congr 1; ring
    calc _ = (Real.sqrt 2 + ε / 2) / Real.sqrt (Real.log (Δ : ℝ)) *
          ((Δ : ℝ) ^ (1 / 2 : ℝ) * (Δ : ℝ) ^ (-E)) := by ring
      _ = _ := by rw [hmul]; dsimp [eT]; ring]
  exact (mul_le_mul_of_nonneg_right h17 (thresh_pos ε h2).le).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hrpow1 (by positivity)) (thresh_pos ε h2).le)

/-- Above `deltaThreshold ε`, both `L₀ ε Δ` and `T₀ ε Δ` strictly exceed `thresh ε Δ`. -/
theorem thresh_lt_L₀_and_T₀_of_deltaThreshold_lt {ε : ℝ} (hε : 0 < ε) {Δ : ℕ}
    (hΔ : deltaThreshold ε < Δ) : thresh ε Δ < L₀ ε Δ ∧ thresh ε Δ < T₀ ε Δ := by
  have h2 := two_le_of_deltaThreshold_lt hε hΔ
  have hpow := Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast (by omega : 1 ≤ Δ) : (1 : ℝ) ≤ (Δ : ℝ))
    (neg_nonpos.2 (sq_nonneg ((1 + ε * Real.exp (-ε) / 10) / (Real.sqrt 2 + ε / 2))))
  have hL : 17 * thresh ε Δ ≤ L₀ ε Δ := (L₀_mul_exp_gap_ge_seventeen_thresh hε hΔ).trans
    (by simpa using mul_le_mul_of_nonneg_left hpow (L₀_pos hε h2).le)
  have := thresh_pos ε h2
  exact ⟨by linarith, by linarith [one_eighth_L₀_le_T₀_of_deltaThreshold_lt hε hΔ]⟩

/-- Initial list-size upper bound `< Δ` and symmetric Lovász Local Lemma product bound `< 1` above
`deltaThreshold ε`. -/
theorem deltaThreshold_procedure_bounds {ε : ℝ} (hε : 0 < ε) {Δ : ℕ}
    (hΔ : deltaThreshold ε < Δ) :
    (2 * Real.sqrt 2 + ε) * Real.sqrt ((Δ : ℝ) / Real.log (Δ : ℝ)) < (Δ : ℝ) ∧
      4 * (Δ : ℝ) ^ 6 * (Δ : ℝ) ^ (-Real.log (Δ : ℝ)) < 1 := by
  have hgd := goodDelta_of_deltaThreshold_lt hε hΔ; have h10 := hgd.1
  have hΔp : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hlog := ten_le_log_of_deltaThreshold_lt hε hΔ
  have hL_lt := (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (div_nonneg hΔp.le (by linarith))
      (div_lt_self hΔp (by linarith))) (by positivity : 0 < 2 * Real.sqrt 2 + ε)).trans_le
    ((mul_le_mul_of_nonneg_right ((Real.le_sqrt (by positivity) hΔp.le).2 hgd.2.1)
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hΔp.le))
  have hpow : (Δ : ℝ) ^ (6 : ℕ) * (Δ : ℝ) ^ (-Real.log (Δ : ℝ)) ≤ (Δ : ℝ) ^ (-1 : ℝ) := by
    rw [← Real.rpow_natCast (Δ : ℝ) 6, ← Real.rpow_add hΔp]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ Δ))
      (by push_cast; linarith)
  have hinv : (Δ : ℝ) ^ (-1 : ℝ) ≤ 1 / 10 := by
    rw [Real.rpow_neg hΔp.le, Real.rpow_one, one_div]
    exact (inv_le_inv₀ hΔp (by norm_num)).2 (by exact_mod_cast h10)
  exact ⟨hL_lt, by linarith⟩

/-- Domain validity and `≤ 1 / 10` ratio bound for `keepStep` when `thresh ε Δ ≤ L`. -/
theorem keepStep_valid_of_thresh_le {ε : ℝ} (hε : 0 < ε) {Δ : ℕ} (hΔ : deltaThreshold ε < Δ)
    {L : ℝ} (hL : thresh ε Δ ≤ L) :
    constK ε * (1 + ε * Real.exp (-ε) / 30) ≤ L * Real.log (Δ : ℝ) ∧
      constK ε * (1 + ε * Real.exp (-ε) / 30) / (L * Real.log (Δ : ℝ)) ≤ 1 / 10 := by
  have hLpos : 0 < L := by linarith [one_thousand_le_thresh_of_deltaThreshold_lt hε hΔ]
  have hlog := ten_le_log_of_deltaThreshold_lt hε hΔ
  have hK : constK ε ≤ Real.log (Δ : ℝ) / 10 := by
    linarith [(div_le_iff₀ (by linarith)).1 (constK_div_log_le_of_deltaThreshold_lt hε hΔ)]
  have := mul_exp_neg_le_one ε; have : 0 ≤ ε * Real.exp (-ε) := mul_nonneg hε.le (Real.exp_pos _).le
  have hbase : constK ε * (1 + ε * Real.exp (-ε) / 30) ≤ L * Real.log (Δ : ℝ) / 10 := by
    have : 1 + ε * Real.exp (-ε) / 30 ≤ 2 := by linarith
    have : 2 ≤ L / 10 := by linarith [one_thousand_le_thresh_of_deltaThreshold_lt hε hΔ]
    have := (constK_pos hε).le; nlinarith
  have hLL : 0 ≤ L * Real.log (Δ : ℝ) := by positivity
  exact ⟨by linarith, (div_le_iff₀ (mul_pos hLpos (by linarith))).2 (by linarith)⟩

/-- Exponential lower bound on `keepStep ε Δ L T` when `thresh ε Δ ≤ L` and `0 ≤ T`. -/
theorem keepStep_ge_exp_of_thresh_le {ε : ℝ} (hε : 0 < ε) {Δ : ℕ} (hΔ : deltaThreshold ε < Δ)
    {L T : ℝ} (hL : thresh ε Δ ≤ L) (hT : 0 ≤ T) :
    Real.exp (-constK ε * (1 + ε * Real.exp (-ε) / 20) * T / (L * Real.log (Δ : ℝ))) ≤
      keepStep ε Δ L T := by
  have hLpos : 0 < L := lt_of_lt_of_le (thresh_pos ε (two_le_of_deltaThreshold_lt hε hΔ)) hL
  have hlog := ten_le_log_of_deltaThreshold_lt hε hΔ
  have hv := keepStep_valid_of_thresh_le hε hΔ hL; have hcK := (constK_pos hε).le
  have hu0 : 0 ≤ ε * Real.exp (-ε) := mul_nonneg hε.le (Real.exp_pos _).le
  have h9' : 30 * constK ε * (1 + ε * Real.exp (-ε) / 20) ^ 2 ≤
      ε * Real.exp (-ε) * L * Real.log (Δ : ℝ) := by
    have := mul_le_mul_of_nonneg_left hL hu0
    nlinarith [(goodDelta_of_deltaThreshold_lt hε hΔ).2.2.2.2.2.2.2.2.1, mul_nonneg hu0 hLpos.le]
  rw [keepStep_eq_of_nonneg ε Δ (by linarith [hv.2])]
  let x₁ := constK ε * (1 + ε * Real.exp (-ε) / 30) / (L * Real.log (Δ : ℝ))
  let x₂ := constK ε * (1 + ε * Real.exp (-ε) / 20) / (L * Real.log (Δ : ℝ))
  have hquad : x₂ ^ 2 / 2 ≤ x₂ - x₁ := by
    have hden : 0 < L * Real.log (Δ : ℝ) := mul_pos hLpos (by linarith)
    have hnum : constK ε ^ 2 * (1 + ε * Real.exp (-ε) / 20) ^ 2 / 2 ≤
        constK ε * (ε * Real.exp (-ε) / 60) * (L * Real.log (Δ : ℝ)) := by nlinarith
    have hle : x₂ ^ 2 / 2 ≤ constK ε * (ε * Real.exp (-ε) / 60) / (L * Real.log (Δ : ℝ)) := by
      dsimp [x₂]; rw [div_pow, div_div, div_le_div_iff₀ (by positivity) hden]; nlinarith
    have hsub : x₂ - x₁ = constK ε * (ε * Real.exp (-ε) / 60) / (L * Real.log (Δ : ℝ)) := by
      dsimp [x₁, x₂]; ring
    linarith
  have hexp_le : Real.exp (-x₂) ≤ 1 - x₁ := by
    linarith [exp_neg_le_one_sub_add_sq_div_two (by dsimp [x₂]; positivity : 0 ≤ x₂)]
  calc _ = (Real.exp (-x₂)) ^ T := by rw [← Real.exp_mul]; congr 1; dsimp [x₂]; ring
    _ ≤ (1 - x₁) ^ T := Real.rpow_le_rpow (Real.exp_pos _).le hexp_le hT

/-- Quadratic Taylor absorption and inverse-factor bounds for `thresh ε Δ ≤ L` and
`0 ≤ t ≤ L ^ (1 / 2 - beta ε)`. -/
theorem keepClaim_and_inv_bounds {ε : ℝ} (hε : 0 < ε) {Δ : ℕ} (hΔ : deltaThreshold ε < Δ)
    {L t : ℝ} (hL : thresh ε Δ ≤ L) (ht0 : 0 ≤ t) (htL : t ≤ L ^ (1 / 2 - beta ε)) :
    let u := ε * Real.exp (-ε); let x := constK ε * (1 + u / 30) * t / (L * Real.log (Δ : ℝ))
    let y := constK ε / Real.log (Δ : ℝ) * (t / L)
    (1 - x + x ^ 2 / 2 ≤ 1 - x / (1 + u / 30)) ∧ y ≤ L ^ (-1 / 2 : ℝ) ∧
      1 / (1 - y) ≤ 1 + u / 40 := by
  have hT1 : 1 ≤ thresh ε Δ := by linarith [one_thousand_le_thresh_of_deltaThreshold_lt hε hΔ]
  have hLpos : 0 < L := by linarith
  have hlog : 1 ≤ Real.log (Δ : ℝ) := by linarith [ten_le_log_of_deltaThreshold_lt hε hΔ]
  let u := ε * Real.exp (-ε); have hu0 : 0 < u := mul_pos hε (Real.exp_pos _)
  have hcK := constK_pos hε; have hgd := goodDelta_of_deltaThreshold_lt hε hΔ
  have hclaim15 := hgd.2.2.2.2.2.2.2.2.2.1; have hforty16 := hgd.2.2.2.2.2.2.2.2.2.2.1
  have hmul := hclaim15.trans (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (by linarith) hL
    (by positivity [beta_pos hε])).trans (le_mul_of_one_le_right
      (Real.rpow_nonneg hLpos.le _) hlog)) (by positivity))
  set x := constK ε * (1 + u / 30) * t / (L * Real.log (Δ : ℝ))
  have hx_le : x ≤ 2 * (u / 30) / (1 + u / 30) := by
    have hpow : L ^ (1 / 2 - beta ε) / L = L ^ (-(1 / 2 + beta ε)) := by
      rw [show 1 / 2 - beta ε = 1 + (-(1 / 2 + beta ε)) by ring, Real.rpow_add hLpos, Real.rpow_one]
      field_simp
    calc _ = (constK ε * (1 + u / 30) / Real.log (Δ : ℝ)) * (t / L) := by ring
      _ ≤ (constK ε * (1 + u / 30) / Real.log (Δ : ℝ)) * (L ^ (1 / 2 - beta ε) / L) := by gcongr
      _ = constK ε * (1 + u / 30) / (L ^ (1 / 2 + beta ε) * Real.log (Δ : ℝ)) := by
          rw [hpow, Real.rpow_neg hLpos.le]; ring
      _ ≤ (u / 30) / (1 + u / 30) := by
          rw [div_le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hLpos _) (by linarith))
            (by positivity)]
          linarith [show constK ε * (1 + u / 30) * (1 + u / 30) =
            constK ε * (1 + u / 30) ^ 2 by ring]
      _ ≤ _ := by gcongr; linarith
  have hquad : x ^ 2 / 2 ≤ x * (u / 30) / (1 + u / 30) := by
    nlinarith [mul_le_mul_of_nonneg_left hx_le (by positivity : 0 ≤ x),
      show x * (2 * (u / 30) / (1 + u / 30)) = 2 * (x * (u / 30) / (1 + u / 30)) by ring]
  have hid : x - x / (1 + u / 30) = x * (u / 30) / (1 + u / 30) := by
    have : 1 + u / 30 ≠ 0 := by positivity
    field_simp; ring
  have hK := constK_div_log_le_of_deltaThreshold_lt hε hΔ
  have hdiv : t / L ≤ L ^ (-beta ε) * L ^ (-1 / 2 : ℝ) := by
    calc _ ≤ L ^ (1 / 2 - beta ε) / L := div_le_div_of_nonneg_right htL hLpos.le
      _ = L ^ (1 + (-beta ε + (-1 / 2 : ℝ))) / L := by congr 2; ring
      _ = _ := by rw [Real.rpow_add hLpos, Real.rpow_one, Real.rpow_add hLpos]; field_simp
  have hy_le : constK ε / Real.log (Δ : ℝ) * (t / L) ≤ L ^ (-1 / 2 : ℝ) :=
    (mul_le_mul (by linarith : constK ε / Real.log (Δ : ℝ) ≤ 1) (hdiv.trans (by
      simpa using mul_le_mul_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith : 1 ≤ L) (neg_nonpos.2 (beta_pos hε).le))
        (Real.rpow_nonneg hLpos.le _))) (by positivity) (by positivity)).trans_eq (by ring)
  have h16 : 1 + u / 40 ≤ (u / 40) * L ^ (1 / 2 : ℝ) := by
    have := Real.rpow_le_rpow (by linarith) hL (by norm_num : (0 : ℝ) ≤ 1 / 2)
    nlinarith
  have hy_small : constK ε / Real.log (Δ : ℝ) * (t / L) ≤ (u / 40) / (1 + u / 40) := hy_le.trans
    (by rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hLpos.le, inv_eq_one_div,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (by positivity)]; linarith)
  refine ⟨by linarith, hy_le, ?_⟩
  rw [div_le_iff₀ (sub_pos.2 (hy_small.trans_lt ((div_lt_one (by positivity)).2 (by linarith))))]
  linarith [(le_div_iff₀' (by positivity)).1 hy_small]

/-- Upper bound on `(1 - constK ε * (1 + ε * exp (-ε) / 30) / (L * log Δ)) ^ t` in terms of
`1 + ε * exp (-ε) / 40` when `thresh ε Δ ≤ L` and `0 ≤ t ≤ L ^ (1 / 2 - beta ε)`. -/
theorem keepClaim_forty_bound {ε : ℝ} (hε : 0 < ε) {Δ : ℕ} (hΔ : deltaThreshold ε < Δ)
    {L t : ℝ} (hL : thresh ε Δ ≤ L) (ht0 : 0 ≤ t) (htL : t ≤ L ^ (1 / 2 - beta ε)) :
    (1 - constK ε * (1 + ε * Real.exp (-ε) / 30) / (L * Real.log (Δ : ℝ))) ^ t ≤
      1 - constK ε * (1 + ε * Real.exp (-ε) / 40) * t / (L * Real.log (Δ : ℝ)) := by
  have h2 := two_le_of_deltaThreshold_lt hε hΔ; have hTpos := thresh_pos ε h2
  have hLpos : 0 < L := lt_of_lt_of_le hTpos hL
  have hlog : 10 ≤ Real.log (Δ : ℝ) := ten_le_log_of_deltaThreshold_lt hε hΔ
  have hlog_pos : 0 < Real.log (Δ : ℝ) := by linarith
  have hu0 : 0 < ε * Real.exp (-ε) := mul_pos hε (Real.exp_pos _)
  have hcK := constK_pos hε; have hv := keepStep_valid_of_thresh_le hε hΔ hL
  let u := ε * Real.exp (-ε)
  let a := constK ε * (1 + u / 30) / (L * Real.log (Δ : ℝ)); let x := a * t
  have ha0 : 0 ≤ a := by dsimp [a, u]; positivity
  have ha_le : a ≤ 1 / 10 := hv.2; have hx0 : 0 ≤ x := mul_nonneg ha0 ht0
  have hexp_a : (1 - a) ^ t ≤ Real.exp (-x) :=
    (Real.rpow_le_rpow (by linarith [ha_le]) (Real.one_sub_le_exp_neg a) ht0).trans_eq
      (by rw [← Real.exp_mul]; dsimp [x]; ring_nf)
  have htaylor : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := exp_neg_le_one_sub_add_sq_div_two hx0
  have hclaim := (goodDelta_of_deltaThreshold_lt hε hΔ).2.2.2.2.2.2.2.2.2.1
  have hLclaim : constK ε * (1 + u / 30) ^ 2 ≤ (u / 30) * L ^ (1 / 2 + beta ε) :=
    hclaim.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hTpos.le hL (by positivity [beta_pos hε])) (by positivity))
  have hx_le : x ≤ (u / 30) / (10 * (1 + u / 30)) := by
    have hpow : L ^ (1 / 2 - beta ε) / L = (L ^ (1 / 2 + beta ε))⁻¹ := by
      rw [show 1 / 2 - beta ε = 1 + (-(1 / 2 + beta ε)) by ring, Real.rpow_add hLpos,
        Real.rpow_one, Real.rpow_neg hLpos.le]
      field_simp
    have hstep1 : x ≤ constK ε * (1 + u / 30) / (L ^ (1 / 2 + beta ε) * Real.log (Δ : ℝ)) := calc
      x = (constK ε * (1 + u / 30) / Real.log (Δ : ℝ)) * (t / L) := by dsimp [x, a]; ring
      _ ≤ (constK ε * (1 + u / 30) / Real.log (Δ : ℝ)) * (L ^ (1 / 2 - beta ε) / L) := by gcongr
      _ = constK ε * (1 + u / 30) / (L ^ (1 / 2 + beta ε) * Real.log (Δ : ℝ)) := by
          rw [hpow]; ring
    refine hstep1.trans ?_
    rw [div_le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hLpos _) hlog_pos) (by positivity)]
    have h10 := mul_le_mul_of_nonneg_left hLclaim (by norm_num : (0 : ℝ) ≤ 10)
    have : 0 ≤ (u / 30) * L ^ (1 / 2 + beta ε) := by positivity
    nlinarith [show constK ε * (1 + u / 30) * (10 * (1 + u / 30)) =
      10 * (constK ε * (1 + u / 30) ^ 2) by ring]
  have hquad : x ^ 2 / 2 ≤ x * ((u / 120) / (1 + u / 30)) := by
    have hhalf : x / 2 ≤ (u / 120) / (1 + u / 30) := by
      have : (u / 30) / (10 * (1 + u / 30)) / 2 ≤ (u / 120) / (1 + u / 30) := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    exact (show x ^ 2 / 2 = x * (x / 2) by ring).trans_le (mul_le_mul_of_nonneg_left hhalf hx0)
  have hid : x - x * ((u / 120) / (1 + u / 30)) =
      constK ε * (1 + ε * Real.exp (-ε) / 40) * t / (L * Real.log (Δ : ℝ)) := by
    have : 1 + u / 30 ≠ 0 := by positivity
    dsimp [x, a, u]; field_simp; ring
  exact hexp_a.trans (htaylor.trans (by linarith))

end Papers.arxiv_2107_04253
