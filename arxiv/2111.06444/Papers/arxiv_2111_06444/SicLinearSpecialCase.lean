module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouria Nezhadmohammad, Mohsen Abedi,
   Mohammad Javad Emadi, Risto Wichman, "SWIPT-Enabled Multiple Access Channel: Effects of
   Decoding Cost and Non-linear EH Model", arXiv:2111.06444 (v1),
   https://arxiv.org/abs/2111.06444, DOI: https://doi.org/10.1109/TCOMM.2021.3121035. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_06444.SicSumRate

/-!
# Classical PS-SWIPT MAC under SIC: Linear EH & Exponential Decoding Cost

This module formalizes the closed-form Branch-1 solution, quadratic feasibility characterization,
threshold comparison, and exact boundary/errata witnesses for the SIC sum-rate problem in the
linear energy-harvesting ($\psi(P_{\mathrm{in}}) = \eta P_{\mathrm{in}}$), exponential
decoding-cost ($\varphi(R) = \beta(2^{2R} - 1)$), high-SNR ($N = 0$) regime of Pouria
Nezhadmohammad, Mohsen Abedi, Mohammad Javad Emadi, and Risto Wichman, *"SWIPT-Enabled Multiple
Access Channel: Effects of Decoding Cost and Non-linear EH Model"* (`arXiv:2111.06444v1`).

## Main declarations

* `Papers.arxiv_2111_06444.sicLinearA`, `sicLinearB`, `sicLinearC`, `sicLinearDelta`,
  `sicLinearOptimalRho`, `sicLinearRho2`, `sicLinearRhoC`, `sicLinearOptimalSumRate`,
  `sicLinearQuad`: signal powers, discriminant $\Delta$, closed-form PS factor $\tilde{\rho}$,
  feasibility/critical thresholds, closed-form sum rate, and quadratic feasibility polynomial.
* `Papers.arxiv_2111_06444.sicLinearDelta_gt_beta_mul_C_mul_Np`,
  `sicLinearOptimalRho_le_sicLinearRhoC`, `sicLinearOptimal_branch1_global_max`: necessary and
  sufficient condition for $\tilde{\rho} \le \rho_c$ and global optimality of $\tilde{\rho}$
  over Branch 1.
* `Papers.arxiv_2111_06444.sicLinearOptimal_not_global_max_on_branch2_counterexample`,
  `sicLinear_eq64_failure_example`,
  `sicLinearSumRateArgPrinted_ne_sicLinearSumRateArg_example`: explicit witnesses for Branch-2
  suboptimality, failure of $\tilde{\rho} \le \rho_c$ when $\Delta < \beta (A + B) N_p$, and the
  missing $\rho$ factor in the printed sum-rate logarithm expansion.

## Source correspondence

* Section II-C, Lemma 3 (`\label{SIC_linear_optimal}`, equations (24)–(26)),
  lines 388–412: `sicLinearA`, `sicLinearB`, `sicLinearC`, `sicLinearDelta`,
  `sicLinearOptimalRho`, `sicLinearOptimalSumRate`, `sicLinearOptimal_branch1_global_max`.
* Appendix B, equations (60)–(64), lines 647–695: `sicLinearRho2`, `sicLinearRhoC`,
  `sicLinearQuad`, `sicLinearSumRateArg`, `sicLinearSumRateArgPrinted`,
  `sicLinearDelta_gt_beta_mul_C_mul_Np`, `sicLinearOptimalRho_le_sicLinearRhoC`.

## Formalization Notes

* In Lemma 3 and Appendix B, the closed-form solution (24)–(25)
  analyzes only Branch 1 ($R_2 = g_1(1-\rho)$) and requires $\beta (A + B) N_p \le \Delta$
  (equivalently $\tilde{\rho} \le \rho_c$); on Branch 2 ($R_1 = g_2(1-\rho)$), a feasible point
  satisfying all standing assumptions ($0 < h_2 < h_1$, $0 < \eta \le 1$, and
  $\beta (A + B) N_p < \Delta$) can achieve a strictly larger sum rate than (25)
  (`sicLinearOptimal_not_global_max_on_branch2_counterexample`).
* Inequality (64) (`\label{eq21}`, line 694) asserts $\beta C N_p < \Delta$ unconditionally,
  which fails when $2 \beta (A B - B^2 - (A + B) N_p) > \eta a (B + N_p)^2$, yielding
  $\rho_c < \tilde{\rho}$ (`sicLinear_eq64_failure_example`).
* In equation (63) (`\label{eq19}`, lines 683–684), the expanded numerator drops a factor of
  $\rho$ in $\frac{\eta a |h_2|^2 P_2 (1 - \rho)}{\beta N_p}$, which should be
  $\frac{\eta a |h_2|^2 P_2 \rho (1 - \rho)}{\beta N_p}$ (`sicLinearSumRateArg` vs
  `sicLinearSumRateArgPrinted`, `sicLinearSumRateArgPrinted_ne_sicLinearSumRateArg_example`).
-/

public noncomputable section

namespace Papers.arxiv_2111_06444

/-! ### Closed-Form Parameters, Thresholds, and Quadratic Feasibility Polynomial -/

/-- Received signal power $A = h_1^2 P_1$ from User 1. -/
def sicLinearA (h1 P1 : ℝ) : ℝ := h1 ^ 2 * P1
/-- Definitional expansion of `sicLinearA`. -/
theorem sicLinearA_def (h1 P1 : ℝ) : sicLinearA h1 P1 = h1 ^ 2 * P1 := by rfl

/-- Received signal power $B = h_2^2 P_2$ from User 2. -/
def sicLinearB (h2 P2 : ℝ) : ℝ := h2 ^ 2 * P2
/-- Definitional expansion of `sicLinearB`. -/
theorem sicLinearB_def (h2 P2 : ℝ) : sicLinearB h2 P2 = h2 ^ 2 * P2 := by rfl

/-- Combined received signal power $C = A + B = h_1^2 P_1 + h_2^2 P_2$. -/
def sicLinearC (h1 h2 P1 P2 : ℝ) : ℝ := sicLinearA h1 P1 + sicLinearB h2 P2
/-- Definitional expansion of `sicLinearC`. -/
theorem sicLinearC_def (h1 h2 P1 P2 : ℝ) :
    sicLinearC h1 h2 P1 P2 = sicLinearA h1 P1 + sicLinearB h2 P2 := by rfl

/-- Discriminant quantity $\Delta$ appearing in the closed-form Branch-1 power-splitting
factor. -/
def sicLinearDelta (β η a A B Np : ℝ) : ℝ :=
  Np * Real.sqrt ((η * a * B - β * (A + B)) ^ 2 +
    η * a * (η * a * Np ^ 2 + 2 * η * a * Np * B + 2 * β * (A + B) * Np + 4 * β * B ^ 2))
/-- Definitional expansion of `sicLinearDelta`. -/
theorem sicLinearDelta_def (β η a A B Np : ℝ) :
    sicLinearDelta β η a A B Np =
      Np * Real.sqrt ((η * a * B - β * (A + B)) ^ 2 +
        η * a * (η * a * Np ^ 2 + 2 * η * a * Np * B + 2 * β * (A + B) * Np +
          4 * β * B ^ 2)) := by rfl

/-- Strict positivity of $\Delta$ when $\beta, \eta, a, A, B, N_p > 0$. -/
theorem sicLinearDelta_pos {β η a A B Np : ℝ} (hβ : 0 < β) (hη : 0 < η) (ha : 0 < a)
    (hA : 0 < A) (hB : 0 < B) (hNp : 0 < Np) : 0 < sicLinearDelta β η a A B Np := by
  rw [sicLinearDelta_def]; exact mul_pos hNp (Real.sqrt_pos.mpr (by positivity))

/-- Closed-form Branch-1 power-splitting factor $\tilde{\rho}$. -/
def sicLinearOptimalRho (β η a A B Np : ℝ) : ℝ :=
  (1 / 2) * (1 + (β * B ^ 2 + β * (A + B) * Np + η * a * Np ^ 2 -
    sicLinearDelta β η a A B Np) / (β * B ^ 2 + η * a * Np * B))
/-- Definitional expansion of `sicLinearOptimalRho`. -/
theorem sicLinearOptimalRho_def (β η a A B Np : ℝ) :
    sicLinearOptimalRho β η a A B Np =
      (1 / 2) * (1 + (β * B ^ 2 + β * (A + B) * Np + η * a * Np ^ 2 -
        sicLinearDelta β η a A B Np) / (β * B ^ 2 + η * a * Np * B)) := by rfl

/-- Lower feasibility threshold $\rho_2 = \frac{\beta B}{\beta B + \eta a N_p}$ for the
linear-EH exponential-cost Branch-1 region. -/
def sicLinearRho2 (β η a B Np : ℝ) : ℝ := β * B / (β * B + η * a * Np)
/-- Definitional expansion of `sicLinearRho2`. -/
theorem sicLinearRho2_def (β η a B Np : ℝ) :
    sicLinearRho2 β η a B Np = β * B / (β * B + η * a * Np) := by rfl

/-- Critical point $\rho_c = \frac{1}{2}(1 + \frac{\beta B^2 + \eta a N_p^2}{(\beta B +
\eta a N_p) B})$ of the Branch-1 sum-rate argument. -/
def sicLinearRhoC (β η a B Np : ℝ) : ℝ :=
  (1 / 2) * (1 + (β * B ^ 2 + η * a * Np ^ 2) / ((β * B + η * a * Np) * B))
/-- Definitional expansion of `sicLinearRhoC`. -/
theorem sicLinearRhoC_def (β η a B Np : ℝ) :
    sicLinearRhoC β η a B Np =
      (1 / 2) * (1 + (β * B ^ 2 + η * a * Np ^ 2) / ((β * B + η * a * Np) * B)) := by rfl

/-- Closed-form Branch-1 sum rate evaluated at `sicLinearOptimalRho`. -/
def sicLinearOptimalSumRate (β η a A B Nu Np : ℝ) : ℝ :=
  macRate ((1 - sicLinearOptimalRho β η a A B Np) * A /
    ((1 - sicLinearOptimalRho β η a A B Np) * Nu + Np)) +
  macRate ((1 - sicLinearOptimalRho β η a A B Np) * B / Np)
/-- Definitional expansion of `sicLinearOptimalSumRate`. -/
theorem sicLinearOptimalSumRate_def (β η a A B Nu Np : ℝ) :
    sicLinearOptimalSumRate β η a A B Nu Np =
      macRate ((1 - sicLinearOptimalRho β η a A B Np) * A /
        ((1 - sicLinearOptimalRho β η a A B Np) * Nu + Np)) +
      macRate ((1 - sicLinearOptimalRho β η a A B Np) * B / Np) := by rfl

/-- Quadratic feasibility polynomial governing whether the Branch-1 power-splitting factor
satisfies the User 1 rate bound. -/
def sicLinearQuad (β η a A B Np ρ : ℝ) : ℝ :=
  -B * (η * a * Np + β * B) * ρ ^ 2 +
    (η * a * Np * (B + Np) + β * (2 * B ^ 2 + (A + B) * Np)) * ρ -
    β * (B ^ 2 + A * Np + B * Np)
/-- Definitional expansion of `sicLinearQuad`. -/
theorem sicLinearQuad_def (β η a A B Np ρ : ℝ) :
    sicLinearQuad β η a A B Np ρ =
      -B * (η * a * Np + β * B) * ρ ^ 2 +
        (η * a * Np * (B + Np) + β * (2 * B ^ 2 + (A + B) * Np)) * ρ -
        β * (B ^ 2 + A * Np + B * Np) := by rfl

/-- Exact polynomial identity linking the cleared rational SINR inequality to `sicLinearQuad`. -/
theorem sicLinearQuad_eq_mul_sub (β η a A B Np ρ : ℝ) :
    sicLinearQuad β η a A B Np ρ =
      (η * ρ * a * Np - β * (1 - ρ) * B) * ((1 - ρ) * B + Np) - β * Np * (1 - ρ) * A := by
  rw [sicLinearQuad_def]; ring

private lemma sicLinearDelta_sq {β η a A B Np : ℝ} (hβ : 0 ≤ β) (hη : 0 ≤ η) (ha : 0 ≤ a)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hNp : 0 ≤ Np) :
    (sicLinearDelta β η a A B Np) ^ 2 = Np ^ 2 * ((η * a * B - β * (A + B)) ^ 2 +
      η * a * (η * a * Np ^ 2 + 2 * η * a * Np * B + 2 * β * (A + B) * Np + 4 * β * B ^ 2)) := by
  rw [sicLinearDelta_def, mul_pow, Real.sq_sqrt (by positivity)]

/-- Exact polynomial factorization of $\Delta^2 - (\beta (A + B) N_p)^2$. -/
theorem sicLinearDelta_sq_sub_sq {β η a A B Np : ℝ} (hβ : 0 ≤ β) (hη : 0 ≤ η) (ha : 0 ≤ a)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hNp : 0 ≤ Np) :
    (sicLinearDelta β η a A B Np) ^ 2 - (β * (A + B) * Np) ^ 2 =
      η * a * Np ^ 2 * (η * a * (B + Np) ^ 2 + 2 * β * ((A + B) * Np + B ^ 2 - A * B)) := by
  rw [sicLinearDelta_sq hβ hη ha hA hB hNp]; ring

/-- Necessary and sufficient condition for $\beta (A + B) N_p < \Delta$ on physical
channel and power parameters. -/
theorem sicLinearDelta_gt_beta_mul_C_mul_Np {β η h1 h2 P1 P2 Np : ℝ}
    (hβ : 0 < β) (hη : 0 < η) (hh1 : 0 < h1) (hh2 : 0 < h2) (hP1 : 0 < P1) (hP2 : 0 < P2)
    (hNp : 0 < Np) :
    let A := sicLinearA h1 P1
    let B := sicLinearB h2 P2
    let a := swiptTotalPower h1 h2 P1 P2 0
    2 * β * (A * B - B ^ 2 - (A + B) * Np) < η * a * (B + Np) ^ 2 →
      β * (A + B) * Np < sicLinearDelta β η a A B Np := by
  intro A B a hcond
  have hA : 0 < A := mul_pos (sq_pos_of_pos hh1) hP1
  have hB : 0 < B := mul_pos (sq_pos_of_pos hh2) hP2
  have ha : 0 < a := swiptTotalPower_pos hh1 hP1 (le_of_lt hP2) le_rfl
  have hdiff : 0 < (sicLinearDelta β η a A B Np) ^ 2 - (β * (A + B) * Np) ^ 2 := by
    rw [sicLinearDelta_sq_sub_sq (le_of_lt hβ) (le_of_lt hη) (le_of_lt ha) (le_of_lt hA)
      (le_of_lt hB) (le_of_lt hNp)]
    exact mul_pos (by positivity) (by linarith)
  nlinarith [sicLinearDelta_pos hβ hη ha hA hB hNp, show 0 ≤ β * (A + B) * Np by positivity]

/-- When $A \le B + N_p$ (including symmetric powers $A = B$), $\beta (A + B) N_p < \Delta$ holds
unconditionally for all positive parameters. -/
theorem sicLinearDelta_gt_beta_mul_C_mul_Np_of_le {β η h1 h2 P1 P2 Np : ℝ}
    (hβ : 0 < β) (hη : 0 < η) (hh1 : 0 < h1) (hh2 : 0 < h2) (hP1 : 0 < P1) (hP2 : 0 < P2)
    (hNp : 0 < Np) :
    let A := sicLinearA h1 P1
    let B := sicLinearB h2 P2
    let a := swiptTotalPower h1 h2 P1 P2 0
    A ≤ B + Np → β * (A + B) * Np < sicLinearDelta β η a A B Np := by
  intro A B a hAB
  refine sicLinearDelta_gt_beta_mul_C_mul_Np hβ hη hh1 hh2 hP1 hP2 hNp ?_
  have hA : 0 < A := mul_pos (sq_pos_of_pos hh1) hP1
  have hB : 0 < B := mul_pos (sq_pos_of_pos hh2) hP2
  have ha : 0 < a := swiptTotalPower_pos hh1 hP1 (le_of_lt hP2) le_rfl
  have h_neg : A * B - B ^ 2 - (A + B) * Np < 0 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hAB) (le_of_lt hB), mul_pos hA hNp]
  have h_mul : 2 * β * (A * B - B ^ 2 - (A + B) * Np) < 0 := mul_neg_of_pos_of_neg (by positivity)
    h_neg
  linarith [show 0 < η * a * (B + Np) ^ 2 by positivity]

/-- Exact equivalence between $\tilde{\rho} \le \rho_c$ (resp. $<$) and
$\beta (A + B) N_p \le \Delta$ (resp. $<$). -/
theorem sicLinearOptimalRho_le_sicLinearRhoC_iff {β η a A B Np : ℝ}
    (hβ : 0 < β) (hη : 0 < η) (ha : 0 < a) (hB : 0 < B) (hNp : 0 < Np) :
    (sicLinearOptimalRho β η a A B Np ≤ sicLinearRhoC β η a B Np ↔
        β * (A + B) * Np ≤ sicLinearDelta β η a A B Np) ∧
      (sicLinearOptimalRho β η a A B Np < sicLinearRhoC β η a B Np ↔
        β * (A + B) * Np < sicLinearDelta β η a A B Np) := by
  have hK : 0 < β * B ^ 2 + η * a * Np * B := by positivity
  have hdiff : sicLinearRhoC β η a B Np - sicLinearOptimalRho β η a A B Np =
      (sicLinearDelta β η a A B Np - β * (A + B) * Np) / (2 * (β * B ^ 2 + η * a * Np * B)) := by
    rw [sicLinearRhoC_def, sicLinearOptimalRho_def,
      show (β * B + η * a * Np) * B = β * B ^ 2 + η * a * Np * B by ring]
    field_simp [ne_of_gt hK]; ring
  have h2K : 0 < 2 * (β * B ^ 2 + η * a * Np * B) := by positivity
  constructor
  · rw [← sub_nonneg, hdiff, div_nonneg_iff]
    exact ⟨fun h ↦ by rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith,
           fun h ↦ Or.inl ⟨by linarith, le_of_lt h2K⟩⟩
  · rw [← sub_pos, hdiff, div_pos_iff]
    exact ⟨fun h ↦ by rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith,
           fun h ↦ Or.inl ⟨by linarith, h2K⟩⟩

/-- When $2 \beta (A B - B^2 - (A + B) N_p) < \eta a (B + N_p)^2$ on physical parameters,
$\tilde{\rho} < \rho_c$ (and in particular $\tilde{\rho} \le \rho_c$). -/
theorem sicLinearOptimalRho_le_sicLinearRhoC {β η h1 h2 P1 P2 Np : ℝ}
    (hβ : 0 < β) (hη : 0 < η) (hh1 : 0 < h1) (hh2 : 0 < h2) (hP1 : 0 < P1) (hP2 : 0 < P2)
    (hNp : 0 < Np) :
    let A := sicLinearA h1 P1
    let B := sicLinearB h2 P2
    let a := swiptTotalPower h1 h2 P1 P2 0
    2 * β * (A * B - B ^ 2 - (A + B) * Np) < η * a * (B + Np) ^ 2 →
      sicLinearOptimalRho β η a A B Np < sicLinearRhoC β η a B Np ∧
        sicLinearOptimalRho β η a A B Np ≤ sicLinearRhoC β η a B Np := by
  intro A B a hcond
  have hB : 0 < B := mul_pos (sq_pos_of_pos hh2) hP2
  have ha : 0 < a := swiptTotalPower_pos hh1 hP1 (le_of_lt hP2) le_rfl
  have hlt := (sicLinearOptimalRho_le_sicLinearRhoC_iff hβ hη ha hB hNp).2.mpr
    (sicLinearDelta_gt_beta_mul_C_mul_Np hβ hη hh1 hh2 hP1 hP2 hNp hcond)
  exact ⟨hlt, le_of_lt hlt⟩

private lemma sicLinearQuad_factor {β η a A B Np ρ : ℝ} (hβ : 0 < β) (hη : 0 < η) (ha : 0 < a)
    (hA : 0 < A) (hB : 0 < B) (hNp : 0 < Np) :
    2 * sicLinearQuad β η a A B Np ρ =
      (ρ - sicLinearOptimalRho β η a A B Np) *
        (η * a * Np * (B + Np) + β * (2 * B ^ 2 + (A + B) * Np) +
          sicLinearDelta β η a A B Np - 2 * (β * B ^ 2 + η * a * Np * B) * ρ) := by
  let K := β * B ^ 2 + η * a * Np * B
  let M := η * a * Np * (B + Np) + β * (2 * B ^ 2 + (A + B) * Np)
  let Δ := sicLinearDelta β η a A B Np
  have hK : 0 < K := by positivity
  have h2Kρ1 : 2 * K * sicLinearOptimalRho β η a A B Np = M - Δ := by
    dsimp [K, M, Δ]; rw [sicLinearOptimalRho_def]; field_simp [ne_of_gt hK]; ring
  have h_disc : -4 * K * sicLinearQuad β η a A B Np ρ = (2 * K * ρ - M) ^ 2 - Δ ^ 2 := by
    dsimp [K, M, Δ]
    rw [sicLinearQuad_def, sicLinearDelta_sq (le_of_lt hβ) (le_of_lt hη) (le_of_lt ha)
      (le_of_lt hA) (le_of_lt hB) (le_of_lt hNp)]
    ring
  apply mul_left_cancel₀ (ne_of_gt (show 0 < 2 * K by positivity))
  calc 2 * K * (2 * sicLinearQuad β η a A B Np ρ)
      = -(-4 * K * sicLinearQuad β η a A B Np ρ) := by ring
    _ = -((2 * K * ρ - M) ^ 2 - Δ ^ 2) := by rw [h_disc]
    _ = (2 * K * ρ - (M - Δ)) * (M + Δ - 2 * K * ρ) := by ring
    _ = (2 * K * ρ - 2 * K * sicLinearOptimalRho β η a A B Np) * (M + Δ - 2 * K * ρ) := by
        rw [h2Kρ1]
    _ = 2 * K * ((ρ - sicLinearOptimalRho β η a A B Np) * (M + Δ - 2 * K * ρ)) := by ring

/-- The closed-form power-splitting factor `sicLinearOptimalRho` is a root of
`sicLinearQuad`. -/
theorem sicLinearQuad_sicLinearOptimalRho {β η a A B Np : ℝ} (hβ : 0 < β) (hη : 0 < η)
    (ha : 0 < a) (hA : 0 < A) (hB : 0 < B) (hNp : 0 < Np) :
    sicLinearQuad β η a A B Np (sicLinearOptimalRho β η a A B Np) = 0 := by
  have h := sicLinearQuad_factor (ρ := sicLinearOptimalRho β η a A B Np) hβ hη ha hA hB hNp
  rw [sub_self, zero_mul] at h; linarith

/-- Equivalence between the quadratic feasibility inequality, the rational SINR inequality, and
$\rho \le \tilde{\rho}$ on $(-\infty, 1]$. -/
theorem sicLinearQuad_nonpos_iff {β η a A B Np ρ : ℝ} (hβ : 0 < β) (hη : 0 < η) (ha : 0 < a)
    (hA : 0 < A) (hB : 0 < B) (hNp : 0 < Np) (hρ1 : ρ ≤ 1) :
    (sicLinearQuad β η a A B Np ρ ≤ 0 ↔ ρ ≤ sicLinearOptimalRho β η a A B Np) ∧
      (sicLinearQuad β η a A B Np ρ < 0 ↔ ρ < sicLinearOptimalRho β η a A B Np) ∧
      (sicLinearQuad β η a A B Np ρ = 0 ↔ ρ = sicLinearOptimalRho β η a A B Np) ∧
      (η * ρ * a / β - (1 - ρ) * B / Np ≤ (1 - ρ) * A / ((1 - ρ) * B + Np) ↔
        sicLinearQuad β η a A B Np ρ ≤ 0) := by
  let K := β * B ^ 2 + η * a * Np * B
  let M := η * a * Np * (B + Np) + β * (2 * B ^ 2 + (A + B) * Np)
  let Δ := sicLinearDelta β η a A B Np
  have hK : 0 < K := by positivity
  have hΔ : 0 < Δ := sicLinearDelta_pos hβ hη ha hA hB hNp
  have hQ1 : 0 < sicLinearQuad β η a A B Np 1 := by
    rw [sicLinearQuad_def]
    have h1 : -B * (η * a * Np + β * B) * 1 ^ 2 +
        (η * a * Np * (B + Np) + β * (2 * B ^ 2 + (A + B) * Np)) * 1 -
        β * (B ^ 2 + A * Np + B * Np) = η * a * Np ^ 2 := by ring
    rw [h1]; positivity
  have h_disc1 : (2 * K - M) ^ 2 < Δ ^ 2 := by
    have hd : -4 * K * sicLinearQuad β η a A B Np 1 = (2 * K - M) ^ 2 - Δ ^ 2 := by
      dsimp [K, M, Δ]
      rw [sicLinearQuad_def, sicLinearDelta_sq (le_of_lt hβ) (le_of_lt hη) (le_of_lt ha)
        (le_of_lt hA) (le_of_lt hB) (le_of_lt hNp)]
      ring
    nlinarith
  have h_second_1 : 0 < M + Δ - 2 * K := by
    have hsq : |2 * K - M| ^ 2 < |Δ| ^ 2 := by simpa [sq_abs] using h_disc1
    have habs : |2 * K - M| < Δ := by simpa [abs_of_pos hΔ] using sq_lt_sq.mp hsq
    linarith [(abs_lt.mp habs).2]
  have h_second : 0 < M + Δ - 2 * K * ρ := by nlinarith
  have hfac := sicLinearQuad_factor (ρ := ρ) hβ hη ha hA hB hNp
  have h_le : sicLinearQuad β η a A B Np ρ ≤ 0 ↔ ρ ≤ sicLinearOptimalRho β η a A B Np :=
    ⟨fun h ↦ by linarith [nonpos_of_mul_nonpos_left (by linarith :
        (ρ - sicLinearOptimalRho β η a A B Np) * (M + Δ - 2 * K * ρ) ≤ 0) h_second],
     fun h ↦ by linarith [(mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
        (le_of_lt h_second))]⟩
  have h_lt : sicLinearQuad β η a A B Np ρ < 0 ↔ ρ < sicLinearOptimalRho β η a A B Np :=
    ⟨fun h ↦ by linarith [neg_of_mul_neg_left (by linarith :
        (ρ - sicLinearOptimalRho β η a A B Np) * (M + Δ - 2 * K * ρ) < 0) (le_of_lt h_second)],
     fun h ↦ by linarith [mul_neg_of_neg_of_pos (sub_neg.mpr h) h_second]⟩
  have h_eq : sicLinearQuad β η a A B Np ρ = 0 ↔ ρ = sicLinearOptimalRho β η a A B Np :=
    ⟨fun h ↦ le_antisymm (h_le.mp (le_of_eq h)) (not_lt.mp (by rw [← h_lt]; linarith)),
     by rintro rfl; exact sicLinearQuad_sicLinearOptimalRho hβ hη ha hA hB hNp⟩
  have h_rat : η * ρ * a / β - (1 - ρ) * B / Np ≤ (1 - ρ) * A / ((1 - ρ) * B + Np) ↔
      sicLinearQuad β η a A B Np ρ ≤ 0 := by
    have hden : 0 < (1 - ρ) * B + Np := by have := sub_nonneg.mpr hρ1; positivity
    have hprod_pos : 0 < β * Np * ((1 - ρ) * B + Np) := by positivity
    have hid : ((η * ρ * a / β - (1 - ρ) * B / Np) - (1 - ρ) * A / ((1 - ρ) * B + Np)) *
        (β * Np * ((1 - ρ) * B + Np)) = sicLinearQuad β η a A B Np ρ := by
      rw [sicLinearQuad_eq_mul_sub]; field_simp [ne_of_gt hβ, ne_of_gt hNp, ne_of_gt hden]
    rw [← sub_nonpos, ← hid]
    exact ⟨fun h ↦ mul_nonpos_of_nonpos_of_nonneg h (le_of_lt hprod_pos),
      fun h ↦ nonpos_of_mul_nonpos_left h hprod_pos⟩
  exact ⟨h_le, h_lt, h_eq, h_rat⟩

/-- Unconditional strict ordering $0 < \rho_2 < \tilde{\rho} < 1$ for all positive parameters. -/
theorem sicLinearRho2_lt_sicLinearOptimalRho {β η a A B Np : ℝ} (hβ : 0 < β) (hη : 0 < η)
    (ha : 0 < a) (hA : 0 < A) (hB : 0 < B) (hNp : 0 < Np) :
    0 < sicLinearRho2 β η a B Np ∧
      sicLinearRho2 β η a B Np < sicLinearOptimalRho β η a A B Np ∧
      sicLinearOptimalRho β η a A B Np < 1 := by
  have hden2 : 0 < β * B + η * a * Np := by positivity
  have hρ2_pos : 0 < sicLinearRho2 β η a B Np := by rw [sicLinearRho2_def]; positivity
  have h1_sub_ρ2 : 1 - sicLinearRho2 β η a B Np = η * a * Np / (β * B + η * a * Np) := by
    rw [sicLinearRho2_def]; field_simp [ne_of_gt hden2]; ring
  have hρ2_lt1 : sicLinearRho2 β η a B Np < 1 := by rw [← sub_pos, h1_sub_ρ2]; positivity
  have hQ_ρ2 : sicLinearQuad β η a A B Np (sicLinearRho2 β η a B Np) < 0 := by
    rw [sicLinearQuad_eq_mul_sub]
    have h_zero : η * sicLinearRho2 β η a B Np * a * Np -
        β * (1 - sicLinearRho2 β η a B Np) * B = 0 := by
      rw [h1_sub_ρ2, sicLinearRho2_def]; field_simp [ne_of_gt hden2]; ring
    rw [h_zero, zero_mul, zero_sub, neg_lt_zero]; have := sub_pos.mpr hρ2_lt1; positivity
  have hρ2_lt_ρ1 := ((sicLinearQuad_nonpos_iff hβ hη ha hA hB hNp (le_of_lt hρ2_lt1)).2.1).mp
    hQ_ρ2
  have hρ1_lt1 : sicLinearOptimalRho β η a A B Np < 1 := by
    by_contra hge
    have hQ1_le := ((sicLinearQuad_nonpos_iff hβ hη ha hA hB hNp le_rfl).1).mpr (not_lt.mp hge)
    have hQ1_eq : sicLinearQuad β η a A B Np 1 = η * a * Np ^ 2 := by
      rw [sicLinearQuad_eq_mul_sub]; ring
    have hQ1_pos : 0 < sicLinearQuad β η a A B Np 1 := by rw [hQ1_eq]; positivity
    linarith
  exact ⟨hρ2_pos, hρ2_lt_ρ1, hρ1_lt1⟩

/-- Equivalence of the lower energy-harvesting threshold $\rho_2 \le \rho$ with
$\varphi(R_2) \le P_{\mathrm{EH}}$ on Branch 1. -/
theorem sicLinearRho2_le_iff {β η a B Np ρ : ℝ} (hβ : 0 < β) (hη : 0 < η) (ha : 0 < a)
    (hB : 0 < B) (hNp : 0 < Np) :
    β * (1 - ρ) * B / Np ≤ η * ρ * a ↔ sicLinearRho2 β η a B Np ≤ ρ := by
  have hden : 0 < β * B + η * a * Np := by positivity
  rw [sicLinearRho2_def, div_le_iff₀ hNp, div_le_iff₀ hden]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### Sum-Rate Logarithm Arguments, Printed Discrepancy, and Branch-1 Global Optimality -/

/-- Branch-1 combined logarithm argument
$(1 + \frac{\eta \rho a}{\beta} - \frac{(1-\rho) B}{N_p})(1 + \frac{(1-\rho) B}{N_p})$. -/
def sicLinearSumRateArg (β η a B Np ρ : ℝ) : ℝ :=
  (1 + η * ρ * a / β - (1 - ρ) * B / Np) * (1 + (1 - ρ) * B / Np)
/-- Definitional expansion of `sicLinearSumRateArg`. -/
theorem sicLinearSumRateArg_def (β η a B Np ρ : ℝ) :
    sicLinearSumRateArg β η a B Np ρ =
      (1 + η * ρ * a / β - (1 - ρ) * B / Np) * (1 + (1 - ρ) * B / Np) := by rfl

/-- Printed expansion of the Branch-1 combined logarithm argument, which omits a factor of $\rho$
in the third numerator term. -/
def sicLinearSumRateArgPrinted (β η a B Np ρ : ℝ) : ℝ :=
  1 + η * ρ * a / β + η * a * B * (1 - ρ) / (β * Np) - (1 - ρ) ^ 2 * B ^ 2 / Np ^ 2
/-- Definitional expansion of `sicLinearSumRateArgPrinted`. -/
theorem sicLinearSumRateArgPrinted_def (β η a B Np ρ : ℝ) :
    sicLinearSumRateArgPrinted β η a B Np ρ =
      1 + η * ρ * a / β + η * a * B * (1 - ρ) / (β * Np) -
        (1 - ρ) ^ 2 * B ^ 2 / Np ^ 2 := by rfl

/-- Exact algebraic expansion of `sicLinearSumRateArg` and exact difference against
`sicLinearSumRateArgPrinted` caused by the missing $\rho$ factor. -/
theorem sicLinearSumRateArg_eq_and_printed_sub (β η a B Np ρ : ℝ)
    (hβ : β ≠ 0) (hNp : Np ≠ 0) :
    sicLinearSumRateArg β η a B Np ρ =
        1 + η * ρ * a / β + η * a * B * ρ * (1 - ρ) / (β * Np) -
          (1 - ρ) ^ 2 * B ^ 2 / Np ^ 2 ∧
      sicLinearSumRateArgPrinted β η a B Np ρ - sicLinearSumRateArg β η a B Np ρ =
        η * a * B * (1 - ρ) ^ 2 / (β * Np) := by
  rw [sicLinearSumRateArg_def, sicLinearSumRateArgPrinted_def]
  constructor <;> (field_simp [hβ, hNp]; ring)

/-- Strict monotonicity of the true Branch-1 logarithm argument `sicLinearSumRateArg` on
$(-\infty, \rho_c]$. -/
theorem sicLinearSumRateArg_strictMonoOn_Iic {β η a B Np : ℝ} (hβ : 0 < β) (hη : 0 < η)
    (ha : 0 < a) (hB : 0 < B) (hNp : 0 < Np) :
    StrictMonoOn (sicLinearSumRateArg β η a B Np) (Set.Iic (sicLinearRhoC β η a B Np)) := by
  intro x hx y hy hxy
  rw [Set.mem_Iic] at hx hy; rw [sicLinearSumRateArg_def, sicLinearSumRateArg_def, ← sub_pos]
  have hden : 0 < (β * B + η * a * Np) * B := by positivity
  have hdiff : (1 + η * y * a / β - (1 - y) * B / Np) * (1 + (1 - y) * B / Np) -
      (1 + η * x * a / β - (1 - x) * B / Np) * (1 + (1 - x) * B / Np) =
      (B * (β * B + η * a * Np) / (β * Np ^ 2)) * (y - x) *
        (2 * sicLinearRhoC β η a B Np - (x + y)) := by
    rw [sicLinearRhoC_def]; field_simp [ne_of_gt hβ, ne_of_gt hNp, ne_of_gt hden]; ring
  rw [hdiff]; exact mul_pos (mul_pos (by positivity) (sub_pos.mpr hxy)) (by linarith)

/-- Global optimality of `sicLinearOptimalRho` over Branch 1 in the linear EH and exponential
decoding-cost regime when $\beta (A + B) N_p \le \Delta$. -/
theorem sicLinearOptimal_branch1_global_max {β η h1 h2 P1 P2 Np : ℝ}
    (hβ : 0 < β) (hη : 0 < η) (hh1 : 0 < h1) (hh2 : 0 < h2)
    (hP1 : 0 < P1) (hP2 : 0 < P2) (hNp : 0 < Np) :
    let A := sicLinearA h1 P1
    let B := sicLinearB h2 P2
    let a := swiptTotalPower h1 h2 P1 P2 0
    let ρ1 := sicLinearOptimalRho β η a A B Np
    let R1 := sicG2 h1 h2 P1 P2 0 Np (1 - ρ1)
    let R2 := sicG1 h2 P2 0 Np (1 - ρ1)
    0 < ρ1 ∧ ρ1 < 1 ∧
    IsSicAchievableAt (expCost β) (linearEH η) h1 h2 P1 P2 0 Np ρ1 R1 R2 ∧
    expCost β R1 + expCost β R2 = linearEH η (ρ1 * a) ∧
    R1 + R2 = sicLinearOptimalSumRate β η a A B B Np ∧
    (β * (A + B) * Np ≤ sicLinearDelta β η a A B Np →
      ∀ ρ R1' R2',
        IsSicAchievableAt (expCost β) (linearEH η) h1 h2 P1 P2 0 Np ρ R1' R2' →
        R2' = sicG1 h2 P2 0 Np (1 - ρ) →
        R1' + R2' ≤ R1 + R2 ∧ (R1' + R2' = R1 + R2 → ρ = ρ1 ∧ R1' = R1 ∧ R2' = R2)) := by
  intro A B a ρ1 R1 R2
  have hA : 0 < A := mul_pos (sq_pos_of_pos hh1) hP1
  have hB : 0 < B := mul_pos (sq_pos_of_pos hh2) hP2
  have ha : 0 < a := swiptTotalPower_pos hh1 hP1 (le_of_lt hP2) le_rfl
  have hNu0 : sicNu h2 P2 0 = B := by dsimp [B]; rw [sicNu_def, sicLinearB_def, add_zero]
  rcases sicLinearRho2_lt_sicLinearOptimalRho (A := A) hβ hη ha hA hB hNp with
    ⟨hρ2_pos, hρ2_lt_ρ1, hρ1_lt1⟩
  have hρ1_pos : 0 < ρ1 := lt_trans hρ2_pos hρ2_lt_ρ1
  have h1_ρ1 : 0 < 1 - ρ1 := sub_pos.mpr hρ1_lt1
  have hQ_ρ1 := sicLinearQuad_sicLinearOptimalRho hβ hη ha hA hB hNp
  have hden_ρ1 : 0 < (1 - ρ1) * B + Np := by positivity
  have h_bal_ρ1 : η * ρ1 * a / β - (1 - ρ1) * B / Np =
      (1 - ρ1) * A / ((1 - ρ1) * B + Np) := by
    rw [sicLinearQuad_eq_mul_sub] at hQ_ρ1
    have hmul : ((η * ρ1 * a / β - (1 - ρ1) * B / Np) - (1 - ρ1) * A / ((1 - ρ1) * B + Np)) *
        (β * Np * ((1 - ρ1) * B + Np)) = 0 := by
      calc ((η * ρ1 * a / β - (1 - ρ1) * B / Np) - (1 - ρ1) * A / ((1 - ρ1) * B + Np)) *
            (β * Np * ((1 - ρ1) * B + Np))
          = (η * ρ1 * a * Np - β * (1 - ρ1) * B) * ((1 - ρ1) * B + Np) -
              β * Np * (1 - ρ1) * A := by
              field_simp [ne_of_gt hβ, ne_of_gt hNp, ne_of_gt hden_ρ1]
        _ = 0 := hQ_ρ1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (by positivity))
  have hR1_eq : R1 = macRate ((1 - ρ1) * A / ((1 - ρ1) * B + Np)) := by
    dsimp [R1, A]; rw [sicG2_def, hNu0, sicLinearA_def]
  have hR2_eq : R2 = macRate ((1 - ρ1) * B / Np) := by
    dsimp [R2, B]; rw [sicG1_def, mul_zero, zero_add, sicLinearB_def]
  have hsnr1_ρ1 : 0 ≤ (1 - ρ1) * A / ((1 - ρ1) * B + Np) := by positivity
  have hsnr2_ρ1 : 0 ≤ (1 - ρ1) * B / Np := by positivity
  have h18_eq : expCost β R1 + expCost β R2 = linearEH η (ρ1 * a) := by
    rw [hR1_eq, hR2_eq, expCost_macRate (by linarith), expCost_macRate (by linarith),
      linearEH_def, ← h_bal_ρ1]
    field_simp [ne_of_gt hβ]; ring
  have hAch1 : IsSicAchievableAt (expCost β) (linearEH η) h1 h2 P1 P2 0 Np ρ1 R1 R2 := by
    rw [isSicAchievableAt_iff]
    exact ⟨le_of_lt hρ1_pos, le_of_lt hρ1_lt1, sicG2_nonneg (le_of_lt hP1) (le_of_lt hP2) le_rfl
      hNp (le_of_lt h1_ρ1), sicG1_nonneg (le_of_lt hP2) le_rfl hNp (le_of_lt h1_ρ1), le_rfl,
      le_rfl, le_of_eq h18_eq⟩
  have hSum_eq : R1 + R2 = sicLinearOptimalSumRate β η a A B B Np := by
    rw [sicLinearOptimalSumRate_def, hR1_eq, hR2_eq]
  refine ⟨hρ1_pos, hρ1_lt1, hAch1, h18_eq, hSum_eq, fun hΔ_le ρ R1' R2' hAch' hR2'_eq ↦ ?_⟩
  rw [isSicAchievableAt_iff] at hAch'
  rcases hAch' with ⟨hρ0, hρ_le1, hR1'_nonneg, _, h16', _, h18'⟩
  have h1_ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ_le1
  have hsnr2_ρ : 0 ≤ (1 - ρ) * B / Np := by positivity
  have hR2'_rw : R2' = macRate ((1 - ρ) * B / Np) := by
    dsimp [B]; rw [hR2'_eq, sicG1_def, mul_zero, zero_add, sicLinearB_def]
  have hφR2' : expCost β R2' = β * ((1 - ρ) * B / Np) := by
    rw [hR2'_rw, expCost_macRate (by linarith)]
  have h1_rpow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * R1') := Real.one_le_rpow (by norm_num) (by linarith)
  have hφ_le : (2 : ℝ) ^ (2 * R1') - 1 ≤ η * ρ * a / β - (1 - ρ) * B / Np := by
    rw [le_sub_iff_add_le, le_div_iff₀ hβ]
    have h_lin : ((2 : ℝ) ^ (2 * R1') - 1 + (1 - ρ) * B / Np) * β =
        expCost β R1' + expCost β R2' := by rw [expCost_def, hφR2']; ring
    have h_rhs : η * ρ * a = linearEH η (ρ * swiptTotalPower h1 h2 P1 P2 0) := by
      dsimp [a]; rw [linearEH_def]; ring
    linarith
  have hu_ρ : 0 ≤ η * ρ * a / β - (1 - ρ) * B / Np := by linarith
  have hR1'_le_eh : R1' ≤ macRate (η * ρ * a / β - (1 - ρ) * B / Np) := by
    rw [← macRate_rpow_two_sub_one R1']
    exact (macRate_le_macRate_iff (by linarith) (by linarith)).mpr hφ_le
  have hρ1_le_ρc : ρ1 ≤ sicLinearRhoC β η a B Np :=
    ((sicLinearOptimalRho_le_sicLinearRhoC_iff hβ hη ha hB hNp).1).mpr hΔ_le
  by_cases hρ_le_ρ1 : ρ ≤ ρ1
  · have h_arg_le : sicLinearSumRateArg β η a B Np ρ ≤ sicLinearSumRateArg β η a B Np ρ1 :=
      (sicLinearSumRateArg_strictMonoOn_Iic hβ hη ha hB hNp).monotoneOn
        (Set.mem_Iic.mpr (le_trans hρ_le_ρ1 hρ1_le_ρc)) (Set.mem_Iic.mpr hρ1_le_ρc) hρ_le_ρ1
    have h_sum_ρ : macRate (η * ρ * a / β - (1 - ρ) * B / Np) + R2' =
        macRate (sicLinearSumRateArg β η a B Np ρ - 1) := by
      rw [hR2'_rw, macRate_add (by linarith) (by linarith), sicLinearSumRateArg_def]
      congr 1; ring
    have h_sum_ρ1 : R1 + R2 = macRate (sicLinearSumRateArg β η a B Np ρ1 - 1) := by
      rw [hR1_eq, hR2_eq, ← h_bal_ρ1, macRate_add (by linarith) (by linarith),
        sicLinearSumRateArg_def]
      congr 1; ring
    have h_arg_pos_ρ : 1 ≤ sicLinearSumRateArg β η a B Np ρ := by
      rw [sicLinearSumRateArg_def]
      exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have h_arg_pos_ρ1 : 1 ≤ sicLinearSumRateArg β η a B Np ρ1 := le_trans h_arg_pos_ρ h_arg_le
    have h_rate_le : macRate (sicLinearSumRateArg β η a B Np ρ - 1) ≤
        macRate (sicLinearSumRateArg β η a B Np ρ1 - 1) :=
      (macRate_le_macRate_iff (by linarith) (by linarith)).mpr (by linarith)
    refine ⟨by linarith, fun h_eq ↦ ?_⟩
    have h_arg_eq : sicLinearSumRateArg β η a B Np ρ = sicLinearSumRateArg β η a B Np ρ1 := by
      linarith [(macRate_eq_macRate_iff (by linarith) (by linarith)).mp
        (by linarith : macRate (sicLinearSumRateArg β η a B Np ρ - 1) =
          macRate (sicLinearSumRateArg β η a B Np ρ1 - 1))]
    have hρ_eq : ρ = ρ1 := by
      by_contra hne
      linarith [sicLinearSumRateArg_strictMonoOn_Iic hβ hη ha hB hNp
        (Set.mem_Iic.mpr (le_trans hρ_le_ρ1 hρ1_le_ρc)) (Set.mem_Iic.mpr hρ1_le_ρc)
        (lt_of_le_of_ne hρ_le_ρ1 hne)]
    subst hρ_eq; exact ⟨rfl, by linarith, by rw [hR2'_eq]⟩
  · have h1_ρ_lt : 1 - ρ < 1 - ρ1 := by linarith [not_le.mp hρ_le_ρ1]
    have hR1'_lt : R1' < R1 := lt_of_le_of_lt h16' (sicG2_strictMonoOn_Ici hh1 hP1 (le_of_lt hP2)
      le_rfl hNp (Set.mem_Ici.mpr h1_ρ) (Set.mem_Ici.mpr (le_of_lt h1_ρ1)) h1_ρ_lt)
    have hR2'_lt : R2' < R2 := by
      rw [hR2'_eq]
      exact sicG1_strictMonoOn_Ici hh2 hP2 le_rfl hNp (Set.mem_Ici.mpr h1_ρ)
        (Set.mem_Ici.mpr (le_of_lt h1_ρ1)) h1_ρ_lt
    exact ⟨by linarith, fun h_eq ↦ by linarith⟩

/-! ### Explicit Counterexamples and Errata Witnesses -/

/-- Counterexample showing that `sicLinearOptimalSumRate` is not a global maximum of the SIC
sum-rate problem on Branch 2 even when all standing assumptions ($0 < h_2 < h_1$,
$0 < \eta \le 1$, and $\beta (A + B) N_p < \Delta$) hold. -/
theorem sicLinearOptimal_not_global_max_on_branch2_counterexample :
    let h1 : ℝ := 5; let h2 : ℝ := 49 / 10; let β : ℝ := 20; let η : ℝ := 1 / 2
    let A := sicLinearA h1 1; let B := sicLinearB h2 1
    let a := swiptTotalPower h1 h2 1 1 0
    let ρ' : ℝ := 9656 / 10000
    let R1' : ℝ := macRate (107500 / 228243)
    let R2' : ℝ := macRate (812673064201 / 1141215000000)
    0 < h2 ∧ h2 < h1 ∧ 0 < η ∧ η ≤ 1 ∧
    A = 25 ∧ B = 2401 / 100 ∧ a = 4901 / 100 ∧
    β * (A + B) * 1 < sicLinearDelta β η a A B 1 ∧
    sicLinearOptimalRho β η a A B 1 < sicLinearRhoC β η a B 1 ∧
    IsSicAchievableAt (expCost β) (linearEH η) h1 h2 1 1 0 1 ρ' R1' R2' ∧
    R1' = sicG2 h1 h2 1 1 0 1 (1 - ρ') ∧
    expCost β R1' + expCost β R2' = linearEH η (ρ' * a) ∧
    sicLinearOptimalSumRate β η a A B B 1 < R1' + R2' := by
  intro h1 h2 β η A B a ρ' R1' R2'
  have hA : A = 25 := by dsimp [A, h1]; rw [sicLinearA_def]; norm_num
  have hB : B = 2401 / 100 := by dsimp [B, h2]; rw [sicLinearB_def]; norm_num
  have ha : a = 4901 / 100 := by dsimp [a, h1, h2]; rw [swiptTotalPower_def]; norm_num
  have hΔ_gt : β * (A + B) * 1 < sicLinearDelta β η a A B 1 := by
    refine sicLinearDelta_gt_beta_mul_C_mul_Np (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    dsimp [A, B, a, β, η, h1, h2]
    rw [sicLinearA_def, sicLinearB_def, swiptTotalPower_def]; norm_num
  have hρ1_lt_ρc : sicLinearOptimalRho β η a A B 1 < sicLinearRhoC β η a B 1 :=
    (sicLinearOptimalRho_le_sicLinearRhoC_iff (by norm_num) (by norm_num) (by rw [ha]; norm_num)
      (by rw [hB]; norm_num) (by norm_num)).2.mpr hΔ_gt
  have hR1'_eq : R1' = sicG2 h1 h2 1 1 0 1 (1 - ρ') := by
    dsimp [R1', ρ', h1, h2]; rw [sicG2_def, sicNu_def]; congr 1; norm_num
  have hR2'_le : R2' ≤ sicG1 h2 1 0 1 (1 - ρ') := by
    dsimp [R2', ρ', h2]; rw [sicG1_def]
    exact (macRate_le_macRate_iff (by norm_num) (by norm_num)).mpr (by norm_num)
  have h18_eq : expCost β R1' + expCost β R2' = linearEH η (ρ' * a) := by
    dsimp [R1', R2', ρ', β, η]
    rw [ha, expCost_macRate (by norm_num), expCost_macRate (by norm_num), linearEH_def]; norm_num
  have hAch' : IsSicAchievableAt (expCost β) (linearEH η) h1 h2 1 1 0 1 ρ' R1' R2' := by
    rw [isSicAchievableAt_iff]
    exact ⟨by dsimp [ρ']; norm_num, by dsimp [ρ']; norm_num,
      by dsimp [R1']; exact macRate_nonneg (by norm_num),
      by dsimp [R2']; exact macRate_nonneg (by norm_num),
      le_of_eq hR1'_eq, hR2'_le, le_of_eq h18_eq⟩
  have hΔ_lt : sicLinearDelta β η a A B 1 < 1167 := by
    rw [sicLinearDelta_def, hA, hB, ha, one_mul]
    exact Real.sqrt_lt' (by norm_num) |>.mpr (by dsimp [β, η]; norm_num)
  have hρ1_gt : (67100783 / 69245526 : ℝ) < sicLinearOptimalRho β η a A B 1 := by
    rw [sicLinearOptimalRho_def, hA, hB, ha]; dsimp [β, η]
    have hX : (20 * (2401 / 100) ^ 2 + 20 * (25 + 2401 / 100) * 1 +
        1 / 2 * (4901 / 100) * 1 ^ 2 : ℝ) = 12534307 / 1000 := by norm_num
    have hY : (20 * (2401 / 100) ^ 2 + 1 / 2 * (4901 / 100) * 1 * (2401 / 100) : ℝ) =
        242359341 / 20000 := by norm_num
    have h_eq : (67100783 / 69245526 : ℝ) =
        1 / 2 * (1 + (12534307 / 1000 - 1167) / (242359341 / 20000)) := by norm_num
    rw [hX, hY, h_eq]
    have hΔ_lt' : sicLinearDelta 20 (1 / 2) (4901 / 100) 25 (2401 / 100) 1 < 1167 := by
      dsimp [β, η] at hΔ_lt
      rwa [hA, hB, ha] at hΔ_lt
    gcongr
  have hρ1_lt1 : sicLinearOptimalRho β η a A B 1 < 1 :=
    (sicLinearRho2_lt_sicLinearOptimalRho (by norm_num) (by norm_num) (by rw [ha]; norm_num)
      (by rw [hA]; norm_num) (by rw [hB]; norm_num) (by norm_num)).2.2
  have h_sum_opt_lt : sicLinearOptimalSumRate β η a A B B 1 < R1' + R2' := by
    let ρ1 := sicLinearOptimalRho β η a A B 1
    have h1ρ1 : 0 < 1 - ρ1 := sub_pos.mpr hρ1_lt1
    have hu : 0 ≤ (1 - ρ1) * A / ((1 - ρ1) * B + 1) := by rw [hA, hB]; positivity
    have hv : 0 ≤ (1 - ρ1) * B / 1 := by rw [hB]; positivity
    have hden : 0 < (1 - ρ1) * B + 1 := by rw [hB]; positivity
    have hsum_id : sicLinearOptimalSumRate β η a A B B 1 = macRate ((1 - ρ1) * (A + B)) := by
      rw [sicLinearOptimalSumRate_def, macRate_add (by linarith) (by linarith)]
      congr 1; field_simp [ne_of_gt hden]; ring
    have h_prod_lt : (1 - ρ1) * (A + B) <
        107500 / 228243 + 812673064201 / 1141215000000 +
          (107500 / 228243) * (812673064201 / 1141215000000) := by
      rw [hA, hB]; linarith
    have hpos_prod : 0 < (1 - ρ1) * (A + B) := by rw [hA, hB]; positivity
    rw [hsum_id]; dsimp [R1', R2']; rw [macRate_add (by norm_num) (by norm_num)]
    exact (macRate_lt_macRate_iff (by linarith) (by norm_num)).mpr h_prod_lt
  exact ⟨by dsimp [h2]; norm_num, by dsimp [h1, h2]; norm_num, by dsimp [η]; norm_num,
    by dsimp [η]; norm_num, hA, hB, ha, hΔ_gt, hρ1_lt_ρc, hAch', hR1'_eq, h18_eq, h_sum_opt_lt⟩

/-- Concrete parameter witness where $2 \beta (A B - B^2 - (A + B) N_p) > \eta a (B + N_p)^2$,
so $\Delta < \beta (A + B) N_p$ and the closed-form Branch-1 point exceeds $\rho_c$. -/
theorem sicLinear_eq64_failure_example :
    let h1 := Real.sqrt 10; let h2 := Real.sqrt 2; let β : ℝ := 10; let η : ℝ := 1 / 5
    let A := sicLinearA h1 1; let B := sicLinearB h2 1
    let a := swiptTotalPower h1 h2 1 1 0
    0 < h2 ∧ h2 < h1 ∧ 0 < η ∧ η ≤ 1 ∧
    A = 10 ∧ B = 2 ∧ a = 12 ∧
    sicLinearDelta β η a A B 1 < β * (A + B) * 1 ∧
    sicLinearRhoC β η a B 1 < sicLinearOptimalRho β η a A B 1 := by
  intro h1 h2 β η A B a
  have hsq10 : (Real.sqrt 10) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hA : A = 10 := by dsimp [A, h1]; rw [sicLinearA_def, hsq10]; ring
  have hB : B = 2 := by dsimp [B, h2]; rw [sicLinearB_def, hsq2]; ring
  have ha : a = 12 := by dsimp [a, h1, h2]; rw [swiptTotalPower_def, hsq10, hsq2]; ring
  have hΔ_lt : sicLinearDelta β η a A B 1 < β * (A + B) * 1 := by
    rw [sicLinearDelta_def, hA, hB, ha, one_mul]
    have hlt : Real.sqrt (((1 / 5 : ℝ) * 12 * 2 - 10 * (10 + 2)) ^ 2 +
        (1 / 5 : ℝ) * 12 * ((1 / 5 : ℝ) * 12 * 1 ^ 2 + 2 * (1 / 5 : ℝ) * 12 * 1 * 2 +
          2 * 10 * (10 + 2) * 1 + 4 * 10 * 2 ^ 2)) < 120 :=
      Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    dsimp [β, η]; linarith
  have hρc_lt : sicLinearRhoC β η a B 1 < sicLinearOptimalRho β η a A B 1 := by
    by_contra hle
    have h1 := ((sicLinearOptimalRho_le_sicLinearRhoC_iff (by norm_num) (by norm_num)
      (by rw [ha]; norm_num) (by rw [hB]; norm_num) (by norm_num)).1).mp (not_lt.mp hle)
    linarith
  exact ⟨Real.sqrt_pos.mpr (by norm_num), Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
    by dsimp [η]; norm_num, by dsimp [η]; norm_num, hA, hB, ha, hΔ_lt, hρc_lt⟩

/-- Concrete parameter witness under $0 < h_2 < h_1$ and $0 < \eta \le 1$ demonstrating that the
printed logarithm argument `sicLinearSumRateArgPrinted` disagrees with the true Branch-1 product
`sicLinearSumRateArg` due to the missing factor of $\rho$. -/
theorem sicLinearSumRateArgPrinted_ne_sicLinearSumRateArg_example :
    let h1 : ℝ := 2; let h2 : ℝ := 1; let β : ℝ := 1; let η : ℝ := 1 / 2
    let A := sicLinearA h1 1; let B := sicLinearB h2 1
    let a := swiptTotalPower h1 h2 1 1 0
    0 < h2 ∧ h2 < h1 ∧ 0 < η ∧ η ≤ 1 ∧
    A = 4 ∧ B = 1 ∧ a = 5 ∧
    sicLinearSumRateArg β η a B 1 (1 / 2) = 21 / 8 ∧
    sicLinearSumRateArgPrinted β η a B 1 (1 / 2) = 13 / 4 ∧
    sicLinearSumRateArgPrinted β η a B 1 (1 / 2) ≠
      sicLinearSumRateArg β η a B 1 (1 / 2) := by
  intro h1 h2 β η A B a
  have hA : A = 4 := by dsimp [A, h1]; rw [sicLinearA_def]; norm_num
  have hB : B = 1 := by dsimp [B, h2]; rw [sicLinearB_def]; norm_num
  have ha : a = 5 := by dsimp [a, h1, h2]; rw [swiptTotalPower_def]; norm_num
  refine ⟨by dsimp [h2]; norm_num, by dsimp [h1, h2]; norm_num, by dsimp [η]; norm_num,
    by dsimp [η]; norm_num, hA, hB, ha, ?_, ?_, ?_⟩
  · dsimp [β, η]; rw [ha, hB, sicLinearSumRateArg_def]; norm_num
  · dsimp [β, η]; rw [ha, hB, sicLinearSumRateArgPrinted_def]; norm_num
  · dsimp [β, η]; rw [ha, hB, sicLinearSumRateArgPrinted_def, sicLinearSumRateArg_def]; norm_num

end Papers.arxiv_2111_06444
