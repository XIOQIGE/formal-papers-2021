module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Eugeniy V. Chizhonkov,
   "Stabilization and blow-up in the relativistic model of cold collisional plasma",
   arXiv:2103.11685, https://arxiv.org/abs/2103.11685, DOI:
   https://doi.org/10.1007/s00033-021-01615-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11685.Characteristics

/-!
# Chaplygin Phase-Plane Limiters and Collisionless Integral Curves

This module formalizes the phase-plane slope $\Psi(\nu, D, Q, P)$ for $\frac{1}{2}\mathrm{d}Q^2 /
\mathrm{d}D$, the constant-curvature Chaplygin limiter slopes $\Sigma_{ij}(D, Q)$, the sharp
bilateral quadrant inequalities on Quadrants I–IV (with refutation of transposed subscripts), and
the exact collisionless ($\nu = 0$) limiter first integral for Olga S. Rozanova and Eugeniy V.
Chizhonkov, *Stabilization and blow-up in the relativistic model of cold collisional plasma*
(`arXiv:2103.11685`).

## Main declarations

* `Papers.arxiv_2103_11685.phaseSlopePsi`,
  `Papers.arxiv_2103_11685.one_sub_charD_eq_div_charJacobian`,
  `Papers.arxiv_2103_11685.hasDerivAt_half_charQ_sq_eq_phaseSlopePsi`: phase-plane slope
  $\Psi(D, Q, P)$, Eulerian density relation along characteristics, and exact chain-rule identity.
* `Papers.arxiv_2103_11685.phaseLimiterSigma`,
  `Papers.arxiv_2103_11685.phaseSlopePsi_bounds_quadrantI`,
  `Papers.arxiv_2103_11685.phaseSlopePsi_bounds_quadrantII`,
  `Papers.arxiv_2103_11685.phaseSlopePsi_bounds_quadrantIII`,
  `Papers.arxiv_2103_11685.phaseSlopePsi_bounds_quadrantIV`,
  `Papers.arxiv_2103_11685.not_forall_printed_quadrant_sigma_bounds`: Chaplygin
  constant-curvature limiters $\Sigma_{ij}(D, Q)$, bilateral bounds in Quadrants I–IV, and
  refutation of the transposed subscript inequalities.
* `Papers.arxiv_2103_11685.collisionlessLimiterInvariant`,
  `Papers.arxiv_2103_11685.hasDerivAt_collisionlessLimiterInvariant`,
  `Papers.arxiv_2103_11685.not_conserved_printed_one_sub_sq`: exact first integral
  $(K_j Q^2 + D^2) / (1 - D)^2 = C$ of the collisionless ($\nu = 0$) limiter curves and refutation
  of $C(1 - D^2) = K_j Q^2 + D^2$.

## Source correspondence

* Section 3.2:
  - `\eqref{QDP}` -> `Papers.arxiv_2103_11685.phaseSlopePsi`,
    `Papers.arxiv_2103_11685.hasDerivAt_half_charQ_sq_eq_phaseSlopePsi`
  - Bilateral $\Sigma_{ij}$ quadrant inequalities ->
    `Papers.arxiv_2103_11685.phaseLimiterSigma`,
    `Papers.arxiv_2103_11685.phaseSlopePsi_bounds_quadrantI`,
    `Papers.arxiv_2103_11685.phaseSlopePsi_bounds_quadrantII`,
    `Papers.arxiv_2103_11685.phaseSlopePsi_bounds_quadrantIII`,
    `Papers.arxiv_2103_11685.phaseSlopePsi_bounds_quadrantIV`,
    `Papers.arxiv_2103_11685.not_forall_printed_quadrant_sigma_bounds`
  - Collisionless ($\nu = 0$) limiter curves ->
    `Papers.arxiv_2103_11685.collisionlessLimiterInvariant`,
    `Papers.arxiv_2103_11685.hasDerivAt_collisionlessLimiterInvariant`,
    `Papers.arxiv_2103_11685.not_conserved_printed_one_sub_sq`

## Formalization Notes

In Section 3.2 of `arXiv:2103.11685`:
* In the four bilateral quadrant inequalities comparing $\Psi(D, Q, P)$ with $\Sigma_{ij}(D, Q)$,
  the subscripts $m$ ($K_m = K_-$) and $p$ ($K_p = K_+ = 1$) are transposed because
  $0 < K_- \le K(P) \le 1$ reverses under reciprocals $1 \le 1 / K(P) \le 1 / K_-$; see
  `Papers.arxiv_2103_11685.not_forall_printed_quadrant_sigma_bounds` and the repaired inequalities
  `Papers.arxiv_2103_11685.phaseSlopePsi_bounds_quadrantI`–`IV`.
* In the collisionless ($\nu = 0$) example, the integral curves of
  $\mathrm{d}Q^2 / \mathrm{d}D = 2 \Sigma_{ij}(D, Q)$ satisfy $C(1 - D)^2 = K_j Q^2 + D^2$ rather
  than $C(1 - D^2) = K_j Q^2 + D^2$
  (`Papers.arxiv_2103_11685.hasDerivAt_collisionlessLimiterInvariant`,
  `Papers.arxiv_2103_11685.not_conserved_printed_one_sub_sq`).
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2103_11685

/-! ### Phase-plane slope, Chaplygin limiters, and bilateral quadrant inequalities -/

/-- Phase-plane slope
$\Psi(\nu, D, Q, P) = -\frac{\nu Q}{(1 - D) K(P)} - \frac{D}{(1 - D) K(P)} - \frac{Q^2}{1 - D}$
governing $\frac{1}{2} \frac{\mathrm{d}Q^2}{\mathrm{d}D}$ along characteristics. -/
def phaseSlopePsi (ν D Q P : ℝ) : ℝ :=
  -ν * Q / ((1 - D) * relCurvature P) - D / ((1 - D) * relCurvature P) - Q ^ 2 / (1 - D)

theorem phaseSlopePsi_def :
    phaseSlopePsi = fun ν D Q P ↦
      -ν * Q / ((1 - D) * relCurvature P) - D / ((1 - D) * relCurvature P) -
        Q ^ 2 / (1 - D) := by rfl

@[simp, grind =]
theorem phaseSlopePsi_apply (ν D Q P : ℝ) :
    phaseSlopePsi ν D Q P =
      -ν * Q / ((1 - D) * relCurvature P) - D / ((1 - D) * relCurvature P) -
        Q ^ 2 / (1 - D) := by rfl

/-- Along any $C^1$-initial-data characteristic where $J(\rho_0, \theta) \ne 0$, the Eulerian
electron density $1 - D_c(\rho_0, \theta)$ equals $(1 - E_0'(\rho_0)) / J(\rho_0, \theta)$. -/
theorem one_sub_charD_eq_div_charJacobian {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀) (ρ₀ θ : ℝ)
    (hJ : charJacobian ν P₀ E₀ ρ₀ θ ≠ 0) :
    1 - charD ν P₀ E₀ ρ₀ θ = (1 - deriv E₀ ρ₀) / charJacobian ν P₀ E₀ ρ₀ θ := by
  have hsub := charETilde_sub_charJacobian (ν := ν) hP₀ hE₀ ρ₀ θ
  have hd : charD ν P₀ E₀ ρ₀ θ = charETilde ν P₀ E₀ ρ₀ θ / charJacobian ν P₀ E₀ ρ₀ θ :=
    congrFun₂ (charD_def ν P₀ E₀) ρ₀ θ
  rw [hd]; field_simp [hJ]; linarith

/-- Characteristic chain-rule identity
$\frac{\mathrm{d}}{\mathrm{d}\theta}\bigl(\frac{1}{2} Q_c^2\bigr) =
\Psi(\nu, D_c, Q_c, P_c) \frac{\mathrm{d}D_c}{\mathrm{d}\theta}$
when $P_0, E_0 \in C^2(\mathbb{R})$, $J(\rho_0, \theta) \ne 0$, and $D_c(\rho_0, \theta) \ne 1$. -/
theorem hasDerivAt_half_charQ_sq_eq_phaseSlopePsi {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) (ρ₀ θ : ℝ)
    (hJ : charJacobian ν P₀ E₀ ρ₀ θ ≠ 0) (hD : charD ν P₀ E₀ ρ₀ θ ≠ 1) :
    HasDerivAt (fun t ↦ (1 / 2 : ℝ) * charQ ν P₀ E₀ ρ₀ t ^ 2)
      (phaseSlopePsi ν (charD ν P₀ E₀ ρ₀ θ) (charQ ν P₀ E₀ ρ₀ θ) (charP ν P₀ E₀ ρ₀ θ) *
        deriv (charD ν P₀ E₀ ρ₀) θ) θ := by
  have hQ := hasDerivAt_charQ (ν := ν) hP₀ hE₀ ρ₀ θ hJ
  have hD_der := hasDerivAt_charD (ν := ν) hP₀ hE₀ ρ₀ θ hJ
  have hK : relCurvature (charP ν P₀ E₀ ρ₀ θ) ≠ 0 := (relCurvature_pos _).ne'
  have h1D : 1 - charD ν P₀ E₀ ρ₀ θ ≠ 0 := sub_ne_zero.2 hD.symm
  refine ((hQ.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [hD_der.deriv, phaseSlopePsi_apply]; field_simp [hK, h1D]; ring

/-- Constant-curvature Chaplygin phase-plane limiter function
$\Sigma(\nu, K_i, K_j, D, Q) =
-\frac{\nu Q}{(1 - D) K_i} - \frac{D}{(1 - D) K_j} - \frac{Q^2}{1 - D}$. -/
def phaseLimiterSigma (ν Ki Kj D Q : ℝ) : ℝ :=
  -ν * Q / ((1 - D) * Ki) - D / ((1 - D) * Kj) - Q ^ 2 / (1 - D)

theorem phaseLimiterSigma_def :
    phaseLimiterSigma = fun ν Ki Kj D Q ↦
      -ν * Q / ((1 - D) * Ki) - D / ((1 - D) * Kj) - Q ^ 2 / (1 - D) := by rfl

@[simp, grind =]
theorem phaseLimiterSigma_apply (ν Ki Kj D Q : ℝ) :
    phaseLimiterSigma ν Ki Kj D Q =
      -ν * Q / ((1 - D) * Ki) - D / ((1 - D) * Kj) - Q ^ 2 / (1 - D) := by rfl

/-- The phase-plane slope $\Psi(\nu, D, Q, P)$ coincides with
$\Sigma(\nu, K(P), K(P), D, Q)$. -/
theorem phaseSlopePsi_eq_phaseLimiterSigma (ν D Q P : ℝ) :
    phaseSlopePsi ν D Q P = phaseLimiterSigma ν (relCurvature P) (relCurvature P) D Q := by
  simp

private lemma inv_bounds_of_le_relCurvature {Km P : ℝ} (hKm : 0 < Km)
    (hKP : Km ≤ relCurvature P) : 1 ≤ (relCurvature P)⁻¹ ∧ (relCurvature P)⁻¹ ≤ Km⁻¹ :=
  ⟨by simpa using inv_anti₀ (relCurvature_pos P) (relCurvature_le_one P), inv_anti₀ hKm hKP⟩

private lemma phaseLimiterSigma_le_iff {ν Ki Kj Ki' Kj' D Q : ℝ} (hD1 : D < 1) :
    phaseLimiterSigma ν Ki Kj D Q ≤ phaseLimiterSigma ν Ki' Kj' D Q ↔
      -ν * Q * Ki⁻¹ - D * Kj⁻¹ ≤ -ν * Q * Ki'⁻¹ - D * Kj'⁻¹ := by
  have heq (a b : ℝ) :
      phaseLimiterSigma ν a b D Q = (-ν * Q * a⁻¹ - D * b⁻¹ - Q ^ 2) / (1 - D) := by
    rw [phaseLimiterSigma_apply]; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [heq, heq, div_le_div_iff_of_pos_right (sub_pos.2 hD1)]
  constructor <;> intro h <;> linarith

/-- Sharp bilateral Chaplygin slope bounds in Quadrant I ($D < 0$, $0 < Q$): for $\nu \ge 0$ and
$0 < K_- \le K(P)$,
$\Sigma(\nu, K_-, 1, D, Q) \le \Psi(\nu, D, Q, P) \le \Sigma(\nu, 1, K_-, D, Q)$. -/
theorem phaseSlopePsi_bounds_quadrantI {ν Km D Q P : ℝ} (hν : 0 ≤ ν) (hKm : 0 < Km)
    (hKP : Km ≤ relCurvature P) (hD : D < 0) (hQ : 0 < Q) :
    phaseLimiterSigma ν Km 1 D Q ≤ phaseSlopePsi ν D Q P ∧
      phaseSlopePsi ν D Q P ≤ phaseLimiterSigma ν 1 Km D Q := by
  obtain ⟨h1K, hKKm⟩ := inv_bounds_of_le_relCurvature hKm hKP
  rw [phaseSlopePsi_eq_phaseLimiterSigma, phaseLimiterSigma_le_iff (by linarith),
    phaseLimiterSigma_le_iff (by linarith), inv_one]
  constructor <;> linarith [mul_le_mul_of_nonneg_left h1K (mul_nonneg hν hQ.le),
    mul_le_mul_of_nonneg_left hKKm (mul_nonneg hν hQ.le),
    mul_le_mul_of_nonneg_left h1K (show 0 ≤ -D by linarith),
    mul_le_mul_of_nonneg_left hKKm (show 0 ≤ -D by linarith)]

/-- Sharp bilateral Chaplygin slope bounds in Quadrant II ($0 < D < 1$, $0 < Q$): for $\nu \ge 0$
and $0 < K_- \le K(P)$,
$\Sigma(\nu, K_-, K_-, D, Q) \le \Psi(\nu, D, Q, P) \le \Sigma(\nu, 1, 1, D, Q)$. -/
theorem phaseSlopePsi_bounds_quadrantII {ν Km D Q P : ℝ} (hν : 0 ≤ ν) (hKm : 0 < Km)
    (hKP : Km ≤ relCurvature P) (hD0 : 0 < D) (hD1 : D < 1) (hQ : 0 < Q) :
    phaseLimiterSigma ν Km Km D Q ≤ phaseSlopePsi ν D Q P ∧
      phaseSlopePsi ν D Q P ≤ phaseLimiterSigma ν 1 1 D Q := by
  obtain ⟨h1K, hKKm⟩ := inv_bounds_of_le_relCurvature hKm hKP
  rw [phaseSlopePsi_eq_phaseLimiterSigma, phaseLimiterSigma_le_iff hD1,
    phaseLimiterSigma_le_iff hD1, inv_one]
  constructor <;> linarith [mul_le_mul_of_nonneg_left h1K (mul_nonneg hν hQ.le),
    mul_le_mul_of_nonneg_left hKKm (mul_nonneg hν hQ.le),
    mul_le_mul_of_nonneg_left h1K hD0.le, mul_le_mul_of_nonneg_left hKKm hD0.le]

/-- Sharp bilateral Chaplygin slope bounds in Quadrant III ($0 < D < 1$, $Q < 0$): for $\nu \ge 0$
and $0 < K_- \le K(P)$,
$\Sigma(\nu, 1, K_-, D, Q) \le \Psi(\nu, D, Q, P) \le \Sigma(\nu, K_-, 1, D, Q)$. -/
theorem phaseSlopePsi_bounds_quadrantIII {ν Km D Q P : ℝ} (hν : 0 ≤ ν) (hKm : 0 < Km)
    (hKP : Km ≤ relCurvature P) (hD0 : 0 < D) (hD1 : D < 1) (hQ : Q < 0) :
    phaseLimiterSigma ν 1 Km D Q ≤ phaseSlopePsi ν D Q P ∧
      phaseSlopePsi ν D Q P ≤ phaseLimiterSigma ν Km 1 D Q := by
  obtain ⟨h1K, hKKm⟩ := inv_bounds_of_le_relCurvature hKm hKP
  rw [phaseSlopePsi_eq_phaseLimiterSigma, phaseLimiterSigma_le_iff hD1,
    phaseLimiterSigma_le_iff hD1, inv_one]
  constructor <;> linarith [mul_le_mul_of_nonneg_left h1K (show 0 ≤ -ν * Q by nlinarith),
    mul_le_mul_of_nonneg_left hKKm (show 0 ≤ -ν * Q by nlinarith),
    mul_le_mul_of_nonneg_left h1K hD0.le, mul_le_mul_of_nonneg_left hKKm hD0.le]

/-- Sharp bilateral Chaplygin slope bounds in Quadrant IV ($D < 0$, $Q < 0$): for $\nu \ge 0$ and
$0 < K_- \le K(P)$,
$\Sigma(\nu, 1, 1, D, Q) \le \Psi(\nu, D, Q, P) \le \Sigma(\nu, K_-, K_-, D, Q)$. -/
theorem phaseSlopePsi_bounds_quadrantIV {ν Km D Q P : ℝ} (hν : 0 ≤ ν) (hKm : 0 < Km)
    (hKP : Km ≤ relCurvature P) (hD : D < 0) (hQ : Q < 0) :
    phaseLimiterSigma ν 1 1 D Q ≤ phaseSlopePsi ν D Q P ∧
      phaseSlopePsi ν D Q P ≤ phaseLimiterSigma ν Km Km D Q := by
  obtain ⟨h1K, hKKm⟩ := inv_bounds_of_le_relCurvature hKm hKP
  rw [phaseSlopePsi_eq_phaseLimiterSigma, phaseLimiterSigma_le_iff (by linarith),
    phaseLimiterSigma_le_iff (by linarith), inv_one]
  constructor <;> linarith [mul_le_mul_of_nonneg_left h1K (show 0 ≤ -ν * Q by nlinarith),
    mul_le_mul_of_nonneg_left hKKm (show 0 ≤ -ν * Q by nlinarith),
    mul_le_mul_of_nonneg_left h1K (show 0 ≤ -D by linarith),
    mul_le_mul_of_nonneg_left hKKm (show 0 ≤ -D by linarith)]

/-- For every $\nu \ge 0$ and every $0 < K_- < 1$, all four quadrant inequalities with transposed
$m, p$ subscripts fail (witnessed at $P = 0$, where $K_- < 1 = K(0)$). -/
theorem not_forall_printed_quadrant_sigma_bounds {ν Km : ℝ} (hν : 0 ≤ ν) (hKm_pos : 0 < Km)
    (hKm_lt : Km < 1) :
    (¬ ∀ P D Q : ℝ, Km ≤ relCurvature P → D < 0 → 0 < Q →
        phaseLimiterSigma ν 1 Km D Q ≤ phaseSlopePsi ν D Q P ∧
          phaseSlopePsi ν D Q P ≤ phaseLimiterSigma ν Km 1 D Q) ∧
    (¬ ∀ P D Q : ℝ, Km ≤ relCurvature P → 0 < D → D < 1 → 0 < Q →
        phaseLimiterSigma ν 1 1 D Q ≤ phaseSlopePsi ν D Q P ∧
          phaseSlopePsi ν D Q P ≤ phaseLimiterSigma ν Km Km D Q) ∧
    (¬ ∀ P D Q : ℝ, Km ≤ relCurvature P → 0 < D → D < 1 → Q < 0 →
        phaseLimiterSigma ν Km 1 D Q ≤ phaseSlopePsi ν D Q P ∧
          phaseSlopePsi ν D Q P ≤ phaseLimiterSigma ν 1 Km D Q) ∧
    (¬ ∀ P D Q : ℝ, Km ≤ relCurvature P → D < 0 → Q < 0 →
        phaseLimiterSigma ν Km Km D Q ≤ phaseSlopePsi ν D Q P ∧
          phaseSlopePsi ν D Q P ≤ phaseLimiterSigma ν 1 1 D Q) := by
  have hKP0 : Km ≤ relCurvature 0 := by rw [relCurvature_zero]; exact hKm_lt.le
  have hinv : 1 < Km⁻¹ := (one_lt_inv₀ hKm_pos).2 hKm_lt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; have h1 := (h 0 (-1) 1 hKP0 (by norm_num) (by norm_num)).1
    rw [phaseSlopePsi_eq_phaseLimiterSigma, relCurvature_zero,
      phaseLimiterSigma_le_iff (by norm_num)] at h1; linarith
  · intro h; have h2 := (h 0 (1 / 2) 1 hKP0 (by norm_num) (by norm_num) (by norm_num)).2
    rw [phaseSlopePsi_eq_phaseLimiterSigma, relCurvature_zero,
      phaseLimiterSigma_le_iff (by norm_num)] at h2
    linarith [mul_le_mul_of_nonneg_left hinv.le hν]
  · intro h; have h2 := (h 0 (1 / 2) (-1) hKP0 (by norm_num) (by norm_num) (by norm_num)).2
    rw [phaseSlopePsi_eq_phaseLimiterSigma, relCurvature_zero,
      phaseLimiterSigma_le_iff (by norm_num)] at h2; linarith
  · intro h; have h1 := (h 0 (-1) (-1) hKP0 (by norm_num) (by norm_num)).1
    rw [phaseSlopePsi_eq_phaseLimiterSigma, relCurvature_zero,
      phaseLimiterSigma_le_iff (by norm_num)] at h1
    linarith [mul_le_mul_of_nonneg_left hinv.le hν]

/-! ### Collisionless limiter integral curves -/

/-- Exact conserved quantity $(K_j Q^2 + D^2) / (1 - D)^2$ of the collisionless ($\nu = 0$)
Chaplygin limiter equation $\frac{1}{2}\mathrm{d}Q^2 / \mathrm{d}D = \Sigma(0, K_i, K_j, D, Q)$. -/
def collisionlessLimiterInvariant (Kj D Q : ℝ) : ℝ :=
  (Kj * Q ^ 2 + D ^ 2) / (1 - D) ^ 2

theorem collisionlessLimiterInvariant_def :
    collisionlessLimiterInvariant = fun Kj D Q ↦ (Kj * Q ^ 2 + D ^ 2) / (1 - D) ^ 2 := by rfl

@[simp, grind =]
theorem collisionlessLimiterInvariant_apply (Kj D Q : ℝ) :
    collisionlessLimiterInvariant Kj D Q = (Kj * Q ^ 2 + D ^ 2) / (1 - D) ^ 2 := by rfl

/-- Along any curve $(D(\theta), Q(\theta))$ with $D(\theta) < 1$ and $K_j \ne 0$ satisfying
$\frac{\mathrm{d}}{\mathrm{d}\theta}\bigl(\frac{1}{2} Q^2\bigr) =
\Sigma(0, K_i, K_j, D, Q) D'(\theta)$, the quantity $(K_j Q^2 + D^2) / (1 - D)^2$ has zero
derivative. -/
theorem hasDerivAt_collisionlessLimiterInvariant {Ki Kj : ℝ} (hKj : Kj ≠ 0) {D Q : ℝ → ℝ}
    {D' θ : ℝ} (hD1 : D θ < 1) (hD : HasDerivAt D D' θ)
    (hQ : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * Q t ^ 2)
      (phaseLimiterSigma 0 Ki Kj (D θ) (Q θ) * D') θ) :
    HasDerivAt (fun t ↦ collisionlessLimiterInvariant Kj (D t) (Q t)) 0 θ := by
  have h1D : 1 - D θ ≠ 0 := sub_ne_zero.2 hD1.ne'
  have hQ2 : HasDerivAt (fun t ↦ Q t ^ 2)
      (2 * (phaseLimiterSigma 0 Ki Kj (D θ) (Q θ) * D')) θ := by
    convert hQ.const_mul 2 using 1; ext t; ring
  have hnum : HasDerivAt (fun t ↦ Kj * Q t ^ 2 + D t ^ 2)
      (Kj * (2 * (phaseLimiterSigma 0 Ki Kj (D θ) (Q θ) * D')) + 2 * D θ * D') θ :=
    (hQ2.const_mul Kj).add (by convert hD.pow 2 using 1; ring)
  have hden : HasDerivAt (fun t ↦ (1 - D t) ^ 2) (-2 * (1 - D θ) * D') θ := by
    convert (hD.const_sub 1).pow 2 using 1; ring
  have hfun : (fun t ↦ collisionlessLimiterInvariant Kj (D t) (Q t)) =
      fun t ↦ (Kj * Q t ^ 2 + D t ^ 2) / (1 - D t) ^ 2 := funext fun t ↦ by simp
  rw [hfun]
  refine (hnum.div hden (pow_ne_zero 2 h1D)).congr_deriv ?_
  rw [phaseLimiterSigma_apply]; field_simp [hKj, h1D]; ring

/-- Counterexample showing that $C (1 - D^2) = K_j Q^2 + D^2$ is not conserved along integral
curves of $\frac{1}{2}\mathrm{d}Q^2 / \mathrm{d}D = \Sigma(0, 1, 1, D, Q)$ with $D < 1$. -/
theorem not_conserved_printed_one_sub_sq :
    ∃ D Q : ℝ → ℝ, ContDiffOn ℝ ∞ D (Icc 0 (Real.pi / 2)) ∧
      ContDiffOn ℝ ∞ Q (Icc 0 (Real.pi / 2)) ∧
      (∀ θ ∈ Icc 0 (Real.pi / 2), D θ < 1 ∧
        HasDerivAt (fun t ↦ (1 / 2 : ℝ) * Q t ^ 2)
          (phaseLimiterSigma 0 1 1 (D θ) (Q θ) * deriv D θ) θ ∧
        collisionlessLimiterInvariant 1 (D θ) (Q θ) = 1) ∧
      ¬ ∃ C : ℝ, ∀ θ ∈ Icc 0 (Real.pi / 2), C * (1 - D θ ^ 2) = 1 * Q θ ^ 2 + D θ ^ 2 := by
  let D : ℝ → ℝ := fun θ ↦ Real.cos θ / (1 + Real.cos θ)
  let Q : ℝ → ℝ := fun θ ↦ -Real.sin θ / (1 + Real.cos θ)
  have hden_pos : ∀ θ ∈ Icc 0 (Real.pi / 2), 0 < 1 + Real.cos θ := fun θ hθ ↦ by
    linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩]
  have hden : ContDiffOn ℝ ∞ (fun θ ↦ 1 + Real.cos θ) (Icc 0 (Real.pi / 2)) :=
    contDiffOn_const.add Real.contDiff_cos.contDiffOn
  refine ⟨D, Q, Real.contDiff_cos.contDiffOn.div hden fun θ hθ ↦ (hden_pos θ hθ).ne',
    Real.contDiff_sin.neg.contDiffOn.div hden fun θ hθ ↦ (hden_pos θ hθ).ne', ?_, ?_⟩
  · intro θ hθ
    have hp : 0 < 1 + Real.cos θ := hden_pos θ hθ
    have hne : 1 + Real.cos θ ≠ 0 := hp.ne'
    have hsc := Real.sin_sq_add_cos_sq θ
    have hD_der : HasDerivAt D (-Real.sin θ / (1 + Real.cos θ) ^ 2) θ := by
      have hden' : HasDerivAt (fun t ↦ 1 + Real.cos t) (-Real.sin θ) θ := by
        simpa using (Real.hasDerivAt_cos θ).const_add 1
      convert (Real.hasDerivAt_cos θ).div hden' hne using 1; ring
    have hQ_der : HasDerivAt Q (-1 / (1 + Real.cos θ)) θ := by
      have hnum : HasDerivAt (fun t ↦ -Real.sin t) (-Real.cos θ) θ :=
        (Real.hasDerivAt_sin θ).neg
      have hden' : HasDerivAt (fun t ↦ 1 + Real.cos t) (-Real.sin θ) θ := by
        simpa using (Real.hasDerivAt_cos θ).const_add 1
      convert hnum.div hden' hne using 1
      field_simp [hne]; linear_combination hsc
    have hQ2_der : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * Q t ^ 2)
        (phaseLimiterSigma 0 1 1 (D θ) (Q θ) * deriv D θ) θ := by
      rw [hD_der.deriv]
      have hQ_sq : HasDerivAt (fun t ↦ Q t ^ 2) (2 * Q θ * (-1 / (1 + Real.cos θ))) θ := by
        have hfun : (fun t ↦ Q t ^ 2) = fun t ↦ Q t * Q t := funext fun t ↦ sq (Q t)
        rw [hfun]; exact (hQ_der.mul hQ_der).congr_deriv (by ring)
      refine (hQ_sq.const_mul (1 / 2 : ℝ)).congr_deriv ?_
      simp only [phaseLimiterSigma_apply, D, Q]
      have h1D : 1 - Real.cos θ / (1 + Real.cos θ) = 1 / (1 + Real.cos θ) := by
        field_simp [hne]; ring
      rw [h1D]; have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith
      field_simp [hne]; rw [hsin2]; ring
    refine ⟨by dsimp [D]; rw [div_lt_one hp]; linarith, hQ2_der, ?_⟩
    simp only [collisionlessLimiterInvariant_apply, D, Q]; field_simp [hne]; linear_combination hsc
  · rintro ⟨C, hC⟩
    have h0 := hC 0 ⟨le_rfl, by positivity⟩
    have hpi2 := hC (Real.pi / 2) ⟨by positivity, le_rfl⟩
    simp only [D, Q, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two,
      Real.sin_pi_div_two] at h0 hpi2
    norm_num at h0 hpi2; linarith

end Papers.arxiv_2103_11685

end

end
