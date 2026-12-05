module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruy Coimbra Charao, Alessandra Piske, Ryo
   Ikehata, "A dissipative logarithmic-Laplacian type of plate equation: Asymptotic profile and
   decay rates", arXiv:2104.08468, https://arxiv.org/abs/2104.08468, DOI:
   https://doi.org/10.3934/dcds.2021189. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_08468.FourierSolution

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Multiplier Method and Global `L²` Decay for the Logarithmic-Laplacian Plate Equation

Formalization of Section 3 of `arXiv:2104.08468`: the frequency-cutoff multiplier `multiplierRho`
($\rho(\xi)$) and threshold `deltaZero` ($\delta_0 \in (0, 1)$), Lemma 3.1
(``), the modified energy functional `modEnergy` ($E(t, \xi)$) with
dissipation `modDissip` ($F(t, \xi)$), remainder `modRemainder` ($R(t, \xi)$), and identity
`\eqref{3.7}`, Lemma 3.2 (``), Lemma 3.3
(``), Proposition 3.1 (``), and
Proposition 3.2 (global `L²` algebraic decay for $n \ge 3$).

## Main declarations

- **Cutoff `δ₀`, Lemma 3.1, and multiplier `ρ`**: `multPhi`, `multPsi`, `multSqrtLog`, `thetaMult`,
  `existsUnique_deltaZero`, `deltaZero`, `deltaZero_pos`, `deltaZero_lt_one`, `thetaMult_deltaZero`,
  `lemma_deltaZero_bounds`, `multiplierRho`, `multiplierRho_eq_min`, `multiplierRho_nonneg`,
  `multiplierRho_le_half_phi`, `multiplierRho_mul_shifted_le_half`,
  `multiplierRho_sq_le_quarter_logWeight`.
- **Modified energy and identity `\eqref{3.7}`**: `modEnergy`, `modDissip`, `modRemainder`,
  `hasDerivAt_modEnergy`.
- **Energy equivalence, differential inequality, and Gronwall decay**: `lemma_modEnergy_equiv`,
  `lemma_modEnergy_diff_ineq`, `deriv_modEnergy_add_le_zero`, `modEnergy_decay`,
  `pointwiseEnergy_decay`.
- **Pointwise and global `L²` decay (Propositions 3.1 and 3.2)**:
  `proposition_pointwise_energy_decay`, `proposition_pointwise_sol_decay`,
  `proposition_multiplier_l2_decay`.

## Source correspondence

- `main.tex` (`arXiv:2104.08468`):
  - Lemma 3.1 (``, Section 3, lines 671–692): `multPhi`, `multPsi`,
    `multSqrtLog`, `thetaMult`, `existsUnique_deltaZero`, `deltaZero`, `lemma_deltaZero_bounds`.
  - Multiplier `\eqref{funcaorho}` (lines 696–703): `multiplierRho`, `multiplierRho_eq_min`.
  - Modified energy, dissipation, remainder, and `\eqref{3.7}` (lines 705–721): `modEnergy`,
    `modDissip`, `modRemainder`, `hasDerivAt_modEnergy`.
  - Lemma 3.2 (``, lines 723–754): `lemma_modEnergy_equiv`.
  - Lemma 3.3 (``, lines 757–779): `lemma_modEnergy_diff_ineq`,
    `deriv_modEnergy_add_le_zero`, `modEnergy_decay`, `pointwiseEnergy_decay`.
  - Proposition 3.1 (``, lines 782–788):
    `proposition_pointwise_energy_decay`, `proposition_pointwise_sol_decay`.
  - Proposition 3.2 (lines 793–844): `proposition_multiplier_l2_decay`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2104_08468

/-! ### Lemma 3.1 (``), cutoff `δ₀`, and multiplier `ρ` -/

/-- Comparison function $\varphi(\xi) = \log(1+|\xi|^2)(1+\log(1+|\xi|^2))$ from Lemma 3.1
(`main.tex:672`). -/
def multPhi {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  logWeight ξ * shiftedLogWeight ξ

/-- Comparison function $\psi(\xi) = (1+\log(1+|\xi|^2))^{-1}$ from Lemma 3.1
(`main.tex:672`). -/
def multPsi {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 / shiftedLogWeight ξ

/-- Comparison function $\phi(\xi) = \sqrt{\log(1+|\xi|^2)}$ from Lemma 3.1 (`main.tex:672`). -/
def multSqrtLog {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (logWeight ξ)

/-- Auxiliary radial function $\theta(r) = (1+\log(1+r^2))\sqrt{\log(1+r^2)} - 1$ from the proof
of Lemma 3.1 (`main.tex:681`). -/
def thetaMult (r : ℝ) : ℝ :=
  (1 + Real.log (1 + r ^ 2)) * Real.sqrt (Real.log (1 + r ^ 2)) - 1

/-- Continuity of `thetaMult` on `ℝ`. -/
theorem continuous_thetaMult : Continuous thetaMult := by
  unfold thetaMult
  have hlog : Continuous fun r : ℝ ↦ Real.log (1 + r ^ 2) :=
    Continuous.log (by fun_prop) fun r ↦ by positivity
  have hsqrt : Continuous fun r : ℝ ↦ Real.sqrt (Real.log (1 + r ^ 2)) :=
    Real.continuous_sqrt.comp hlog
  fun_prop

/-- `thetaMult 0 = -1` (`main.tex:681`). -/
@[simp, grind =]
theorem thetaMult_zero : thetaMult 0 = -1 := by
  simp [thetaMult]

/-- `thetaMult 1 > 0` (`main.tex:681`). -/
theorem thetaMult_one_pos : 0 < thetaMult 1 := by
  unfold thetaMult
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have harg : (1 : ℝ) + (1 : ℝ) ^ 2 = 2 := by norm_num
  rw [harg]
  set x : ℝ := (1 + Real.log 2) * Real.sqrt (Real.log 2)
  have hx_nn : 0 ≤ x := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hx_sq : x ^ 2 = (1 + Real.log 2) ^ 2 * Real.log 2 := by
    dsimp [x]
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  have hgt1 : (1 : ℝ) ^ 2 < x ^ 2 := by
    rw [hx_sq]
    nlinarith
  have hx_gt : 1 < x := by nlinarith
  linarith

/-- `thetaMult` is strictly increasing on `[0, ∞)` (`main.tex:681`). -/
theorem strictMonoOn_thetaMult : StrictMonoOn thetaMult (Ici 0) := by
  intro r hr s hs hrs
  have hr0 : 0 ≤ r := hr
  have hs0 : 0 ≤ s := hs
  unfold thetaMult
  have hsq : r ^ 2 < s ^ 2 := by nlinarith
  have hlog : Real.log (1 + r ^ 2) < Real.log (1 + s ^ 2) :=
    Real.log_lt_log (by positivity) (by linarith)
  have hr_nn : 0 ≤ Real.log (1 + r ^ 2) := Real.log_nonneg (by nlinarith)
  have hsqrt : Real.sqrt (Real.log (1 + r ^ 2)) < Real.sqrt (Real.log (1 + s ^ 2)) :=
    Real.sqrt_lt_sqrt hr_nn hlog
  have hsqrt_nn : 0 ≤ Real.sqrt (Real.log (1 + r ^ 2)) := Real.sqrt_nonneg _
  nlinarith

/-- Existence and uniqueness of $\delta_0 \in (0, 1)$ satisfying $\theta(\delta_0) = 0$
(`main.tex:673, 681`). -/
theorem existsUnique_deltaZero : ∃! r : ℝ, 0 < r ∧ r < 1 ∧ thetaMult r = 0 := by
  have h0_mem : (0 : ℝ) ∈ Icc (thetaMult 0) (thetaMult 1) := by
    rw [thetaMult_zero]
    exact ⟨by norm_num, thetaMult_one_pos.le⟩
  obtain ⟨r, hr_mem, hr_eq⟩ :=
    intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) continuous_thetaMult.continuousOn h0_mem
  have hr_pos : 0 < r := by
    rcases eq_or_lt_of_le hr_mem.1 with rfl | hpos
    · rw [thetaMult_zero] at hr_eq; norm_num at hr_eq
    · exact hpos
  have hr_lt : r < 1 := by
    rcases eq_or_lt_of_le hr_mem.2 with rfl | hlt
    · linarith [thetaMult_one_pos]
    · exact hlt
  refine ⟨r, ⟨hr_pos, hr_lt, hr_eq⟩, fun s ⟨hs_pos, _, hs_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy s r with hlt | rfl | hgt
  · linarith [strictMonoOn_thetaMult hs_pos.le hr_pos.le hlt]
  · rfl
  · linarith [strictMonoOn_thetaMult hr_pos.le hs_pos.le hgt]

/-- The unique frequency threshold $\delta_0 \in (0, 1)$ from Lemma 3.1
(``, `main.tex:673`). -/
def deltaZero : ℝ :=
  Classical.choose existsUnique_deltaZero

/-- Defining specification of `deltaZero`: `0 < deltaZero < 1` and `thetaMult deltaZero = 0`. -/
theorem deltaZero_spec : 0 < deltaZero ∧ deltaZero < 1 ∧ thetaMult deltaZero = 0 :=
  (Classical.choose_spec existsUnique_deltaZero).1

/-- `0 < deltaZero`. -/
theorem deltaZero_pos : 0 < deltaZero := deltaZero_spec.1

/-- `deltaZero < 1`. -/
theorem deltaZero_lt_one : deltaZero < 1 := deltaZero_spec.2.1

/-- `thetaMult deltaZero = 0`. -/
theorem thetaMult_deltaZero : thetaMult deltaZero = 0 := deltaZero_spec.2.2

/-- For `0 ≤ r ≤ deltaZero`, `thetaMult r ≤ 0`. -/
theorem thetaMult_nonpos_of_le_deltaZero {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ deltaZero) :
    thetaMult r ≤ 0 := by
  rw [← thetaMult_deltaZero]
  rcases eq_or_lt_of_le hr with rfl | hlt
  · exact le_rfl
  · exact (strictMonoOn_thetaMult hr0 deltaZero_pos.le hlt).le

/-- For `deltaZero ≤ r`, `0 ≤ thetaMult r`. -/
theorem thetaMult_nonneg_of_deltaZero_le {r : ℝ} (hr : deltaZero ≤ r) : 0 ≤ thetaMult r := by
  rw [← thetaMult_deltaZero]
  rcases eq_or_lt_of_le hr with rfl | hlt
  · exact le_rfl
  · exact (strictMonoOn_thetaMult deltaZero_pos.le (deltaZero_pos.le.trans hr) hlt).le

/-- **Lemma 3.1** (``, `main.tex:671–692`):
comparison of `multPhi` ($\varphi$), `multPsi` ($\psi$), and `multSqrtLog` ($\phi$) on the low-
and high-frequency zones determined by `deltaZero` ($\delta_0$). -/
theorem lemma_deltaZero_bounds {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    (‖ξ‖ ≤ deltaZero → multPhi ξ ≤ multPsi ξ ∧ multPhi ξ ≤ multSqrtLog ξ) ∧
    (deltaZero ≤ ‖ξ‖ → multPsi ξ ≤ multPhi ξ ∧ multPsi ξ ≤ multSqrtLog ξ) := by
  have hw_nn : 0 ≤ logWeight ξ := logWeight_nonneg ξ
  have hs_pos : 0 < shiftedLogWeight ξ := shiftedLogWeight_pos ξ
  have hq_nn : 0 ≤ Real.sqrt (logWeight ξ) := Real.sqrt_nonneg _
  have hq_sq : Real.sqrt (logWeight ξ) * Real.sqrt (logWeight ξ) = logWeight ξ :=
    Real.mul_self_sqrt hw_nn
  have htheta : thetaMult ‖ξ‖ = shiftedLogWeight ξ * Real.sqrt (logWeight ξ) - 1 := by
    simp [thetaMult, logWeight_def, shiftedLogWeight_def]
  constructor
  · intro hle
    have hprod : shiftedLogWeight ξ * Real.sqrt (logWeight ξ) ≤ 1 := by
      have := thetaMult_nonpos_of_le_deltaZero (norm_nonneg ξ) hle
      linarith
    have hphi_le_sqrt : multPhi ξ ≤ multSqrtLog ξ := by
      unfold multPhi multSqrtLog
      have hmul : (shiftedLogWeight ξ * Real.sqrt (logWeight ξ)) * Real.sqrt (logWeight ξ) ≤
          1 * Real.sqrt (logWeight ξ) :=
        mul_le_mul_of_nonneg_right hprod hq_nn
      calc
        logWeight ξ * shiftedLogWeight ξ
          = (shiftedLogWeight ξ * Real.sqrt (logWeight ξ)) * Real.sqrt (logWeight ξ) := by
              rw [mul_assoc, hq_sq, mul_comm]
        _ ≤ 1 * Real.sqrt (logWeight ξ) := hmul
        _ = Real.sqrt (logWeight ξ) := one_mul _
    have hsqrt_le_psi : multSqrtLog ξ ≤ multPsi ξ := by
      unfold multSqrtLog multPsi
      rw [le_div_iff₀ hs_pos]
      rwa [mul_comm]
    exact ⟨hphi_le_sqrt.trans hsqrt_le_psi, hphi_le_sqrt⟩
  · intro hge
    have hprod : 1 ≤ shiftedLogWeight ξ * Real.sqrt (logWeight ξ) := by
      have := thetaMult_nonneg_of_deltaZero_le hge
      linarith
    have hpsi_le_sqrt : multPsi ξ ≤ multSqrtLog ξ := by
      unfold multPsi multSqrtLog
      rw [div_le_iff₀ hs_pos]
      rwa [mul_comm]
    have hsqrt_le_phi : multSqrtLog ξ ≤ multPhi ξ := by
      unfold multSqrtLog multPhi
      have hmul : 1 * Real.sqrt (logWeight ξ) ≤
          (shiftedLogWeight ξ * Real.sqrt (logWeight ξ)) * Real.sqrt (logWeight ξ) :=
        mul_le_mul_of_nonneg_right hprod hq_nn
      calc
        Real.sqrt (logWeight ξ) = 1 * Real.sqrt (logWeight ξ) := (one_mul _).symm
        _ ≤ (shiftedLogWeight ξ * Real.sqrt (logWeight ξ)) * Real.sqrt (logWeight ξ) := hmul
        _ = logWeight ξ * shiftedLogWeight ξ := by rw [mul_assoc, hq_sq, mul_comm]
    exact ⟨hpsi_le_sqrt.trans hsqrt_le_phi, hpsi_le_sqrt⟩

/-- The multiplier weight $\rho(\xi)$ from `\eqref{funcaorho}` (`main.tex:696–701`). -/
def multiplierRho {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if ‖ξ‖ ≤ deltaZero then
    (1 / 2) * logWeight ξ * shiftedLogWeight ξ
  else
    1 / (2 * shiftedLogWeight ξ)

/-- Formula for `multiplierRho` on the low-frequency zone `‖ξ‖ ≤ deltaZero`. -/
theorem multiplierRho_of_le_deltaZero {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ ≤ deltaZero) :
    multiplierRho ξ = (1 / 2) * logWeight ξ * shiftedLogWeight ξ := by
  unfold multiplierRho
  simp only [hξ, ↓reduceIte]

/-- Formula for `multiplierRho` on the high-frequency zone `deltaZero < ‖ξ‖`. -/
theorem multiplierRho_of_deltaZero_lt {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : deltaZero < ‖ξ‖) :
    multiplierRho ξ = 1 / (2 * shiftedLogWeight ξ) := by
  unfold multiplierRho
  have hnot : ¬ ‖ξ‖ ≤ deltaZero := not_le.2 hξ
  simp only [hnot, ↓reduceIte]

/-- Minimum characterization of `multiplierRho` (`main.tex:703`):
$\rho(\xi) = \min\{\frac{1}{2}\varphi(\xi), \frac{1}{2}\psi(\xi), \frac{1}{2}\phi(\xi)\}$. -/
theorem multiplierRho_eq_min {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    multiplierRho ξ =
      min ((1 / 2) * multPhi ξ) (min ((1 / 2) * multPsi ξ) ((1 / 2) * multSqrtLog ξ)) := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hphi_eq : (1 / 2) * multPhi ξ = (1 / 2) * logWeight ξ * shiftedLogWeight ξ := by
    unfold multPhi; ring
  have hpsi_eq : (1 / 2) * multPsi ξ = 1 / (2 * shiftedLogWeight ξ) := by
    unfold multPsi; ring
  by_cases hle : ‖ξ‖ ≤ deltaZero
  · obtain ⟨h1, h2⟩ := (lemma_deltaZero_bounds ξ).1 hle
    have h1' : (1 / 2) * multPhi ξ ≤ (1 / 2) * multPsi ξ :=
      mul_le_mul_of_nonneg_left h1 hhalf
    have h2' : (1 / 2) * multPhi ξ ≤ (1 / 2) * multSqrtLog ξ :=
      mul_le_mul_of_nonneg_left h2 hhalf
    rw [multiplierRho_of_le_deltaZero hle, ← hphi_eq, min_eq_left (le_min h1' h2')]
  · have hgt : deltaZero < ‖ξ‖ := not_le.1 hle
    obtain ⟨h1, h2⟩ := (lemma_deltaZero_bounds ξ).2 hgt.le
    have h1' : (1 / 2) * multPsi ξ ≤ (1 / 2) * multPhi ξ :=
      mul_le_mul_of_nonneg_left h1 hhalf
    have h2' : (1 / 2) * multPsi ξ ≤ (1 / 2) * multSqrtLog ξ :=
      mul_le_mul_of_nonneg_left h2 hhalf
    rw [multiplierRho_of_deltaZero_lt hgt, ← hpsi_eq, min_eq_left h2', min_eq_right h1']

/-- `multiplierRho ξ` is nonnegative for all `ξ`. -/
theorem multiplierRho_nonneg {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : 0 ≤ multiplierRho ξ := by
  by_cases hle : ‖ξ‖ ≤ deltaZero
  · rw [multiplierRho_of_le_deltaZero hle]
    have := logWeight_nonneg ξ
    have := shiftedLogWeight_pos ξ
    positivity
  · rw [multiplierRho_of_deltaZero_lt (not_le.1 hle)]
    have := shiftedLogWeight_pos ξ
    positivity

/-- `multiplierRho ξ ≤ (1 / 2) * logWeight ξ * shiftedLogWeight ξ` for all `ξ`. -/
theorem multiplierRho_le_half_phi {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    multiplierRho ξ ≤ (1 / 2) * logWeight ξ * shiftedLogWeight ξ := by
  rw [multiplierRho_eq_min]
  have hle := min_le_left ((1 / 2) * multPhi ξ)
    (min ((1 / 2) * multPsi ξ) ((1 / 2) * multSqrtLog ξ))
  exact hle.trans_eq (by unfold multPhi; ring)

/-- `multiplierRho ξ * shiftedLogWeight ξ ≤ 1 / 2` for all `ξ`. -/
theorem multiplierRho_mul_shifted_le_half {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    multiplierRho ξ * shiftedLogWeight ξ ≤ 1 / 2 := by
  have hle : multiplierRho ξ ≤ (1 / 2) * multPsi ξ := by
    rw [multiplierRho_eq_min]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hs_pos : 0 < shiftedLogWeight ξ := shiftedLogWeight_pos ξ
  have hmul := mul_le_mul_of_nonneg_right hle hs_pos.le
  unfold multPsi at hmul
  have heq : (1 / 2) * (1 / shiftedLogWeight ξ) * shiftedLogWeight ξ = 1 / 2 := by
    field_simp [hs_pos.ne']
  linarith

/-- `multiplierRho ξ ^ 2 ≤ logWeight ξ / 4` for all `ξ`. -/
theorem multiplierRho_sq_le_quarter_logWeight {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    multiplierRho ξ ^ 2 ≤ logWeight ξ / 4 := by
  have hle : multiplierRho ξ ≤ (1 / 2) * multSqrtLog ξ := by
    rw [multiplierRho_eq_min]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hsq : multiplierRho ξ ^ 2 ≤ ((1 / 2) * Real.sqrt (logWeight ξ)) ^ 2 :=
    pow_le_pow_left₀ (multiplierRho_nonneg ξ) hle 2
  rw [mul_pow, Real.sq_sqrt (logWeight_nonneg ξ)] at hsq
  linarith

/-! ### Modified energy `E`, dissipation `F`, remainder `R`, and identity `\eqref{3.7}` -/

/-- Modified energy density $E(t, \xi)$ from `main.tex:714`:
$E(t,\xi) = E_0(t,\xi) + \rho(\xi)(1+\log(1+|\xi|^2))\mathrm{Re}(\hat{u}_t\overline{\hat{u}})
  + \frac{\rho(\xi)}{2}|\hat{u}|^2$. -/
def modEnergy {n : ℕ} (u₀hat u₁hat : ℂ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  pointwiseEnergy u₀hat u₁hat t ξ +
    multiplierRho ξ * shiftedLogWeight ξ *
      (fourierSolDeriv u₀hat u₁hat t ξ * starRingEnd ℂ (fourierSol u₀hat u₁hat t ξ)).re +
    multiplierRho ξ / 2 * ‖fourierSol u₀hat u₁hat t ξ‖ ^ 2

/-- Modified dissipation density $F(t, \xi)$ from `main.tex:715`:
$F(t,\xi) = |\hat{u}_t|^2 + \rho(\xi)\log(1+|\xi|^2)(1+\log(1+|\xi|^2))|\hat{u}|^2$. -/
def modDissip {n : ℕ} (u₀hat u₁hat : ℂ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖fourierSolDeriv u₀hat u₁hat t ξ‖ ^ 2 +
    multiplierRho ξ * logWeight ξ * shiftedLogWeight ξ * ‖fourierSol u₀hat u₁hat t ξ‖ ^ 2

/-- Modified remainder density $R(t, \xi)$ from `main.tex:716`:
$R(t,\xi) = \rho(\xi)(1+\log(1+|\xi|^2))|\hat{u}_t|^2$. -/
def modRemainder {n : ℕ} (u₀hat u₁hat : ℂ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  multiplierRho ξ * shiftedLogWeight ξ * ‖fourierSolDeriv u₀hat u₁hat t ξ‖ ^ 2

private theorem hasDerivAt_re_mul_conj {z w : ℝ → ℂ} {z' w' : ℂ} {t : ℝ}
    (hz : HasDerivAt z z' t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s ↦ (z s * starRingEnd ℂ (w s)).re)
      ((z' * starRingEnd ℂ (w t)).re + (z t * starRingEnd ℂ w').re) t := by
  have hz_re : HasDerivAt (fun s ↦ (z s).re) z'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hz
  have hz_im : HasDerivAt (fun s ↦ (z s).im) z'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hz
  have hw_re : HasDerivAt (fun s ↦ (w s).re) w'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hw
  have hw_im : HasDerivAt (fun s ↦ (w s).im) w'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hw
  have hfun : (fun s ↦ (z s * starRingEnd ℂ (w s)).re) =
      fun s ↦ (z s).re * (w s).re + (z s).im * (w s).im := by
    ext s
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hfun]
  convert (hz_re.mul hw_re).add (hz_im.mul hw_im) using 1
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Differential identity `\eqref{3.7}` (`main.tex:720`):
$\frac{d}{dt} E(t, \xi) = R(t, \xi) - F(t, \xi)$ for all $t \in \mathbb{R}$ and
$\xi \in \mathbb{R}^n$. -/
theorem hasDerivAt_modEnergy {n : ℕ} (u₀hat u₁hat : ℂ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s ↦ modEnergy u₀hat u₁hat s ξ)
      (modRemainder u₀hat u₁hat t ξ - modDissip u₀hat u₁hat t ξ) t := by
  have hd_E0 := hasDerivAt_pointwiseEnergy u₀hat u₁hat t ξ
  have hd_u := hasDerivAt_fourierSol u₀hat u₁hat t ξ
  have hd_v := hasDerivAt_fourierSolDeriv u₀hat u₁hat t ξ
  have hd_cross := hasDerivAt_re_mul_conj hd_v hd_u
  have hd_usq := hasDerivAt_norm_sq_complex hd_u
  have hd : HasDerivAt (fun s ↦ modEnergy u₀hat u₁hat s ξ)
      ((-‖fourierSolDeriv u₀hat u₁hat t ξ‖ ^ 2 +
        multiplierRho ξ * shiftedLogWeight ξ *
          ((fourierSolDeriv2 u₀hat u₁hat t ξ *
            starRingEnd ℂ (fourierSol u₀hat u₁hat t ξ)).re +
           (fourierSolDeriv u₀hat u₁hat t ξ *
            starRingEnd ℂ (fourierSolDeriv u₀hat u₁hat t ξ)).re)) +
       multiplierRho ξ / 2 *
         (2 * (fourierSolDeriv u₀hat u₁hat t ξ *
           starRingEnd ℂ (fourierSol u₀hat u₁hat t ξ)).re)) t :=
    (hd_E0.add (hd_cross.const_mul (multiplierRho ξ * shiftedLogWeight ξ))).add
      (hd_usq.const_mul (multiplierRho ξ / 2))
  convert hd using 1
  set u := fourierSol u₀hat u₁hat t ξ
  set v := fourierSolDeriv u₀hat u₁hat t ξ
  set a := fourierSolDeriv2 u₀hat u₁hat t ξ
  have hvv : (v * starRingEnd ℂ v).re = ‖v‖ ^ 2 := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hode_mul :
      ((shiftedLogWeight ξ : ℂ) * a +
        (logWeight ξ : ℂ) * (shiftedLogWeight ξ : ℂ) * u + v) * starRingEnd ℂ u = 0 := by
    rw [fourierSol_ode u₀hat u₁hat t ξ, zero_mul]
  have hode_re := congrArg Complex.re hode_mul
  simp only [Complex.zero_re] at hode_re
  have hre_expand :
      (((shiftedLogWeight ξ : ℂ) * a +
        (logWeight ξ : ℂ) * (shiftedLogWeight ξ : ℂ) * u + v) * starRingEnd ℂ u).re =
      shiftedLogWeight ξ * (a * starRingEnd ℂ u).re +
        logWeight ξ * shiftedLogWeight ξ * ‖u‖ ^ 2 + (v * starRingEnd ℂ u).re := by
    have hsplit :
        ((shiftedLogWeight ξ : ℂ) * a +
          (logWeight ξ : ℂ) * (shiftedLogWeight ξ : ℂ) * u + v) * starRingEnd ℂ u =
        (shiftedLogWeight ξ : ℂ) * (a * starRingEnd ℂ u) +
          ((logWeight ξ * shiftedLogWeight ξ : ℝ) : ℂ) * (u * starRingEnd ℂ u) +
          (v * starRingEnd ℂ u) := by
      push_cast; ring
    rw [hsplit, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hre_expand] at hode_re
  unfold modRemainder modDissip
  rw [hvv]
  linear_combination -multiplierRho ξ * hode_re

/-! ### Lemma 3.2 (``), Lemma 3.3 (``),
and Gronwall decay -/

/-- **Lemma 3.2** (``, `main.tex:723–754`):
$\frac{1}{2} E_0(t, \xi) \le E(t, \xi) \le 3 E_0(t, \xi)$ for all $t \in \mathbb{R}$ and
$\xi \in \mathbb{R}^n$. -/
theorem lemma_modEnergy_equiv {n : ℕ} (u₀hat u₁hat : ℂ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (1 / 2) * pointwiseEnergy u₀hat u₁hat t ξ ≤ modEnergy u₀hat u₁hat t ξ ∧
      modEnergy u₀hat u₁hat t ξ ≤ 3 * pointwiseEnergy u₀hat u₁hat t ξ := by
  set u := fourierSol u₀hat u₁hat t ξ
  set v := fourierSolDeriv u₀hat u₁hat t ξ
  have hw_nn : 0 ≤ logWeight ξ := logWeight_nonneg ξ
  have hs_pos : 0 < shiftedLogWeight ξ := shiftedLogWeight_pos ξ
  have hrho_nn : 0 ≤ multiplierRho ξ := multiplierRho_nonneg ξ
  have hrho_phi : multiplierRho ξ ≤ (1 / 2) * logWeight ξ * shiftedLogWeight ξ :=
    multiplierRho_le_half_phi ξ
  have hrho_sq : multiplierRho ξ ^ 2 ≤ logWeight ξ / 4 :=
    multiplierRho_sq_le_quarter_logWeight ξ
  have hre_abs : |(v * starRingEnd ℂ u).re| ≤ ‖v‖ * ‖u‖ := by
    calc
      |(v * starRingEnd ℂ u).re| ≤ ‖v * starRingEnd ℂ u‖ := Complex.abs_re_le_norm _
      _ = ‖v‖ * ‖starRingEnd ℂ u‖ := norm_mul _ _
      _ = ‖v‖ * ‖u‖ := by rw [RCLike.norm_conj]
  have hre_le : (v * starRingEnd ℂ u).re ≤ ‖v‖ * ‖u‖ := le_of_abs_le hre_abs
  have hre_ge : -(‖v‖ * ‖u‖) ≤ (v * starRingEnd ℂ u).re := neg_le_of_abs_le hre_abs
  have hprod_nn : 0 ≤ multiplierRho ξ * shiftedLogWeight ξ := mul_nonneg hrho_nn hs_pos.le
  constructor
  · have hcs : multiplierRho ξ * shiftedLogWeight ξ * (‖v‖ * ‖u‖) ≤
        shiftedLogWeight ξ / 4 * ‖v‖ ^ 2 +
          multiplierRho ξ ^ 2 * shiftedLogWeight ξ * ‖u‖ ^ 2 := by
      have hsq : 0 ≤ shiftedLogWeight ξ * (‖v‖ / 2 - multiplierRho ξ * ‖u‖) ^ 2 :=
        mul_nonneg hs_pos.le (sq_nonneg _)
      linarith
    have hq_bound : multiplierRho ξ ^ 2 * shiftedLogWeight ξ * ‖u‖ ^ 2 ≤
        logWeight ξ * shiftedLogWeight ξ / 4 * ‖u‖ ^ 2 := by
      have h1 : multiplierRho ξ ^ 2 * shiftedLogWeight ξ ≤
          (logWeight ξ / 4) * shiftedLogWeight ξ :=
        mul_le_mul_of_nonneg_right hrho_sq hs_pos.le
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖u‖)
      linarith
    have hcross : -(multiplierRho ξ * shiftedLogWeight ξ * (v * starRingEnd ℂ u).re) ≤
        multiplierRho ξ * shiftedLogWeight ξ * (‖v‖ * ‖u‖) := by
      nlinarith
    have hlast : 0 ≤ multiplierRho ξ / 2 * ‖u‖ ^ 2 := by positivity
    unfold modEnergy pointwiseEnergy
    linarith
  · have hcs : multiplierRho ξ * shiftedLogWeight ξ * (‖v‖ * ‖u‖) ≤
        shiftedLogWeight ξ / 2 * ‖v‖ ^ 2 +
          multiplierRho ξ ^ 2 * shiftedLogWeight ξ / 2 * ‖u‖ ^ 2 := by
      have hsq : 0 ≤ shiftedLogWeight ξ * (‖v‖ - multiplierRho ξ * ‖u‖) ^ 2 :=
        mul_nonneg hs_pos.le (sq_nonneg _)
      linarith
    have hq_bound : multiplierRho ξ ^ 2 * shiftedLogWeight ξ / 2 * ‖u‖ ^ 2 ≤
        logWeight ξ * shiftedLogWeight ξ / 8 * ‖u‖ ^ 2 := by
      have h1 : multiplierRho ξ ^ 2 * shiftedLogWeight ξ ≤
          (logWeight ξ / 4) * shiftedLogWeight ξ :=
        mul_le_mul_of_nonneg_right hrho_sq hs_pos.le
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖u‖)
      linarith
    have hphi_bound : multiplierRho ξ / 2 * ‖u‖ ^ 2 ≤
        logWeight ξ * shiftedLogWeight ξ / 4 * ‖u‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hrho_phi (sq_nonneg ‖u‖)
      linarith
    have hcross : multiplierRho ξ * shiftedLogWeight ξ * (v * starRingEnd ℂ u).re ≤
        multiplierRho ξ * shiftedLogWeight ξ * (‖v‖ * ‖u‖) :=
      mul_le_mul_of_nonneg_left hre_le hprod_nn
    have hws_u : 0 ≤ logWeight ξ * shiftedLogWeight ξ * ‖u‖ ^ 2 := by positivity
    have hs_v : 0 ≤ shiftedLogWeight ξ * ‖v‖ ^ 2 := by positivity
    unfold modEnergy pointwiseEnergy
    linarith

/-- **Lemma 3.3** (``, `main.tex:757–771`):
$(R(t,\xi) - F(t,\xi)) + \frac{\rho(\xi)}{2} E(t, \xi) \le 0$ for all $t \in \mathbb{R}$ and
$\xi \in \mathbb{R}^n$. -/
theorem lemma_modEnergy_diff_ineq {n : ℕ} (u₀hat u₁hat : ℂ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (modRemainder u₀hat u₁hat t ξ - modDissip u₀hat u₁hat t ξ) +
      (multiplierRho ξ / 2) * modEnergy u₀hat u₁hat t ξ ≤ 0 := by
  have hrho_nn : 0 ≤ multiplierRho ξ := multiplierRho_nonneg ξ
  have hE_le : modEnergy u₀hat u₁hat t ξ ≤ 3 * pointwiseEnergy u₀hat u₁hat t ξ :=
    (lemma_modEnergy_equiv u₀hat u₁hat t ξ).2
  have hstep1 : (multiplierRho ξ / 2) * modEnergy u₀hat u₁hat t ξ ≤
      (3 * multiplierRho ξ / 2) * pointwiseEnergy u₀hat u₁hat t ξ := by
    have := mul_le_mul_of_nonneg_left hE_le (div_nonneg hrho_nn zero_le_two)
    linarith
  have hrho_s : multiplierRho ξ * shiftedLogWeight ξ ≤ 1 / 2 :=
    multiplierRho_mul_shifted_le_half ξ
  have hv_term : (7 / 4 * (multiplierRho ξ * shiftedLogWeight ξ) - 1) *
      ‖fourierSolDeriv u₀hat u₁hat t ξ‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have hu_term : 0 ≤ (1 / 4) * multiplierRho ξ * logWeight ξ * shiftedLogWeight ξ *
      ‖fourierSol u₀hat u₁hat t ξ‖ ^ 2 := by
    have := logWeight_nonneg ξ
    have := shiftedLogWeight_pos ξ
    positivity
  unfold pointwiseEnergy at hstep1
  unfold modRemainder modDissip
  linarith

/-- Derivative form of **Lemma 3.3** (``, `main.tex:758`):
$\frac{d}{dt} E(t, \xi) + \frac{\rho(\xi)}{2} E(t, \xi) \le 0$. -/
theorem deriv_modEnergy_add_le_zero {n : ℕ} (u₀hat u₁hat : ℂ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    deriv (fun s ↦ modEnergy u₀hat u₁hat s ξ) t +
      (multiplierRho ξ / 2) * modEnergy u₀hat u₁hat t ξ ≤ 0 := by
  rw [(hasDerivAt_modEnergy u₀hat u₁hat t ξ).deriv]
  exact lemma_modEnergy_diff_ineq u₀hat u₁hat t ξ

/-- Gronwall exponential decay of the modified energy `modEnergy` (`main.tex:774`):
$E(t, \xi) \le E(0, \xi) e^{-\frac{\rho(\xi)}{2} t}$ for all $t \ge 0$. -/
theorem modEnergy_decay {n : ℕ} (u₀hat u₁hat : ℂ) {t : ℝ} (ht : 0 ≤ t)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    modEnergy u₀hat u₁hat t ξ ≤
      modEnergy u₀hat u₁hat 0 ξ * Real.exp (-(multiplierRho ξ / 2) * t) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp ((multiplierRho ξ / 2) * s) * modEnergy u₀hat u₁hat s ξ
  have hg_deriv : ∀ s : ℝ, HasDerivAt g
      (Real.exp ((multiplierRho ξ / 2) * s) *
        ((modRemainder u₀hat u₁hat s ξ - modDissip u₀hat u₁hat s ξ) +
          (multiplierRho ξ / 2) * modEnergy u₀hat u₁hat s ξ)) s := by
    intro s
    have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp ((multiplierRho ξ / 2) * r))
        (Real.exp ((multiplierRho ξ / 2) * s) * (multiplierRho ξ / 2)) s := by
      have hl : HasDerivAt (fun r : ℝ ↦ (multiplierRho ξ / 2) * r) (multiplierRho ξ / 2) s := by
        simpa using (hasDerivAt_id s).const_mul (multiplierRho ξ / 2)
      exact hl.exp
    have h2 := hasDerivAt_modEnergy u₀hat u₁hat s ξ
    convert h1.mul h2 using 1
    ring
  have hg_anti : Antitone g := by
    refine antitone_of_deriv_nonpos (fun s ↦ (hg_deriv s).differentiableAt) fun s ↦ ?_
    rw [(hg_deriv s).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (lemma_modEnergy_diff_ineq u₀hat u₁hat s ξ)
  have hle : g t ≤ g 0 := hg_anti ht
  dsimp [g] at hle
  rw [mul_zero, Real.exp_zero, one_mul] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-(multiplierRho ξ / 2) * t)).le
  have hcancel : Real.exp ((multiplierRho ξ / 2) * t) * modEnergy u₀hat u₁hat t ξ *
      Real.exp (-(multiplierRho ξ / 2) * t) = modEnergy u₀hat u₁hat t ξ := by
    rw [mul_right_comm, ← Real.exp_add]
    have hzero : (multiplierRho ξ / 2) * t + -(multiplierRho ξ / 2) * t = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
  rwa [hcancel] at hmul

/-- Pointwise exponential decay of the standard Fourier energy `pointwiseEnergy` (`main.tex:778`):
$E_0(t, \xi) \le 6 E_0(0, \xi) e^{-\frac{\rho(\xi)}{2} t}$ for all $t \ge 0$. -/
theorem pointwiseEnergy_decay {n : ℕ} (u₀hat u₁hat : ℂ) {t : ℝ} (ht : 0 ≤ t)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    pointwiseEnergy u₀hat u₁hat t ξ ≤
      6 * pointwiseEnergy u₀hat u₁hat 0 ξ * Real.exp (-(multiplierRho ξ / 2) * t) := by
  have hlow := (lemma_modEnergy_equiv u₀hat u₁hat t ξ).1
  have hdec := modEnergy_decay u₀hat u₁hat ht ξ
  have hupp := (lemma_modEnergy_equiv u₀hat u₁hat 0 ξ).2
  have hexp_nn : 0 ≤ Real.exp (-(multiplierRho ξ / 2) * t) := (Real.exp_pos _).le
  have hstep : modEnergy u₀hat u₁hat 0 ξ * Real.exp (-(multiplierRho ξ / 2) * t) ≤
      3 * pointwiseEnergy u₀hat u₁hat 0 ξ * Real.exp (-(multiplierRho ξ / 2) * t) :=
    mul_le_mul_of_nonneg_right hupp hexp_nn
  linarith

/-! ### Proposition 3.1 (``) -/

/-- **Proposition 3.1, Part 1** (``, `main.tex:782–786`):
pointwise Fourier-space energy decay estimate for all $t \ge 0$ and $\xi \in \mathbb{R}^n$. -/
theorem proposition_pointwise_energy_decay {n : ℕ} (u₀hat u₁hat : ℂ) {t : ℝ} (ht : 0 ≤ t)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    shiftedLogWeight ξ * ‖fourierSolDeriv u₀hat u₁hat t ξ‖ ^ 2 +
      logWeight ξ * shiftedLogWeight ξ * ‖fourierSol u₀hat u₁hat t ξ‖ ^ 2 ≤
    6 * shiftedLogWeight ξ * Real.exp (-(multiplierRho ξ / 2) * t) * ‖u₁hat‖ ^ 2 +
      6 * logWeight ξ * shiftedLogWeight ξ * Real.exp (-(multiplierRho ξ / 2) * t) *
        ‖u₀hat‖ ^ 2 := by
  have h := pointwiseEnergy_decay u₀hat u₁hat ht ξ
  rw [pointwiseEnergy_zero] at h
  unfold pointwiseEnergy at h
  linarith

/-- **Proposition 3.1, Part 2** (``, `main.tex:787`):
pointwise Fourier-space solution decay estimate for all $t \ge 0$ and $\xi \ne 0$:
$|\hat{u}(t,\xi)|^2 \le 6 \frac{e^{-\frac{\rho(\xi)}{2} t}}{\log(1+|\xi|^2)} |\hat{u}_1|^2
  + 6 e^{-\frac{\rho(\xi)}{2} t} |\hat{u}_0|^2$. -/
theorem proposition_pointwise_sol_decay {n : ℕ} (u₀hat u₁hat : ℂ) {t : ℝ} (ht : 0 ≤ t)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    ‖fourierSol u₀hat u₁hat t ξ‖ ^ 2 ≤
      6 * (Real.exp (-(multiplierRho ξ / 2) * t) / logWeight ξ) * ‖u₁hat‖ ^ 2 +
      6 * Real.exp (-(multiplierRho ξ / 2) * t) * ‖u₀hat‖ ^ 2 := by
  have h1 := proposition_pointwise_energy_decay u₀hat u₁hat ht ξ
  have hw_pos : 0 < logWeight ξ := logWeight_pos hξ
  have hs_pos : 0 < shiftedLogWeight ξ := shiftedLogWeight_pos ξ
  have hprod_pos : 0 < logWeight ξ * shiftedLogWeight ξ := mul_pos hw_pos hs_pos
  have hv_nn : 0 ≤ shiftedLogWeight ξ * ‖fourierSolDeriv u₀hat u₁hat t ξ‖ ^ 2 :=
    mul_nonneg hs_pos.le (sq_nonneg _)
  have hle : logWeight ξ * shiftedLogWeight ξ * ‖fourierSol u₀hat u₁hat t ξ‖ ^ 2 ≤
      6 * shiftedLogWeight ξ * Real.exp (-(multiplierRho ξ / 2) * t) * ‖u₁hat‖ ^ 2 +
        6 * logWeight ξ * shiftedLogWeight ξ * Real.exp (-(multiplierRho ξ / 2) * t) *
          ‖u₀hat‖ ^ 2 := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hle hprod_pos.le
  have hlhs : logWeight ξ * shiftedLogWeight ξ * ‖fourierSol u₀hat u₁hat t ξ‖ ^ 2 /
      (logWeight ξ * shiftedLogWeight ξ) = ‖fourierSol u₀hat u₁hat t ξ‖ ^ 2 := by
    field_simp [hw_pos.ne', hs_pos.ne']
  have hrhs : (6 * shiftedLogWeight ξ * Real.exp (-(multiplierRho ξ / 2) * t) * ‖u₁hat‖ ^ 2 +
      6 * logWeight ξ * shiftedLogWeight ξ * Real.exp (-(multiplierRho ξ / 2) * t) * ‖u₀hat‖ ^ 2) /
      (logWeight ξ * shiftedLogWeight ξ) =
      6 * (Real.exp (-(multiplierRho ξ / 2) * t) / logWeight ξ) * ‖u₁hat‖ ^ 2 +
        6 * Real.exp (-(multiplierRho ξ / 2) * t) * ‖u₀hat‖ ^ 2 := by
    field_simp [hw_pos.ne', hs_pos.ne']
  linarith

/-! ### Proposition 3.2: Global `L²` decay via the multiplier method (`n ≥ 3`) -/

private lemma div_one_add_le_log_one_add {s : ℝ} (hs : 0 ≤ s) :
    s / (1 + s) ≤ Real.log (1 + s) := by
  have h1s : 0 < 1 + s := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.2 h1s)
  rw [Real.log_inv] at h
  have hsub : 1 - (1 + s)⁻¹ = s / (1 + s) := by
    field_simp [h1s.ne']
    ring
  linarith

private lemma ae_ne_zero_euclideanSpace {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn)
  rw [ae_iff]
  have hset : {ξ : EuclideanSpace ℝ (Fin n) | ¬ ξ ≠ 0} = {0} := by
    ext ξ; simp
  rw [hset]
  exact measure_singleton (0 : EuclideanSpace ℝ (Fin n))

private lemma exp_neg_half_rho_le_lowFreq {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ ≤ deltaZero) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-(multiplierRho ξ / 2) * t) ≤ (1 + ‖ξ‖ ^ 2) ^ (-(t / 4)) := by
  rw [multiplierRho_of_le_deltaZero hξ, Real.rpow_def_of_pos (by positivity)]
  refine Real.exp_le_exp.2 ?_
  have hw_nn : 0 ≤ logWeight ξ := logWeight_nonneg ξ
  have hs_ge : 1 ≤ shiftedLogWeight ξ := one_le_shiftedLogWeight ξ
  have hmul : logWeight ξ ≤ logWeight ξ * shiftedLogWeight ξ := by nlinarith
  rw [logWeight_def] at hmul ⊢
  nlinarith

private lemma inv_logWeight_le_two_div_norm_sq {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ0 : ξ ≠ 0) (hξ : ‖ξ‖ ≤ deltaZero) :
    1 / logWeight ξ ≤ 2 / ‖ξ‖ ^ 2 := by
  have hn_pos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hξ0)
  have hw_pos : 0 < logWeight ξ := logWeight_pos hξ0
  have h1 : ‖ξ‖ ^ 2 / (1 + ‖ξ‖ ^ 2) ≤ logWeight ξ := by
    rw [logWeight_def]
    exact div_one_add_le_log_one_add (sq_nonneg ‖ξ‖)
  have h2 : 1 + ‖ξ‖ ^ 2 ≤ 2 := by
    have hlt : ‖ξ‖ < 1 := lt_of_le_of_lt hξ deltaZero_lt_one
    nlinarith [norm_nonneg ξ]
  rw [div_le_div_iff₀ hw_pos hn_pos]
  have h3 : ‖ξ‖ ^ 2 ≤ logWeight ξ * (1 + ‖ξ‖ ^ 2) := (div_le_iff₀ (by positivity)).1 h1
  nlinarith

private lemma lowFreq_zone_decay {n : ℕ} (hn : 3 ≤ n) :
    ∃ L₁ > 0, ∃ L₂ > 0,
      ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        Integrable (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) →
        Integrable (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) →
        ∀ t > 0,
          (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ deltaZero},
            ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ‖ ^ 2) ≤
            L₁ * t ^ (-((n - 2 : ℝ) / 2)) * l1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 +
            L₂ * t ^ (-(n : ℝ) / 2) * l1Norm (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hp1 : (-1 : ℝ) < (n : ℝ) - 3 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hp2 : (-1 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨C₁, hC₁, hI₁⟩ := exists_lowFreqIntegral_le hp1
  obtain ⟨C₂, hC₂, hI₂⟩ := exists_lowFreqIntegral_le hp2
  have hω : 0 < MvPolynomial.sphereSurfaceArea n := MvPolynomial.sphereSurfaceArea_pos hn1
  refine ⟨12 * MvPolynomial.sphereSurfaceArea n * C₁ * (1 / 4 : ℝ) ^ (-((n - 2 : ℝ) / 2)),
    by positivity, 6 * MvPolynomial.sphereSurfaceArea n * C₂ * (1 / 4 : ℝ) ^ (-(n : ℝ) / 2),
    by positivity, ?_⟩
  intro u₀ u₁ hu₀ hu₁ t ht
  set A : Set (EuclideanSpace ℝ (Fin n)) := {ξ | ‖ξ‖ ≤ deltaZero}
  have hA_meas : MeasurableSet A :=
    measurableSet_le continuous_norm.measurable measurable_const
  let g₁ : ℝ → ℝ := fun r ↦ (1 + r ^ 2) ^ (-(t / 4)) / r ^ 2
  let g₂ : ℝ → ℝ := fun r ↦ (1 + r ^ 2) ^ (-(t / 4))
  have hsub_Icc : Set.Icc (0 : ℝ) deltaZero ⊆ Set.Icc (0 : ℝ) 1 :=
    Icc_subset_Icc_right deltaZero_lt_one.le
  have hg₁_eq : ∀ r ∈ Set.Ioo (0 : ℝ) deltaZero,
      r ^ (n - 1) * g₁ r = (1 + r ^ 2) ^ (-(t / 4)) * r ^ ((n : ℝ) - 3) := by
    intro r hr
    have hr0 : r ≠ 0 := hr.1.ne'
    have hexp_nat : n - 1 = (n - 3) + 2 := by omega
    have hrpow : r ^ (n - 3) = r ^ ((n : ℝ) - 3) := by
      rw [← Real.rpow_natCast, Nat.cast_sub hn]
      norm_num
    dsimp [g₁]
    rw [hexp_nat, pow_add, ← hrpow]
    field_simp [hr0]
  have hint_r1 : IntegrableOn (fun r : ℝ ↦ (1 + r ^ 2) ^ (-(t / 4)) * r ^ ((n : ℝ) - 3))
      (Set.Icc 0 deltaZero) :=
    (integrableOn_lowFreqIntegrand_Icc hp1 (t / 4)).mono_set hsub_Icc
  have hg₁_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g₁ ‖ξ‖) A := by
    rw [integrableOn_radial_norm_le_iff hn1, integrableOn_Icc_iff_integrableOn_Ioo]
    exact (hint_r1.mono_set Ioo_subset_Icc_self).congr_fun
      (fun r hr ↦ (hg₁_eq r hr).symm) measurableSet_Ioo
  have hg₁_bound : (∫ ξ in A, g₁ ‖ξ‖) ≤
      MvPolynomial.sphereSurfaceArea n * C₁ * (1 / 4 : ℝ) ^ (-((n - 2 : ℝ) / 2)) *
        t ^ (-((n - 2 : ℝ) / 2)) := by
    rw [setIntegral_radial_norm_le hn1 g₁, integral_Icc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hg₁_eq, ← integral_Icc_eq_integral_Ioo]
    have h1 := setIntegral_Icc_le_lowFreqIntegral hp1 deltaZero_lt_one.le (t / 4)
    have h2 := hI₁ (t / 4) (by positivity)
    have hexp_eq : -(((n : ℝ) - 3) + 1) / 2 = -((n - 2 : ℝ) / 2) := by ring
    have hpow : (t / 4) ^ (-((n - 2 : ℝ) / 2)) =
        (1 / 4 : ℝ) ^ (-((n - 2 : ℝ) / 2)) * t ^ (-((n - 2 : ℝ) / 2)) := by
      rw [show t / 4 = (1 / 4 : ℝ) * t by ring, Real.mul_rpow (by positivity) ht.le]
    rw [hexp_eq, hpow] at h2
    calc
      MvPolynomial.sphereSurfaceArea n *
          ∫ r in Set.Icc 0 deltaZero, (1 + r ^ 2) ^ (-(t / 4)) * r ^ ((n : ℝ) - 3)
        ≤ MvPolynomial.sphereSurfaceArea n * lowFreqIntegral ((n : ℝ) - 3) (t / 4) :=
            mul_le_mul_of_nonneg_left h1 hω.le
      _ ≤ MvPolynomial.sphereSurfaceArea n *
            (C₁ * ((1 / 4 : ℝ) ^ (-((n - 2 : ℝ) / 2)) * t ^ (-((n - 2 : ℝ) / 2)))) :=
            mul_le_mul_of_nonneg_left h2 hω.le
      _ = MvPolynomial.sphereSurfaceArea n * C₁ * (1 / 4 : ℝ) ^ (-((n - 2 : ℝ) / 2)) *
            t ^ (-((n - 2 : ℝ) / 2)) := by ring
  have hg₂_eq : ∀ r : ℝ,
      r ^ (n - 1) * g₂ r = (1 + r ^ 2) ^ (-(t / 4)) * r ^ ((n : ℝ) - 1) := by
    intro r
    have hrpow : r ^ (n - 1) = r ^ ((n : ℝ) - 1) := by
      rw [← Real.rpow_natCast, Nat.cast_sub hn1, Nat.cast_one]
    dsimp [g₂]
    rw [hrpow, mul_comm]
  have hint_r2 : IntegrableOn (fun r : ℝ ↦ (1 + r ^ 2) ^ (-(t / 4)) * r ^ ((n : ℝ) - 1))
      (Set.Icc 0 deltaZero) :=
    (integrableOn_lowFreqIntegrand_Icc hp2 (t / 4)).mono_set hsub_Icc
  have hg₂_int : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g₂ ‖ξ‖) A := by
    rw [integrableOn_radial_norm_le_iff hn1]
    simpa only [hg₂_eq] using hint_r2
  have hg₂_bound : (∫ ξ in A, g₂ ‖ξ‖) ≤
      MvPolynomial.sphereSurfaceArea n * C₂ * (1 / 4 : ℝ) ^ (-(n : ℝ) / 2) *
        t ^ (-(n : ℝ) / 2) := by
    rw [setIntegral_radial_norm_le hn1 g₂]
    simp_rw [hg₂_eq]
    have h1 := setIntegral_Icc_le_lowFreqIntegral hp2 deltaZero_lt_one.le (t / 4)
    have h2 := hI₂ (t / 4) (by positivity)
    have hexp_eq : -(((n : ℝ) - 1) + 1) / 2 = -(n : ℝ) / 2 := by ring
    have hpow : (t / 4) ^ (-(n : ℝ) / 2) =
        (1 / 4 : ℝ) ^ (-(n : ℝ) / 2) * t ^ (-(n : ℝ) / 2) := by
      rw [show t / 4 = (1 / 4 : ℝ) * t by ring, Real.mul_rpow (by positivity) ht.le]
    rw [hexp_eq, hpow] at h2
    calc
      MvPolynomial.sphereSurfaceArea n *
          ∫ r in Set.Icc 0 deltaZero, (1 + r ^ 2) ^ (-(t / 4)) * r ^ ((n : ℝ) - 1)
        ≤ MvPolynomial.sphereSurfaceArea n * lowFreqIntegral ((n : ℝ) - 1) (t / 4) :=
            mul_le_mul_of_nonneg_left h1 hω.le
      _ ≤ MvPolynomial.sphereSurfaceArea n *
            (C₂ * ((1 / 4 : ℝ) ^ (-(n : ℝ) / 2) * t ^ (-(n : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_left h2 hω.le
      _ = MvPolynomial.sphereSurfaceArea n * C₂ * (1 / 4 : ℝ) ^ (-(n : ℝ) / 2) *
            t ^ (-(n : ℝ) / 2) := by ring
  set a₁ : ℝ := 12 * l1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2
  set a₀ : ℝ := 6 * l1Norm (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2
  have hae : ∀ᵐ ξ ∂volume.restrict A,
      ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ‖ ^ 2 ≤ a₁ * g₁ ‖ξ‖ + a₀ * g₂ ‖ξ‖ := by
    filter_upwards [ae_restrict_mem hA_meas,
      ae_restrict_of_ae (coeFn_paperFourierLp_plateSolution u₀ u₁ t),
      ae_restrict_of_ae (coeFn_paperFourierLp_of_integrable hu₀),
      ae_restrict_of_ae (coeFn_paperFourierLp_of_integrable hu₁),
      ae_restrict_of_ae (ae_ne_zero_euclideanSpace hn1)]
      with ξ hξA hsol h0 h1 hξ0
    rw [hsol]
    have hpw := proposition_pointwise_sol_decay (paperFourierLp n u₀ ξ)
      (paperFourierLp n u₁ ξ) ht.le hξ0
    have hnorm0 : ‖paperFourierLp n u₀ ξ‖ ^ 2 ≤ l1Norm (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 := by
      rw [h0]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_paperFourier_le_l1Norm ξ) 2
    have hnorm1 : ‖paperFourierLp n u₁ ξ‖ ^ 2 ≤ l1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 := by
      rw [h1]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_paperFourier_le_l1Norm ξ) 2
    have hexp := exp_neg_half_rho_le_lowFreq hξA ht.le
    have hinv := inv_logWeight_le_two_div_norm_sq hξ0 hξA
    have hterm1 : 6 * (Real.exp (-(multiplierRho ξ / 2) * t) / logWeight ξ) *
        ‖paperFourierLp n u₁ ξ‖ ^ 2 ≤ a₁ * g₁ ‖ξ‖ := by
      have hdiv : Real.exp (-(multiplierRho ξ / 2) * t) / logWeight ξ ≤ 2 * g₁ ‖ξ‖ := by
        rw [div_eq_mul_inv, show 2 * g₁ ‖ξ‖ = (1 + ‖ξ‖ ^ 2) ^ (-(t / 4)) * (2 / ‖ξ‖ ^ 2) by
          dsimp [g₁]; ring]
        exact mul_le_mul hexp (by simpa only [one_div] using hinv)
          (inv_nonneg.2 (logWeight_nonneg ξ)) (by positivity)
      have h2 := mul_le_mul hdiv hnorm1 (sq_nonneg _) (by dsimp [g₁]; positivity)
      dsimp only [a₁]
      linarith
    have hterm0 : 6 * Real.exp (-(multiplierRho ξ / 2) * t) *
        ‖paperFourierLp n u₀ ξ‖ ^ 2 ≤ a₀ * g₂ ‖ξ‖ := by
      have h2 := mul_le_mul hexp hnorm0 (sq_nonneg _) (by positivity)
      dsimp only [a₀, g₂]
      linarith
    linarith
  have hint_lhs : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ‖ ^ 2) A :=
    (integrable_norm_sq_lp _).integrableOn
  have hint_rhs : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      a₁ * g₁ ‖ξ‖ + a₀ * g₂ ‖ξ‖) A :=
    (hg₁_int.const_mul a₁).add (hg₂_int.const_mul a₀)
  calc
    (∫ ξ in A, ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ‖ ^ 2)
      ≤ ∫ ξ in A, (a₁ * g₁ ‖ξ‖ + a₀ * g₂ ‖ξ‖) :=
          setIntegral_mono_ae_restrict hint_lhs hint_rhs hae
    _ = a₁ * (∫ ξ in A, g₁ ‖ξ‖) + a₀ * (∫ ξ in A, g₂ ‖ξ‖) := by
          rw [integral_add (hg₁_int.const_mul a₁) (hg₂_int.const_mul a₀),
            integral_const_mul, integral_const_mul]
    _ ≤ a₁ * (MvPolynomial.sphereSurfaceArea n * C₁ * (1 / 4 : ℝ) ^ (-((n - 2 : ℝ) / 2)) *
            t ^ (-((n - 2 : ℝ) / 2))) +
          a₀ * (MvPolynomial.sphereSurfaceArea n * C₂ * (1 / 4 : ℝ) ^ (-(n : ℝ) / 2) *
            t ^ (-(n : ℝ) / 2)) :=
          add_le_add
            (mul_le_mul_of_nonneg_left hg₁_bound (by dsimp [a₁]; positivity))
            (mul_le_mul_of_nonneg_left hg₂_bound (by dsimp [a₀]; positivity))
    _ = 12 * MvPolynomial.sphereSurfaceArea n * C₁ * (1 / 4 : ℝ) ^ (-((n - 2 : ℝ) / 2)) *
          t ^ (-((n - 2 : ℝ) / 2)) * l1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 +
        6 * MvPolynomial.sphereSurfaceArea n * C₂ * (1 / 4 : ℝ) ^ (-(n : ℝ) / 2) *
          t ^ (-(n : ℝ) / 2) * l1Norm (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 := by
          dsimp [a₁, a₀]; ring

private lemma highFreq_zone_decay {n : ℕ} (hn : 3 ≤ n) :
    ∃ H₁ > 0, ∃ H₂ > 0,
      ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        MemY ((n - 2 : ℝ) / 2) u₀ →
        MemY ((n - 2 : ℝ) / 2) u₁ →
        ∀ t > 0,
          (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ deltaZero}ᶜ,
            ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ‖ ^ 2) ≤
            H₁ * t ^ (-((n - 2 : ℝ) / 2)) * yNormSq ((n - 2 : ℝ) / 2) u₀ +
            H₂ * t ^ (-(n : ℝ) / 2) * yNormSq ((n - 2 : ℝ) / 2) u₁ := by
  have hn_real : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hν_pos : (0 : ℝ) < (n : ℝ) / 2 := by linarith
  have hν'_pos : (0 : ℝ) < (n - 2 : ℝ) / 2 := by linarith
  set w₀ : ℝ := Real.log (1 + deltaZero ^ 2)
  have hw₀_pos : 0 < w₀ := Real.log_pos (by nlinarith [deltaZero_pos])
  set M₀ : ℝ := (1 + w₀) / w₀
  have hM₀_pos : 0 < M₀ := by positivity
  set K₀ : ℝ := (((1 / 4 : ℝ)⁻¹ * ((n - 2 : ℝ) / 2)) / Real.exp 1) ^ ((n - 2 : ℝ) / 2)
  set K₁ : ℝ := (((1 / 4 : ℝ)⁻¹ * ((n : ℝ) / 2)) / Real.exp 1) ^ ((n : ℝ) / 2)
  have hK₀_pos : 0 < K₀ := by positivity
  have hK₁_pos : 0 < K₁ := by positivity
  refine ⟨6 * K₀, by positivity, 6 * K₁ * M₀, by positivity, ?_⟩
  intro u₀ u₁ hu₀ hu₁ t ht
  set A : Set (EuclideanSpace ℝ (Fin n)) := {ξ | ‖ξ‖ ≤ deltaZero}
  have hA_meas : MeasurableSet A :=
    measurableSet_le continuous_norm.measurable measurable_const
  have hexp_bound : ∀ {ν : ℝ}, 0 < ν → ∀ {ξ : EuclideanSpace ℝ (Fin n)}, deltaZero < ‖ξ‖ →
      Real.exp (-(multiplierRho ξ / 2) * t) ≤
        (((1 / 4 : ℝ)⁻¹ * ν) / Real.exp 1) ^ ν * t ^ (-ν) * shiftedLogWeight ξ ^ ν := by
    intro ν hν ξ hξ
    have h1 := rpow_mul_exp_shiftedLog_le (c := 1 / 4) (by norm_num) hν (-1) ξ ht.le
    rw [multiplierRho_of_deltaZero_lt hξ]
    have harg : -(1 / (2 * shiftedLogWeight ξ) / 2) * t =
        -(1 / 4) * (1 + Real.log (1 + ‖ξ‖ ^ 2)) ^ (-1 : ℝ) * t := by
      rw [Real.rpow_neg_one, ← shiftedLogWeight_def]
      field_simp [(shiftedLogWeight_pos ξ).ne']
      ring
    rw [harg]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht.le (-ν))
    have hcancel : t ^ (-ν) * (t ^ ν *
        Real.exp (-(1 / 4) * (1 + Real.log (1 + ‖ξ‖ ^ 2)) ^ (-1 : ℝ) * t)) =
        Real.exp (-(1 / 4) * (1 + Real.log (1 + ‖ξ‖ ^ 2)) ^ (-1 : ℝ) * t) := by
      rw [← mul_assoc, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [hcancel, neg_neg, one_mul, ← shiftedLogWeight_def] at h2
    calc
      Real.exp (-(1 / 4) * shiftedLogWeight ξ ^ (-1 : ℝ) * t)
        ≤ t ^ (-ν) * ((((1 / 4 : ℝ)⁻¹ * ν) / Real.exp 1) ^ ν * shiftedLogWeight ξ ^ ν) := h2
      _ = (((1 / 4 : ℝ)⁻¹ * ν) / Real.exp 1) ^ ν * t ^ (-ν) * shiftedLogWeight ξ ^ ν := by ring
  set b₁ : ℝ := 6 * K₁ * M₀ * t ^ (-(n : ℝ) / 2)
  set b₀ : ℝ := 6 * K₀ * t ^ (-((n - 2 : ℝ) / 2))
  have hae : ∀ᵐ ξ ∂volume.restrict Aᶜ,
      ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ‖ ^ 2 ≤
        b₁ * (shiftedLogWeight ξ ^ ((n - 2 : ℝ) / 2) * ‖paperFourierLp n u₁ ξ‖ ^ 2) +
        b₀ * (shiftedLogWeight ξ ^ ((n - 2 : ℝ) / 2) * ‖paperFourierLp n u₀ ξ‖ ^ 2) := by
    filter_upwards [ae_restrict_mem hA_meas.compl,
      ae_restrict_of_ae (coeFn_paperFourierLp_plateSolution u₀ u₁ t)] with ξ hξAc hsol
    have hgt : deltaZero < ‖ξ‖ := not_le.1 hξAc
    have hξ0 : ξ ≠ 0 := norm_pos_iff.1 (deltaZero_pos.trans hgt)
    rw [hsol]
    have hpw := proposition_pointwise_sol_decay (paperFourierLp n u₀ ξ)
      (paperFourierLp n u₁ ξ) ht.le hξ0
    have hw_ge : w₀ ≤ logWeight ξ := by
      rw [logWeight_def]
      exact Real.log_le_log (by positivity) (by nlinarith [deltaZero_pos, hgt])
    have hw_pos : 0 < logWeight ξ := hw₀_pos.trans_le hw_ge
    have hratio : shiftedLogWeight ξ / logWeight ξ ≤ M₀ := by
      rw [shiftedLogWeight_def, ← logWeight_def, div_le_iff₀ hw_pos]
      dsimp only [M₀]
      rw [div_mul_eq_mul_div, le_div_iff₀ hw₀_pos]
      nlinarith
    have hsplit : shiftedLogWeight ξ ^ ((n : ℝ) / 2) =
        shiftedLogWeight ξ * shiftedLogWeight ξ ^ ((n - 2 : ℝ) / 2) := by
      rw [show (n : ℝ) / 2 = 1 + (n - 2 : ℝ) / 2 by ring,
        Real.rpow_add (shiftedLogWeight_pos ξ), Real.rpow_one]
    have h1_exp : Real.exp (-(multiplierRho ξ / 2) * t) / logWeight ξ ≤
        K₁ * M₀ * t ^ (-(n : ℝ) / 2) * shiftedLogWeight ξ ^ ((n - 2 : ℝ) / 2) := by
      have hb : Real.exp (-(multiplierRho ξ / 2) * t) ≤
          K₁ * t ^ (-(n : ℝ) / 2) * shiftedLogWeight ξ ^ ((n : ℝ) / 2) := by
        rw [show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring]
        exact hexp_bound hν_pos hgt
      have hdiv := div_le_div_of_nonneg_right hb hw_pos.le
      rw [hsplit] at hdiv
      have hrw : K₁ * t ^ (-(n : ℝ) / 2) *
            (shiftedLogWeight ξ * shiftedLogWeight ξ ^ ((n - 2 : ℝ) / 2)) / logWeight ξ =
          (K₁ * t ^ (-(n : ℝ) / 2) * shiftedLogWeight ξ ^ ((n - 2 : ℝ) / 2)) *
            (shiftedLogWeight ξ / logWeight ξ) := by ring
      rw [hrw] at hdiv
      have hmul := mul_le_mul_of_nonneg_left hratio
        (mul_nonneg (mul_nonneg hK₁_pos.le (Real.rpow_nonneg ht.le (-(n : ℝ) / 2)))
          (Real.rpow_nonneg (shiftedLogWeight_pos ξ).le ((n - 2 : ℝ) / 2)))
      linarith
    have h0_exp : Real.exp (-(multiplierRho ξ / 2) * t) ≤
        K₀ * t ^ (-((n - 2 : ℝ) / 2)) * shiftedLogWeight ξ ^ ((n - 2 : ℝ) / 2) :=
      hexp_bound hν'_pos hgt
    have hterm1 : 6 * (Real.exp (-(multiplierRho ξ / 2) * t) / logWeight ξ) *
        ‖paperFourierLp n u₁ ξ‖ ^ 2 ≤
        b₁ * (shiftedLogWeight ξ ^ ((n - 2 : ℝ) / 2) * ‖paperFourierLp n u₁ ξ‖ ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_right h1_exp (sq_nonneg ‖paperFourierLp n u₁ ξ‖)
      dsimp only [b₁]
      linarith
    have hterm0 : 6 * Real.exp (-(multiplierRho ξ / 2) * t) * ‖paperFourierLp n u₀ ξ‖ ^ 2 ≤
        b₀ * (shiftedLogWeight ξ ^ ((n - 2 : ℝ) / 2) * ‖paperFourierLp n u₀ ξ‖ ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_right h0_exp (sq_nonneg ‖paperFourierLp n u₀ ξ‖)
      dsimp only [b₀]
      linarith
    linarith
  have hint_lhs : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ‖ ^ 2) Aᶜ :=
    (integrable_norm_sq_lp _).integrableOn
  have hint_u₁ : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      b₁ * (shiftedLogWeight ξ ^ ((n - 2 : ℝ) / 2) * ‖paperFourierLp n u₁ ξ‖ ^ 2)) Aᶜ :=
    (hu₁.const_mul b₁).integrableOn
  have hint_u₀ : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      b₀ * (shiftedLogWeight ξ ^ ((n - 2 : ℝ) / 2) * ‖paperFourierLp n u₀ ξ‖ ^ 2)) Aᶜ :=
    (hu₀.const_mul b₀).integrableOn
  have hle_u₁ : (∫ ξ in Aᶜ, shiftedLogWeight ξ ^ ((n - 2 : ℝ) / 2) *
      ‖paperFourierLp n u₁ ξ‖ ^ 2) ≤ yNormSq ((n - 2 : ℝ) / 2) u₁ :=
    setIntegral_le_integral hu₁ (Eventually.of_forall fun ξ ↦
      mul_nonneg (Real.rpow_nonneg (shiftedLogWeight_pos ξ).le _) (sq_nonneg _))
  have hle_u₀ : (∫ ξ in Aᶜ, shiftedLogWeight ξ ^ ((n - 2 : ℝ) / 2) *
      ‖paperFourierLp n u₀ ξ‖ ^ 2) ≤ yNormSq ((n - 2 : ℝ) / 2) u₀ :=
    setIntegral_le_integral hu₀ (Eventually.of_forall fun ξ ↦
      mul_nonneg (Real.rpow_nonneg (shiftedLogWeight_pos ξ).le _) (sq_nonneg _))
  calc
    (∫ ξ in Aᶜ, ‖paperFourierLp n (plateSolution u₀ u₁ t) ξ‖ ^ 2)
      ≤ ∫ ξ in Aᶜ,
          (b₁ * (shiftedLogWeight ξ ^ ((n - 2 : ℝ) / 2) * ‖paperFourierLp n u₁ ξ‖ ^ 2) +
            b₀ * (shiftedLogWeight ξ ^ ((n - 2 : ℝ) / 2) * ‖paperFourierLp n u₀ ξ‖ ^ 2)) :=
          setIntegral_mono_ae_restrict hint_lhs (hint_u₁.add hint_u₀) hae
    _ = b₁ * (∫ ξ in Aᶜ, shiftedLogWeight ξ ^ ((n - 2 : ℝ) / 2) * ‖paperFourierLp n u₁ ξ‖ ^ 2) +
          b₀ * (∫ ξ in Aᶜ, shiftedLogWeight ξ ^ ((n - 2 : ℝ) / 2) *
            ‖paperFourierLp n u₀ ξ‖ ^ 2) := by
          rw [integral_add hint_u₁ hint_u₀, integral_const_mul, integral_const_mul]
    _ ≤ b₁ * yNormSq ((n - 2 : ℝ) / 2) u₁ + b₀ * yNormSq ((n - 2 : ℝ) / 2) u₀ :=
          add_le_add
            (mul_le_mul_of_nonneg_left hle_u₁ (by dsimp [b₁]; positivity))
            (mul_le_mul_of_nonneg_left hle_u₀ (by dsimp [b₀]; positivity))
    _ = 6 * K₀ * t ^ (-((n - 2 : ℝ) / 2)) * yNormSq ((n - 2 : ℝ) / 2) u₀ +
        6 * K₁ * M₀ * t ^ (-(n : ℝ) / 2) * yNormSq ((n - 2 : ℝ) / 2) u₁ := by
          dsimp [b₁, b₀]; ring

/-- **Proposition 3.2** (`main.tex:793–844`): global `L²` algebraic decay via the multiplier method
for $n \ge 3$ and initial data $u_0, u_1 \in L^1(\mathbb{R}^n) \cap Y^{(n-2)/2}$. -/
theorem proposition_multiplier_l2_decay {n : ℕ} (hn : 3 ≤ n) :
    ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ (u₀ u₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
        Integrable (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) →
        Integrable (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) →
        MemY ((n - 2 : ℝ) / 2) u₀ →
        MemY ((n - 2 : ℝ) / 2) u₁ →
        ∀ t > 0,
          ‖plateSolution u₀ u₁ t‖ ^ 2 ≤
            C₁ * t ^ (-((n - 2 : ℝ) / 2)) *
                (l1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 +
                  yNormSq ((n - 2 : ℝ) / 2) u₀) +
            C₂ * t ^ (-(n : ℝ) / 2) *
                (yNormSq ((n - 2 : ℝ) / 2) u₁ +
                  l1Norm (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2) := by
  obtain ⟨L₁, hL₁, L₂, hL₂, hlow⟩ := lowFreq_zone_decay hn
  obtain ⟨H₁, hH₁, H₂, hH₂, hhigh⟩ := highFreq_zone_decay hn
  have hpi_pos : (0 : ℝ) < (2 * Real.pi) ^ n := by positivity
  set M₁ : ℝ := max L₁ H₁
  set M₂ : ℝ := max L₂ H₂
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le hL₁ (le_max_left _ _)
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le hL₂ (le_max_left _ _)
  refine ⟨((2 * Real.pi) ^ n)⁻¹ * M₁, by positivity,
    ((2 * Real.pi) ^ n)⁻¹ * M₂, by positivity, ?_⟩
  intro u₀ u₁ hu₀ hu₁ hy₀ hy₁ t ht
  set A : Set (EuclideanSpace ℝ (Fin n)) := {ξ | ‖ξ‖ ≤ deltaZero}
  have hA_meas : MeasurableSet A :=
    measurableSet_le continuous_norm.measurable measurable_const
  have hsplit := integral_add_compl hA_meas
    (integrable_norm_sq_lp (paperFourierLp n (plateSolution u₀ u₁ t)))
  have hplanch := integral_norm_sq_paperFourierLp (plateSolution u₀ u₁ t)
  have h1 := hlow u₀ u₁ hu₀ hu₁ t ht
  have h2 := hhigh u₀ u₁ hy₀ hy₁ t ht
  have ht1_nn : 0 ≤ t ^ (-((n - 2 : ℝ) / 2)) := Real.rpow_nonneg ht.le _
  have ht2_nn : 0 ≤ t ^ (-(n : ℝ) / 2) := Real.rpow_nonneg ht.le _
  have hy₀_nn : 0 ≤ yNormSq ((n - 2 : ℝ) / 2) u₀ := yNormSq_nonneg _ _
  have hy₁_nn : 0 ≤ yNormSq ((n - 2 : ℝ) / 2) u₁ := yNormSq_nonneg _ _
  have hsum : (2 * Real.pi) ^ n * ‖plateSolution u₀ u₁ t‖ ^ 2 ≤
      M₁ * t ^ (-((n - 2 : ℝ) / 2)) *
        (l1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 + yNormSq ((n - 2 : ℝ) / 2) u₀) +
      M₂ * t ^ (-(n : ℝ) / 2) *
        (yNormSq ((n - 2 : ℝ) / 2) u₁ + l1Norm (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2) := by
    have hL₁_le : L₁ * t ^ (-((n - 2 : ℝ) / 2)) *
        l1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 ≤
        M₁ * t ^ (-((n - 2 : ℝ) / 2)) * l1Norm (u₁ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) ht1_nn)
        (sq_nonneg _)
    have hH₁_le : H₁ * t ^ (-((n - 2 : ℝ) / 2)) * yNormSq ((n - 2 : ℝ) / 2) u₀ ≤
        M₁ * t ^ (-((n - 2 : ℝ) / 2)) * yNormSq ((n - 2 : ℝ) / 2) u₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) ht1_nn) hy₀_nn
    have hL₂_le : L₂ * t ^ (-(n : ℝ) / 2) * l1Norm (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 ≤
        M₂ * t ^ (-(n : ℝ) / 2) * l1Norm (u₀ : EuclideanSpace ℝ (Fin n) → ℂ) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) ht2_nn)
        (sq_nonneg _)
    have hH₂_le : H₂ * t ^ (-(n : ℝ) / 2) * yNormSq ((n - 2 : ℝ) / 2) u₁ ≤
        M₂ * t ^ (-(n : ℝ) / 2) * yNormSq ((n - 2 : ℝ) / 2) u₁ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) ht2_nn) hy₁_nn
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hpi_pos.le)
  rw [inv_mul_cancel_left₀ hpi_pos.ne'] at hmul
  linarith

end Papers.arxiv_2104_08468
