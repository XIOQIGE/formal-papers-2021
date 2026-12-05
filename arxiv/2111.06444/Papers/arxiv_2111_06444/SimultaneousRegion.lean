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

public import Papers.arxiv_2111_06444.SystemModel
import Mathlib.Topology.Order.IntermediateValue

/-!
# Classical PS-SWIPT MAC: Simultaneous Decoding Achievable Region and Root Thresholds

This module formalizes the simultaneous decoding achievable rate region and boundary root
thresholds from Section II-B of Pouria Nezhadmohammad, Mohsen Abedi, Mohammad Javad Emadi, and
Risto Wichman, *"SWIPT-Enabled Multiple Access Channel: Effects of Decoding Cost and Non-linear
EH Model"* (`arXiv:2111.06444v1`): individual and sum-rate bounds, decoding-cost rate bound,
achievable rate-pair predicate, boundary threshold functions $\Gamma_c, \Gamma_1, \Gamma_2$, and
existence, uniqueness, and strict ordering ($\rho_1^* < \rho_c^*$, $\rho_2^* < \rho_c^*$) of the
power-splitting thresholds in $(0, 1)$.

## Main declarations

* `Papers.arxiv_2111_06444.swiptSimulRate1Bound`,
  `Papers.arxiv_2111_06444.swiptSimulRate2Bound`,
  `Papers.arxiv_2111_06444.swiptSimulSumRateBound`,
  `Papers.arxiv_2111_06444.swiptSimulCostBound`: simultaneous decoding rate and cost bounds.
* `Papers.arxiv_2111_06444.IsSwiptSimulAchievableAt`: achievable rate-pair predicate at fixed
  power-splitting factor $\rho \in [0, 1]$.
* `Papers.arxiv_2111_06444.swiptSimulGammaC`, `Papers.arxiv_2111_06444.swiptSimulGamma1`,
  `Papers.arxiv_2111_06444.swiptSimulGamma2`: boundary threshold functions.
* `Papers.arxiv_2111_06444.existsUnique_swiptSimulGammaC_eq_Np`,
  `Papers.arxiv_2111_06444.existsUnique_swiptSimulGamma1_eq_Np`,
  `Papers.arxiv_2111_06444.existsUnique_swiptSimulGamma2_eq_Np`,
  `Papers.arxiv_2111_06444.swiptSimul_rho1Star_lt_rhocStar`,
  `Papers.arxiv_2111_06444.swiptSimul_rho2Star_lt_rhocStar`: existence, uniqueness, and strict
  ordering of the power-splitting root thresholds.

## Source correspondence

* Section II-B, equations (6)–(9), lines 158–180: `swiptSimulRate1Bound`, `swiptSimulRate2Bound`,
  `swiptSimulSumRateBound`, `swiptSimulCostBound`, `IsSwiptSimulAchievableAt`.
* Section II-B, Theorem 1, lines 209–222: `swiptSimulGammaC`,
  `swiptSimulGamma1`, `swiptSimulGamma2`, `existsUnique_swiptSimulGammaC_eq_Np`,
  `existsUnique_swiptSimulGamma1_eq_Np`, `existsUnique_swiptSimulGamma2_eq_Np`,
  `swiptSimul_rho1Star_lt_rhocStar`, `swiptSimul_rho2Star_lt_rhocStar`.

## Formalization Notes

* None in equations (6)–(9) or the threshold definitions of Section II-B.
-/

public noncomputable section

namespace Papers.arxiv_2111_06444

/-! ### Simultaneous Decoding Rate Bounds and Achievable Region -/

/-- First user's information-decoding rate bound
$g((1 - \rho) h_1^2 P_1 / ((1 - \rho) N + N_p))$. -/
def swiptSimulRate1Bound (h1 P1 N Np ρ : ℝ) : ℝ := swiptIdRate (h1 ^ 2 * P1) N Np ρ

/-- Definitional expansion of `swiptSimulRate1Bound`. -/
theorem swiptSimulRate1Bound_def (h1 P1 N Np ρ : ℝ) :
    swiptSimulRate1Bound h1 P1 N Np ρ = swiptIdRate (h1 ^ 2 * P1) N Np ρ := by rfl

@[simp]
theorem swiptSimulRate1Bound_one (h1 P1 N Np : ℝ) :
    swiptSimulRate1Bound h1 P1 N Np 1 = 0 := swiptIdRate_one _ N Np

/-- Non-negativity of `swiptSimulRate1Bound` for $P_1 \ge 0$, $N \ge 0$, $N_p > 0$, $\rho \le 1$. -/
theorem swiptSimulRate1Bound_nonneg {h1 P1 N Np ρ : ℝ}
    (hP1 : 0 ≤ P1) (hN : 0 ≤ N) (hNp : 0 < Np) (hρ1 : ρ ≤ 1) :
    0 ≤ swiptSimulRate1Bound h1 P1 N Np ρ := swiptIdRate_nonneg (by positivity) hN hNp hρ1

/-- Strict positivity of `swiptSimulRate1Bound` for $h_1, P_1, N_p > 0$, $N \ge 0$, $\rho < 1$. -/
theorem swiptSimulRate1Bound_pos {h1 P1 N Np ρ : ℝ}
    (hh1 : 0 < h1) (hP1 : 0 < P1) (hN : 0 ≤ N) (hNp : 0 < Np) (hρ1 : ρ < 1) :
    0 < swiptSimulRate1Bound h1 P1 N Np ρ :=
  swiptIdRate_pos (mul_pos (sq_pos_of_pos hh1) hP1) hN hNp hρ1

/-- Strict anti-monotonicity of `swiptSimulRate1Bound` on $[0, 1]$. -/
theorem swiptSimulRate1Bound_strictAntiOn_Icc {h1 P1 N Np : ℝ}
    (hh1 : 0 < h1) (hP1 : 0 < P1) (hN : 0 ≤ N) (hNp : 0 < Np) :
    StrictAntiOn (swiptSimulRate1Bound h1 P1 N Np) (Set.Icc 0 1) :=
  swiptIdRate_strictAntiOn_Icc (mul_pos (sq_pos_of_pos hh1) hP1) hN hNp

/-- Continuity of `swiptSimulRate1Bound` on $[0, 1]$. -/
theorem continuousOn_swiptSimulRate1Bound_Icc {h1 P1 N Np : ℝ}
    (hP1 : 0 ≤ P1) (hN : 0 ≤ N) (hNp : 0 < Np) :
    ContinuousOn (swiptSimulRate1Bound h1 P1 N Np) (Set.Icc 0 1) :=
  continuousOn_swiptIdRate_Icc (by positivity) hN hNp

/-- Second user's information-decoding rate bound
$g((1 - \rho) h_2^2 P_2 / ((1 - \rho) N + N_p))$. -/
def swiptSimulRate2Bound (h2 P2 N Np ρ : ℝ) : ℝ := swiptIdRate (h2 ^ 2 * P2) N Np ρ

/-- Definitional expansion of `swiptSimulRate2Bound`. -/
theorem swiptSimulRate2Bound_def (h2 P2 N Np ρ : ℝ) :
    swiptSimulRate2Bound h2 P2 N Np ρ = swiptIdRate (h2 ^ 2 * P2) N Np ρ := by rfl

@[simp]
theorem swiptSimulRate2Bound_one (h2 P2 N Np : ℝ) :
    swiptSimulRate2Bound h2 P2 N Np 1 = 0 := swiptIdRate_one _ N Np

/-- Non-negativity of `swiptSimulRate2Bound` for $P_2 \ge 0$, $N \ge 0$, $N_p > 0$, $\rho \le 1$. -/
theorem swiptSimulRate2Bound_nonneg {h2 P2 N Np ρ : ℝ}
    (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np) (hρ1 : ρ ≤ 1) :
    0 ≤ swiptSimulRate2Bound h2 P2 N Np ρ := swiptIdRate_nonneg (by positivity) hN hNp hρ1

/-- Strict positivity of `swiptSimulRate2Bound` for $h_2, P_2, N_p > 0$, $N \ge 0$, $\rho < 1$. -/
theorem swiptSimulRate2Bound_pos {h2 P2 N Np ρ : ℝ}
    (hh2 : 0 < h2) (hP2 : 0 < P2) (hN : 0 ≤ N) (hNp : 0 < Np) (hρ1 : ρ < 1) :
    0 < swiptSimulRate2Bound h2 P2 N Np ρ :=
  swiptIdRate_pos (mul_pos (sq_pos_of_pos hh2) hP2) hN hNp hρ1

/-- Strict anti-monotonicity of `swiptSimulRate2Bound` on $[0, 1]$. -/
theorem swiptSimulRate2Bound_strictAntiOn_Icc {h2 P2 N Np : ℝ}
    (hh2 : 0 < h2) (hP2 : 0 < P2) (hN : 0 ≤ N) (hNp : 0 < Np) :
    StrictAntiOn (swiptSimulRate2Bound h2 P2 N Np) (Set.Icc 0 1) :=
  swiptIdRate_strictAntiOn_Icc (mul_pos (sq_pos_of_pos hh2) hP2) hN hNp

/-- Continuity of `swiptSimulRate2Bound` on $[0, 1]$. -/
theorem continuousOn_swiptSimulRate2Bound_Icc {h2 P2 N Np : ℝ}
    (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np) :
    ContinuousOn (swiptSimulRate2Bound h2 P2 N Np) (Set.Icc 0 1) :=
  continuousOn_swiptIdRate_Icc (by positivity) hN hNp

/-- Simultaneous decoding information-decoding sum-rate bound
$g((1 - \rho)(h_1^2 P_1 + h_2^2 P_2) / ((1 - \rho) N + N_p))$. -/
def swiptSimulSumRateBound (h1 h2 P1 P2 N Np ρ : ℝ) : ℝ :=
  swiptIdRate (h1 ^ 2 * P1 + h2 ^ 2 * P2) N Np ρ

/-- Definitional expansion of `swiptSimulSumRateBound`. -/
theorem swiptSimulSumRateBound_def (h1 h2 P1 P2 N Np ρ : ℝ) :
    swiptSimulSumRateBound h1 h2 P1 P2 N Np ρ =
      swiptIdRate (h1 ^ 2 * P1 + h2 ^ 2 * P2) N Np ρ := by rfl

@[simp]
theorem swiptSimulSumRateBound_one (h1 h2 P1 P2 N Np : ℝ) :
    swiptSimulSumRateBound h1 h2 P1 P2 N Np 1 = 0 := swiptIdRate_one _ N Np

/-- Non-negativity of `swiptSimulSumRateBound` for $P_1, P_2, N \ge 0$, $N_p > 0$, $\rho \le 1$. -/
theorem swiptSimulSumRateBound_nonneg {h1 h2 P1 P2 N Np ρ : ℝ}
    (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np) (hρ1 : ρ ≤ 1) :
    0 ≤ swiptSimulSumRateBound h1 h2 P1 P2 N Np ρ := swiptIdRate_nonneg (by positivity) hN hNp hρ1

/-- Strict anti-monotonicity of `swiptSimulSumRateBound` on $[0, 1]$. -/
theorem swiptSimulSumRateBound_strictAntiOn_Icc {h1 h2 P1 P2 N Np : ℝ}
    (hh1 : 0 < h1) (hP1 : 0 < P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np) :
    StrictAntiOn (swiptSimulSumRateBound h1 h2 P1 P2 N Np) (Set.Icc 0 1) :=
  swiptIdRate_strictAntiOn_Icc
    (add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hh1) hP1) (by positivity)) hN hNp

/-- Continuity of `swiptSimulSumRateBound` on $[0, 1]$. -/
theorem continuousOn_swiptSimulSumRateBound_Icc {h1 h2 P1 P2 N Np : ℝ}
    (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np) :
    ContinuousOn (swiptSimulSumRateBound h1 h2 P1 P2 N Np) (Set.Icc 0 1) :=
  continuousOn_swiptIdRate_Icc (by positivity) hN hNp

/-- Simultaneous decoding harvested-energy cost rate bound $\varphi^{-1}(P_{\mathrm{EH}})$. -/
def swiptSimulCostBound (φInv ψ : ℝ → ℝ) (h1 h2 P1 P2 N ρ : ℝ) : ℝ :=
  φInv (swiptHarvestedPower ψ h1 h2 P1 P2 N ρ)

/-- Definitional expansion of `swiptSimulCostBound`. -/
theorem swiptSimulCostBound_def (φInv ψ : ℝ → ℝ) (h1 h2 P1 P2 N ρ : ℝ) :
    swiptSimulCostBound φInv ψ h1 h2 P1 P2 N ρ =
      φInv (swiptHarvestedPower ψ h1 h2 P1 P2 N ρ) := by rfl

@[simp]
theorem swiptSimulCostBound_zero (φInv ψ : ℝ → ℝ) (h1 h2 P1 P2 N : ℝ) :
    swiptSimulCostBound φInv ψ h1 h2 P1 P2 N 0 = φInv (ψ 0) := by
  rw [swiptSimulCostBound_def, swiptHarvestedPower_rho_zero]

/-- At $\rho = 0$, `swiptSimulCostBound` vanishes whenever $\psi(0) = 0$ and
$\varphi^{-1}(0) = 0$. -/
theorem swiptSimulCostBound_zero_eq_zero {φInv ψ : ℝ → ℝ}
    (hφInv0 : φInv 0 = 0) (hψ0 : ψ 0 = 0) (h1 h2 P1 P2 N : ℝ) :
    swiptSimulCostBound φInv ψ h1 h2 P1 P2 N 0 = 0 := by
  rw [swiptSimulCostBound_zero, hψ0, hφInv0]

/-- Strict monotonicity of `swiptSimulCostBound` on $[0, 1]$ when $\varphi^{-1}$ and $\psi$ are
strictly increasing on $[0, \infty)$ with $\psi(0) = 0$. -/
theorem swiptSimulCostBound_strictMonoOn_Icc {φInv ψ : ℝ → ℝ} {h1 h2 P1 P2 N : ℝ}
    (hh1 : 0 < h1) (hP1 : 0 < P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N)
    (hφInv_m : StrictMonoOn φInv (Set.Ici 0)) (hψ_m : StrictMonoOn ψ (Set.Ici 0))
    (hψ0 : ψ 0 = 0) : StrictMonoOn (swiptSimulCostBound φInv ψ h1 h2 P1 P2 N) (Set.Icc 0 1) := by
  intro ρ1 hρ1 ρ2 hρ2 hlt
  rw [swiptSimulCostBound_def, swiptSimulCostBound_def, swiptHarvestedPower_def,
    swiptHarvestedPower_def]
  have ha := swiptTotalPower_pos (h2 := h2) hh1 hP1 hP2 hN
  have hp1 := mul_nonneg hρ1.1 ha.le; have hp2 := mul_nonneg hρ2.1 ha.le
  have hψ1 : 0 ≤ ψ (ρ1 * swiptTotalPower h1 h2 P1 P2 N) := by
    have h := hψ_m.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hp1) hp1; rwa [hψ0] at h
  have hψlt := hψ_m (Set.mem_Ici.mpr hp1) (Set.mem_Ici.mpr hp2) (mul_lt_mul_of_pos_right hlt ha)
  exact hφInv_m (Set.mem_Ici.mpr hψ1) (Set.mem_Ici.mpr (hψ1.trans_lt hψlt).le) hψlt

/-- Continuity of `swiptSimulCostBound` on $[0, 1]$. -/
theorem continuousOn_swiptSimulCostBound_Icc {φInv ψ : ℝ → ℝ} {h1 h2 P1 P2 N : ℝ}
    (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hφInv_c : ContinuousOn φInv (Set.Ici 0))
    (hψ_c : ContinuousOn ψ (Set.Ici 0)) (hψ_nn : ∀ x ≥ 0, 0 ≤ ψ x) :
    ContinuousOn (swiptSimulCostBound φInv ψ h1 h2 P1 P2 N) (Set.Icc 0 1) := by
  have ha := swiptTotalPower_nonneg (h1 := h1) (h2 := h2) hP1 hP2 hN
  rw [show swiptSimulCostBound φInv ψ h1 h2 P1 P2 N =
      fun ρ ↦ φInv (ψ (ρ * swiptTotalPower h1 h2 P1 P2 N)) from
    funext fun ρ ↦ by rw [swiptSimulCostBound_def, swiptHarvestedPower_def]]
  have hm : Set.MapsTo (fun ρ : ℝ ↦ ρ * swiptTotalPower h1 h2 P1 P2 N) (Set.Icc 0 1)
      (Set.Ici 0) := fun _ hρ ↦ Set.mem_Ici.mpr (mul_nonneg hρ.1 ha)
  exact hφInv_c.comp (hψ_c.comp (continuous_id.mul continuous_const).continuousOn hm)
    (fun _ hρ ↦ Set.mem_Ici.mpr (hψ_nn _ (hm hρ)))

private lemma swiptIdRate_lt_of_signal_lt {S1 S2 N Np ρ : ℝ}
    (hS1 : 0 ≤ S1) (hlt : S1 < S2) (hN : 0 ≤ N) (hNp : 0 < Np) (hρ1 : ρ < 1) :
    swiptIdRate S1 N Np ρ < swiptIdRate S2 N Np ρ := by
  rw [swiptIdRate_def, swiptIdRate_def]
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1; have hd : 0 < (1 - ρ) * N + Np := by positivity
  have hu : 0 ≤ (1 - ρ) * S1 / ((1 - ρ) * N + Np) := by positivity
  have hv : 0 ≤ (1 - ρ) * S2 / ((1 - ρ) * N + Np) :=
    div_nonneg (mul_nonneg h1ρ.le (by linarith)) hd.le
  exact (macRate_lt_macRate_iff (by linarith) (by linarith)).mpr
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt h1ρ) hd)

private lemma swiptIdRate_add_eq {S1 S2 N Np ρ : ℝ} (hS1 : 0 ≤ S1) (hS2 : 0 ≤ S2) (hN : 0 ≤ N)
    (hNp : 0 < Np) (hρ1 : ρ ≤ 1) :
    let u := (1 - ρ) * S1 / ((1 - ρ) * N + Np); let v := (1 - ρ) * S2 / ((1 - ρ) * N + Np)
    swiptIdRate S1 N Np ρ + swiptIdRate S2 N Np ρ = macRate (u + v + u * v) ∧
      swiptIdRate (S1 + S2) N Np ρ = macRate (u + v) := by
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1; have hd : 0 < (1 - ρ) * N + Np := by positivity
  have hu : 0 ≤ (1 - ρ) * S1 / ((1 - ρ) * N + Np) := by positivity
  have hv : 0 ≤ (1 - ρ) * S2 / ((1 - ρ) * N + Np) := by positivity
  refine ⟨by rw [swiptIdRate_def, swiptIdRate_def, macRate_add (by linarith) (by linarith)], ?_⟩
  rw [swiptIdRate_def, show (1 - ρ) * (S1 + S2) / ((1 - ρ) * N + Np) =
    (1 - ρ) * S1 / ((1 - ρ) * N + Np) + (1 - ρ) * S2 / ((1 - ρ) * N + Np) by ring]

/-- Subadditivity of the Gaussian MAC sum-rate bound relative to the sum of the two single-user
bounds. -/
theorem swiptSimulSumRateBound_le_add {h1 h2 P1 P2 N Np ρ : ℝ}
    (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np) (hρ1 : ρ ≤ 1) :
    swiptSimulSumRateBound h1 h2 P1 P2 N Np ρ ≤
      swiptSimulRate1Bound h1 P1 N Np ρ + swiptSimulRate2Bound h2 P2 N Np ρ := by
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1; have hd : 0 < (1 - ρ) * N + Np := by positivity
  have h := swiptIdRate_add_eq (by positivity : 0 ≤ h1 ^ 2 * P1) (by positivity : 0 ≤ h2 ^ 2 * P2)
    hN hNp hρ1
  have hu : 0 ≤ (1 - ρ) * (h1 ^ 2 * P1) / ((1 - ρ) * N + Np) := by positivity
  have hv : 0 ≤ (1 - ρ) * (h2 ^ 2 * P2) / ((1 - ρ) * N + Np) := by positivity
  rw [swiptSimulSumRateBound_def, swiptSimulRate1Bound_def, swiptSimulRate2Bound_def, h.1, h.2]
  exact (macRate_le_macRate_iff (by linarith) (by linarith [mul_nonneg hu hv])).mpr
    (by linarith [mul_nonneg hu hv])

/-- Strict gap between the Gaussian MAC sum-rate bound and the sum of the two single-user bounds
when both signals are strictly positive and $\rho < 1$. -/
theorem swiptSimulSumRateBound_lt_add {h1 h2 P1 P2 N Np ρ : ℝ}
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hP1 : 0 < P1) (hP2 : 0 < P2)
    (hN : 0 ≤ N) (hNp : 0 < Np) (hρ1 : ρ < 1) :
    swiptSimulSumRateBound h1 h2 P1 P2 N Np ρ <
      swiptSimulRate1Bound h1 P1 N Np ρ + swiptSimulRate2Bound h2 P2 N Np ρ := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1; have hd : 0 < (1 - ρ) * N + Np := by positivity
  have h := swiptIdRate_add_eq (by positivity : 0 ≤ h1 ^ 2 * P1) (by positivity : 0 ≤ h2 ^ 2 * P2)
    hN hNp hρ1.le
  have hu : 0 < (1 - ρ) * (h1 ^ 2 * P1) / ((1 - ρ) * N + Np) :=
    div_pos (mul_pos h1ρ (mul_pos (sq_pos_of_pos hh1) hP1)) hd
  have hv : 0 < (1 - ρ) * (h2 ^ 2 * P2) / ((1 - ρ) * N + Np) :=
    div_pos (mul_pos h1ρ (mul_pos (sq_pos_of_pos hh2) hP2)) hd
  rw [swiptSimulSumRateBound_def, swiptSimulRate1Bound_def, swiptSimulRate2Bound_def, h.1, h.2]
  exact (macRate_lt_macRate_iff (by linarith) (by linarith [mul_pos hu hv])).mpr
    (by linarith [mul_pos hu hv])

/-- Classical PS-SWIPT MAC simultaneous decoding achievable rate-pair constraints. -/
def IsSwiptSimulAchievableAt (φInv ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np ρ R1 R2 : ℝ) : Prop :=
  0 ≤ ρ ∧ ρ ≤ 1 ∧ 0 ≤ R1 ∧ 0 ≤ R2 ∧
  R1 ≤ swiptSimulRate1Bound h1 P1 N Np ρ ∧ R2 ≤ swiptSimulRate2Bound h2 P2 N Np ρ ∧
  R1 + R2 ≤ swiptSimulSumRateBound h1 h2 P1 P2 N Np ρ ∧
  R1 + R2 ≤ swiptSimulCostBound φInv ψ h1 h2 P1 P2 N ρ

@[simp, grind =]
theorem isSwiptSimulAchievableAt_iff
    (φInv ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np ρ R1 R2 : ℝ) :
    IsSwiptSimulAchievableAt φInv ψ h1 h2 P1 P2 N Np ρ R1 R2 ↔
      0 ≤ ρ ∧ ρ ≤ 1 ∧ 0 ≤ R1 ∧ 0 ≤ R2 ∧
      R1 ≤ swiptSimulRate1Bound h1 P1 N Np ρ ∧ R2 ≤ swiptSimulRate2Bound h2 P2 N Np ρ ∧
      R1 + R2 ≤ swiptSimulSumRateBound h1 h2 P1 P2 N Np ρ ∧
      R1 + R2 ≤ swiptSimulCostBound φInv ψ h1 h2 P1 P2 N ρ := Iff.rfl

/-- The zero rate pair $(0, 0)$ is simultaneously achievable at $\rho = 0$ whenever
$P_1, P_2, N \ge 0$, $N_p > 0$, and $0 \le \varphi^{-1}(\psi(0))$. -/
theorem isSwiptSimulAchievableAt_zero {φInv ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np : ℝ}
    (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np) (h0 : 0 ≤ φInv (ψ 0)) :
    IsSwiptSimulAchievableAt φInv ψ h1 h2 P1 P2 N Np 0 0 0 :=
  ⟨le_rfl, zero_le_one, le_rfl, le_rfl, swiptSimulRate1Bound_nonneg hP1 hN hNp zero_le_one,
    swiptSimulRate2Bound_nonneg hP2 hN hNp zero_le_one,
    by simpa using swiptSimulSumRateBound_nonneg hP1 hP2 hN hNp zero_le_one, by simpa using h0⟩

/-- Infeasibility of saturating both single-user rate bounds simultaneously when
$h_1, h_2, P_1, P_2, N_p > 0$ and $\rho < 1$. -/
theorem not_isSwiptSimulAchievableAt_of_rate1_eq_of_rate2_eq {φInv ψ : ℝ → ℝ}
    {h1 h2 P1 P2 N Np ρ R1 R2 : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2) (hP1 : 0 < P1) (hP2 : 0 < P2)
    (hN : 0 ≤ N) (hNp : 0 < Np) (hρ1 : ρ < 1)
    (hR1 : R1 = swiptSimulRate1Bound h1 P1 N Np ρ)
    (hR2 : R2 = swiptSimulRate2Bound h2 P2 N Np ρ) :
    ¬ IsSwiptSimulAchievableAt φInv ψ h1 h2 P1 P2 N Np ρ R1 R2 := by
  intro hAch
  linarith [swiptSimulSumRateBound_lt_add hh1 hh2 hP1 hP2 hN hNp hρ1, hAch.2.2.2.2.2.2.1]

/-! ### Boundary Functions $\Gamma_c, \Gamma_1, \Gamma_2$ and Unique Root Thresholds -/

/-- Boundary function $\Gamma_c(x) = 2^{2 \varphi^{-1}(\psi(x a))} ((1 - x) N + N_p) -
(1 - x) a$. -/
def swiptSimulGammaC (φInv ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np x : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * φInv (ψ (x * swiptTotalPower h1 h2 P1 P2 N))) * ((1 - x) * N + Np) -
    (1 - x) * swiptTotalPower h1 h2 P1 P2 N

/-- Definitional expansion of `swiptSimulGammaC`. -/
theorem swiptSimulGammaC_def (φInv ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np x : ℝ) :
    swiptSimulGammaC φInv ψ h1 h2 P1 P2 N Np x =
      (2 : ℝ) ^ (2 * φInv (ψ (x * swiptTotalPower h1 h2 P1 P2 N))) * ((1 - x) * N + Np) -
        (1 - x) * swiptTotalPower h1 h2 P1 P2 N := by rfl

/-- Boundary function $\Gamma_1(x) = \Gamma_c(x) + (1 - x) h_1^2 P_1$. -/
def swiptSimulGamma1 (φInv ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np x : ℝ) : ℝ :=
  swiptSimulGammaC φInv ψ h1 h2 P1 P2 N Np x + (1 - x) * (h1 ^ 2 * P1)

/-- Definitional expansion of `swiptSimulGamma1`. -/
theorem swiptSimulGamma1_def (φInv ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np x : ℝ) :
    swiptSimulGamma1 φInv ψ h1 h2 P1 P2 N Np x =
      swiptSimulGammaC φInv ψ h1 h2 P1 P2 N Np x + (1 - x) * (h1 ^ 2 * P1) := by rfl

/-- Boundary function $\Gamma_2(x) = \Gamma_c(x) + (1 - x) h_2^2 P_2$. -/
def swiptSimulGamma2 (φInv ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np x : ℝ) : ℝ :=
  swiptSimulGammaC φInv ψ h1 h2 P1 P2 N Np x + (1 - x) * (h2 ^ 2 * P2)

/-- Definitional expansion of `swiptSimulGamma2`. -/
theorem swiptSimulGamma2_def (φInv ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np x : ℝ) :
    swiptSimulGamma2 φInv ψ h1 h2 P1 P2 N Np x =
      swiptSimulGammaC φInv ψ h1 h2 P1 P2 N Np x + (1 - x) * (h2 ^ 2 * P2) := by rfl

private lemma rpow_two_mul_eq_iff_swiptIdRate {C S N Np x : ℝ}
    (hS : 0 ≤ S) (hN : 0 ≤ N) (hNp : 0 < Np) (hx1 : x ≤ 1) :
    (2 : ℝ) ^ (2 * C) * ((1 - x) * N + Np) - (1 - x) * (S + N) = Np ↔
      C = swiptIdRate S N Np x := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1; have hd : 0 < (1 - x) * N + Np := by positivity
  have hsnr : 0 ≤ (1 - x) * S / ((1 - x) * N + Np) := div_nonneg (mul_nonneg h1x hS) hd.le
  have hrpow : -1 < (2 : ℝ) ^ (2 * C) - 1 := by
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (2 * C)]
  rw [swiptIdRate_def]; nth_rw 2 [← macRate_rpow_two_sub_one C]
  rw [macRate_eq_macRate_iff hrpow (by linarith), eq_div_iff hd.ne']
  constructor <;> intro h <;> linarith

/-- Equivalence between $\Gamma_c(x) = N_p$ and equality of the cost bound and sum-rate bound. -/
theorem swiptSimulGammaC_eq_Np_iff {φInv ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np x : ℝ}
    (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np) (hx1 : x ≤ 1) :
    swiptSimulGammaC φInv ψ h1 h2 P1 P2 N Np x = Np ↔
      swiptSimulCostBound φInv ψ h1 h2 P1 P2 N x = swiptSimulSumRateBound h1 h2 P1 P2 N Np x := by
  rw [swiptSimulGammaC_def, swiptSimulCostBound_def, swiptSimulSumRateBound_def,
    swiptHarvestedPower_def]
  nth_rw 2 [swiptTotalPower_def]
  exact rpow_two_mul_eq_iff_swiptIdRate (by positivity) hN hNp hx1

/-- Equivalence between $\Gamma_1(x) = N_p$ and equality of the cost bound and User 2 rate bound. -/
theorem swiptSimulGamma1_eq_Np_iff {φInv ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np x : ℝ}
    (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np) (hx1 : x ≤ 1) :
    swiptSimulGamma1 φInv ψ h1 h2 P1 P2 N Np x = Np ↔
      swiptSimulCostBound φInv ψ h1 h2 P1 P2 N x = swiptSimulRate2Bound h2 P2 N Np x := by
  rw [swiptSimulGamma1_def, swiptSimulGammaC_def, swiptSimulCostBound_def,
    swiptSimulRate2Bound_def, swiptHarvestedPower_def,
    show (2 : ℝ) ^ (2 * φInv (ψ (x * swiptTotalPower h1 h2 P1 P2 N))) *
      ((1 - x) * N + Np) - (1 - x) * swiptTotalPower h1 h2 P1 P2 N + (1 - x) * (h1 ^ 2 * P1) =
      (2 : ℝ) ^ (2 * φInv (ψ (x * swiptTotalPower h1 h2 P1 P2 N))) * ((1 - x) * N + Np) -
      (1 - x) * (h2 ^ 2 * P2 + N) from by nth_rw 2 [swiptTotalPower_def]; ring]
  exact rpow_two_mul_eq_iff_swiptIdRate (by positivity) hN hNp hx1

/-- Equivalence between $\Gamma_2(x) = N_p$ and equality of the cost bound and User 1 rate bound. -/
theorem swiptSimulGamma2_eq_Np_iff {φInv ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np x : ℝ}
    (hP1 : 0 ≤ P1) (hN : 0 ≤ N) (hNp : 0 < Np) (hx1 : x ≤ 1) :
    swiptSimulGamma2 φInv ψ h1 h2 P1 P2 N Np x = Np ↔
      swiptSimulCostBound φInv ψ h1 h2 P1 P2 N x = swiptSimulRate1Bound h1 P1 N Np x := by
  rw [swiptSimulGamma2_def, swiptSimulGammaC_def, swiptSimulCostBound_def,
    swiptSimulRate1Bound_def, swiptHarvestedPower_def,
    show (2 : ℝ) ^ (2 * φInv (ψ (x * swiptTotalPower h1 h2 P1 P2 N))) *
      ((1 - x) * N + Np) - (1 - x) * swiptTotalPower h1 h2 P1 P2 N + (1 - x) * (h2 ^ 2 * P2) =
      (2 : ℝ) ^ (2 * φInv (ψ (x * swiptTotalPower h1 h2 P1 P2 N))) * ((1 - x) * N + Np) -
      (1 - x) * (h1 ^ 2 * P1 + N) from by nth_rw 2 [swiptTotalPower_def]; ring]
  exact rpow_two_mul_eq_iff_swiptIdRate (by positivity) hN hNp hx1

private lemma existsUnique_swipt_cost_eq_id_rate {φInv ψ : ℝ → ℝ} {h1 h2 P1 P2 S N Np : ℝ}
    (hh1 : 0 < h1) (hP1 : 0 < P1) (hP2 : 0 ≤ P2) (hS : 0 < S) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hφInv_c : ContinuousOn φInv (Set.Ici 0)) (hψ_c : ContinuousOn ψ (Set.Ici 0))
    (hφInv_m : StrictMonoOn φInv (Set.Ici 0)) (hψ_m : StrictMonoOn ψ (Set.Ici 0))
    (hφInv0 : φInv 0 = 0) (hψ0 : ψ 0 = 0) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1,
      swiptSimulCostBound φInv ψ h1 h2 P1 P2 N x = swiptIdRate S N Np x ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1,
        swiptSimulCostBound φInv ψ h1 h2 P1 P2 N y = swiptIdRate S N Np y → y = x := by
  have hψ_nn : ∀ u ≥ 0, 0 ≤ ψ u := fun u hu ↦ by
    have h := hψ_m.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu; rwa [hψ0] at h
  let f (x : ℝ) := swiptSimulCostBound φInv ψ h1 h2 P1 P2 N x - swiptIdRate S N Np x
  have hf_c : ContinuousOn f (Set.Icc 0 1) := (continuousOn_swiptSimulCostBound_Icc hP1.le hP2 hN
    hφInv_c hψ_c hψ_nn).sub (continuousOn_swiptIdRate_Icc hS.le hN hNp)
  have hf_m : StrictMonoOn f (Set.Icc 0 1) := fun x hx y hy hxy ↦ by
    have hc := swiptSimulCostBound_strictMonoOn_Icc (h2 := h2) hh1 hP1 hP2 hN hφInv_m hψ_m hψ0
      hx hy hxy
    dsimp [f]; linarith [swiptIdRate_lt_of_rho_lt hS hN hNp hy.2 hxy]
  have hf0 : f 0 < 0 := by
    dsimp [f]; rw [swiptSimulCostBound_zero_eq_zero hφInv0 hψ0]
    linarith [swiptIdRate_pos hS hN hNp (by norm_num : (0 : ℝ) < 1)]
  have hf1 : 0 < f 1 := by
    dsimp [f]; rw [swiptIdRate_one, sub_zero, ← swiptSimulCostBound_zero_eq_zero hφInv0 hψ0 h1 h2
      P1 P2 N]
    exact swiptSimulCostBound_strictMonoOn_Icc (h2 := h2) hh1 hP1 hP2 hN hφInv_m hψ_m hψ0
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  rcases intermediate_value_Icc zero_le_one hf_c ⟨hf0.le, hf1.le⟩ with ⟨x, hx, hfx⟩
  exact ⟨x, ⟨lt_of_le_of_ne hx.1 (by rintro rfl; exact hf0.ne hfx),
    lt_of_le_of_ne hx.2 (by rintro rfl; exact hf1.ne' hfx)⟩, sub_eq_zero.mp hfx,
    fun y hy hfy ↦ hf_m.injOn hy hx (by rw [hfx]; dsimp [f]; linarith)⟩

/-- Existence and uniqueness of $\rho_c^* \in (0, 1)$ solving $\Gamma_c(\rho_c^*) = N_p$ on
$[0, 1]$. -/
theorem existsUnique_swiptSimulGammaC_eq_Np {φInv ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np : ℝ}
    (hh1 : 0 < h1) (hP1 : 0 < P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hφInv_c : ContinuousOn φInv (Set.Ici 0)) (hψ_c : ContinuousOn ψ (Set.Ici 0))
    (hφInv_m : StrictMonoOn φInv (Set.Ici 0)) (hψ_m : StrictMonoOn ψ (Set.Ici 0))
    (hφInv0 : φInv 0 = 0) (hψ0 : ψ 0 = 0) :
    ∃ ρcStar ∈ Set.Ioo (0 : ℝ) 1, swiptSimulGammaC φInv ψ h1 h2 P1 P2 N Np ρcStar = Np ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1,
        swiptSimulGammaC φInv ψ h1 h2 P1 P2 N Np y = Np → y = ρcStar := by
  have hS : 0 < h1 ^ 2 * P1 + h2 ^ 2 * P2 :=
    add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hh1) hP1) (by positivity)
  rcases existsUnique_swipt_cost_eq_id_rate (h2 := h2) hh1 hP1 hP2 hS hN hNp
    hφInv_c hψ_c hφInv_m hψ_m hφInv0 hψ0 with ⟨x, hx, hEq, hU⟩
  exact ⟨x, hx, (swiptSimulGammaC_eq_Np_iff hP1.le hP2 hN hNp hx.2.le).mpr hEq,
    fun y hy hG ↦ hU y hy ((swiptSimulGammaC_eq_Np_iff hP1.le hP2 hN hNp hy.2).mp hG)⟩

/-- Existence and uniqueness of $\rho_1^* \in (0, 1)$ solving $\Gamma_1(\rho_1^*) = N_p$ on
$[0, 1]$. -/
theorem existsUnique_swiptSimulGamma1_eq_Np {φInv ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np : ℝ}
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hP1 : 0 < P1) (hP2 : 0 < P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hφInv_c : ContinuousOn φInv (Set.Ici 0)) (hψ_c : ContinuousOn ψ (Set.Ici 0))
    (hφInv_m : StrictMonoOn φInv (Set.Ici 0)) (hψ_m : StrictMonoOn ψ (Set.Ici 0))
    (hφInv0 : φInv 0 = 0) (hψ0 : ψ 0 = 0) :
    ∃ ρ1Star ∈ Set.Ioo (0 : ℝ) 1, swiptSimulGamma1 φInv ψ h1 h2 P1 P2 N Np ρ1Star = Np ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1,
        swiptSimulGamma1 φInv ψ h1 h2 P1 P2 N Np y = Np → y = ρ1Star := by
  have hS : 0 < h2 ^ 2 * P2 := mul_pos (sq_pos_of_pos hh2) hP2
  rcases existsUnique_swipt_cost_eq_id_rate (h2 := h2) hh1 hP1 hP2.le hS
    hN hNp hφInv_c hψ_c hφInv_m hψ_m hφInv0 hψ0 with ⟨x, hx, hEq, hU⟩
  exact ⟨x, hx, (swiptSimulGamma1_eq_Np_iff hP2.le hN hNp hx.2.le).mpr hEq,
    fun y hy hG ↦ hU y hy ((swiptSimulGamma1_eq_Np_iff hP2.le hN hNp hy.2).mp hG)⟩

/-- Existence and uniqueness of $\rho_2^* \in (0, 1)$ solving $\Gamma_2(\rho_2^*) = N_p$ on
$[0, 1]$. -/
theorem existsUnique_swiptSimulGamma2_eq_Np {φInv ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np : ℝ}
    (hh1 : 0 < h1) (hP1 : 0 < P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hφInv_c : ContinuousOn φInv (Set.Ici 0)) (hψ_c : ContinuousOn ψ (Set.Ici 0))
    (hφInv_m : StrictMonoOn φInv (Set.Ici 0)) (hψ_m : StrictMonoOn ψ (Set.Ici 0))
    (hφInv0 : φInv 0 = 0) (hψ0 : ψ 0 = 0) :
    ∃ ρ2Star ∈ Set.Ioo (0 : ℝ) 1, swiptSimulGamma2 φInv ψ h1 h2 P1 P2 N Np ρ2Star = Np ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1,
        swiptSimulGamma2 φInv ψ h1 h2 P1 P2 N Np y = Np → y = ρ2Star := by
  have hS : 0 < h1 ^ 2 * P1 := mul_pos (sq_pos_of_pos hh1) hP1
  rcases existsUnique_swipt_cost_eq_id_rate (h2 := h2) hh1 hP1 hP2 hS
    hN hNp hφInv_c hψ_c hφInv_m hψ_m hφInv0 hψ0 with ⟨x, hx, hEq, hU⟩
  exact ⟨x, hx, (swiptSimulGamma2_eq_Np_iff hP1.le hN hNp hx.2.le).mpr hEq,
    fun y hy hG ↦ hU y hy ((swiptSimulGamma2_eq_Np_iff hP1.le hN hNp hy.2).mp hG)⟩

private lemma swiptSimul_rhoStar_lt_rhocStar_aux {φInv ψ : ℝ → ℝ}
    {h1 h2 P1 P2 N Np S ρStar ρcStar : ℝ}
    (hh1 : 0 < h1) (hP1 : 0 < P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hS0 : 0 ≤ S) (hS_lt : S < h1 ^ 2 * P1 + h2 ^ 2 * P2)
    (hφInv_m : StrictMonoOn φInv (Set.Ici 0)) (hψ_m : StrictMonoOn ψ (Set.Ici 0))
    (hφInv0 : φInv 0 = 0) (hψ0 : ψ 0 = 0) (hρ : ρStar ∈ Set.Icc (0 : ℝ) 1)
    (hρc : ρcStar ∈ Set.Icc (0 : ℝ) 1)
    (hEq : swiptSimulCostBound φInv ψ h1 h2 P1 P2 N ρStar = swiptIdRate S N Np ρStar)
    (hEqc : swiptSimulCostBound φInv ψ h1 h2 P1 P2 N ρcStar =
      swiptSimulSumRateBound h1 h2 P1 P2 N Np ρcStar) : ρStar < ρcStar := by
  have hρ_lt1 : ρStar < 1 := lt_of_le_of_ne hρ.2 (by
    rintro rfl; rw [swiptIdRate_one] at hEq
    have hp : 0 < swiptSimulCostBound φInv ψ h1 h2 P1 P2 N 1 := by
      rw [← swiptSimulCostBound_zero_eq_zero hφInv0 hψ0 h1 h2 P1 P2 N]
      exact swiptSimulCostBound_strictMonoOn_Icc (h2 := h2) hh1 hP1 hP2 hN hφInv_m hψ_m hψ0
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
    linarith)
  have hlt : swiptIdRate S N Np ρStar < swiptSimulSumRateBound h1 h2 P1 P2 N Np ρStar :=
    swiptIdRate_lt_of_signal_lt hS0 hS_lt hN hNp hρ_lt1
  by_contra hnot; have hle := not_lt.mp hnot
  have hc := (swiptSimulCostBound_strictMonoOn_Icc (h2 := h2) hh1 hP1 hP2 hN
    hφInv_m hψ_m hψ0).monotoneOn hρc hρ hle
  linarith [(swiptSimulSumRateBound_strictAntiOn_Icc (h2 := h2) hh1 hP1 hP2 hN hNp).antitoneOn
    hρc hρ hle]

/-- Strict ordering $\rho_1^* < \rho_c^*$ between the root thresholds of $\Gamma_1$ and
$\Gamma_c$. -/
theorem swiptSimul_rho1Star_lt_rhocStar {φInv ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np ρ1Star ρcStar : ℝ}
    (hh1 : 0 < h1) (hP1 : 0 < P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hφInv_m : StrictMonoOn φInv (Set.Ici 0)) (hψ_m : StrictMonoOn ψ (Set.Ici 0))
    (hφInv0 : φInv 0 = 0) (hψ0 : ψ 0 = 0)
    (hρ1 : ρ1Star ∈ Set.Icc (0 : ℝ) 1) (hρc : ρcStar ∈ Set.Icc (0 : ℝ) 1)
    (hG1 : swiptSimulGamma1 φInv ψ h1 h2 P1 P2 N Np ρ1Star = Np)
    (hGc : swiptSimulGammaC φInv ψ h1 h2 P1 P2 N Np ρcStar = Np) : ρ1Star < ρcStar :=
  swiptSimul_rhoStar_lt_rhocStar_aux hh1 hP1 hP2 hN hNp (by positivity)
    (lt_add_of_pos_left _ (mul_pos (sq_pos_of_pos hh1) hP1)) hφInv_m hψ_m hφInv0 hψ0 hρ1 hρc
    ((swiptSimulGamma1_eq_Np_iff hP2 hN hNp hρ1.2).mp hG1)
    ((swiptSimulGammaC_eq_Np_iff hP1.le hP2 hN hNp hρc.2).mp hGc)

/-- Strict ordering $\rho_2^* < \rho_c^*$ between the root thresholds of $\Gamma_2$ and
$\Gamma_c$. -/
theorem swiptSimul_rho2Star_lt_rhocStar {φInv ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np ρ2Star ρcStar : ℝ}
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hP1 : 0 < P1) (hP2 : 0 < P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hφInv_m : StrictMonoOn φInv (Set.Ici 0)) (hψ_m : StrictMonoOn ψ (Set.Ici 0))
    (hφInv0 : φInv 0 = 0) (hψ0 : ψ 0 = 0)
    (hρ2 : ρ2Star ∈ Set.Icc (0 : ℝ) 1) (hρc : ρcStar ∈ Set.Icc (0 : ℝ) 1)
    (hG2 : swiptSimulGamma2 φInv ψ h1 h2 P1 P2 N Np ρ2Star = Np)
    (hGc : swiptSimulGammaC φInv ψ h1 h2 P1 P2 N Np ρcStar = Np) : ρ2Star < ρcStar :=
  swiptSimul_rhoStar_lt_rhocStar_aux hh1 hP1 hP2.le hN hNp (by positivity)
    (lt_add_of_pos_right _ (mul_pos (sq_pos_of_pos hh2) hP2)) hφInv_m hψ_m hφInv0 hψ0 hρ2 hρc
    ((swiptSimulGamma2_eq_Np_iff hP1.le hN hNp hρ2.2).mp hG2)
    ((swiptSimulGammaC_eq_Np_iff hP1.le hP2.le hN hNp hρc.2).mp hGc)

end Papers.arxiv_2111_06444
