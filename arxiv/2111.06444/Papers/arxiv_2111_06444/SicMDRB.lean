module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouria Nezhadmohammad, Mohsen Abedi,
   Mohammad Javad Emadi, Risto Wichman, "SWIPT-Enabled Multiple Access Channel: Effects of
   Decoding Cost and Non-linear EH Model", arXiv:2111.06444 (v1),
   https://arxiv.org/abs/2111.06444, DOI: https://doi.org/10.1109/TCOMM.2021.3121035. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_06444.SystemModel
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.Order.IntermediateValue

/-!
# Classical PS-SWIPT MAC under SIC: Achievable Region and MDRB Characterization

Formalization of the achievable rate region, Gaussian MAC chain rule, threshold existence and
uniqueness, and Maximum Departure Region Boundary (MDRB) characterization for the two-user
classical PS-SWIPT MAC under Successive Interference Cancellation (SIC) from Pouria
Nezhadmohammad, Mohsen Abedi, Mohammad Javad Emadi, and Risto Wichman, *"SWIPT-Enabled Multiple
Access Channel: Effects of Decoding Cost and Non-linear EH Model"* (`arXiv:2111.06444v1`).

## Main declarations

* `sicNu`, `sicG1`, `sicG2`, `sicG2_add_sicG1`, `IsSicAchievableAt`, `IsSicSwappedAchievableAt`:
  interference-plus-noise power, SIC rate profiles, chain rule, and achievable rate predicates.
* `sicGammaC`, `sicGamma1`, `sicGamma2`, `sic_rho_thresholds_exist_unique`, `sic_rho_le_of_eq`:
  threshold functions, unique interior thresholds, and threshold ordering.
* `IsSicMDRBBranch1`, `IsSicMDRBBranch2`, `IsSicMDRB`, `sic_mdrb_characterization`,
  `sic_mdrb_characterization_of_gamma_eq`, `IsSicSwappedMDRB`,
  `sic_swapped_mdrb_characterization`, `sicMaxDepartureRegion`: direct/swapped MDRB and hull.

## Source correspondence

* Section II-C, equations (17)–(19), lines 289–297: `sicNu`, `sicG1`, `sicG2`, `IsSicAchievableAt`.
* Section II-C, Theorem 3 and equations (20)–(21), lines 298–344: `sicGammaC`, `sicGamma1`,
  `sicGamma2`,
  `sic_rho_thresholds_exist_unique`, `sic_rho_le_of_eq`, `IsSicMDRB`, `sic_mdrb_characterization`,
  `sic_mdrb_characterization_of_gamma_eq`, `IsSicSwappedMDRB`, `sicMaxDepartureRegion`.

## Formalization Notes

* None in Theorem 3 or the MDRB characterization of Section II-C.
-/

public noncomputable section

namespace Papers.arxiv_2111_06444

/-! ### SIC Signal Parameters, Rate Functions, and Achievable Region -/

/-- Interference-plus-noise power $N_u = h_2^2 P_2 + N$ when decoding User 1 first. -/
def sicNu (h2 P2 N : ℝ) : ℝ := h2 ^ 2 * P2 + N
/-- Definitional expansion of `sicNu`. -/
theorem sicNu_def (h2 P2 N : ℝ) : sicNu h2 P2 N = h2 ^ 2 * P2 + N := by rfl
/-- Non-negativity of $N_u = h_2^2 P_2 + N$ when $P_2 \ge 0$ and $N \ge 0$. -/
theorem sicNu_nonneg {h2 P2 N : ℝ} (hP2 : 0 ≤ P2) (hN : 0 ≤ N) : 0 ≤ sicNu h2 P2 N := by
  rw [sicNu_def]; positivity
/-- Strict positivity of $N_u = h_2^2 P_2 + N$ when $h_2 > 0$, $P_2 > 0$, and $N \ge 0$. -/
theorem sicNu_pos {h2 P2 N : ℝ} (hh2 : 0 < h2) (hP2 : 0 < P2) (hN : 0 ≤ N) : 0 < sicNu h2 P2 N :=
  by rw [sicNu_def]; exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hh2) hP2) hN
/-- Symmetry of the total received power under swapping Users 1 and 2. -/
theorem swiptTotalPower_comm (h1 h2 P1 P2 N : ℝ) :
    swiptTotalPower h2 h1 P2 P1 N = swiptTotalPower h1 h2 P1 P2 N := by
  rw [swiptTotalPower_def, swiptTotalPower_def]; ring

/-- Auxiliary SIC rate $g_1(x)$ for User 2 after interference cancellation. -/
def sicG1 (h2 P2 N Np x : ℝ) : ℝ := macRate (x * (h2 ^ 2 * P2) / (x * N + Np))
/-- Definitional expansion of `sicG1`. -/
theorem sicG1_def (h2 P2 N Np x : ℝ) :
    sicG1 h2 P2 N Np x = macRate (x * (h2 ^ 2 * P2) / (x * N + Np)) := by rfl
/-- Auxiliary SIC rate $g_2(x)$ for User 1 treating User 2's signal as noise. -/
def sicG2 (h1 h2 P1 P2 N Np x : ℝ) : ℝ := macRate (x * (h1 ^ 2 * P1) / (x * sicNu h2 P2 N + Np))
/-- Definitional expansion of `sicG2`. -/
theorem sicG2_def (h1 h2 P1 P2 N Np x : ℝ) :
    sicG2 h1 h2 P1 P2 N Np x = macRate (x * (h1 ^ 2 * P1) / (x * sicNu h2 P2 N + Np)) := by rfl
/-- Structural identity expressing `sicG2` via `sicG1` with interference noise `sicNu`. -/
theorem sicG2_eq_sicG1 (h1 h2 P1 P2 N Np x : ℝ) :
    sicG2 h1 h2 P1 P2 N Np x = sicG1 h1 P1 (sicNu h2 P2 N) Np x := by rfl
/-- Relation between `sicG1` and `swiptIdRate`. -/
theorem sicG1_eq_swiptIdRate (h2 P2 N Np x : ℝ) :
    sicG1 h2 P2 N Np x = swiptIdRate (h2 ^ 2 * P2) N Np (1 - x) := by
  rw [sicG1_def, swiptIdRate_def, sub_sub_cancel]
/-- Relation between `sicG2` and `swiptIdRate`. -/
theorem sicG2_eq_swiptIdRate (h1 h2 P1 P2 N Np x : ℝ) :
    sicG2 h1 h2 P1 P2 N Np x = swiptIdRate (h1 ^ 2 * P1) (sicNu h2 P2 N) Np (1 - x) :=
  sicG1_eq_swiptIdRate h1 P1 (sicNu h2 P2 N) Np x
@[simp] theorem sicG1_zero (h2 P2 N Np : ℝ) : sicG1 h2 P2 N Np 0 = 0 := by
  rw [sicG1_def, zero_mul, zero_div, macRate_zero]
@[simp] theorem sicG2_zero (h1 h2 P1 P2 N Np : ℝ) : sicG2 h1 h2 P1 P2 N Np 0 = 0 :=
  sicG1_zero h1 P1 (sicNu h2 P2 N) Np
/-- Non-negativity of `sicG1` on $[0, \infty)$. -/
theorem sicG1_nonneg {h2 P2 N Np x : ℝ} (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np) (hx : 0 ≤ x) :
    0 ≤ sicG1 h2 P2 N Np x := by rw [sicG1_def]; exact macRate_nonneg (by positivity)
/-- Non-negativity of `sicG2` on $[0, \infty)$. -/
theorem sicG2_nonneg {h1 h2 P1 P2 N Np x : ℝ} (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N)
    (hNp : 0 < Np) (hx : 0 ≤ x) : 0 ≤ sicG2 h1 h2 P1 P2 N Np x :=
  sicG1_nonneg hP1 (sicNu_nonneg hP2 hN) hNp hx
/-- Strict positivity of `sicG1` on $(0, \infty)$ when $h_2, P_2, N_p > 0$ and $N \ge 0$. -/
theorem sicG1_pos {h2 P2 N Np x : ℝ} (hh2 : 0 < h2) (hP2 : 0 < P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hx : 0 < x) : 0 < sicG1 h2 P2 N Np x := by
  rw [sicG1_def]; exact macRate_pos (div_pos (mul_pos hx (mul_pos (sq_pos_of_pos hh2) hP2))
    (by positivity))
/-- Strict positivity of `sicG2` on $(0, \infty)$ when $h_1, P_1, N_p > 0$ and $P_2, N \ge 0$. -/
theorem sicG2_pos {h1 h2 P1 P2 N Np x : ℝ} (hh1 : 0 < h1) (hP1 : 0 < P1) (hP2 : 0 ≤ P2)
    (hN : 0 ≤ N) (hNp : 0 < Np) (hx : 0 < x) : 0 < sicG2 h1 h2 P1 P2 N Np x :=
  sicG1_pos hh1 hP1 (sicNu_nonneg hP2 hN) hNp hx
/-- Strict monotonicity of `sicG1` on $[0, \infty)$. -/
theorem sicG1_strictMonoOn_Ici {h2 P2 N Np : ℝ} (hh2 : 0 < h2) (hP2 : 0 < P2) (hN : 0 ≤ N)
    (hNp : 0 < Np) : StrictMonoOn (sicG1 h2 P2 N Np) (Set.Ici 0) := fun x hx y _ hxy ↦ by
  rw [sicG1_eq_swiptIdRate, sicG1_eq_swiptIdRate]
  exact swiptIdRate_lt_of_rho_lt (mul_pos (sq_pos_of_pos hh2) hP2) hN hNp
    (sub_le_self 1 (Set.mem_Ici.mp hx)) (by linarith)
/-- Strict monotonicity of `sicG1` on $[0, 1]$. -/
theorem sicG1_strictMonoOn_Icc {h2 P2 N Np : ℝ} (hh2 : 0 < h2) (hP2 : 0 < P2) (hN : 0 ≤ N)
    (hNp : 0 < Np) : StrictMonoOn (sicG1 h2 P2 N Np) (Set.Icc 0 1) :=
  (sicG1_strictMonoOn_Ici hh2 hP2 hN hNp).mono fun _ hx ↦ Set.mem_Ici.mpr hx.1
/-- Strict monotonicity of `sicG2` on $[0, \infty)$. -/
theorem sicG2_strictMonoOn_Ici {h1 h2 P1 P2 N Np : ℝ} (hh1 : 0 < h1) (hP1 : 0 < P1)
    (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np) :
    StrictMonoOn (sicG2 h1 h2 P1 P2 N Np) (Set.Ici 0) :=
  sicG1_strictMonoOn_Ici hh1 hP1 (sicNu_nonneg hP2 hN) hNp
/-- Strict monotonicity of `sicG2` on $[0, 1]$. -/
theorem sicG2_strictMonoOn_Icc {h1 h2 P1 P2 N Np : ℝ} (hh1 : 0 < h1) (hP1 : 0 < P1) (hP2 : 0 ≤ P2)
    (hN : 0 ≤ N) (hNp : 0 < Np) : StrictMonoOn (sicG2 h1 h2 P1 P2 N Np) (Set.Icc 0 1) :=
  (sicG2_strictMonoOn_Ici hh1 hP1 hP2 hN hNp).mono fun _ hx ↦ Set.mem_Ici.mpr hx.1
/-- Continuity of `sicG1` on $[0, \infty)$. -/
theorem continuousOn_sicG1_Ici {h2 P2 N Np : ℝ} (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np) :
    ContinuousOn (sicG1 h2 P2 N Np) (Set.Ici 0) := by
  rw [funext (sicG1_eq_swiptIdRate h2 P2 N Np)]
  exact (continuousOn_swiptIdRate_Iic (by positivity) hN hNp).comp
    (continuous_const.sub continuous_id).continuousOn fun _ hx ↦
    Set.mem_Iic.mpr (sub_le_self 1 (Set.mem_Ici.mp hx))
/-- Continuity of `sicG1` on $[0, 1]$. -/
theorem continuousOn_sicG1_Icc {h2 P2 N Np : ℝ} (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np) :
    ContinuousOn (sicG1 h2 P2 N Np) (Set.Icc 0 1) :=
  (continuousOn_sicG1_Ici hP2 hN hNp).mono fun _ hx ↦ Set.mem_Ici.mpr hx.1
/-- Continuity of `sicG2` on $[0, \infty)$. -/
theorem continuousOn_sicG2_Ici {h1 h2 P1 P2 N Np : ℝ} (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N)
    (hNp : 0 < Np) : ContinuousOn (sicG2 h1 h2 P1 P2 N Np) (Set.Ici 0) :=
  continuousOn_sicG1_Ici hP1 (sicNu_nonneg hP2 hN) hNp
/-- Continuity of `sicG2` on $[0, 1]$. -/
theorem continuousOn_sicG2_Icc {h1 h2 P1 P2 N Np : ℝ} (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N)
    (hNp : 0 < Np) : ContinuousOn (sicG2 h1 h2 P1 P2 N Np) (Set.Icc 0 1) :=
  (continuousOn_sicG2_Ici hP1 hP2 hN hNp).mono fun _ hx ↦ Set.mem_Ici.mpr hx.1

/-- Gaussian MAC chain rule equating $g_2(x) + g_1(x)$ to the Gaussian MAC sum-rate bound. -/
theorem sicG2_add_sicG1 {h1 h2 P1 P2 N Np x : ℝ} (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N)
    (hNp : 0 < Np) (hx : 0 ≤ x) :
    sicG2 h1 h2 P1 P2 N Np x + sicG1 h2 P2 N Np x =
      swiptIdRate (h1 ^ 2 * P1 + h2 ^ 2 * P2) N Np (1 - x) := by
  rw [sicG2_def, sicG1_def, swiptIdRate_def, sicNu_def]
  have hd1 : 0 < x * (h2 ^ 2 * P2 + N) + Np := by positivity
  have hd2 : 0 < x * N + Np := by positivity
  have hu : 0 ≤ x * (h1 ^ 2 * P1) / (x * (h2 ^ 2 * P2 + N) + Np) := by positivity
  have hv : 0 ≤ x * (h2 ^ 2 * P2) / (x * N + Np) := by positivity
  rw [macRate_add (by linarith) (by linarith), sub_sub_cancel]
  congr 1; field_simp [ne_of_gt hd1, ne_of_gt hd2]; ring

/-- Achievable rate-pair predicate under SIC decoding at power-splitting factor $\rho$. -/
def IsSicAchievableAt (φ ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np ρ R1 R2 : ℝ) : Prop :=
  0 ≤ ρ ∧ ρ ≤ 1 ∧ 0 ≤ R1 ∧ 0 ≤ R2 ∧ R1 ≤ sicG2 h1 h2 P1 P2 N Np (1 - ρ) ∧
    R2 ≤ sicG1 h2 P2 N Np (1 - ρ) ∧ φ R1 + φ R2 ≤ ψ (ρ * swiptTotalPower h1 h2 P1 P2 N)
@[simp, grind =] theorem isSicAchievableAt_iff (φ ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np ρ R1 R2 : ℝ) :
    IsSicAchievableAt φ ψ h1 h2 P1 P2 N Np ρ R1 R2 ↔
      0 ≤ ρ ∧ ρ ≤ 1 ∧ 0 ≤ R1 ∧ 0 ≤ R2 ∧ R1 ≤ sicG2 h1 h2 P1 P2 N Np (1 - ρ) ∧
        R2 ≤ sicG1 h2 P2 N Np (1 - ρ) ∧ φ R1 + φ R2 ≤ ψ (ρ * swiptTotalPower h1 h2 P1 P2 N) := by
  rfl
/-- Any SIC-achievable rate pair obeys the Gaussian MAC sum-rate bound. -/
theorem isSicAchievableAt_sumRate_le {φ ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np ρ R1 R2 : ℝ}
    (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hAch : IsSicAchievableAt φ ψ h1 h2 P1 P2 N Np ρ R1 R2) :
    R1 + R2 ≤ swiptIdRate (h1 ^ 2 * P1 + h2 ^ 2 * P2) N Np ρ := by
  have hchain := sicG2_add_sicG1 (h1 := h1) (h2 := h2) hP1 hP2 hN hNp (sub_nonneg.mpr hAch.2.1)
  rw [sub_sub_cancel] at hchain; linarith [hAch.2.2.2.2.1, hAch.2.2.2.2.2.1]
/-- Zero rate pair $(0, 0)$ is SIC-achievable at $\rho = 0$ when $2 \varphi(0) \le \psi(0)$. -/
theorem isSicAchievableAt_zero {φ ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np : ℝ}
    (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N) (hNp : 0 < Np) (hφψ : φ 0 + φ 0 ≤ ψ 0) :
    IsSicAchievableAt φ ψ h1 h2 P1 P2 N Np 0 0 0 :=
  ⟨le_rfl, zero_le_one, le_rfl, le_rfl, by simpa using sicG2_nonneg hP1 hP2 hN hNp zero_le_one,
    by simpa using sicG1_nonneg hP2 hN hNp zero_le_one, by simpa using hφψ⟩
/-- Swapped-order SIC achievable rate-pair predicate decoding User 2 first and User 1 second. -/
def IsSicSwappedAchievableAt (φ ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np ρ R1 R2 : ℝ) : Prop :=
  IsSicAchievableAt φ ψ h2 h1 P2 P1 N Np ρ R2 R1
@[simp, grind =] theorem isSicSwappedAchievableAt_iff (φ ψ : ℝ → ℝ)
    (h1 h2 P1 P2 N Np ρ R1 R2 : ℝ) : IsSicSwappedAchievableAt φ ψ h1 h2 P1 P2 N Np ρ R1 R2 ↔
      IsSicAchievableAt φ ψ h2 h1 P2 P1 N Np ρ R2 R1 := by rfl

/-! ### SIC Thresholds and MDRB Characterization -/

/-- Inverse threshold function $\Gamma_c(x)$ for simultaneous User 1 and User 2 saturation. -/
def sicGammaC (ψInv φ : ℝ → ℝ) (h1 h2 P1 P2 N Np x : ℝ) : ℝ :=
  (1 / x) * ψInv (φ (sicG2 h1 h2 P1 P2 N Np (1 - x)) + φ (sicG1 h2 P2 N Np (1 - x)))
/-- Definitional expansion of `sicGammaC`. -/
theorem sicGammaC_def (ψInv φ : ℝ → ℝ) (h1 h2 P1 P2 N Np x : ℝ) :
    sicGammaC ψInv φ h1 h2 P1 P2 N Np x =
      (1 / x) * ψInv (φ (sicG2 h1 h2 P1 P2 N Np (1 - x)) + φ (sicG1 h2 P2 N Np (1 - x))) := by rfl
/-- Threshold function $\Gamma_1(x) = \frac{1}{x} \psi^{-1}(\varphi(g_1(1-x)))$. -/
def sicGamma1 (ψInv φ : ℝ → ℝ) (h2 P2 N Np x : ℝ) : ℝ :=
  (1 / x) * ψInv (φ (sicG1 h2 P2 N Np (1 - x)))
/-- Definitional expansion of `sicGamma1`. -/
theorem sicGamma1_def (ψInv φ : ℝ → ℝ) (h2 P2 N Np x : ℝ) :
    sicGamma1 ψInv φ h2 P2 N Np x = (1 / x) * ψInv (φ (sicG1 h2 P2 N Np (1 - x))) := by rfl
/-- Threshold function $\Gamma_2(x) = \frac{1}{x} \psi^{-1}(\varphi(g_2(1-x)))$. -/
def sicGamma2 (ψInv φ : ℝ → ℝ) (h1 h2 P1 P2 N Np x : ℝ) : ℝ :=
  (1 / x) * ψInv (φ (sicG2 h1 h2 P1 P2 N Np (1 - x)))
/-- Definitional expansion of `sicGamma2`. -/
theorem sicGamma2_def (ψInv φ : ℝ → ℝ) (h1 h2 P1 P2 N Np x : ℝ) :
    sicGamma2 ψInv φ h1 h2 P1 P2 N Np x =
      (1 / x) * ψInv (φ (sicG2 h1 h2 P1 P2 N Np (1 - x))) := by rfl

private lemma sic_psi_eq_of_one_div_mul_psiInv_eq {ψ ψInv : ℝ → ℝ} {x a y : ℝ} (hx0 : 0 < x)
    (hy : 0 ≤ y) (hyle : y ≤ ψ a) (h_right : ∀ v ∈ Set.Icc 0 (ψ a), ψ (ψInv v) = v)
    (h : (1 / x) * ψInv y = a) : ψ (x * a) = y := by
  have h1 : ψInv y = x * a := (show ψInv y = x * ((1 / x) * ψInv y) by field_simp [ne_of_gt hx0])
    |>.trans (by rw [h])
  rw [← h1, h_right y ⟨hy, hyle⟩]
private lemma sic_one_div_mul_psiInv_eq_iff {ψ ψInv : ℝ → ℝ} {x a y : ℝ} (hx0 : 0 < x)
    (hx1 : x ≤ 1) (ha : 0 ≤ a) (hy : 0 ≤ y) (hψ_mono : MonotoneOn ψ (Set.Icc 0 a))
    (h_left : ∀ u ∈ Set.Icc 0 a, ψInv (ψ u) = u)
    (h_right : ∀ v ∈ Set.Icc 0 (ψ a), ψ (ψInv v) = v) :
    (1 / x) * ψInv y = a ∧ y ≤ ψ a ↔ ψ (x * a) = y := by
  have hxa : x * a ∈ Set.Icc 0 a := ⟨mul_nonneg hx0.le ha, mul_le_of_le_one_left ha hx1⟩
  refine ⟨fun ⟨h, hyle⟩ ↦ sic_psi_eq_of_one_div_mul_psiInv_eq hx0 hy hyle h_right h,
    fun h ↦ ⟨?_, by rw [← h]; exact hψ_mono hxa ⟨ha, le_rfl⟩ hxa.2⟩⟩
  rw [← h, h_left (x * a) hxa]; field_simp [ne_of_gt hx0]

/-- Equivalence of $\Gamma_c(x) = a$ on $[0, \psi(a)]$ with the energy-balance root equation. -/
theorem sicGammaC_eq_iff {ψ ψInv φ : ℝ → ℝ} {h1 h2 P1 P2 N Np x : ℝ} (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2)
    (hN : 0 ≤ N) (hNp : 0 < Np) (hx0 : 0 < x) (hx1 : x ≤ 1) (hφ_nonneg : ∀ r ≥ 0, 0 ≤ φ r)
    (hψ_mono : MonotoneOn ψ (Set.Icc 0 (swiptTotalPower h1 h2 P1 P2 N)))
    (h_left : ∀ u ∈ Set.Icc 0 (swiptTotalPower h1 h2 P1 P2 N), ψInv (ψ u) = u)
    (h_right : ∀ v ∈ Set.Icc 0 (ψ (swiptTotalPower h1 h2 P1 P2 N)), ψ (ψInv v) = v) :
    sicGammaC ψInv φ h1 h2 P1 P2 N Np x = swiptTotalPower h1 h2 P1 P2 N ∧
        φ (sicG2 h1 h2 P1 P2 N Np (1 - x)) + φ (sicG1 h2 P2 N Np (1 - x)) ≤
          ψ (swiptTotalPower h1 h2 P1 P2 N) ↔
      ψ (x * swiptTotalPower h1 h2 P1 P2 N) =
        φ (sicG2 h1 h2 P1 P2 N Np (1 - x)) + φ (sicG1 h2 P2 N Np (1 - x)) := by
  rw [sicGammaC_def]; have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  exact sic_one_div_mul_psiInv_eq_iff hx0 hx1 (swiptTotalPower_nonneg hP1 hP2 hN)
    (add_nonneg (hφ_nonneg _ (sicG2_nonneg hP1 hP2 hN hNp h1x))
      (hφ_nonneg _ (sicG1_nonneg hP2 hN hNp h1x))) hψ_mono h_left h_right
/-- Equivalence of $\Gamma_1(x) = a$ on $[0, \psi(a)]$ with $\psi(x a) = \varphi(g_1(1-x))$. -/
theorem sicGamma1_eq_iff {ψ ψInv φ : ℝ → ℝ} {h1 h2 P1 P2 N Np x : ℝ} (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2)
    (hN : 0 ≤ N) (hNp : 0 < Np) (hx0 : 0 < x) (hx1 : x ≤ 1) (hφ_nonneg : ∀ r ≥ 0, 0 ≤ φ r)
    (hψ_mono : MonotoneOn ψ (Set.Icc 0 (swiptTotalPower h1 h2 P1 P2 N)))
    (h_left : ∀ u ∈ Set.Icc 0 (swiptTotalPower h1 h2 P1 P2 N), ψInv (ψ u) = u)
    (h_right : ∀ v ∈ Set.Icc 0 (ψ (swiptTotalPower h1 h2 P1 P2 N)), ψ (ψInv v) = v) :
    sicGamma1 ψInv φ h2 P2 N Np x = swiptTotalPower h1 h2 P1 P2 N ∧
        φ (sicG1 h2 P2 N Np (1 - x)) ≤ ψ (swiptTotalPower h1 h2 P1 P2 N) ↔
      ψ (x * swiptTotalPower h1 h2 P1 P2 N) = φ (sicG1 h2 P2 N Np (1 - x)) := by
  rw [sicGamma1_def]; exact sic_one_div_mul_psiInv_eq_iff hx0 hx1
    (swiptTotalPower_nonneg hP1 hP2 hN)
    (hφ_nonneg _ (sicG1_nonneg hP2 hN hNp (sub_nonneg.mpr hx1))) hψ_mono h_left h_right
/-- Equivalence of $\Gamma_2(x) = a$ on $[0, \psi(a)]$ with $\psi(x a) = \varphi(g_2(1-x))$. -/
theorem sicGamma2_eq_iff {ψ ψInv φ : ℝ → ℝ} {h1 h2 P1 P2 N Np x : ℝ} (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2)
    (hN : 0 ≤ N) (hNp : 0 < Np) (hx0 : 0 < x) (hx1 : x ≤ 1) (hφ_nonneg : ∀ r ≥ 0, 0 ≤ φ r)
    (hψ_mono : MonotoneOn ψ (Set.Icc 0 (swiptTotalPower h1 h2 P1 P2 N)))
    (h_left : ∀ u ∈ Set.Icc 0 (swiptTotalPower h1 h2 P1 P2 N), ψInv (ψ u) = u)
    (h_right : ∀ v ∈ Set.Icc 0 (ψ (swiptTotalPower h1 h2 P1 P2 N)), ψ (ψInv v) = v) :
    sicGamma2 ψInv φ h1 h2 P1 P2 N Np x = swiptTotalPower h1 h2 P1 P2 N ∧
        φ (sicG2 h1 h2 P1 P2 N Np (1 - x)) ≤ ψ (swiptTotalPower h1 h2 P1 P2 N) ↔
      ψ (x * swiptTotalPower h1 h2 P1 P2 N) = φ (sicG2 h1 h2 P1 P2 N Np (1 - x)) := by
  rw [sicGamma2_def]; exact sic_one_div_mul_psiInv_eq_iff hx0 hx1
    (swiptTotalPower_nonneg hP1 hP2 hN)
    (hφ_nonneg _ (sicG2_nonneg hP1 hP2 hN hNp (sub_nonneg.mpr hx1))) hψ_mono h_left h_right

private lemma sic_psi_strictMonoOn_Icc {ψ : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hψ_mono : StrictMonoOn ψ (Set.Ici 0)) : StrictMonoOn (fun x ↦ ψ (x * a)) (Set.Icc 0 1) :=
  fun _ hx _ hy hxy ↦ hψ_mono (Set.mem_Ici.mpr (mul_nonneg hx.1 ha.le))
    (Set.mem_Ici.mpr (mul_nonneg hy.1 ha.le)) (mul_lt_mul_of_pos_right hxy ha)
private lemma sic_phi_sicG1_strictAntiOn_Icc {φ : ℝ → ℝ} {h P N Np : ℝ} (hh : 0 < h)
    (hP : 0 < P) (hN : 0 ≤ N) (hNp : 0 < Np) (hφ_mono : StrictMonoOn φ (Set.Ici 0)) :
    StrictAntiOn (fun x ↦ φ (sicG1 h P N Np (1 - x))) (Set.Icc 0 1) :=
  fun _ hx _ hy hxy ↦ hφ_mono
    (Set.mem_Ici.mpr (sicG1_nonneg hP.le hN hNp (sub_nonneg.mpr hy.2)))
    (Set.mem_Ici.mpr (sicG1_nonneg hP.le hN hNp (sub_nonneg.mpr hx.2)))
    (sicG1_strictMonoOn_Icc hh hP hN hNp ⟨sub_nonneg.mpr hy.2, sub_le_self 1 hy.1⟩
      ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩ (by linarith))
private lemma sic_root_order_iff {R L : ℝ → ℝ} {ρ0 : ℝ}
    (hR_mono : StrictMonoOn R (Set.Icc 0 1)) (hL_anti : StrictAntiOn L (Set.Icc 0 1))
    (hρ0 : ρ0 ∈ Set.Icc (0 : ℝ) 1) (heq : R ρ0 = L ρ0) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (R x ≤ L x ↔ x ≤ ρ0) ∧ (L x ≤ R x ↔ ρ0 ≤ x) := by
  have hH : StrictMonoOn (fun t ↦ R t - L t) (Set.Icc 0 1) := fun _ hu _ hv huv ↦
    sub_lt_sub (hR_mono hu hv huv) (hL_anti hu hv huv)
  exact ⟨by rw [← sub_nonpos, ← sub_eq_zero.mpr heq]; exact hH.le_iff_le hx hρ0,
    by rw [← sub_nonneg, ← sub_eq_zero.mpr heq]; exact hH.le_iff_le hρ0 hx⟩
private lemma sic_exists_unique_balance {R L : ℝ → ℝ}
    (hR_cont : ContinuousOn R (Set.Icc 0 1)) (hL_cont : ContinuousOn L (Set.Icc 0 1))
    (hR_mono : StrictMonoOn R (Set.Icc 0 1)) (hL_anti : StrictAntiOn L (Set.Icc 0 1))
    (hR0 : R 0 = 0) (hR1 : 0 < R 1) (hL0 : 0 < L 0) (hL1 : L 1 = 0) :
    ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, R ρ = L ρ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (R x = L x ↔ x = ρ) ∧ (R x ≤ L x ↔ x ≤ ρ) ∧ (L x ≤ R x ↔ ρ ≤ x) := by
  let H (x : ℝ) : ℝ := R x - L x
  have hH_mono : StrictMonoOn H (Set.Icc 0 1) := fun x hx y hy hxy ↦
    sub_lt_sub (hR_mono hx hy hxy) (hL_anti hx hy hxy)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (H 0) (H 1) :=
    ⟨le_of_lt (by dsimp [H]; linarith), le_of_lt (by dsimp [H]; linarith)⟩
  rcases intermediate_value_Icc zero_le_one (hR_cont.sub hL_cont) h0_mem with ⟨ρ, hρ_mem, hHρ⟩
  have hRLρ : R ρ = L ρ := sub_eq_zero.mp hHρ
  exact ⟨ρ, ⟨lt_of_le_of_ne hρ_mem.1 (by rintro rfl; linarith [hRLρ]),
      lt_of_le_of_ne hρ_mem.2 (by rintro rfl; linarith [hRLρ])⟩, hRLρ, fun x hx ↦
    ⟨⟨fun hRLx ↦ (hH_mono.eq_iff_eq hx hρ_mem).mp (by dsimp [H]; linarith),
      by rintro rfl; exact hRLρ⟩, sic_root_order_iff hR_mono hL_anti hρ_mem hRLρ hx⟩⟩
private lemma sic_comp_phi_sicG1 {φ : ℝ → ℝ} {h P N Np : ℝ} (hh : 0 < h) (hP : 0 < P)
    (hN : 0 ≤ N) (hNp : 0 < Np) (hφ_cont : ContinuousOn φ (Set.Ici 0))
    (hφ_mono : StrictMonoOn φ (Set.Ici 0)) (hφ0 : φ 0 = 0) :
    ContinuousOn (fun x ↦ φ (sicG1 h P N Np (1 - x))) (Set.Icc 0 1) ∧
    StrictAntiOn (fun x ↦ φ (sicG1 h P N Np (1 - x))) (Set.Icc 0 1) ∧
    0 < φ (sicG1 h P N Np (1 - 0)) ∧ φ (sicG1 h P N Np (1 - 1)) = 0 ∧
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < φ (sicG1 h P N Np (1 - x)) := by
  have h1x : Set.MapsTo (fun x : ℝ ↦ 1 - x) (Set.Icc 0 1) (Set.Icc 0 1) := fun _ hx ↦
    ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩
  have hg_maps : Set.MapsTo (fun x : ℝ ↦ sicG1 h P N Np (1 - x)) (Set.Icc 0 1) (Set.Ici 0) :=
    fun _ hx ↦ Set.mem_Ici.mpr (sicG1_nonneg hP.le hN hNp (sub_nonneg.mpr hx.2))
  have hpos : ∀ x < (1 : ℝ), 0 < φ (sicG1 h P N Np (1 - x)) := fun x hx ↦ by
    have hg := sicG1_pos hh hP hN hNp (sub_pos.mpr hx)
    simpa [hφ0] using hφ_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hg.le) hg
  exact ⟨hφ_cont.comp ((continuousOn_sicG1_Icc hP.le hN hNp).comp
      (continuous_const.sub continuous_id).continuousOn h1x) hg_maps,
    sic_phi_sicG1_strictAntiOn_Icc hh hP hN hNp hφ_mono,
    hpos 0 zero_lt_one, by simp [hφ0], fun x hx ↦ hpos x hx.2⟩

/-- Existence, uniqueness, strict ordering, and inverse identities for the SIC thresholds. -/
theorem sic_rho_thresholds_exist_unique {φ ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np : ℝ}
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hP1 : 0 < P1) (hP2 : 0 < P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hφ_cont : ContinuousOn φ (Set.Ici 0)) (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hφ_mono : StrictMonoOn φ (Set.Ici 0)) (hψ_mono : StrictMonoOn ψ (Set.Ici 0))
    (hφ0 : φ 0 = 0) (hψ0 : ψ 0 = 0) :
    ∃ ρc ρ1 ρ2, ρc ∈ Set.Ioo (0 : ℝ) 1 ∧ ρ1 ∈ Set.Ioo (0 : ℝ) 1 ∧ ρ2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      ρ1 < ρc ∧ ρ2 < ρc ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        (ψ (x * swiptTotalPower h1 h2 P1 P2 N) =
            φ (sicG2 h1 h2 P1 P2 N Np (1 - x)) + φ (sicG1 h2 P2 N Np (1 - x)) ↔ x = ρc) ∧
        (ψ (x * swiptTotalPower h1 h2 P1 P2 N) ≤
            φ (sicG2 h1 h2 P1 P2 N Np (1 - x)) + φ (sicG1 h2 P2 N Np (1 - x)) ↔ x ≤ ρc) ∧
        (φ (sicG2 h1 h2 P1 P2 N Np (1 - x)) + φ (sicG1 h2 P2 N Np (1 - x)) ≤
            ψ (x * swiptTotalPower h1 h2 P1 P2 N) ↔ ρc ≤ x)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        (ψ (x * swiptTotalPower h1 h2 P1 P2 N) = φ (sicG1 h2 P2 N Np (1 - x)) ↔ x = ρ1) ∧
        (ψ (x * swiptTotalPower h1 h2 P1 P2 N) ≤ φ (sicG1 h2 P2 N Np (1 - x)) ↔ x ≤ ρ1) ∧
        (φ (sicG1 h2 P2 N Np (1 - x)) ≤ ψ (x * swiptTotalPower h1 h2 P1 P2 N) ↔ ρ1 ≤ x)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        (ψ (x * swiptTotalPower h1 h2 P1 P2 N) = φ (sicG2 h1 h2 P1 P2 N Np (1 - x)) ↔ x = ρ2) ∧
        (ψ (x * swiptTotalPower h1 h2 P1 P2 N) ≤ φ (sicG2 h1 h2 P1 P2 N Np (1 - x)) ↔ x ≤ ρ2) ∧
        (φ (sicG2 h1 h2 P1 P2 N Np (1 - x)) ≤ ψ (x * swiptTotalPower h1 h2 P1 P2 N) ↔ ρ2 ≤ x)) ∧
      (∀ ψInv : ℝ → ℝ, (∀ u ∈ Set.Icc 0 (swiptTotalPower h1 h2 P1 P2 N), ψInv (ψ u) = u) →
        sicGammaC ψInv φ h1 h2 P1 P2 N Np ρc = swiptTotalPower h1 h2 P1 P2 N ∧
        sicGamma1 ψInv φ h2 P2 N Np ρ1 = swiptTotalPower h1 h2 P1 P2 N ∧
        sicGamma2 ψInv φ h1 h2 P1 P2 N Np ρ2 = swiptTotalPower h1 h2 P1 P2 N) := by
  let a := swiptTotalPower h1 h2 P1 P2 N
  have ha_pos := swiptTotalPower_pos (h2 := h2) hh1 hP1 hP2.le hN
  let R (x : ℝ) : ℝ := ψ (x * a); let L1 (x : ℝ) : ℝ := φ (sicG1 h2 P2 N Np (1 - x))
  let L2 (x : ℝ) : ℝ := φ (sicG2 h1 h2 P1 P2 N Np (1 - x))
  have hR_cont : ContinuousOn R (Set.Icc 0 1) :=
    hψ_cont.comp (continuous_id.mul continuous_const).continuousOn
      fun _ hx ↦ Set.mem_Ici.mpr (mul_nonneg hx.1 ha_pos.le)
  have hR_mono : StrictMonoOn R (Set.Icc 0 1) := sic_psi_strictMonoOn_Icc ha_pos hψ_mono
  have hR1 : 0 < R 1 := by
    simpa [R, hψ0] using hψ_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ha_pos.le) ha_pos
  rcases sic_comp_phi_sicG1 hh2 hP2 hN hNp hφ_cont hφ_mono hφ0
    with ⟨hL1_c, hL1_a, hL1_0, hL1_1, hL1_p⟩
  rcases sic_comp_phi_sicG1 hh1 hP1 (sicNu_nonneg (h2 := h2) hP2.le hN) hNp hφ_cont hφ_mono hφ0
    with ⟨hL2_c, hL2_a, hL2_0, hL2_1, hL2_p⟩
  rcases sic_exists_unique_balance hR_cont (hL2_c.add hL1_c) hR_mono
    (fun x hx y hy hxy ↦ add_lt_add (hL2_a hx hy hxy) (hL1_a hx hy hxy)) (by simp [R, hψ0])
    hR1 (add_pos hL2_0 hL1_0) (by dsimp [L2, L1]; rw [hL2_1, hL1_1, add_zero])
    with ⟨ρc, hρc_mem, hρc_eq, hρc_char⟩
  rcases sic_exists_unique_balance hR_cont hL1_c hR_mono hL1_a (by simp [R, hψ0]) hR1 hL1_0
    hL1_1 with ⟨ρ1, hρ1_mem, hρ1_eq, hρ1_char⟩
  rcases sic_exists_unique_balance hR_cont hL2_c hR_mono hL2_a (by simp [R, hψ0]) hR1 hL2_0
    hL2_1 with ⟨ρ2, hρ2_mem, hρ2_eq, hρ2_char⟩
  have h_lt {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hlt : R x < L2 x + L1 x) : x < ρc :=
    lt_of_le_of_ne ((hρc_char x (Set.Ioo_subset_Icc_self hx)).2.1.mp hlt.le) fun h ↦
      hlt.ne ((hρc_char x (Set.Ioo_subset_Icc_self hx)).1.mpr h)
  refine ⟨ρc, ρ1, ρ2, hρc_mem, hρ1_mem, hρ2_mem,
    h_lt hρ1_mem (by have hp := hL2_p ρ1 hρ1_mem; rw [← sicG2_eq_sicG1] at hp; linarith),
    h_lt hρ2_mem (by
      have hp := hL1_p ρ2 hρ2_mem; dsimp [L2, L1]; rw [sicG2_eq_sicG1]; linarith),
    hρc_char, hρ1_char, hρ2_char, fun ψInv hψ_left ↦ ?_⟩
  have hG {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : ψ (x * a) = y) : (1 / x) * ψInv y = a := by
    rw [← hy, hψ_left _ ⟨mul_nonneg hx.1.le ha_pos.le, mul_le_of_le_one_left ha_pos.le hx.2.le⟩]
    field_simp [ne_of_gt hx.1]; rfl
  exact ⟨by rw [sicGammaC_def]; exact hG hρc_mem hρc_eq,
    by rw [sicGamma1_def]; exact hG hρ1_mem hρ1_eq,
    by rw [sicGamma2_def, sicG2_eq_sicG1]; exact hG hρ2_mem hρ2_eq⟩

/-- Threshold ordering $\rho_1^* \le \rho_c^*$ and $\rho_2^* \le \rho_c^*$ from root equations. -/
theorem sic_rho_le_of_eq {φ ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np ρ1 ρ2 ρc : ℝ}
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hP1 : 0 < P1) (hP2 : 0 < P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hρ1_mem : ρ1 ∈ Set.Icc (0 : ℝ) 1) (hρ2_mem : ρ2 ∈ Set.Icc (0 : ℝ) 1)
    (hρc_mem : ρc ∈ Set.Icc (0 : ℝ) 1) (hφ_mono : StrictMonoOn φ (Set.Ici 0))
    (hψ_mono : StrictMonoOn ψ (Set.Ici 0)) (hφ0 : φ 0 = 0)
    (hρc_eq : ψ (ρc * swiptTotalPower h1 h2 P1 P2 N) =
      φ (sicG2 h1 h2 P1 P2 N Np (1 - ρc)) + φ (sicG1 h2 P2 N Np (1 - ρc)))
    (hρ1_eq : ψ (ρ1 * swiptTotalPower h1 h2 P1 P2 N) = φ (sicG1 h2 P2 N Np (1 - ρ1)))
    (hρ2_eq : ψ (ρ2 * swiptTotalPower h1 h2 P1 P2 N) = φ (sicG2 h1 h2 P1 P2 N Np (1 - ρ2))) :
    ρ1 ≤ ρc ∧ ρ2 ≤ ρc := by
  have ha := swiptTotalPower_pos (h2 := h2) hh1 hP1 hP2.le hN
  have hφ_nn (r : ℝ) (hr : 0 ≤ r) : 0 ≤ φ r := by
    simpa [hφ0] using hφ_mono.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr) hr
  have hL2 := sic_phi_sicG1_strictAntiOn_Icc hh1 hP1 (sicNu_nonneg (h2 := h2) hP2.le hN) hNp
    hφ_mono
  have hL1 := sic_phi_sicG1_strictAntiOn_Icc hh2 hP2 hN hNp hφ_mono
  have hc {x} (hx : x ∈ Set.Icc (0 : ℝ) 1) := (sic_root_order_iff (sic_psi_strictMonoOn_Icc ha
    hψ_mono) (fun _ hu _ hv huv ↦ add_lt_add (hL2 hu hv huv) (hL1 hu hv huv)) hρc_mem
    (by simpa [sicG2_eq_sicG1] using hρc_eq) hx).1
  have h2_nn := hφ_nn _
    (sicG2_nonneg (h1 := h1) (h2 := h2) hP1.le hP2.le hN hNp (sub_nonneg.mpr hρ1_mem.2))
  have h1_nn := hφ_nn _ (sicG1_nonneg (h2 := h2) hP2.le hN hNp (sub_nonneg.mpr hρ2_mem.2))
  exact ⟨(hc hρ1_mem).mp (by dsimp only; rw [← sicG2_eq_sicG1]; linarith),
    (hc hρ2_mem).mp (by dsimp only; rw [← sicG2_eq_sicG1]; linarith)⟩

/-- First SIC MDRB branch with $\rho_1^* \le \rho \le \rho_c^*$ and $R_2^* = g_1(1-\rho)$. -/
def IsSicMDRBBranch1 (φInv φ ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np ρ1 ρc ρ R1 R2 : ℝ) : Prop :=
  ρ1 ≤ ρ ∧ ρ ≤ ρc ∧ R2 = sicG1 h2 P2 N Np (1 - ρ) ∧
    R1 = φInv (ψ (ρ * swiptTotalPower h1 h2 P1 P2 N) - φ R2)
@[simp, grind =] theorem isSicMDRBBranch1_iff (φInv φ ψ : ℝ → ℝ)
    (h1 h2 P1 P2 N Np ρ1 ρc ρ R1 R2 : ℝ) :
    IsSicMDRBBranch1 φInv φ ψ h1 h2 P1 P2 N Np ρ1 ρc ρ R1 R2 ↔
      ρ1 ≤ ρ ∧ ρ ≤ ρc ∧ R2 = sicG1 h2 P2 N Np (1 - ρ) ∧
        R1 = φInv (ψ (ρ * swiptTotalPower h1 h2 P1 P2 N) - φ R2) := by rfl
/-- Second SIC MDRB branch with $\rho_2^* \le \rho \le \rho_c^*$ and $R_1^* = g_2(1-\rho)$. -/
def IsSicMDRBBranch2 (φInv φ ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np ρ2 ρc ρ R1 R2 : ℝ) : Prop :=
  ρ2 ≤ ρ ∧ ρ ≤ ρc ∧ R1 = sicG2 h1 h2 P1 P2 N Np (1 - ρ) ∧
    R2 = φInv (ψ (ρ * swiptTotalPower h1 h2 P1 P2 N) - φ R1)
@[simp, grind =] theorem isSicMDRBBranch2_iff (φInv φ ψ : ℝ → ℝ)
    (h1 h2 P1 P2 N Np ρ2 ρc ρ R1 R2 : ℝ) :
    IsSicMDRBBranch2 φInv φ ψ h1 h2 P1 P2 N Np ρ2 ρc ρ R1 R2 ↔
      ρ2 ≤ ρ ∧ ρ ≤ ρc ∧ R1 = sicG2 h1 h2 P1 P2 N Np (1 - ρ) ∧
        R2 = φInv (ψ (ρ * swiptTotalPower h1 h2 P1 P2 N) - φ R1) := by rfl
/-- Combined two-branch SIC Maximum Departure Region Boundary predicate. -/
def IsSicMDRB (φInv φ ψ : ℝ → ℝ) (h1 h2 P1 P2 N Np ρ1 ρ2 ρc ρ R1 R2 : ℝ) : Prop :=
  IsSicMDRBBranch1 φInv φ ψ h1 h2 P1 P2 N Np ρ1 ρc ρ R1 R2 ∨
    IsSicMDRBBranch2 φInv φ ψ h1 h2 P1 P2 N Np ρ2 ρc ρ R1 R2
@[simp, grind =] theorem isSicMDRB_iff (φInv φ ψ : ℝ → ℝ)
    (h1 h2 P1 P2 N Np ρ1 ρ2 ρc ρ R1 R2 : ℝ) :
    IsSicMDRB φInv φ ψ h1 h2 P1 P2 N Np ρ1 ρ2 ρc ρ R1 R2 ↔
      IsSicMDRBBranch1 φInv φ ψ h1 h2 P1 P2 N Np ρ1 ρc ρ R1 R2 ∨
        IsSicMDRBBranch2 φInv φ ψ h1 h2 P1 P2 N Np ρ2 ρc ρ R1 R2 := by rfl
private lemma sic_branch_equiv_core {φInv φ P_eh gA gB : ℝ → ℝ} {ρA ρc ρ RA RB : ℝ}
    (hρA_mem : ρA ∈ Set.Icc (0 : ℝ) 1) (hρc_mem : ρc ∈ Set.Icc (0 : ℝ) 1)
    (hgA_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ gA x) (hgB_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ gB x)
    (hP_mono : StrictMonoOn P_eh (Set.Icc 0 1))
    (hLA_anti : StrictAntiOn (fun x ↦ φ (gA x)) (Set.Icc 0 1))
    (hLB_anti : StrictAntiOn (fun x ↦ φ (gB x)) (Set.Icc 0 1))
    (hφ_mono : StrictMonoOn φ (Set.Ici 0)) (hφ0 : φ 0 = 0) (hφ_left : ∀ r ≥ 0, φInv (φ r) = r)
    (hφ_right : ∀ y ≥ 0, φ (φInv y) = y) (hφInv_nonneg : ∀ y ≥ 0, 0 ≤ φInv y)
    (hρc_eq : P_eh ρc = φ (gB ρc) + φ (gA ρc)) (hρA_eq : P_eh ρA = φ (gA ρA)) :
    (ρA ≤ ρ ∧ ρ ≤ ρc ∧ RA = gA ρ ∧ RB = φInv (P_eh ρ - φ RA)) ↔
      (0 ≤ ρ ∧ ρ ≤ 1 ∧ 0 ≤ RA ∧ 0 ≤ RB ∧ RB ≤ gB ρ ∧ RA ≤ gA ρ ∧
        φ RB + φ RA ≤ P_eh ρ ∧ RA = gA ρ ∧ φ RB + φ RA = P_eh ρ) := by
  have hφ_nn (r : ℝ) (hr : 0 ≤ r) : 0 ≤ φ r := by
    simpa [hφ0] using hφ_mono.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr) hr
  have hρc_le {x} (hx : x ∈ Set.Icc (0 : ℝ) 1) :=
    (sic_root_order_iff hP_mono (fun _ hu _ hv huv ↦ add_lt_add (hLB_anti hu hv huv)
      (hLA_anti hu hv huv)) hρc_mem hρc_eq hx).1
  have hρA_ge {x} (hx : x ∈ Set.Icc (0 : ℝ) 1) :=
    (sic_root_order_iff hP_mono hLA_anti hρA_mem hρA_eq hx).2
  refine ⟨fun ⟨hρA, hρc, hRA_eq, hRB_eq⟩ ↦ ?_,
    fun ⟨hρ0, hρ1, _, hRB_nn, hRB_le, _, _, hRA_eq, h_sum_eq⟩ ↦ ?_⟩
  · have hρI : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hρA_mem.1 hρA, le_trans hρc hρc_mem.2⟩
    have h_diff : 0 ≤ P_eh ρ - φ RA := by rw [sub_nonneg, hRA_eq]; exact (hρA_ge hρI).mpr hρA
    have hRB_nn : 0 ≤ RB := hRB_eq ▸ hφInv_nonneg _ h_diff
    have h_sum_eq : φ RB + φ RA = P_eh ρ := by rw [hRB_eq, hφ_right _ h_diff]; ring
    have h_sum_le := (hρc_le hρI).mpr hρc
    have hRB_le : RB ≤ gB ρ := (hφ_mono.le_iff_le (Set.mem_Ici.mpr hRB_nn)
      (Set.mem_Ici.mpr (hgB_nn ρ hρI))).mp
      (by dsimp only at h_sum_le; rw [hRA_eq] at h_sum_eq; linarith)
    exact ⟨hρI.1, hρI.2, hRA_eq ▸ hgA_nn ρ hρI, hRB_nn, hRB_le, hRA_eq.le, h_sum_eq.le, hRA_eq,
      h_sum_eq⟩
  · have hφRB_le := hφ_mono.monotoneOn (Set.mem_Ici.mpr hRB_nn)
      (Set.mem_Ici.mpr (hgB_nn ρ ⟨hρ0, hρ1⟩)) hRB_le
    exact ⟨(hρA_ge ⟨hρ0, hρ1⟩).mp (by rw [← hRA_eq]; linarith [hφ_nn RB hRB_nn]),
      (hρc_le ⟨hρ0, hρ1⟩).mp (by dsimp only; rw [← hRA_eq]; linarith), hRA_eq,
      by rw [show P_eh ρ - φ RA = φ RB by linarith, hφ_left RB hRB_nn]⟩
/-- Equivalence between Branch 1 and SIC-achievability with User 2 and energy bounds active. -/
theorem isSicMDRBBranch1_iff_achievable_and_eq {φInv φ ψ : ℝ → ℝ}
    {h1 h2 P1 P2 N Np ρ1 ρc ρ R1 R2 : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2) (hP1 : 0 < P1)
    (hP2 : 0 < P2) (hN : 0 ≤ N) (hNp : 0 < Np) (hρ1_mem : ρ1 ∈ Set.Icc (0 : ℝ) 1)
    (hρc_mem : ρc ∈ Set.Icc (0 : ℝ) 1) (hφ_mono : StrictMonoOn φ (Set.Ici 0))
    (hψ_mono : StrictMonoOn ψ (Set.Ici 0)) (hφ0 : φ 0 = 0) (hφ_left : ∀ r ≥ 0, φInv (φ r) = r)
    (hφ_right : ∀ y ≥ 0, φ (φInv y) = y) (hφInv_nonneg : ∀ y ≥ 0, 0 ≤ φInv y)
    (hρc_eq : ψ (ρc * swiptTotalPower h1 h2 P1 P2 N) =
      φ (sicG2 h1 h2 P1 P2 N Np (1 - ρc)) + φ (sicG1 h2 P2 N Np (1 - ρc)))
    (hρ1_eq : ψ (ρ1 * swiptTotalPower h1 h2 P1 P2 N) = φ (sicG1 h2 P2 N Np (1 - ρ1))) :
    IsSicMDRBBranch1 φInv φ ψ h1 h2 P1 P2 N Np ρ1 ρc ρ R1 R2 ↔
      IsSicAchievableAt φ ψ h1 h2 P1 P2 N Np ρ R1 R2 ∧ R2 = sicG1 h2 P2 N Np (1 - ρ) ∧
        φ R1 + φ R2 = ψ (ρ * swiptTotalPower h1 h2 P1 P2 N) := by
  simpa [isSicMDRBBranch1_iff, isSicAchievableAt_iff, and_assoc, and_left_comm] using
    sic_branch_equiv_core (P_eh := fun x ↦ ψ (x * swiptTotalPower h1 h2 P1 P2 N))
      (gA := fun x ↦ sicG1 h2 P2 N Np (1 - x)) (gB := fun x ↦ sicG2 h1 h2 P1 P2 N Np (1 - x))
      (ρ := ρ) (RA := R2) (RB := R1) hρ1_mem hρc_mem
      (fun _ hx ↦ sicG1_nonneg hP2.le hN hNp (sub_nonneg.mpr hx.2))
      (fun _ hx ↦ sicG2_nonneg hP1.le hP2.le hN hNp (sub_nonneg.mpr hx.2))
      (sic_psi_strictMonoOn_Icc (swiptTotalPower_pos hh1 hP1 hP2.le hN) hψ_mono)
      (sic_phi_sicG1_strictAntiOn_Icc hh2 hP2 hN hNp hφ_mono)
      (by simpa [← sicG2_eq_sicG1] using
        sic_phi_sicG1_strictAntiOn_Icc hh1 hP1 (sicNu_nonneg (h2 := h2) hP2.le hN) hNp hφ_mono)
      hφ_mono hφ0 hφ_left hφ_right hφInv_nonneg hρc_eq hρ1_eq
/-- Equivalence between Branch 2 and SIC-achievability with User 1 and energy bounds active. -/
theorem isSicMDRBBranch2_iff_achievable_and_eq {φInv φ ψ : ℝ → ℝ}
    {h1 h2 P1 P2 N Np ρ2 ρc ρ R1 R2 : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2) (hP1 : 0 < P1)
    (hP2 : 0 < P2) (hN : 0 ≤ N) (hNp : 0 < Np) (hρ2_mem : ρ2 ∈ Set.Icc (0 : ℝ) 1)
    (hρc_mem : ρc ∈ Set.Icc (0 : ℝ) 1) (hφ_mono : StrictMonoOn φ (Set.Ici 0))
    (hψ_mono : StrictMonoOn ψ (Set.Ici 0)) (hφ0 : φ 0 = 0) (hφ_left : ∀ r ≥ 0, φInv (φ r) = r)
    (hφ_right : ∀ y ≥ 0, φ (φInv y) = y) (hφInv_nonneg : ∀ y ≥ 0, 0 ≤ φInv y)
    (hρc_eq : ψ (ρc * swiptTotalPower h1 h2 P1 P2 N) =
      φ (sicG2 h1 h2 P1 P2 N Np (1 - ρc)) + φ (sicG1 h2 P2 N Np (1 - ρc)))
    (hρ2_eq : ψ (ρ2 * swiptTotalPower h1 h2 P1 P2 N) = φ (sicG2 h1 h2 P1 P2 N Np (1 - ρ2))) :
    IsSicMDRBBranch2 φInv φ ψ h1 h2 P1 P2 N Np ρ2 ρc ρ R1 R2 ↔
      IsSicAchievableAt φ ψ h1 h2 P1 P2 N Np ρ R1 R2 ∧ R1 = sicG2 h1 h2 P1 P2 N Np (1 - ρ) ∧
        φ R1 + φ R2 = ψ (ρ * swiptTotalPower h1 h2 P1 P2 N) := by
  simpa [isSicMDRBBranch2_iff, isSicAchievableAt_iff, add_comm, and_assoc, and_left_comm] using
    sic_branch_equiv_core (P_eh := fun x ↦ ψ (x * swiptTotalPower h1 h2 P1 P2 N))
      (gA := fun x ↦ sicG2 h1 h2 P1 P2 N Np (1 - x)) (gB := fun x ↦ sicG1 h2 P2 N Np (1 - x))
      (ρ := ρ) (RA := R1) (RB := R2) hρ2_mem hρc_mem
      (fun _ hx ↦ sicG2_nonneg hP1.le hP2.le hN hNp (sub_nonneg.mpr hx.2))
      (fun _ hx ↦ sicG1_nonneg hP2.le hN hNp (sub_nonneg.mpr hx.2))
      (sic_psi_strictMonoOn_Icc (swiptTotalPower_pos hh1 hP1 hP2.le hN) hψ_mono)
      (by simpa [← sicG2_eq_sicG1] using
        sic_phi_sicG1_strictAntiOn_Icc hh1 hP1 (sicNu_nonneg (h2 := h2) hP2.le hN) hNp hφ_mono)
      (sic_phi_sicG1_strictAntiOn_Icc hh2 hP2 hN hNp hφ_mono)
      hφ_mono hφ0 hφ_left hφ_right hφInv_nonneg (by rw [add_comm]; exact hρc_eq) hρ2_eq
private lemma sic_pos_near_of_continuousWithinAt {f : ℝ → ℝ} {s : Set ℝ} {x₀ : ℝ}
    (hf : ContinuousWithinAt f s x₀) (hpos : 0 < f x₀) :
    ∃ r > 0, ∀ x ∈ s, |x - x₀| < r → 0 < f x := by
  rcases Metric.continuousWithinAt_iff.mp hf (f x₀) hpos with ⟨r, hr, hball⟩
  refine ⟨r, hr, fun x hx hdist ↦ ?_⟩
  have h := hball hx (by rwa [Real.dist_eq]); rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).1]
private lemma sic_exists_strict_of_all_strict {φ ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np ρ R1 R2 : ℝ}
    (hφ_cont : ContinuousOn φ (Set.Ici 0)) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hR1 : 0 ≤ R1)
    (hR2 : 0 ≤ R2) (h16 : R1 < sicG2 h1 h2 P1 P2 N Np (1 - ρ))
    (h17 : R2 < sicG1 h2 P2 N Np (1 - ρ))
    (h18 : φ R1 + φ R2 < ψ (ρ * swiptTotalPower h1 h2 P1 P2 N)) :
    ∃ δ > 0, IsSicAchievableAt φ ψ h1 h2 P1 P2 N Np ρ (R1 + δ) (R2 + δ) := by
  let Φ (δ : ℝ) : ℝ := min (min (sicG2 h1 h2 P1 P2 N Np (1 - ρ) - (R1 + δ))
      (sicG1 h2 P2 N Np (1 - ρ) - (R2 + δ)))
    (ψ (ρ * swiptTotalPower h1 h2 P1 P2 N) - (φ (R1 + δ) + φ (R2 + δ)))
  have c_φ (R : ℝ) (hR : 0 ≤ R) : ContinuousOn (fun δ : ℝ ↦ φ (R + δ)) (Set.Ici 0) :=
    hφ_cont.comp (continuous_const.add continuous_id).continuousOn
      fun _ hδ ↦ Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hδ])
  have c_lin : ContinuousOn (fun δ : ℝ ↦ δ) (Set.Ici 0) := continuous_id.continuousOn
  have c_Φ : ContinuousWithinAt Φ (Set.Ici 0) 0 :=
    (((continuousOn_const.sub (continuousOn_const.add c_lin)).inf
      (continuousOn_const.sub (continuousOn_const.add c_lin))).inf
      (continuousOn_const.sub ((c_φ R1 hR1).add (c_φ R2 hR2)))) 0 (Set.mem_Ici.mpr le_rfl)
  rcases sic_pos_near_of_continuousWithinAt c_Φ (lt_min (lt_min (by simpa [Φ, sub_pos] using h16)
    (by simpa [Φ, sub_pos] using h17)) (by simpa [Φ, sub_pos] using h18)) with ⟨r, hr, hball⟩
  have hΦ := hball (r / 2) (Set.mem_Ici.mpr (half_pos hr).le)
    (by rw [sub_zero, abs_of_pos (half_pos hr)]; linarith)
  exact ⟨r / 2, half_pos hr, ⟨hρ0, hρ1, by linarith, by linarith,
    by linarith [lt_of_lt_of_le hΦ (le_trans (min_le_left _ _) (min_le_left _ _))],
    by linarith [lt_of_lt_of_le hΦ (le_trans (min_le_left _ _) (min_le_right _ _))],
    by linarith [lt_of_lt_of_le hΦ (min_le_right _ _)]⟩⟩
/-- Every Pareto-undominated SIC-achievable pair saturates decoding cost and one rate bound. -/
theorem sic_constraints_eq_of_not_strictly_dominated {φ ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np ρ R1 R2 : ℝ}
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hP1 : 0 < P1) (hP2 : 0 < P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hφ_cont : ContinuousOn φ (Set.Ici 0)) (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hφ_mono : StrictMonoOn φ (Set.Ici 0)) (hψ_mono : StrictMonoOn ψ (Set.Ici 0))
    (hφ0 : φ 0 = 0) (hψ0 : ψ 0 = 0) (hAch : IsSicAchievableAt φ ψ h1 h2 P1 P2 N Np ρ R1 R2)
    (hDom : ¬ ∃ ρ' R1' R2',
      IsSicAchievableAt φ ψ h1 h2 P1 P2 N Np ρ' R1' R2' ∧ R1 < R1' ∧ R2 < R2') :
    φ R1 + φ R2 = ψ (ρ * swiptTotalPower h1 h2 P1 P2 N) ∧
      (R1 = sicG2 h1 h2 P1 P2 N Np (1 - ρ) ∨ R2 = sicG1 h2 P2 N Np (1 - ρ)) := by
  rcases hAch with ⟨hρ0, hρ1, hR1, hR2, h16, h17, h18⟩
  let a := swiptTotalPower h1 h2 P1 P2 N
  have ha_pos := swiptTotalPower_pos (h2 := h2) hh1 hP1 hP2.le hN
  have hφ_nn (r : ℝ) (hr : 0 ≤ r) : 0 ≤ φ r := by
    simpa [hφ0] using hφ_mono.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr) hr
  have h_not_zero : ¬ (R1 = 0 ∧ R2 = 0) := fun ⟨hr1, hr2⟩ ↦ by
    subst hr1 hr2
    have hψ2 : φ 0 + φ 0 < ψ ((1 / 2 : ℝ) * a) := by
      simpa [hφ0, hψ0] using hψ_mono (Set.mem_Ici.mpr le_rfl)
        (Set.mem_Ici.mpr (by positivity)) (show 0 < (1 / 2 : ℝ) * a by positivity)
    rcases sic_exists_strict_of_all_strict hφ_cont (by norm_num) (by norm_num) le_rfl le_rfl
      (sicG2_pos hh1 hP1 hP2.le hN hNp (by norm_num)) (sicG1_pos hh2 hP2 hN hNp (by norm_num))
      hψ2 with ⟨δ, _, hAch_δ⟩
    exact hDom ⟨1 / 2, 0 + δ, 0 + δ, hAch_δ, by linarith, by linarith⟩
  have hφ_z {r : ℝ} (hr : 0 ≤ r) (h0 : φ r ≤ 0) : r = 0 :=
    (hφ_mono.eq_iff_eq (Set.mem_Ici.mpr hr) (Set.mem_Ici.mpr le_rfl)).mp
      ((le_antisymm h0 (hφ_nn r hr)).trans hφ0.symm)
  have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ0 fun h_eq ↦ h_not_zero <| by
    subst h_eq; rw [zero_mul, hψ0] at h18
    exact ⟨hφ_z hR1 (by linarith [hφ_nn R2 hR2]), hφ_z hR2 (by linarith [hφ_nn R1 hR1])⟩
  have hρ_lt1 : ρ < 1 := lt_of_le_of_ne hρ1 fun h_eq ↦ h_not_zero <| by
    subst h_eq; simp only [sub_self, sicG2_zero, sicG1_zero] at h16 h17
    exact ⟨le_antisymm h16 hR1, le_antisymm h17 hR2⟩
  have h18_eq : φ R1 + φ R2 = ψ (ρ * a) := by
    refine le_antisymm h18 ?_; by_contra hlt_not
    have c_Ψ : ContinuousWithinAt (fun ρ' ↦ ψ (ρ' * a) - (φ R1 + φ R2)) (Set.Ici 0) ρ :=
      ((hψ_cont.comp (continuous_id.mul continuous_const).continuousOn fun _ hρ' ↦
        Set.mem_Ici.mpr (mul_nonneg (Set.mem_Ici.mp hρ') ha_pos.le)).sub
        continuousOn_const) ρ (Set.mem_Ici.mpr hρ0)
    rcases sic_pos_near_of_continuousWithinAt c_Ψ (sub_pos.mpr (not_le.mp hlt_not)) with
      ⟨r, hr, hb⟩
    let ε := min (r / 2) (ρ / 2); have hε : 0 < ε := lt_min (half_pos hr) (half_pos hρ_pos)
    have hρ' : 0 ≤ ρ - ε := by linarith [min_le_right (r / 2) (ρ / 2)]
    have h18' : φ R1 + φ R2 < ψ ((ρ - ε) * a) := sub_pos.mp (hb (ρ - ε) (Set.mem_Ici.mpr hρ')
      (by rw [show ρ - ε - ρ = -ε by ring, abs_neg, abs_of_pos hε]
          linarith [min_le_left (r / 2) (ρ / 2)]))
    rcases sic_exists_strict_of_all_strict hφ_cont hρ' (by linarith) hR1 hR2
      (h16.trans_lt (sicG2_strictMonoOn_Ici hh1 hP1 hP2.le hN hNp
        (Set.mem_Ici.mpr (sub_nonneg.mpr hρ1)) (Set.mem_Ici.mpr (by linarith)) (by linarith)))
      (h17.trans_lt (sicG1_strictMonoOn_Ici hh2 hP2 hN hNp
        (Set.mem_Ici.mpr (sub_nonneg.mpr hρ1)) (Set.mem_Ici.mpr (by linarith)) (by linarith)))
      h18' with ⟨δ, _, hAch_δ⟩
    exact hDom ⟨ρ - ε, R1 + δ, R2 + δ, hAch_δ, by linarith, by linarith⟩
  refine ⟨h18_eq, ?_⟩; by_contra h_neither; rw [not_or] at h_neither
  let Ψ (ρ' : ℝ) : ℝ := min (sicG2 h1 h2 P1 P2 N Np (1 - ρ') - R1)
    (sicG1 h2 P2 N Np (1 - ρ') - R2)
  have h1x : Set.MapsTo (fun ρ' : ℝ ↦ 1 - ρ') (Set.Icc 0 1) (Set.Icc 0 1) := fun _ hx ↦
    ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩
  have c_sub : ContinuousOn (fun ρ' : ℝ ↦ 1 - ρ') (Set.Icc 0 1) :=
    (continuous_const.sub continuous_id).continuousOn
  have c_Ψ : ContinuousWithinAt Ψ (Set.Icc 0 1) ρ :=
    ((((continuousOn_sicG2_Icc hP1.le hP2.le hN hNp).comp c_sub h1x).sub continuousOn_const).inf
      (((continuousOn_sicG1_Icc hP2.le hN hNp).comp c_sub h1x).sub continuousOn_const))
      ρ ⟨hρ0, hρ1⟩
  rcases sic_pos_near_of_continuousWithinAt c_Ψ (lt_min (sub_pos.mpr (lt_of_le_of_ne h16
    h_neither.1)) (sub_pos.mpr (lt_of_le_of_ne h17 h_neither.2))) with ⟨r, hr, hb⟩
  let ε := min (r / 2) ((1 - ρ) / 2)
  have hε : 0 < ε := lt_min (half_pos hr) (half_pos (sub_pos.mpr hρ_lt1))
  have hρ'1 : ρ + ε ≤ 1 := by linarith [min_le_right (r / 2) ((1 - ρ) / 2)]
  have hΨ := hb (ρ + ε) ⟨by linarith, hρ'1⟩ (by
    rw [show ρ + ε - ρ = ε by ring, abs_of_pos hε]; linarith [min_le_left (r / 2) ((1 - ρ) / 2)])
  have h18' : φ R1 + φ R2 < ψ ((ρ + ε) * a) := h18_eq.trans_lt <| hψ_mono
    (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (mul_nonneg (by linarith) ha_pos.le))
    (mul_lt_mul_of_pos_right (by linarith) ha_pos)
  rcases sic_exists_strict_of_all_strict hφ_cont (by linarith) hρ'1 hR1 hR2
    (sub_pos.mp (hΨ.trans_le (min_le_left _ _)))
    (sub_pos.mp (hΨ.trans_le (min_le_right _ _))) h18' with ⟨δ, _, hAch_δ⟩
  exact hDom ⟨ρ + ε, R1 + δ, R2 + δ, hAch_δ, by linarith, by linarith⟩

/-- Characterization of the SIC MDRB via active constraints and Pareto non-domination. -/
theorem sic_mdrb_characterization {φInv φ ψ : ℝ → ℝ} {h1 h2 P1 P2 N Np ρ1 ρ2 ρc ρ R1 R2 : ℝ}
    (hh1 : 0 < h1) (hh2 : 0 < h2) (hP1 : 0 < P1) (hP2 : 0 < P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hρ1_mem : ρ1 ∈ Set.Icc (0 : ℝ) 1) (hρ2_mem : ρ2 ∈ Set.Icc (0 : ℝ) 1)
    (hρc_mem : ρc ∈ Set.Icc (0 : ℝ) 1) (hφ_cont : ContinuousOn φ (Set.Ici 0))
    (hψ_cont : ContinuousOn ψ (Set.Ici 0)) (hφ_mono : StrictMonoOn φ (Set.Ici 0))
    (hψ_mono : StrictMonoOn ψ (Set.Ici 0)) (hφ0 : φ 0 = 0) (hψ0 : ψ 0 = 0)
    (hφ_left : ∀ r ≥ 0, φInv (φ r) = r) (hφ_right : ∀ y ≥ 0, φ (φInv y) = y)
    (hφInv_nonneg : ∀ y ≥ 0, 0 ≤ φInv y)
    (hρc_eq : ψ (ρc * swiptTotalPower h1 h2 P1 P2 N) =
      φ (sicG2 h1 h2 P1 P2 N Np (1 - ρc)) + φ (sicG1 h2 P2 N Np (1 - ρc)))
    (hρ1_eq : ψ (ρ1 * swiptTotalPower h1 h2 P1 P2 N) = φ (sicG1 h2 P2 N Np (1 - ρ1)))
    (hρ2_eq : ψ (ρ2 * swiptTotalPower h1 h2 P1 P2 N) = φ (sicG2 h1 h2 P1 P2 N Np (1 - ρ2))) :
    (IsSicMDRB φInv φ ψ h1 h2 P1 P2 N Np ρ1 ρ2 ρc ρ R1 R2 ↔
      IsSicAchievableAt φ ψ h1 h2 P1 P2 N Np ρ R1 R2 ∧
        φ R1 + φ R2 = ψ (ρ * swiptTotalPower h1 h2 P1 P2 N) ∧
        (R2 = sicG1 h2 P2 N Np (1 - ρ) ∨ R1 = sicG2 h1 h2 P1 P2 N Np (1 - ρ))) ∧
    (IsSicMDRB φInv φ ψ h1 h2 P1 P2 N Np ρ1 ρ2 ρc ρ R1 R2 ↔
      (IsSicAchievableAt φ ψ h1 h2 P1 P2 N Np ρ R1 R2 ∧ ¬ ∃ ρ' R1' R2',
        IsSicAchievableAt φ ψ h1 h2 P1 P2 N Np ρ' R1' R2' ∧ R1 < R1' ∧ R2 < R2')) := by
  have h_iff : IsSicMDRB φInv φ ψ h1 h2 P1 P2 N Np ρ1 ρ2 ρc ρ R1 R2 ↔
      (IsSicAchievableAt φ ψ h1 h2 P1 P2 N Np ρ R1 R2 ∧
        φ R1 + φ R2 = ψ (ρ * swiptTotalPower h1 h2 P1 P2 N) ∧
        (R2 = sicG1 h2 P2 N Np (1 - ρ) ∨ R1 = sicG2 h1 h2 P1 P2 N Np (1 - ρ))) := by
    rw [isSicMDRB_iff, isSicMDRBBranch1_iff_achievable_and_eq hh1 hh2 hP1 hP2 hN hNp hρ1_mem
      hρc_mem hφ_mono hψ_mono hφ0 hφ_left hφ_right hφInv_nonneg hρc_eq hρ1_eq,
      isSicMDRBBranch2_iff_achievable_and_eq hh1 hh2 hP1 hP2 hN hNp hρ2_mem hρc_mem hφ_mono
      hψ_mono hφ0 hφ_left hφ_right hφInv_nonneg hρc_eq hρ2_eq]; tauto
  refine ⟨h_iff, ⟨fun hM ↦ ?_, fun ⟨hAch, hDom⟩ ↦ h_iff.mpr ?_⟩⟩
  · rcases h_iff.mp hM with ⟨hAch, h18_eq, h_or⟩
    refine ⟨hAch, fun ⟨ρ', R1', R2', hAch', h1lt, h2lt⟩ ↦ ?_⟩
    rcases le_or_gt ρ' ρ with hle | hgt
    · have ha := swiptTotalPower_nonneg (h1 := h1) (h2 := h2) hP1.le hP2.le hN
      have hψ_le := hψ_mono.monotoneOn
        (Set.mem_Ici.mpr (mul_nonneg hAch'.1 ha)) (Set.mem_Ici.mpr (mul_nonneg hAch.1 ha))
        (mul_le_mul_of_nonneg_right hle ha)
      linarith [hAch'.2.2.2.2.2.2,
        hφ_mono (Set.mem_Ici.mpr hAch.2.2.1) (Set.mem_Ici.mpr hAch'.2.2.1) h1lt,
        hφ_mono (Set.mem_Ici.mpr hAch.2.2.2.1) (Set.mem_Ici.mpr hAch'.2.2.2.1) h2lt]
    · rcases h_or with hR2 | hR1
      · linarith [hAch'.2.2.2.2.2.1, sicG1_strictMonoOn_Ici hh2 hP2 hN hNp
          (Set.mem_Ici.mpr (sub_nonneg.mpr hAch'.2.1))
          (Set.mem_Ici.mpr (sub_nonneg.mpr hAch.2.1)) (by linarith)]
      · linarith [hAch'.2.2.2.2.1, sicG2_strictMonoOn_Ici (h2 := h2) hh1 hP1 hP2.le hN hNp
          (Set.mem_Ici.mpr (sub_nonneg.mpr hAch'.2.1))
          (Set.mem_Ici.mpr (sub_nonneg.mpr hAch.2.1)) (by linarith)]
  · rcases sic_constraints_eq_of_not_strictly_dominated hh1 hh2 hP1 hP2 hN hNp hφ_cont hψ_cont
      hφ_mono hψ_mono hφ0 hψ0 hAch hDom with ⟨h18_eq, h_or⟩
    exact ⟨hAch, h18_eq, h_or.symm⟩
/-- Characterization of the SIC MDRB from the inverse threshold equations on $[0, \psi(a)]$. -/
theorem sic_mdrb_characterization_of_gamma_eq {ψInv φInv φ ψ : ℝ → ℝ}
    {h1 h2 P1 P2 N Np ρ1 ρ2 ρc ρ R1 R2 : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2) (hP1 : 0 < P1)
    (hP2 : 0 < P2) (hN : 0 ≤ N) (hNp : 0 < Np) (hρ1_mem : ρ1 ∈ Set.Ioo (0 : ℝ) 1)
    (hρ2_mem : ρ2 ∈ Set.Ioo (0 : ℝ) 1) (hρc_mem : ρc ∈ Set.Ioo (0 : ℝ) 1)
    (hφ_cont : ContinuousOn φ (Set.Ici 0)) (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hφ_mono : StrictMonoOn φ (Set.Ici 0)) (hψ_mono : StrictMonoOn ψ (Set.Ici 0))
    (hφ0 : φ 0 = 0) (hψ0 : ψ 0 = 0) (hφ_left : ∀ r ≥ 0, φInv (φ r) = r)
    (hφ_right : ∀ y ≥ 0, φ (φInv y) = y) (hφInv_nonneg : ∀ y ≥ 0, 0 ≤ φInv y)
    (hψ_right : ∀ v ∈ Set.Icc 0 (ψ (swiptTotalPower h1 h2 P1 P2 N)), ψ (ψInv v) = v)
    (hGc_dom : φ (sicG2 h1 h2 P1 P2 N Np (1 - ρc)) + φ (sicG1 h2 P2 N Np (1 - ρc)) ≤
      ψ (swiptTotalPower h1 h2 P1 P2 N))
    (hG1_dom : φ (sicG1 h2 P2 N Np (1 - ρ1)) ≤ ψ (swiptTotalPower h1 h2 P1 P2 N))
    (hG2_dom : φ (sicG2 h1 h2 P1 P2 N Np (1 - ρ2)) ≤ ψ (swiptTotalPower h1 h2 P1 P2 N))
    (hGc : sicGammaC ψInv φ h1 h2 P1 P2 N Np ρc = swiptTotalPower h1 h2 P1 P2 N)
    (hG1 : sicGamma1 ψInv φ h2 P2 N Np ρ1 = swiptTotalPower h1 h2 P1 P2 N)
    (hG2 : sicGamma2 ψInv φ h1 h2 P1 P2 N Np ρ2 = swiptTotalPower h1 h2 P1 P2 N) :
    (IsSicMDRB φInv φ ψ h1 h2 P1 P2 N Np ρ1 ρ2 ρc ρ R1 R2 ↔
      IsSicAchievableAt φ ψ h1 h2 P1 P2 N Np ρ R1 R2 ∧
        φ R1 + φ R2 = ψ (ρ * swiptTotalPower h1 h2 P1 P2 N) ∧
        (R2 = sicG1 h2 P2 N Np (1 - ρ) ∨ R1 = sicG2 h1 h2 P1 P2 N Np (1 - ρ))) ∧
    (IsSicMDRB φInv φ ψ h1 h2 P1 P2 N Np ρ1 ρ2 ρc ρ R1 R2 ↔
      (IsSicAchievableAt φ ψ h1 h2 P1 P2 N Np ρ R1 R2 ∧ ¬ ∃ ρ' R1' R2',
        IsSicAchievableAt φ ψ h1 h2 P1 P2 N Np ρ' R1' R2' ∧ R1 < R1' ∧ R2 < R2')) := by
  have hφ_nn (r : ℝ) (hr : 0 ≤ r) : 0 ≤ φ r := by
    simpa [hφ0] using hφ_mono.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr) hr
  exact sic_mdrb_characterization hh1 hh2 hP1 hP2 hN hNp (Set.Ioo_subset_Icc_self hρ1_mem)
    (Set.Ioo_subset_Icc_self hρ2_mem) (Set.Ioo_subset_Icc_self hρc_mem) hφ_cont hψ_cont hφ_mono
    hψ_mono hφ0 hψ0 hφ_left hφ_right hφInv_nonneg
    (sic_psi_eq_of_one_div_mul_psiInv_eq hρc_mem.1
      (add_nonneg (hφ_nn _ (sicG2_nonneg hP1.le hP2.le hN hNp (sub_nonneg.mpr hρc_mem.2.le)))
        (hφ_nn _ (sicG1_nonneg hP2.le hN hNp (sub_nonneg.mpr hρc_mem.2.le))))
      hGc_dom hψ_right (by rwa [sicGammaC_def] at hGc))
    (sic_psi_eq_of_one_div_mul_psiInv_eq hρ1_mem.1
      (hφ_nn _ (sicG1_nonneg hP2.le hN hNp (sub_nonneg.mpr hρ1_mem.2.le)))
      hG1_dom hψ_right (by rwa [sicGamma1_def] at hG1))
    (sic_psi_eq_of_one_div_mul_psiInv_eq hρ2_mem.1
      (hφ_nn _ (sicG2_nonneg hP1.le hP2.le hN hNp (sub_nonneg.mpr hρ2_mem.2.le)))
      hG2_dom hψ_right (by rwa [sicGamma2_def] at hG2))
/-- Swapped-order SIC MDRB predicate decoding User 2 first and User 1 second. -/
def IsSicSwappedMDRB (φInv φ ψ : ℝ → ℝ)
    (h1 h2 P1 P2 N Np ρ1Hat ρ2Hat ρcHat ρ R1 R2 : ℝ) : Prop :=
  IsSicMDRB φInv φ ψ h2 h1 P2 P1 N Np ρ1Hat ρ2Hat ρcHat ρ R2 R1
@[simp, grind =] theorem isSicSwappedMDRB_iff_isSicMDRB (φInv φ ψ : ℝ → ℝ)
    (h1 h2 P1 P2 N Np ρ1Hat ρ2Hat ρcHat ρ R1 R2 : ℝ) :
    IsSicSwappedMDRB φInv φ ψ h1 h2 P1 P2 N Np ρ1Hat ρ2Hat ρcHat ρ R1 R2 ↔
      IsSicMDRB φInv φ ψ h2 h1 P2 P1 N Np ρ1Hat ρ2Hat ρcHat ρ R2 R1 := by rfl
/-- Symmetry characterization of the swapped-order SIC MDRB from the direct-order result. -/
theorem sic_swapped_mdrb_characterization {φInv φ ψ : ℝ → ℝ}
    {h1 h2 P1 P2 N Np ρ1Hat ρ2Hat ρcHat ρ R1 R2 : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2)
    (hP1 : 0 < P1) (hP2 : 0 < P2) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hρ1_mem : ρ1Hat ∈ Set.Icc (0 : ℝ) 1) (hρ2_mem : ρ2Hat ∈ Set.Icc (0 : ℝ) 1)
    (hρc_mem : ρcHat ∈ Set.Icc (0 : ℝ) 1) (hφ_cont : ContinuousOn φ (Set.Ici 0))
    (hψ_cont : ContinuousOn ψ (Set.Ici 0)) (hφ_mono : StrictMonoOn φ (Set.Ici 0))
    (hψ_mono : StrictMonoOn ψ (Set.Ici 0)) (hφ0 : φ 0 = 0) (hψ0 : ψ 0 = 0)
    (hφ_left : ∀ r ≥ 0, φInv (φ r) = r) (hφ_right : ∀ y ≥ 0, φ (φInv y) = y)
    (hφInv_nonneg : ∀ y ≥ 0, 0 ≤ φInv y)
    (hρc_eq : ψ (ρcHat * swiptTotalPower h1 h2 P1 P2 N) =
      φ (sicG2 h2 h1 P2 P1 N Np (1 - ρcHat)) + φ (sicG1 h1 P1 N Np (1 - ρcHat)))
    (hρ1_eq : ψ (ρ1Hat * swiptTotalPower h1 h2 P1 P2 N) = φ (sicG1 h1 P1 N Np (1 - ρ1Hat)))
    (hρ2_eq : ψ (ρ2Hat * swiptTotalPower h1 h2 P1 P2 N) =
      φ (sicG2 h2 h1 P2 P1 N Np (1 - ρ2Hat))) :
    (IsSicSwappedMDRB φInv φ ψ h1 h2 P1 P2 N Np ρ1Hat ρ2Hat ρcHat ρ R1 R2 ↔
      IsSicSwappedAchievableAt φ ψ h1 h2 P1 P2 N Np ρ R1 R2 ∧
        φ R1 + φ R2 = ψ (ρ * swiptTotalPower h1 h2 P1 P2 N) ∧
        (R1 = sicG1 h1 P1 N Np (1 - ρ) ∨ R2 = sicG2 h2 h1 P2 P1 N Np (1 - ρ))) ∧
    (IsSicSwappedMDRB φInv φ ψ h1 h2 P1 P2 N Np ρ1Hat ρ2Hat ρcHat ρ R1 R2 ↔
      (IsSicSwappedAchievableAt φ ψ h1 h2 P1 P2 N Np ρ R1 R2 ∧ ¬ ∃ ρ' R1' R2',
        IsSicSwappedAchievableAt φ ψ h1 h2 P1 P2 N Np ρ' R1' R2' ∧ R1 < R1' ∧ R2 < R2')) := by
  have hswap := sic_mdrb_characterization (ρ := ρ) (R1 := R2) (R2 := R1) hh2 hh1 hP2 hP1 hN hNp
    hρ1_mem hρ2_mem hρc_mem hφ_cont hψ_cont hφ_mono hψ_mono hφ0 hψ0 hφ_left hφ_right hφInv_nonneg
    (by simpa [swiptTotalPower_comm h2 h1 P2 P1 N] using hρc_eq)
    (by simpa [swiptTotalPower_comm h2 h1 P2 P1 N] using hρ1_eq)
    (by simpa [swiptTotalPower_comm h2 h1 P2 P1 N] using hρ2_eq)
  refine ⟨by rw [isSicSwappedMDRB_iff_isSicMDRB, isSicSwappedAchievableAt_iff, hswap.1,
      swiptTotalPower_comm h2 h1 P2 P1 N, add_comm (φ R2) (φ R1)], ?_⟩
  rw [isSicSwappedMDRB_iff_isSicMDRB, hswap.2, isSicSwappedAchievableAt_iff]
  exact and_congr_right fun _ ↦ not_congr
    ⟨fun ⟨x, b, a, hA, h2, h1⟩ ↦ ⟨x, a, b, (isSicSwappedAchievableAt_iff ..).mpr hA, h1, h2⟩,
     fun ⟨x, a, b, hA, h1, h2⟩ ↦ ⟨x, b, a, (isSicSwappedAchievableAt_iff ..).mp hA, h2, h1⟩⟩
/-- Maximum departure region formed as the convex hull of the direct and swapped SIC MDRBs. -/
def sicMaxDepartureRegion (φInv φ ψ : ℝ → ℝ)
    (h1 h2 P1 P2 N Np ρ1 ρ2 ρc ρ1Hat ρ2Hat ρcHat : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ ({p : ℝ × ℝ | ∃ ρ, IsSicMDRB φInv φ ψ h1 h2 P1 P2 N Np ρ1 ρ2 ρc ρ p.1 p.2} ∪
    {p : ℝ × ℝ | ∃ ρ, IsSicSwappedMDRB φInv φ ψ h1 h2 P1 P2 N Np ρ1Hat ρ2Hat ρcHat ρ p.1 p.2})
/-- Definitional expansion of `sicMaxDepartureRegion`. -/
theorem sicMaxDepartureRegion_def (φInv φ ψ : ℝ → ℝ)
    (h1 h2 P1 P2 N Np ρ1 ρ2 ρc ρ1Hat ρ2Hat ρcHat : ℝ) :
    sicMaxDepartureRegion φInv φ ψ h1 h2 P1 P2 N Np ρ1 ρ2 ρc ρ1Hat ρ2Hat ρcHat =
      convexHull ℝ ({p : ℝ × ℝ | ∃ ρ, IsSicMDRB φInv φ ψ h1 h2 P1 P2 N Np ρ1 ρ2 ρc ρ p.1 p.2} ∪
        {p : ℝ × ℝ |
          ∃ ρ, IsSicSwappedMDRB φInv φ ψ h1 h2 P1 P2 N Np ρ1Hat ρ2Hat ρcHat ρ p.1 p.2}) := by rfl
/-- Convexity of the SIC maximum departure region. -/
theorem convex_sicMaxDepartureRegion (φInv φ ψ : ℝ → ℝ)
    (h1 h2 P1 P2 N Np ρ1 ρ2 ρc ρ1Hat ρ2Hat ρcHat : ℝ) :
    Convex ℝ (sicMaxDepartureRegion φInv φ ψ h1 h2 P1 P2 N Np ρ1 ρ2 ρc ρ1Hat ρ2Hat ρcHat) := by
  rw [sicMaxDepartureRegion_def]; exact convex_convexHull ℝ _
/-- Every direct-order SIC MDRB rate pair belongs to the maximum departure region. -/
theorem mem_sicMaxDepartureRegion_of_isSicMDRB {φInv φ ψ : ℝ → ℝ}
    {h1 h2 P1 P2 N Np ρ1 ρ2 ρc ρ1Hat ρ2Hat ρcHat ρ R1 R2 : ℝ}
    (h : IsSicMDRB φInv φ ψ h1 h2 P1 P2 N Np ρ1 ρ2 ρc ρ R1 R2) :
    (R1, R2) ∈ sicMaxDepartureRegion φInv φ ψ h1 h2 P1 P2 N Np ρ1 ρ2 ρc ρ1Hat ρ2Hat ρcHat := by
  rw [sicMaxDepartureRegion_def]; exact subset_convexHull ℝ _ (Or.inl ⟨ρ, h⟩)
/-- Every swapped-order SIC MDRB rate pair belongs to the maximum departure region. -/
theorem mem_sicMaxDepartureRegion_of_isSicSwappedMDRB {φInv φ ψ : ℝ → ℝ}
    {h1 h2 P1 P2 N Np ρ1 ρ2 ρc ρ1Hat ρ2Hat ρcHat ρ R1 R2 : ℝ}
    (h : IsSicSwappedMDRB φInv φ ψ h1 h2 P1 P2 N Np ρ1Hat ρ2Hat ρcHat ρ R1 R2) :
    (R1, R2) ∈ sicMaxDepartureRegion φInv φ ψ h1 h2 P1 P2 N Np ρ1 ρ2 ρc ρ1Hat ρ2Hat ρcHat := by
  rw [sicMaxDepartureRegion_def]; exact subset_convexHull ℝ _ (Or.inr ⟨ρ, h⟩)
end Papers.arxiv_2111_06444
