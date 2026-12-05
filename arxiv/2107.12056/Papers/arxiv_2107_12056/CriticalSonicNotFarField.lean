module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Guo, Mahir Hadžić, Juhi Jang, Matthew
   Schrecker, "Gravitational Collapse for Polytropic Gaseous Stars: Self-Similar Solutions",
   arXiv:2107.12056v1, https://arxiv.org/abs/2107.12056v1, DOI:
   https://doi.org/10.1007/s00205-022-01827-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12056.LeftShooting
public import Papers.arxiv_2107_12056.SupersonicAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Non-Coincidence of the Critical Sonic Point and the Far-Field Sonic Point

Formalizes the remainder of Section 4.4 (`Asymptotics at the scaling origin, y = 0`)
of `arXiv:2107.12056v1` under standard Lean axioms:
- `hasDerivAt_farFieldCompF_lphLeft`, `farFieldCompF_lphLeft_farField_eq_zero`,
  `farFieldCompF_lphLeft_self_pos`: ODE (`\label{eq:f'2}`) and boundary signs of the far-field
  comparison function `farFieldCompF`.
- `mul_div_epG_eq_farFieldCompF_add`, `hasDerivAt_two_sub_gamma_sub_omega_farFieldCompF`,
  `hasDerivAt_linearComb_farFieldCompF`: algebraic and derivative identities (`\label{eq:2-g-om}`,
  `\label{E:HILFE}`, `\label{eq:gA'}`) for `2 - γ - ω` and `A * f + (2 - γ - ω)`.
- `critSonicPoint_ne_farFieldSonicPoint`, `farFieldSonicPoint_lt_critSonicPoint`,
  `sonicOmega0_critSonicPoint_lt_two_sub_gamma`, `lphLeft_critSonicPoint_ne_farField`:
  proof that $\bar y_* \ne y_f(\gamma)$ (`\label{lemma:y*notyf}`), so the global left solution
  at $\bar y_*$ is distinct from the explicit far-field solution.
- `witness_criticalSonicNotFarField`: concrete non-vacuity witness at $\gamma = 7 / 6$.
-/

public section
noncomputable section
open Real Set Filter Topology
namespace Papers.arxiv_2107_12056

/-! ### 1. Far-Field Comparison Function ODE and Boundary Signs (`\label{eq:f'2}`) -/

section FarFieldCompIdentities

/-- Evolution identity (`\label{eq:f'2}`) for `farFieldCompF` along `(lphLeftRho, lphLeftOmega)`
at any $y \in (s(y_*), y_*)$ for $y_* \in [y_f(\gamma), y_F(\gamma)]$. -/
theorem hasDerivAt_farFieldCompF_lphLeft {γ y_star y : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hy : y ∈ Set.Ioo (sonicTime γ y_star) y_star) :
    HasDerivAt
      (fun z ↦ farFieldCompF γ z (lphLeftRho γ y_star z) (lphLeftOmega γ y_star z))
      (4 * π / (γ * (4 - 3 * γ)) * y * lphLeftRho γ y_star y ^ (2 - γ) *
        (farFieldCompF γ y (lphLeftRho γ y_star y) (lphLeftOmega γ y_star y) * (γ - 1) *
          (2 - γ + y ^ 2 * lphLeftOmega γ y_star y ^ 3 /
            epG γ y (lphLeftRho γ y_star y) (lphLeftOmega γ y_star y)) +
        (2 - γ - lphLeftOmega γ y_star y) * (1 -
          (γ - 1) * (4 * π / (γ * (4 - 3 * γ)) * y ^ 2 * lphLeftOmega γ y_star y *
            lphLeftRho γ y_star y ^ (2 - γ)) -
          (γ - 1) * (y ^ 2 * lphLeftOmega γ y_star y * (γ - 1) *
            (2 * lphLeftOmega γ y_star y / (2 - γ) + 1) /
            epG γ y (lphLeftRho γ y_star y) (lphLeftOmega γ y_star y))))) y :=
  hasDerivAt_farFieldCompF hγ1 hγ2 (isEulerPoissonSolOn_lphLeft hγ1 hγ2 hy_star)
    (Ioo_mem_nhds hy.1 hy.2)

/-- Along the far-field branch $y_* = y_f(\gamma)$, `farFieldCompF` vanishes identically on
$(0, y_f(\gamma)]$. -/
@[simp, grind =]
theorem farFieldCompF_lphLeft_farField_eq_zero {γ y : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y ∈ Set.Ioc 0 (farFieldSonicPoint γ)) :
    farFieldCompF γ y (lphLeftRho γ (farFieldSonicPoint γ) y)
      (lphLeftOmega γ (farFieldSonicPoint γ) y) = 0 := by
  obtain ⟨_, hρ_eq, hω_eq⟩ := sonicTime_and_eqOn_farField hγ1 hγ2
  rw [hρ_eq hy, hω_eq hy]
  exact farFieldCompF_farField hγ1 hγ2 hy.1

/-- For $y_* \in (y_f(\gamma), y_F(\gamma)]$, the far-field comparison function is strictly
positive at $y = y_*$. -/
theorem farFieldCompF_lphLeft_self_pos {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Ioc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    0 < farFieldCompF γ y_star (lphLeftRho γ y_star y_star) (lphLeftOmega γ y_star y_star) := by
  rw [lphLeftRho_self hγ1 hγ2, lphLeftOmega_self hγ1 hγ2]
  exact (sonic_farFieldComp_pos hγ1 hγ2 hy).2

/-! ### 2. Helper Identities (`\label{eq:2-g-om}`, `\label{E:HILFE}`, `\label{eq:gA'}`) -/

/-- Algebraic splitting (`\label{E:HILFE}`) relating the far-field comparison numerator over $G$
to `farFieldCompF`. -/
theorem mul_div_epG_eq_farFieldCompF_add {γ y ρ ω : ℝ}
    (hγ : 0 < γ) (hρ : 0 < ρ) (hG : epG γ y ρ ω ≠ 0) :
    (ω / y) * ((4 * π * y ^ 2 * ρ * ω / (4 - 3 * γ) -
        2 / (2 - γ) * γ * ρ ^ (γ - 1)) / epG γ y ρ ω) =
      (ω / y) * farFieldCompF γ y ρ ω +
        (ω / y) * farFieldCompF γ y ρ ω * (y ^ 2 * ω ^ 2 / epG γ y ρ ω) := by
  rw [← mul_farFieldCompF_eq hγ hρ]
  have hR : γ * ρ ^ (γ - 1) = epG γ y ρ ω + y ^ 2 * ω ^ 2 := by rw [epG_def]; ring
  rw [hR]
  field_simp [hG]

/-- Derivative of $2 - \gamma - \omega$ expressed via `farFieldCompF` along any non-sonic
Euler-Poisson trajectory (`\label{eq:2-g-om}` + `\label{E:HILFE}`). -/
theorem hasDerivAt_two_sub_gamma_sub_omega_farFieldCompF {γ y : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hγ0 : 0 < γ) (hγ2 : γ ≠ 2) (hsol : IsEulerPoissonSolOn γ S ρ ω) (hS : S ∈ 𝓝 y) :
    HasDerivAt (fun z ↦ 2 - γ - ω z)
      (-((4 - 3 * γ) / (2 - γ) * (2 - γ - ω y)) / y +
        (ω y / y) * ((γ - 1) * y ^ 2 * (2 * ω y / (2 - γ) + 1) / epG γ y (ρ y) (ω y)) *
          (2 - γ - ω y) -
        (ω y / y) * farFieldCompF γ y (ρ y) (ω y) *
          (1 + y ^ 2 * ω y ^ 2 / epG γ y (ρ y) (ω y))) y := by
  have hy : y ∈ S := mem_of_mem_nhds hS
  rcases (isEulerPoissonSolOn_def.mp hsol).2.2 y hy with ⟨_, hρpos, hG_ne, _, _⟩
  refine (hasDerivAt_two_sub_gamma_sub_omega hγ2 hsol hS).congr_deriv ?_
  rw [mul_div_epG_eq_farFieldCompF_add hγ0 hρpos hG_ne]
  ring

/-- Exact derivative formula (`\label{eq:gA'}`) for the linear combination
$z \mapsto A f(z) + (2 - \gamma - \omega(z))$ along any non-sonic Euler-Poisson trajectory. -/
theorem hasDerivAt_linearComb_farFieldCompF {γ y A : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hsol : IsEulerPoissonSolOn γ S ρ ω) (hS : S ∈ 𝓝 y)
    (hω_ne : ω y ≠ 0) :
    HasDerivAt (fun z ↦ A * farFieldCompF γ z (ρ z) (ω z) + (2 - γ - ω z))
      ((farFieldCompF γ y (ρ y) (ω y) / y) *
        (A * (farFieldCompF γ y (ρ y) (ω y) + 2 / (2 - γ)) / ω y * (γ - 1) *
            (2 - γ + y ^ 2 * ω y ^ 3 / epG γ y (ρ y) (ω y)) -
          ω y * (1 + y ^ 2 * ω y ^ 2 / epG γ y (ρ y) (ω y))) +
        ((2 - γ - ω y) / y) *
          (A * (farFieldCompF γ y (ρ y) (ω y) + 2 / (2 - γ)) / ω y *
              (1 - (γ - 1) * (farFieldCompF γ y (ρ y) (ω y) + 2 / (2 - γ)) -
                (γ - 1) * (y ^ 2 * ω y * (γ - 1) * (2 * ω y / (2 - γ) + 1) /
                  epG γ y (ρ y) (ω y))) -
            (4 - 3 * γ) / (2 - γ) +
            ω y * ((γ - 1) * y ^ 2 * (2 * ω y / (2 - γ) + 1) / epG γ y (ρ y) (ω y)))) y := by
  rcases (isEulerPoissonSolOn_def.mp hsol).2.2 y (mem_of_mem_nhds hS) with
    ⟨hy_ne, _, hG_ne, _, _⟩
  refine (((hasDerivAt_farFieldCompF hγ1 hγ2 hsol hS).const_mul A).add
    (hasDerivAt_two_sub_gamma_sub_omega_farFieldCompF (by linarith) (by linarith) hsol
      hS)).congr_deriv ?_
  set f := farFieldCompF γ y (ρ y) (ω y)
  have hf_eq : 4 * π / (γ * (4 - 3 * γ)) * y ^ 2 * ω y * ρ y ^ (2 - γ) =
      f + 2 / (2 - γ) := by
    dsimp [f]; rw [farFieldCompF_def]; ring
  have hP : 4 * π / (γ * (4 - 3 * γ)) * y * ρ y ^ (2 - γ) =
      (f + 2 / (2 - γ)) / (y * ω y) := by
    rw [← hf_eq]; field_simp [hy_ne, hω_ne]
  rw [hf_eq, hP]
  field_simp [hy_ne, hω_ne, hG_ne, (by linarith : 2 - γ ≠ 0), (by linarith : γ ≠ 0),
    (by linarith : 4 - 3 * γ ≠ 0)]
  ring

end FarFieldCompIdentities

/-! ### 3. Non-Coincidence of the Critical Sonic Point and Far-Field Sonic Point
(`\label{lemma:y*notyf}`) -/

section CriticalSonicNotFarField

private lemma epG_ge_one_of_rpow_ge {γ y ρ ω M : ℝ} (hγ1 : 1 < γ)
    (hy : y ∈ Set.Ioc 0 1) (hω : ω ∈ Set.Ioo 0 (2 - γ))
    (hM_pos : 0 < M) (hM : 1 + (2 - γ) ^ 2 ≤ γ * M ^ (γ - 1)) (hρ : M ≤ ρ) :
    1 ≤ epG γ y ρ ω := by
  rw [epG_def]
  nlinarith only [hM.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM_pos.le hρ
    (by linarith)) (by linarith)), (by nlinarith only [hy.1, hy.2] : y ^ 2 ≤ 1),
    (by nlinarith only [hω.1, hω.2] : ω ^ 2 ≤ (2 - γ) ^ 2), sq_nonneg y, sq_nonneg ω]

private lemma omega_tail_fac_le_one {γ ω₀ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hω0 : 0 < ω₀) (hω1 : ω₀ < 2 - γ) :
    (γ - 1) ^ 2 * ω₀ * (2 * ω₀ / (2 - γ) + 1) ≤ 1 := by
  have hω_sub : 2 * ω₀ / (2 - γ) + 1 ≤ 3 := by
    linarith only [(div_le_iff₀ (by linarith only [hγ2] : 0 < 2 - γ)).mpr
      (by linarith only [hω1] : 2 * ω₀ ≤ 2 * (2 - γ))]
  nlinarith only [(by nlinarith only [hγ1, hγ2] : (γ - 1) ^ 2 ≤ 1 / 9),
    (by linarith only [hω1, hγ1] : ω₀ ≤ 1), mul_nonneg (sq_nonneg (γ - 1)) hω0.le, hω_sub]

private lemma one_sub_tail_ge_half {γ ω₀ f r : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hω0 : 0 < ω₀) (hω1 : ω₀ < 2 - γ) (hf0 : 0 ≤ f)
    (hf_hi : f ≤ (4 - 3 * γ) / (4 * (2 - γ))) (hr_nn : 0 ≤ r)
    (hr_hi : r ≤ (4 - 3 * γ) / (12 * (2 - γ))) :
    1 / 2 * ((4 - 3 * γ) / (2 - γ)) ≤ 1 - (γ - 1) * (f + 2 / (2 - γ)) -
      r * ((γ - 1) ^ 2 * ω₀ * (2 * ω₀ / (2 - γ) + 1)) := by
  have h2g : 0 < 2 - γ := by linarith only [hγ2]
  have hsub_r : r * ((γ - 1) ^ 2 * ω₀ * (2 * ω₀ / (2 - γ) + 1)) ≤ 3 * r :=
    (mul_le_mul_of_nonneg_left ((omega_tail_fac_le_one hγ1 hγ2 hω0 hω1).trans (by norm_num))
      hr_nn).trans_eq (mul_comm _ _)
  linarith only [(by field_simp [h2g.ne']; ring :
      1 - (γ - 1) * (2 / (2 - γ)) = (4 - 3 * γ) / (2 - γ)),
    ((mul_le_mul (by linarith only [hγ2]) hf_hi hf0 zero_le_one).trans_eq
      (by field_simp [h2g.ne']) : (γ - 1) * f ≤ 1 / 4 * ((4 - 3 * γ) / (2 - γ))),
    ((mul_le_mul_of_nonneg_left hr_hi (by norm_num)).trans_eq
      (by field_simp [h2g.ne']; ring) : 3 * r ≤ 1 / 4 * ((4 - 3 * γ) / (2 - γ))), hsub_r]

private lemma deriv_farFieldCompF_pos_of_bounds {γ y : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hsol : IsEulerPoissonSolOn γ S ρ ω) (hS : S ∈ 𝓝 y)
    (hy_pos : 0 < y) (hω : ω y ∈ Set.Ioo 0 (2 - γ))
    (hf0 : 0 ≤ farFieldCompF γ y (ρ y) (ω y))
    (hf_hi : farFieldCompF γ y (ρ y) (ω y) ≤ (4 - 3 * γ) / (4 * (2 - γ)))
    (hG_pos : 0 < epG γ y (ρ y) (ω y))
    (hr_hi : y ^ 2 / epG γ y (ρ y) (ω y) ≤ (4 - 3 * γ) / (12 * (2 - γ))) :
    0 < deriv (fun z ↦ farFieldCompF γ z (ρ z) (ω z)) y := by
  rw [(hasDerivAt_farFieldCompF hγ1 hγ2 hsol hS).deriv]
  rcases (isEulerPoissonSolOn_def.mp hsol).2.2 y (mem_of_mem_nhds hS) with ⟨_, hρ_pos, _, _, _⟩
  set f := farFieldCompF γ y (ρ y) (ω y); set r := y ^ 2 / epG γ y (ρ y) (ω y)
  have h2g : 0 < 2 - γ := (by linarith); have h43 : 0 < 4 - 3 * γ := (by linarith)
  have hpre : 0 < 4 * π / (γ * (4 - 3 * γ)) * y * ρ y ^ (2 - γ) := by
    have := Real.pi_pos; have := Real.rpow_pos_of_pos hρ_pos (2 - γ); positivity
  have hterm1 : 0 ≤ f * (γ - 1) * (2 - γ + y ^ 2 * ω y ^ 3 / epG γ y (ρ y) (ω y)) := by
    have : 0 ≤ γ - 1 := (by linarith only [hγ1]); have := hω.1; positivity
  have h1_rem : 0 < 1 - (γ - 1) * (f + 2 / (2 - γ)) -
      (γ - 1) * (y ^ 2 * ω y * (γ - 1) * (2 * ω y / (2 - γ) + 1) / epG γ y (ρ y) (ω y)) := by
    rw [show (γ - 1) * (y ^ 2 * ω y * (γ - 1) * (2 * ω y / (2 - γ) + 1) / epG γ y (ρ y) (ω y)) =
      r * ((γ - 1) ^ 2 * ω y * (2 * ω y / (2 - γ) + 1)) by dsimp [r]; ring]
    exact (by positivity : 0 < 1 / 2 * ((4 - 3 * γ) / (2 - γ))).trans_le
      (one_sub_tail_ge_half hγ1 hγ2 hω.1 hω.2 hf0 hf_hi
        (div_nonneg (sq_nonneg y) hG_pos.le) hr_hi)
  refine mul_pos hpre ?_
  rw [show 4 * π / (γ * (4 - 3 * γ)) * y ^ 2 * ω y * ρ y ^ (2 - γ) = f + 2 / (2 - γ) by
    dsimp [f]; rw [farFieldCompF_def]; ring]
  exact add_pos_of_nonneg_of_pos hterm1 (mul_pos (sub_pos.mpr hω.2) h1_rem)

private lemma deriv_linearComb_A_nonneg_of_bounds {γ y : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hsol : IsEulerPoissonSolOn γ S ρ ω) (hS : S ∈ 𝓝 y)
    (hy_pos : 0 < y) (hω : ω y ∈ Set.Ioo 0 (2 - γ))
    (hf0 : 0 ≤ farFieldCompF γ y (ρ y) (ω y))
    (hf_hi : farFieldCompF γ y (ρ y) (ω y) ≤ (4 - 3 * γ) / (4 * (2 - γ)))
    (hG_pos : 0 < epG γ y (ρ y) (ω y))
    (hr_hi : y ^ 2 / epG γ y (ρ y) (ω y) ≤ (4 - 3 * γ) / (12 * (2 - γ))) :
    let A := (2 - γ) ^ 2 / (γ - 1) + 1
    0 ≤ deriv (fun z ↦ A * farFieldCompF γ z (ρ z) (ω z) + (2 - γ - ω z)) y := by
  intro A
  rw [(hasDerivAt_linearComb_farFieldCompF hγ1 hγ2 hsol hS (A := A) hω.1.ne').deriv]
  set f := farFieldCompF γ y (ρ y) (ω y); set ω₀ := ω y; set r := y ^ 2 / epG γ y (ρ y) (ω y)
  have h2g : 0 < 2 - γ := (by linarith); have h43 : 0 < 4 - 3 * γ := (by linarith)
  have hγ1' : 0 < γ - 1 := (by linarith); have hA_pos : 0 < A := (by dsimp [A]; positivity)
  have hr_nn : 0 ≤ r := div_nonneg (sq_nonneg y) hG_pos.le
  have hf2_nn : 0 ≤ f + 2 / (2 - γ) := add_nonneg hf0 (div_nonneg zero_le_two h2g.le)
  have hfront : A * (2 / (2 - γ)) / (2 - γ) ≤ A * (f + 2 / (2 - γ)) / ω₀ :=
    div_le_div₀ (mul_nonneg hA_pos.le (by positivity))
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hf0) hA_pos.le) hω.1 hω.2.le
  have hcoeff_f : 0 ≤ A * (f + 2 / (2 - γ)) / ω₀ * (γ - 1) * (2 - γ + r * ω₀ ^ 3) -
      ω₀ * (1 + r * ω₀ ^ 2) := by
    have h1_ge : A * (2 / (2 - γ)) / (2 - γ) * (γ - 1) * (2 - γ) ≤
        A * (f + 2 / (2 - γ)) / ω₀ * (γ - 1) * (2 - γ + r * ω₀ ^ 3) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hfront hγ1'.le)
        (le_add_of_nonneg_right (mul_nonneg hr_nn (pow_nonneg hω.1.le 3))) h2g.le
        (mul_nonneg (div_nonneg (mul_nonneg hA_pos.le hf2_nn) hω.1.le) hγ1'.le)
    have h2_le : ω₀ * (1 + r * ω₀ ^ 2) ≤ (2 - γ) * (1 + r) := mul_le_mul hω.2.le
      (by nlinarith only [hr_nn, (by nlinarith only [hω.1, hω.2, hγ1] : ω₀ ^ 2 ≤ 1)])
      (by positivity) h2g.le
    nlinarith only [h1_ge, h2_le, (by dsimp [A]; field_simp [h2g.ne', hγ1'.ne'] :
        A * (2 / (2 - γ)) / (2 - γ) * (γ - 1) * (2 - γ) = 2 * (2 - γ) + 2 * (γ - 1) / (2 - γ)),
      hr_hi.trans ((div_le_one (by positivity)).mpr (by linarith only [hγ1, hγ2])), h2g,
      (div_nonneg (by linarith only [hγ1]) h2g.le : 0 ≤ 2 * (γ - 1) / (2 - γ))]
  have hcoeff_d : 0 ≤ A * (f + 2 / (2 - γ)) / ω₀ *
      (1 - (γ - 1) * (f + 2 / (2 - γ)) - r * ((γ - 1) ^ 2 * ω₀ * (2 * ω₀ / (2 - γ) + 1))) -
      (4 - 3 * γ) / (2 - γ) + ω₀ * (r * (γ - 1) * (2 * ω₀ / (2 - γ) + 1)) := by
    have hprod_ge := mul_le_mul hfront (one_sub_tail_ge_half hγ1 hγ2 hω.1 hω.2 hf0 hf_hi hr_nn
      hr_hi) (mul_nonneg (by norm_num) (div_nonneg h43.le h2g.le))
      (div_nonneg (mul_nonneg hA_pos.le hf2_nn) hω.1.le)
    have hA_ge : 1 ≤ A / (2 - γ) ^ 2 := (one_le_div (sq_pos_of_pos h2g)).mpr (by
      have := (le_div_iff₀ hγ1').mpr (by nlinarith only [sq_nonneg (2 - γ), hγ2] :
        (2 - γ) ^ 2 * (γ - 1) ≤ (2 - γ) ^ 2); dsimp [A]; linarith only [this])
    have hA_big := (le_mul_of_one_le_left (div_nonneg h43.le h2g.le) hA_ge).trans_eq
      (by field_simp [h2g.ne'] : A / (2 - γ) ^ 2 * ((4 - 3 * γ) / (2 - γ)) =
        A * (2 / (2 - γ)) / (2 - γ) * (1 / 2 * ((4 - 3 * γ) / (2 - γ))))
    linarith only [hprod_ge, hA_big,
      (by have := hω.1; positivity : 0 ≤ ω₀ * (r * (γ - 1) * (2 * ω₀ / (2 - γ) + 1)))]
  refine (add_nonneg (mul_nonneg (div_nonneg hf0 hy_pos.le) hcoeff_f)
    (mul_nonneg (div_nonneg (sub_nonneg.mpr hω.2.le) hy_pos.le) hcoeff_d)).trans_eq ?_
  dsimp [r]; ring

private lemma deriv_linearComb_Atilde_nonneg_of_bounds {γ y : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hsol : IsEulerPoissonSolOn γ S ρ ω) (hS : S ∈ 𝓝 y)
    (hy_pos : 0 < y) (hω_hi : ω y < 2 - γ) (hd_hi : 2 - γ - ω y ≤ 1 / 24)
    (hf_lo : -(4 - 3 * γ) / 120 ≤ farFieldCompF γ y (ρ y) (ω y))
    (hf_hi : farFieldCompF γ y (ρ y) (ω y) ≤ 0) (hG_pos : 0 < epG γ y (ρ y) (ω y))
    (hr_hi : y ^ 2 / epG γ y (ρ y) (ω y) ≤ (4 - 3 * γ) / 108) :
    let At := (2 - γ) ^ 2 / 2 + 1 / 36
    0 ≤ deriv (fun z ↦ At * farFieldCompF γ z (ρ z) (ω z) + (2 - γ - ω z)) y := by
  intro At
  have hω_pos : 0 < ω y := (by linarith only [hd_hi, hγ2])
  rw [(hasDerivAt_linearComb_farFieldCompF hγ1 hγ2 hsol hS (A := At) hω_pos.ne').deriv]
  set f := farFieldCompF γ y (ρ y) (ω y); set ω₀ := ω y; set r := y ^ 2 / epG γ y (ρ y) (ω y)
  have h2g : 0 < 2 - γ := (by linarith); have h43 : 0 < 4 - 3 * γ := (by linarith)
  have hγ1' : 0 < γ - 1 := (by linarith)
  have hr_nn : 0 ≤ r := div_nonneg (sq_nonneg y) hG_pos.le
  have hAt_pos : 0 < At := (by dsimp [At]; positivity)
  have hAt_lt : At < 1 := (by dsimp [At]; nlinarith only [hγ1, hγ2])
  have hf2_pos : 0 < f + 2 / (2 - γ) := by
    have : (2 : ℝ) ≤ 2 / (2 - γ) := (le_div_iff₀ h2g).mpr (by nlinarith only [hγ1, hγ2])
    linarith only [this, hf_lo, hγ1]
  set T1 := At * (f + 2 / (2 - γ)) / ω₀ * (γ - 1) * (2 - γ + r * ω₀ ^ 3) - ω₀ * (1 + r * ω₀ ^ 2)
  have hcoeff_f_le : T1 ≤ 0 := by
    rw [show T1 = (At * (f + 2 / (2 - γ)) * (γ - 1) * (2 - γ + r * ω₀ ^ 3) -
      ω₀ ^ 2 * (1 + r * ω₀ ^ 2)) / ω₀ by dsimp [T1]; field_simp [hω_pos.ne']]
    refine div_nonpos_of_nonpos_of_nonneg ?_ hω_pos.le
    have h1_le : At * (f + 2 / (2 - γ)) * (γ - 1) * (2 - γ + r * ω₀ ^ 3) ≤
        At * (2 / (2 - γ)) * (γ - 1) * (2 - γ + r) := mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith only [hf_hi] : f + 2 / (2 - γ) ≤ 2 / (2 - γ)) hAt_pos.le) hγ1'.le)
      (add_le_add (le_refl (2 - γ)) (mul_le_of_le_one_right hr_nn
        (pow_le_one₀ hω_pos.le (by linarith only [hω_hi, hγ1]))))
      (by positivity) (by positivity)
    have hr_bound : (2 * At * (γ - 1) / (2 - γ)) * r ≤ r := mul_le_of_le_one_left hr_nn
      ((div_le_one h2g).mpr (by nlinarith only [hAt_pos, hAt_lt, hγ1, hγ2]))
    have h2_ge : (2 - γ) ^ 2 - 2 * (2 - γ - ω₀) ≤ ω₀ ^ 2 * (1 + r * ω₀ ^ 2) :=
      (by nlinarith only [hγ1, hω_hi] : (2 - γ) ^ 2 - 2 * (2 - γ - ω₀) ≤ ω₀ ^ 2).trans
        (le_mul_of_one_le_right (sq_nonneg _) (by nlinarith only [hr_nn, sq_nonneg ω₀]))
    have h2g_cub : (8 / 27 : ℝ) ≤ (2 - γ) ^ 3 := (by norm_num : (8 / 27 : ℝ) = (2 / 3) ^ 3) ▸
      pow_le_pow_left₀ (by norm_num) (by linarith only [hγ2]) 3
    linarith only [h1_le, hr_bound, h2_ge, h2g_cub,
      (by field_simp [h2g.ne'] : At * (2 / (2 - γ)) * (γ - 1) * (2 - γ + r) =
        2 * At * (γ - 1) + (2 * At * (γ - 1) / (2 - γ)) * r),
      (by dsimp [At]; ring : 2 * At * (γ - 1) = (2 - γ) ^ 2 * (γ - 1) + (γ - 1) / 18),
      (by ring : (2 - γ) ^ 2 * (γ - 1) - (2 - γ) ^ 2 = -(2 - γ) ^ 3),
      (hr_hi.trans (by linarith only [hγ1]) : r ≤ 1 / 108), hd_hi, hγ2]
  set T2 := At * (f + 2 / (2 - γ)) / ω₀ *
      (1 - (γ - 1) * (f + 2 / (2 - γ)) - r * ((γ - 1) ^ 2 * ω₀ * (2 * ω₀ / (2 - γ) + 1))) -
      (4 - 3 * γ) / (2 - γ) + ω₀ * (r * (γ - 1) * (2 * ω₀ / (2 - γ) + 1))
  have hcoeff_d_ge : 0 ≤ T2 := by
    rw [show T2 = (At * (f + 2 / (2 - γ)) * (1 - (γ - 1) * (f + 2 / (2 - γ)) -
      r * ((γ - 1) ^ 2 * ω₀ * (2 * ω₀ / (2 - γ) + 1))) - ω₀ * ((4 - 3 * γ) / (2 - γ)) +
      ω₀ ^ 2 * (r * (γ - 1) * (2 * ω₀ / (2 - γ) + 1))) / ω₀ by
      dsimp [T2]; field_simp [hω_pos.ne']]
    refine div_nonneg ?_ hω_pos.le
    have hbr_ge : (4 - 3 * γ) / (2 - γ) - r ≤ 1 - (γ - 1) * (f + 2 / (2 - γ)) -
        r * ((γ - 1) ^ 2 * ω₀ * (2 * ω₀ / (2 - γ) + 1)) := by
      linarith only [(by field_simp [h2g.ne']; ring :
          1 - (γ - 1) * (2 / (2 - γ)) = (4 - 3 * γ) / (2 - γ)),
        (mul_nonpos_of_nonneg_of_nonpos hγ1'.le hf_hi : (γ - 1) * f ≤ 0),
        (mul_le_of_le_one_right hr_nn (omega_tail_fac_le_one hγ1 hγ2 hω_pos hω_hi) :
          r * ((γ - 1) ^ 2 * ω₀ * (2 * ω₀ / (2 - γ) + 1)) ≤ r)]
    have hbr_nn : 0 ≤ (4 - 3 * γ) / (2 - γ) - r := by
      linarith only [hr_hi, h43, (le_div_iff₀ h2g).mpr (by nlinarith only [h43, hγ1, h2g] :
        (4 - 3 * γ) * (2 - γ) ≤ 4 - 3 * γ)]
    have hf_At : 2 * At / (2 - γ) - (4 - 3 * γ) / 120 ≤ At * (f + 2 / (2 - γ)) := by
      linarith only [(by nlinarith only [hf_lo, hAt_pos, hAt_lt, h43] :
        -(4 - 3 * γ) / 120 ≤ At * f),
        show At * (f + 2 / (2 - γ)) = At * f + 2 * At / (2 - γ) by ring]
    have hprod_ge := mul_le_mul hf_At hbr_ge hbr_nn (mul_nonneg hAt_pos.le hf2_pos.le)
    have h_exp : (2 * At / (2 - γ) - (4 - 3 * γ) / 120) * ((4 - 3 * γ) / (2 - γ) - r) =
        (2 * At / (2 - γ) ^ 2) * (4 - 3 * γ) - (4 - 3 * γ) / 120 * ((4 - 3 * γ) / (2 - γ)) -
          2 * At / (2 - γ) * r + (4 - 3 * γ) / 120 * r := by field_simp [h2g.ne']; ring
    have hAt_main : (4 - 3 * γ) + (4 - 3 * γ) / 18 ≤ (2 * At / (2 - γ) ^ 2) * (4 - 3 * γ) := by
      rw [show 2 * At / (2 - γ) ^ 2 = 1 + 1 / (18 * (2 - γ) ^ 2) by
        dsimp [At]; field_simp [h2g.ne']; ring]
      nlinarith only [(one_div_le_one_div (by positivity) (by positivity)).mpr
        (by nlinarith only [hγ1, h2g] : 18 * (2 - γ) ^ 2 ≤ 18), h43]
    have h_e1 : (4 - 3 * γ) / 120 * ((4 - 3 * γ) / (2 - γ)) ≤ (4 - 3 * γ) / 80 := by
      nlinarith only [(div_le_iff₀ h2g).mpr (by linarith only [hγ1, hγ2] :
        4 - 3 * γ ≤ 3 / 2 * (2 - γ)), h43]
    have h_e2 : 2 * At / (2 - γ) * r ≤ (4 - 3 * γ) / 36 :=
      (mul_le_mul ((div_le_iff₀ h2g).mpr (by nlinarith only [hAt_pos, hAt_lt, hγ2]))
        hr_hi hr_nn (by norm_num)).trans_eq (by ring)
    have h_om : ω₀ * ((4 - 3 * γ) / (2 - γ)) ≤ 4 - 3 * γ := (mul_le_mul_of_nonneg_right
      hω_hi.le (div_nonneg h43.le h2g.le)).trans_eq (mul_div_cancel₀ _ h2g.ne')
    linarith only [hprod_ge, h_exp, hAt_main, h_e1, h_e2, h_om,
      (by positivity : 0 ≤ (4 - 3 * γ) / 120 * r),
      (by positivity : 0 ≤ ω₀ ^ 2 * (γ - 1) * r * (2 * ω₀ / (2 - γ) + 1)), h43]
  refine (add_nonneg
    (mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg hf_hi hy_pos.le) hcoeff_f_le)
    (mul_nonneg (div_nonneg (sub_nonneg.mpr hω_hi.le) hy_pos.le) hcoeff_d_ge)).trans_eq ?_
  dsimp [T1, T2, r]; ring

private lemma neg_farFieldCompF_lt_of_deriv_omega_pos {γ y : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hsol : IsEulerPoissonSolOn γ S ρ ω) (hS : S ∈ 𝓝 y)
    (hy_pos : 0 < y) (hω_pos : 0 < ω y) (hω_lt : ω y < 2 - γ)
    (hdω_pos : 0 < deriv ω y) (hG_pos : 0 < epG γ y (ρ y) (ω y)) :
    -farFieldCompF γ y (ρ y) (ω y) < (4 - 3 * γ) / (2 - γ) * (2 - γ - ω y) / ω y := by
  by_cases hf0 : 0 < farFieldCompF γ y (ρ y) (ω y)
  · have : 0 < (4 - 3 * γ) / (2 - γ) * (2 - γ - ω y) / ω y :=
      div_pos (mul_pos (div_pos (by linarith) (by linarith)) (sub_pos.mpr hω_lt)) hω_pos
    linarith only [hf0, this]
  · push Not at hf0
    set f := farFieldCompF γ y (ρ y) (ω y); set G := epG γ y (ρ y) (ω y)
    have hdω := (hasDerivAt_of_isEulerPoissonSolOn_nhds hsol hS).2
    have heq := (hasDerivAt_two_sub_gamma_sub_omega_farFieldCompF
      (by linarith only [hγ1]) (by linarith only [hγ2]) hsol hS).unique (hdω.const_sub (2 - γ))
    have hE_neg : -((4 - 3 * γ) / (2 - γ) * (2 - γ - ω y)) / y +
        (ω y / y) * ((γ - 1) * y ^ 2 * (2 * ω y / (2 - γ) + 1) / G) * (2 - γ - ω y) -
        (ω y / y) * f * (1 + y ^ 2 * ω y ^ 2 / G) < 0 := by
      rw [heq, ← hdω.deriv]; exact neg_neg_of_pos hdω_pos
    have hmul_neg := mul_neg_of_pos_of_neg hy_pos hE_neg
    rw [show y * (-((4 - 3 * γ) / (2 - γ) * (2 - γ - ω y)) / y +
        (ω y / y) * ((γ - 1) * y ^ 2 * (2 * ω y / (2 - γ) + 1) / G) * (2 - γ - ω y) -
        (ω y / y) * f * (1 + y ^ 2 * ω y ^ 2 / G)) = -((4 - 3 * γ) / (2 - γ) * (2 - γ - ω y)) +
        ω y * ((γ - 1) * y ^ 2 * (2 * ω y / (2 - γ) + 1) / G) * (2 - γ - ω y) -
        ω y * f * (1 + y ^ 2 * ω y ^ 2 / G) by field_simp [hy_pos.ne']] at hmul_neg
    have hT_nn : 0 ≤ ω y * ((γ - 1) * y ^ 2 * (2 * ω y / (2 - γ) + 1) / G) * (2 - γ - ω y) := by
      have : 0 ≤ γ - 1 := (by linarith only [hγ1]); have : 0 < 2 - γ := (by linarith only [hγ2])
      have := sub_nonneg.mpr hω_lt.le; positivity
    have hprod_ge : -(ω y * f) ≤ -(ω y * f) * (1 + y ^ 2 * ω y ^ 2 / G) :=
      le_mul_of_one_le_right (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hω_pos.le hf0))
        (le_add_of_nonneg_right (div_nonneg (mul_nonneg (sq_nonneg y) (sq_nonneg _)) hG_pos.le))
    exact (lt_div_iff₀' hω_pos).mpr (by linarith only [hmul_neg, hT_nn, hprod_ge])

private lemma eventually_lt_nhdsLT_of_hasDerivAt_pos {f : ℝ → ℝ} {x d : ℝ}
    (hd : HasDerivAt f d x) (hd_pos : 0 < d) : ∀ᶠ v in 𝓝[<] x, f v < f x := by
  have hlim : Tendsto (fun v ↦ (f v - f x) / (v - x)) (𝓝[<] x) (𝓝 d) :=
    ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono x (s := Set.Iio x) fun _ ↦ ne_of_lt)).congr fun v ↦ slope_def_field f x v
  filter_upwards [hlim.eventually (lt_mem_nhds hd_pos), self_mem_nhdsWithin] with v hv hv_lt
  have hneg : v - x < 0 := sub_neg.mpr hv_lt
  simpa [div_mul_cancel₀ _ hneg.ne, sub_neg] using mul_neg_of_pos_of_neg hv hneg

private lemma nonneg_invariant_of_pos_deriv {f f' : ℝ → ℝ} {a b : ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_deriv : ∀ z ∈ Set.Icc a b, 0 ≤ f z → HasDerivAt f (f' z) z ∧ 0 < f' z) :
    ∀ t ∈ Set.Ico a b, 0 ≤ f t → ∀ u ∈ Set.Ioc t b, f t < f u := by
  intro t ht hft u hu
  let U : Set ℝ := {z ∈ Set.Icc t u | ∀ w ∈ Set.Ioc t z, f t < f w}
  have ht_U : t ∈ U := ⟨⟨le_rfl, hu.1.le⟩, fun _ hw ↦ absurd hw.1 (not_lt_of_ge hw.2)⟩
  have hU_bdd : BddAbove U := ⟨u, fun _ h ↦ h.1.2⟩
  let s := sSup U
  have hts : t ≤ s := le_csSup hU_bdd ht_U
  have hsu : s ≤ u := csSup_le ⟨t, ht_U⟩ fun _ h ↦ h.1.2
  have hs_Ioo : ∀ w ∈ Set.Ioo t s, f t < f w := fun w hw ↦ by
    obtain ⟨z, hzU, hwz⟩ := (lt_csSup_iff hU_bdd ⟨t, ht_U⟩).mp hw.2
    exact hzU.2 w ⟨hw.1, hwz.le⟩
  have hft_lt_fs : t < s → f t < f s := fun hlt ↦ by
    have hne : (𝓝[Set.Ioo t s] s).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (closure_Ioo hlt.ne ▸ ⟨hlt.le, le_rfl⟩)
    have h_le : f t ≤ f s := ge_of_tendsto ((hf_cont s ⟨ht.1.trans hlt.le, hsu.trans hu.2⟩).mono
      (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc ht.1 (hsu.trans hu.2))))
      (eventually_nhdsWithin_of_forall fun w hw ↦ (hs_Ioo w hw).le)
    obtain ⟨hd_s, hd_s_pos⟩ := hf_deriv s ⟨ht.1.trans hlt.le, hsu.trans hu.2⟩ (hft.trans h_le)
    obtain ⟨v, hv_lt, hv_Ioo⟩ := ((eventually_lt_nhdsLT_of_hasDerivAt_pos hd_s hd_s_pos).and
      (Filter.Eventually.and (nhdsWithin_le_nhds (Ioi_mem_nhds hlt))
        self_mem_nhdsWithin)).exists
    exact (hs_Ioo v hv_Ioo).trans hv_lt
  have hs_Ioc : ∀ w ∈ Set.Ioc t s, f t < f w := fun w hw ↦
    (eq_or_lt_of_le hw.2).elim (fun h ↦ h ▸ hft_lt_fs (h ▸ hw.1)) fun h ↦ hs_Ioo w ⟨hw.1, h⟩
  by_cases h_eq : s = u
  · exact hs_Ioc u ⟨hu.1, h_eq.symm.le⟩
  · have hsu_lt : s < u := lt_of_le_of_ne hsu h_eq
    have hft_le_fs : f t ≤ f s := (eq_or_lt_of_le hts).elim (fun h ↦ h ▸ le_rfl)
      fun h ↦ (hft_lt_fs h).le
    obtain ⟨hd_s, hd_s_pos⟩ := hf_deriv s ⟨ht.1.trans hts, hsu.trans hu.2⟩ (hft.trans hft_le_fs)
    have hev : ∀ᶠ v in 𝓝[>] s, f s < f v := by
      filter_upwards [(((hasDerivAt_iff_tendsto_slope.mp hd_s).mono_left
        (nhdsWithin_mono s (s := Set.Ioi s) fun _ ↦ ne_of_gt)).congr
        fun v ↦ slope_def_field f s v).eventually (lt_mem_nhds hd_s_pos),
        self_mem_nhdsWithin] with v hv hgt
      exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hgt)).mp hv)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev
    let δ₀ := min (δ / 2) (u - s)
    have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hδ_pos) (sub_pos.mpr hsu_lt)
    have hsδ_U : s + δ₀ ∈ U := ⟨⟨by linarith, by linarith [min_le_right (δ / 2) (u - s)]⟩,
      fun w hw ↦ (le_or_gt w s).elim (fun hws ↦ hs_Ioc w ⟨hw.1, hws⟩) fun hsw ↦
        hft_le_fs.trans_lt (hδ ⟨by rw [Metric.mem_ball, Real.dist_eq,
          abs_of_pos (sub_pos.mpr hsw)]; linarith [hw.2, min_le_left (δ / 2) (u - s), hδ_pos],
          hsw⟩)⟩
    linarith [le_csSup hU_bdd hsδ_U, hδ₀_pos]

private lemma exists_farField_near_crit_bounds {γ M ε y₀ : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hε : 0 < ε) (hy₀_pos : 0 < y₀)
    (hy₀_lt : y₀ < farFieldSonicPoint γ - lphNu γ) (hM_rho : M + 1 ≤ farFieldRho γ y₀) :
    let A := (2 - γ) ^ 2 / (γ - 1) + 1
    ∃ y_star ∈ Set.Ioo (farFieldSonicPoint γ) (friedmanSonicPoint γ),
      sonicTime γ y_star < y₀ / 2 ∧ M < lphLeftRho γ y_star y₀ ∧
      |2 - γ - lphLeftOmega γ y_star y₀| +
        A * |farFieldCompF γ y₀ (lphLeftRho γ y_star y₀) (lphLeftOmega γ y_star y₀)| < ε ∧
      ∀ y ∈ Set.Icc (y₀ / 2) y_star, (4 - 3 * γ) / 3 < lphLeftOmega γ y_star y := by
  intro A
  set y_f := farFieldSonicPoint γ; set y_F := friedmanSonicPoint γ
  have hyf_lt_yF : y_f < y_F := farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2
  have hyf_Icc : y_f ∈ Set.Icc y_f y_F := ⟨le_rfl, hyf_lt_yF.le⟩
  have hν : 0 < lphNu γ := lphNu_pos hγ1 hγ2
  have hA_pos : 0 < A := by dsimp [A]; positivity
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := exists_sonicTime_lt_add hγ1 hγ2 hyf_Icc (half_pos hy₀_pos)
  have hF₀_cont : ContinuousAt
      (fun p : ℝ × ℝ ↦ 4 * π / (γ * (4 - 3 * γ)) * y₀ ^ 2 * p.2 * p.1 ^ (2 - γ) - 2 / (2 - γ))
      (farFieldRho γ y₀, farFieldOmega γ) :=
    ((continuousAt_const.mul continuousAt_snd).mul (continuousAt_fst.rpow continuousAt_const
      (Or.inl (farFieldRho_pos hγ1 hγ2 hy₀_pos).ne'))).sub continuousAt_const
  obtain ⟨δ_F, hδ_F, hδ_F_spec⟩ :=
    Metric.continuousAt_iff.mp hF₀_cont (ε / (2 * A)) (div_pos hε (by positivity))
  let η₁ := min (min δ_F (ε / 2)) (min 1 (1 / 3))
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := exists_lphLeft_uniform_C1_convergence hγ1 hγ2 hyf_Icc
    (a := y₀ / 2) (b := y_f - lphNu γ) (by linarith [sonicTime_farField hγ1 hγ2]) (by linarith)
    (by linarith) (lt_min (lt_min hδ_F (half_pos hε)) (by norm_num) : 0 < η₁)
  let r_loc := min (lphNu γ / 2) ((y_F - y_f) / 2)
  have hr_loc : 0 < r_loc := lt_min (half_pos hν) (half_pos (sub_pos.mpr hyf_lt_yF))
  have hr1 : r_loc ≤ lphNu γ / 2 := min_le_left _ _
  have hr2 : r_loc ≤ (y_F - y_f) / 2 := min_le_right _ _
  have hK_unif : UniformContinuousOn (fun p : ℝ × ℝ ↦ lphLocalOmega γ p.1 p.2)
      (Set.Icc y_f (y_f + r_loc) ×ˢ Set.Icc (y_f - lphNu γ) (y_f + r_loc)) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous <|
      (continuousOn_lphLocalOmega_uncurried hγ1 hγ2).mono fun p hp ↦
        ⟨⟨hp.1.1, by linarith only [hp.1.2, hr2, hyf_lt_yF]⟩, abs_le.mpr
          ⟨by linarith only [hp.1.2, hp.2.1, hr1], by linarith only [hp.1.1, hp.2.2, hr1, hν]⟩⟩
  obtain ⟨δ₃, hδ₃, hδ₃_spec⟩ := Metric.uniformContinuousOn_iff.mp hK_unif (1 / 3) (by norm_num)
  let δ := min (min δ₁ δ₂) (min r_loc δ₃)
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hr_loc hδ₃)
  let y_star := y_f + δ / 2; have hδ_r : δ ≤ r_loc := (min_le_right _ _).trans (min_le_left _ _)
  have hy_Ioo : y_star ∈ Set.Ioo y_f y_F := ⟨by dsimp [y_star]; linarith,
    by dsimp [y_star]; linarith [hδ_r, hr2]⟩
  have hy_Icc : y_star ∈ Set.Icc y_f y_F := ⟨hy_Ioo.1.le, hy_Ioo.2.le⟩
  have hy_diff : |y_star - y_f| = δ / 2 := by
    dsimp [y_star]; rw [add_sub_cancel_left, abs_of_pos (half_pos hδ)]
  have hC1 := (hδ₂_spec _ hy_Icc
    (by linarith [hy_diff, ((min_le_left _ _).trans (min_le_right _ _) : δ ≤ δ₂)])).2.2
  have hff := sonicTime_and_eqOn_farField hγ1 hγ2
  have hy₀_Ioc : y₀ ∈ Set.Ioc 0 y_f := ⟨hy₀_pos, by linarith [hν]⟩
  have ⟨hρ, hω, _⟩ := hC1 y₀ ⟨by linarith, hy₀_lt.le⟩
  rw [hff.2.1 hy₀_Ioc] at hρ; rw [hff.2.2 hy₀_Ioc, farFieldOmega_def] at hω
  refine ⟨y_star, hy_Ioo, ?_, ?_, ?_, ?_⟩
  · linarith [hδ₁_spec _ hy_Icc
      (by linarith [hy_diff, ((min_le_left _ _).trans (min_le_left _ _) : δ ≤ δ₁)]),
      sonicTime_farField hγ1 hγ2]
  · linarith [(abs_lt.mp hρ).1, ((min_le_right _ _).trans (min_le_left _ _) : η₁ ≤ 1)]
  · have hf_bd := hδ_F_spec (x := (lphLeftRho γ y_star y₀, lphLeftOmega γ y_star y₀)) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, farFieldOmega_def]
      exact max_lt (hρ.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        (hω.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
    rw [Real.dist_eq, show 4 * π / (γ * (4 - 3 * γ)) * y₀ ^ 2 * farFieldOmega γ *
        farFieldRho γ y₀ ^ (2 - γ) - 2 / (2 - γ) = 0 by
      rw [← farFieldCompF_def]; exact farFieldCompF_farField hγ1 hγ2 hy₀_pos,
      sub_zero, ← farFieldCompF_def] at hf_bd
    have hA_bd := (mul_lt_mul_of_pos_left hf_bd hA_pos).trans_eq
      (by field_simp [hA_pos.ne'] : A * (ε / (2 * A)) = ε / 2)
    have hω_bd := ((abs_sub_comm (2 - γ) _).trans_lt hω).trans_le
      ((min_le_left _ _).trans (min_le_right _ _))
    linarith only [hA_bd, hω_bd]
  · intro y hy
    by_cases hy_le : y ≤ y_f - lphNu γ
    · have hωy := (hC1 y ⟨hy.1, hy_le⟩).2.1
      rw [hff.2.2 ⟨by linarith [hy.1], by linarith [hν]⟩, farFieldOmega_def] at hωy
      linarith [(abs_lt.mp hωy).1, ((min_le_right _ _).trans (min_le_right _ _) : η₁ ≤ 1 / 3)]
    · push Not at hy_le
      have hys_r : y_star ≤ y_f + r_loc := by dsimp [y_star]; linarith [hδ_r]
      have hloc := hδ₃_spec (y_star, y) ⟨⟨hy_Ioo.1.le, hys_r⟩, ⟨hy_le.le, hy.2.trans hys_r⟩⟩
        (y_f, y) ⟨⟨le_rfl, by linarith⟩, ⟨hy_le.le, hy.2.trans hys_r⟩⟩ (by
          rw [Prod.dist_eq, dist_self, Real.dist_eq, hy_diff]
          exact max_lt (by linarith [((min_le_right _ _).trans (min_le_right _ _) : δ ≤ δ₃)])
            hδ₃)
      rw [Real.dist_eq, ← (eqOn_lphLeft_lphLocal γ y_star).2
          ⟨by dsimp [y_star]; linarith [hδ_r, hr1], by linarith [hy.2]⟩,
        (eqOn_lphLocal_farField hγ1 hγ2).2 ⟨by linarith, by linarith [hy.2, hys_r, hr1]⟩,
        farFieldOmega_def] at hloc
      linarith [(abs_lt.mp hloc).1]

/-- **Lemma 4.18** (`\label{lemma:y*notyf}`): the critical sonic point $\bar y_*$ is strictly
distinct from the far-field sonic point $y_f(\gamma)$. -/
theorem critSonicPoint_ne_farFieldSonicPoint {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    critSonicPoint γ ≠ farFieldSonicPoint γ := by
  intro hcrit
  set y_f := farFieldSonicPoint γ; set y_F := friedmanSonicPoint γ
  have h2g : 0 < 2 - γ := (by linarith); have h43 : 0 < 4 - 3 * γ := (by linarith)
  have hγ1' : 0 < γ - 1 := (by linarith); have hν : 0 < lphNu γ := lphNu_pos hγ1 hγ2
  have h2ν : 2 * lphNu γ < y_f := two_mul_lphNu_lt_farFieldSonicPoint hγ1 hγ2
  let A : ℝ := (2 - γ) ^ 2 / (γ - 1) + 1; let At : ℝ := (2 - γ) ^ 2 / 2 + 1 / 36
  let C₀ : ℝ := 5; let C₂ : ℝ := (4 - 3 * γ) / (2 - γ) / ((3 / 4) * (2 - γ))
  let C₁ : ℝ := C₂ * C₀ + 1; let η_G : ℝ := (4 - 3 * γ) / 108
  let ε : ℝ := (4 - 3 * γ) / (120 * C₁)
  let M : ℝ := ((1 + (2 - γ) ^ 2) / γ) ^ (1 / (γ - 1))
  have hA_gt1 : 1 < A := by dsimp [A]; linarith [div_pos (sq_pos_of_pos h2g) hγ1']
  have hAt_pos : 0 < At := by dsimp [At]; positivity
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
  have hC₁_gt1 : 1 < C₁ := by dsimp [C₁, C₀]; linarith
  have hηG_pos : 0 < η_G := by dsimp [η_G]; positivity
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hM_pos : 0 < M := Real.rpow_pos_of_pos (div_pos (by positivity) (by linarith)) _
  have hM_eq : 1 + (2 - γ) ^ 2 = γ * M ^ (γ - 1) := by
    dsimp [M]; rw [← Real.rpow_mul (div_pos (by positivity) (by linarith)).le,
      one_div_mul_cancel hγ1'.ne', Real.rpow_one]; field_simp [(by linarith : γ ≠ 0)]
  have hAtC₂ : At * C₂ < 3 / 4 := by
    have ht2 : (4 - 3 * γ) / (27 * (2 - γ) ^ 2) < 1 / 12 :=
      (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr
        (by nlinarith only [(by nlinarith only [hγ2] : 4 / 9 < (2 - γ) ^ 2), hγ1])
    linarith only [show At * C₂ = 2 / 3 * (4 - 3 * γ) + (4 - 3 * γ) / (27 * (2 - γ) ^ 2) by
      dsimp [At, C₂]; field_simp [h2g.ne']; ring, ht2, hγ1]
  have hC₁ε : C₁ * ε = (4 - 3 * γ) / 120 := by dsimp [ε]; field_simp [(by linarith : C₁ ≠ 0)]
  have hε_le : ε ≤ (4 - 3 * γ) / 120 := hC₁ε ▸ le_mul_of_one_le_left hε_pos.le hC₁_gt1.le
  have hε_C₀ : ε ≤ C₀ * ε := by dsimp [C₀]; linarith only [hε_pos]
  have hε_C₁ : ε ≤ C₁ * ε := le_mul_of_one_le_left hε_pos.le hC₁_gt1.le
  have hε_small : C₀ * ε ≤ 1 / 24 := by dsimp [C₀]; linarith only [hε_le, hγ1]
  have hε_om : (4 - 3 * γ) / 3 < 2 - γ - C₀ * ε := by linarith only [hε_small, hγ1, hγ2]
  have hε_f : ε ≤ (4 - 3 * γ) / (4 * (2 - γ)) := hε_le.trans
    (div_le_div_of_nonneg_left h43.le (by positivity) (by linarith only [hγ1]))
  have hη_le : η_G ≤ (4 - 3 * γ) / (12 * (2 - γ)) := by
    dsimp [η_G]; exact div_le_div_of_nonneg_left h43.le (by positivity) (by linarith only [hγ1])
  let y_M : ℝ := ((M + 1) / farFieldKappa γ) ^ (-(2 - γ) / 2)
  have hK_pos : 0 < farFieldKappa γ := farFieldKappa_pos hγ1 hγ2
  let y₀ : ℝ := min (min 1 (Real.sqrt η_G)) (min ((y_f - 2 * lphNu γ) / 2) y_M)
  have hy₀_pos : 0 < y₀ := lt_min (lt_min one_pos (Real.sqrt_pos.mpr hηG_pos))
    (lt_min (by linarith) (Real.rpow_pos_of_pos (div_pos (by linarith) hK_pos) _))
  have hy₀_le1 : y₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hy₀_sq : y₀ ^ 2 ≤ η_G := (sq_le_sq' (by linarith [hy₀_pos, Real.sqrt_nonneg η_G])
    ((min_le_left _ _).trans (min_le_right _ _))).trans_eq (Real.sq_sqrt hηG_pos.le)
  have hy₀_lt_sub : y₀ < y_f - lphNu γ := by
    linarith [((min_le_right _ _).trans (min_le_left _ _) : y₀ ≤ (y_f - 2 * lphNu γ) / 2)]
  have hM_rho : M + 1 ≤ farFieldRho γ y₀ := by
    have hyM_eq : y_M ^ (-2 / (2 - γ)) = (M + 1) / farFieldKappa γ := by
      dsimp [y_M]; rw [← Real.rpow_mul (div_pos (by linarith) hK_pos).le,
        show (-(2 - γ) / 2) * (-2 / (2 - γ)) = 1 by field_simp [h2g.ne'], Real.rpow_one]
    have hmul := mul_le_mul_of_nonneg_left (hyM_eq ▸ Real.rpow_le_rpow_of_nonpos hy₀_pos
      ((min_le_right _ _).trans (min_le_right _ _))
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) h2g.le)) hK_pos.le
    rw [farFieldRho_def]; rwa [mul_div_cancel₀ _ hK_pos.ne'] at hmul
  obtain ⟨y_star, hy_Ioo, hs_lt, hM_lph, h_init, h_om_hi⟩ :=
    exists_farField_near_crit_bounds hγ1 hγ2 hε_pos hy₀_pos hy₀_lt_sub hM_rho
  have hy_fund : y_star ∈ fundamentalSetY γ := by
    rw [fundamentalSetY_eq_Ioo hγ1 hγ2, hcrit]; exact hy_Ioo
  have hy_sonY : y_star ∈ sonicSetY γ := fundamentalSetY_subset_sonicSetY γ hy_fund
  have hy_Ico : y_star ∈ Set.Ico y_f y_F := ⟨hy_Ioo.1.le, hy_Ioo.2⟩
  have hy_Icc : y_star ∈ Set.Icc y_f y_F := ⟨hy_Ioo.1.le, hy_Ioo.2.le⟩
  have hy₀_lt_ys : y₀ < y_star := by linarith [hy_Ioo.1]
  have hcrit_le_half : critTime γ y_star ≤ y₀ / 2 :=
    csInf_le (bddBelow_critTimeSet γ y_star) (mem_critTimeSet_iff.mpr
      ⟨⟨hs_lt, by linarith⟩, fun y hy ↦ h_om_hi y ⟨hy.1.le, hy.2.le⟩⟩)
  have hs_lt_crit : sonicTime γ y_star < critTime γ y_star :=
    ((mem_sonicSetY_iff_sonicTime_lt_critTime hγ1 hγ2).mp hy_sonY).2
  set ρ := lphLeftRho γ y_star; set ω := lphLeftOmega γ y_star
  set f := fun z ↦ farFieldCompF γ z (ρ z) (ω z)
  have hA_pos : 0 < A := by linarith only [hA_gt1]
  have h_init' : A * |f y₀| + |2 - γ - ω y₀| < ε := by dsimp [A, f, ρ, ω]; linarith [h_init]
  have hω_y₀_abs : |2 - γ - ω y₀| < ε := by nlinarith only [h_init', hA_gt1, abs_nonneg (f y₀)]
  have hf_y₀_abs : |f y₀| < ε := by
    nlinarith only [h_init', hA_gt1, abs_nonneg (f y₀), abs_nonneg (2 - γ - ω y₀)]
  let F : Set ℝ := {y ∈ Set.Ioc (sonicTime γ y_star) y₀ | ∀ z ∈ Set.Icc y y₀,
    2 - γ - C₀ * ε ≤ ω z ∧ -C₁ * ε ≤ f z ∧ f z ≤ |f y₀|}
  have hy₀_F : y₀ ∈ F := ⟨⟨by linarith only [hs_lt, hy₀_pos], le_rfl⟩, fun y hy ↦ by
    obtain rfl : y = y₀ := le_antisymm hy.2 hy.1
    exact ⟨by linarith only [(abs_lt.mp hω_y₀_abs).2, hε_C₀],
      by linarith only [(abs_lt.mp hf_y₀_abs).1, hε_C₁], le_abs_self _⟩⟩
  have hF_gt_crit : ∀ y ∈ F, critTime γ y_star < y := fun y hy ↦ by
    by_contra hle; push Not at hle
    have hbd := (hy.2 (critTime γ y_star) ⟨hle, by linarith only [hcrit_le_half, hy₀_pos]⟩).1
    linarith only [hbd, lphLeftOmega_critTime_eq hγ1 hγ2 hy_Ico hs_lt_crit, hε_om]
  have hF_bdd : BddBelow F := ⟨critTime γ y_star, fun _ hy ↦ (hF_gt_crit _ hy).le⟩
  set y_inf := sInf F
  have hy_inf_le : y_inf ≤ y₀ := csInf_le hF_bdd hy₀_F
  have hy_inf_ge_crit : critTime γ y_star ≤ y_inf :=
    le_csInf ⟨y₀, hy₀_F⟩ fun _ hy ↦ (hF_gt_crit _ hy).le
  have h_all_on_Ioc : ∀ z ∈ Set.Ioc y_inf y₀,
      2 - γ - C₀ * ε ≤ ω z ∧ -C₁ * ε ≤ f z ∧ f z ≤ |f y₀| := fun z hz ↦ by
    obtain ⟨y, hyF, hy_lt⟩ := (csInf_lt_iff hF_bdd ⟨y₀, hy₀_F⟩).mp hz.1
    exact hyF.2 z ⟨hy_lt.le, hz.2⟩
  have hf_cont_Ioc : ContinuousOn f (Set.Ioc (sonicTime γ y_star) y_star) :=
    (((((continuousOn_const.mul (continuousOn_id.pow 2)).mul
      (continuousOn_lphLeftOmega_Ioc hγ1 hγ2 hy_Icc)).mul
      ((continuousOn_lphLeftRho_Ioc hγ1 hγ2 hy_Icc).rpow continuousOn_const fun z hz ↦
        Or.inl (lphLeftRho_pos hγ1 hγ2 hy_Icc hz).ne')).sub continuousOn_const)).congr
      fun z _ ↦ by dsimp [f]; rw [farFieldCompF_def]
  have hy_inf_F : y_inf ∈ F := by
    refine ⟨⟨hs_lt_crit.trans_le hy_inf_ge_crit, hy_inf_le⟩, fun z hz ↦ ?_⟩
    rcases eq_or_lt_of_le hz.1 with rfl | hlt
    · rcases eq_or_lt_of_le hy_inf_le with h_eq | hy_inf_lt
      · exact (h_eq ▸ hy₀_F).2 y_inf ⟨le_rfl, hy_inf_le⟩
      · have hne : (𝓝[Set.Ioc y_inf y₀] y_inf).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
          (closure_Ioc hy_inf_lt.ne ▸ ⟨le_rfl, hy_inf_lt.le⟩)
        have hy_nhds : Set.Ioc (sonicTime γ y_star) y_star ∈ 𝓝 y_inf :=
          Ioc_mem_nhds (hs_lt_crit.trans_le hy_inf_ge_crit) (hy_inf_le.trans_lt hy₀_lt_ys)
        have hω_lim := ((continuousOn_lphLeftOmega_Ioc hγ1 hγ2 hy_Icc).continuousAt
          hy_nhds).continuousWithinAt (s := Set.Ioc y_inf y₀)
        have hf_lim := (hf_cont_Ioc.continuousAt hy_nhds).continuousWithinAt
          (s := Set.Ioc y_inf y₀)
        have hev : ∀ᶠ t in 𝓝[Set.Ioc y_inf y₀] y_inf, t ∈ Set.Ioc y_inf y₀ := self_mem_nhdsWithin
        exact ⟨ge_of_tendsto hω_lim (hev.mono fun t ht ↦ (h_all_on_Ioc t ht).1),
          ge_of_tendsto hf_lim (hev.mono fun t ht ↦ (h_all_on_Ioc t ht).2.1),
          le_of_tendsto hf_lim (hev.mono fun t ht ↦ (h_all_on_Ioc t ht).2.2)⟩
    · exact h_all_on_Ioc z ⟨hlt, hz.2⟩
  have hy_inf_gt_crit : critTime γ y_star < y_inf := hF_gt_crit y_inf hy_inf_F
  have hIcc_sub_Ioo : Set.Icc y_inf y₀ ⊆ Set.Ioo (sonicTime γ y_star) y_star := fun z hz ↦
    ⟨hs_lt_crit.trans (hy_inf_gt_crit.trans_le hz.1), hz.2.trans_lt hy₀_lt_ys⟩
  have hIcc_pos : ∀ {z}, z ∈ Set.Icc y_inf y₀ → 0 < z := fun hz ↦
    (sonicTime_nonneg hγ1 hγ2 hy_Icc).trans_lt (hIcc_sub_Ioo hz).1
  have hIcc_nhds : ∀ {z}, z ∈ Set.Icc y_inf y₀ → Set.Ioo (sonicTime γ y_star) y_star ∈ 𝓝 z :=
    fun hz ↦ isOpen_Ioo.mem_nhds (hIcc_sub_Ioo hz)
  have hIcc_sol := isEulerPoissonSolOn_lphLeft hγ1 hγ2 hy_Icc
  have hω_lt_2g : ∀ z ∈ Set.Icc y_inf y₀, ω z < 2 - γ := fun z hz ↦ by
    have hlt := (strictMonoOn_lphLeftOmega_of_mem_fundamentalSetY hγ1 hγ2 hy_fund)
      ⟨(hy_inf_gt_crit.trans_le hz.1).le, (hz.2.trans_lt hy₀_lt_ys).le⟩
      ⟨(critTime_lt_self hγ1 hγ2 hy_Ico).le, le_rfl⟩ (hz.2.trans_lt hy₀_lt_ys)
    exact hlt.trans ((lphLeftOmega_self hγ1 hγ2).symm ▸
      sonicOmega0_lt_two_sub_gamma hγ1 hγ2 ⟨hy_Ioo.1, hy_Ioo.2.le⟩)
  have hdω_pos : ∀ z ∈ Set.Icc y_inf y₀, 0 < deriv ω z := fun z hz ↦
    deriv_lphLeftOmega_pos_of_mem_fundamentalSetY hγ1 hγ2 hy_fund
      ⟨(hy_inf_gt_crit.trans_le hz.1).le, (hz.2.trans_lt hy₀_lt_ys).le⟩
  have hω_pos : ∀ z ∈ Set.Icc y_inf y₀, 0 < ω z := fun z hz ↦ by
    linarith only [(hy_inf_F.2 z hz).1, hε_om, h43]
  have hG_pos : ∀ z ∈ Set.Icc y_inf y₀, 0 < epG γ z (ρ z) (ω z) := fun z hz ↦
    isSubsonicOn_lphLeft hγ1 hγ2 hy_Icc z (hIcc_sub_Ioo hz)
  have hr_bd : ∀ z ∈ Set.Icc y_inf y₀, z ^ 2 / epG γ z (ρ z) (ω z) ≤ η_G := fun z hz ↦ by
    have hdρ : ∀ t ∈ Set.Icc z y₀, HasDerivAt (fun x ↦ -ρ x) (-deriv ρ t) t := fun t ht ↦
      have hd := (hasDerivAt_of_isEulerPoissonSolOn_nhds hIcc_sol
        (hIcc_nhds ⟨hz.1.trans ht.1, ht.2⟩)).1
      hd.deriv.symm ▸ hd.neg
    have hρ_le : ρ y₀ ≤ ρ z := (eq_or_lt_of_le hz.2).elim (fun h ↦ h ▸ le_rfl) fun hzy₀ ↦
      neg_le_neg_iff.mp <| le_of_hasDerivAt_nonneg_Icc (g := fun x ↦ -ρ x) hzy₀ hdρ fun t ht ↦
        neg_nonneg.mpr (deriv_lphLeftRho_neg_on_critTime_Icc_of_mem_sonicSetY hγ1 hγ2 hy_sonY
          t ⟨(hy_inf_gt_crit.trans_le (hz.1.trans ht.1)).le, ht.2.trans hy₀_lt_ys.le⟩).le
    exact (div_le_self (sq_nonneg z) (epG_ge_one_of_rpow_ge hγ1 ⟨hIcc_pos hz, hz.2.trans hy₀_le1⟩
      ⟨hω_pos z hz, hω_lt_2g z hz⟩ hM_pos hM_eq.le (hM_lph.le.trans hρ_le))).trans
      ((sq_le_sq' (by linarith only [hIcc_pos hz, hz.2]) hz.2).trans hy₀_sq)
  have hf_pos_deriv : ∀ z ∈ Set.Icc y_inf y₀, 0 ≤ f z →
      HasDerivAt f (deriv f z) z ∧ 0 < deriv f z := fun z hz hfz ↦ by
    have hd := hasDerivAt_farFieldCompF_lphLeft hγ1 hγ2 hy_Icc (hIcc_sub_Ioo hz)
    exact ⟨hd.deriv.symm ▸ hd, deriv_farFieldCompF_pos_of_bounds hγ1 hγ2 hIcc_sol (hIcc_nhds hz)
      (hIcc_pos hz) ⟨hω_pos z hz, hω_lt_2g z hz⟩ hfz
      ((hy_inf_F.2 z hz).2.2.trans (hf_y₀_abs.le.trans hε_f))
      (hG_pos z hz) ((hr_bd z hz).trans hη_le)⟩
  have h_left_step : ∀ {y_b : ℝ}, y_b ∈ Set.Ioo (sonicTime γ y_star) y_star → y_b ≤ y₀ →
      (∀ z ∈ Set.Icc y_b y₀, 2 - γ - C₀ * ε ≤ ω z ∧ -C₁ * ε ≤ f z ∧ f z ≤ |f y₀|) →
      2 - γ - C₀ * ε < ω y_b → -C₁ * ε < f y_b → (∀ᶠ z in 𝓝[<] y_b, f z ≤ |f y₀|) →
      ∃ y' ∈ F, y' < y_b := by
    intro y_b hy_b hy_b_le h_tail hω_s hf_s hf_hi_ev
    have hy_b_nhds : Set.Ioc (sonicTime γ y_star) y_star ∈ 𝓝 y_b := Ioc_mem_nhds hy_b.1 hy_b.2
    have hω_ev : ∀ᶠ z in 𝓝[<] y_b, 2 - γ - C₀ * ε ≤ ω z :=
      (((continuousOn_lphLeftOmega_Ioc hγ1 hγ2 hy_Icc).continuousAt hy_b_nhds).eventually
        (lt_mem_nhds hω_s)).filter_mono nhdsWithin_le_nhds |>.mono fun _ h ↦ h.le
    have hf_lo_ev : ∀ᶠ z in 𝓝[<] y_b, -C₁ * ε ≤ f z :=
      ((hf_cont_Ioc.continuousAt hy_b_nhds).eventually
        (lt_mem_nhds hf_s)).filter_mono nhdsWithin_le_nhds |>.mono fun _ h ↦ h.le
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
      (hω_ev.and (hf_lo_ev.and (hf_hi_ev.and (nhdsWithin_le_nhds (Ioi_mem_nhds hy_b.1)))))
    let y' := y_b - δ / 2; have hy'_lt : y' < y_b := by dsimp [y']; linarith only [hδ_pos]
    have hmem : ∀ z ∈ Set.Ico y' y_b, z ∈ Metric.ball y_b δ ∩ Set.Iio y_b := fun z hz ↦
      ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hz.2)]
          dsimp [y'] at hz; linarith only [hz.1, hδ_pos], hz.2⟩
    refine ⟨y', ⟨⟨(hδ (hmem y' ⟨le_rfl, hy'_lt⟩)).2.2.2, hy'_lt.le.trans hy_b_le⟩,
      fun z hz ↦ (le_or_gt y_b z).elim (fun h ↦ h_tail z ⟨h, hz.2⟩) fun h ↦
        let r := hδ (hmem z ⟨hz.1, h⟩); ⟨r.1, r.2.1, r.2.2.1⟩⟩, hy'_lt⟩
  have hy_inf_lt_y₀ : y_inf < y₀ := by
    have hf_hi_ev : ∀ᶠ z in 𝓝[<] y₀, f z ≤ |f y₀| := by
      by_cases hfy₀ : f y₀ < 0
      · exact ((hf_cont_Ioc.continuousAt (Ioc_mem_nhds (by linarith [hs_lt])
          hy₀_lt_ys)).eventually (gt_mem_nhds (hfy₀.trans_le (abs_nonneg _)))).filter_mono
          nhdsWithin_le_nhds |>.mono fun _ h ↦ h.le
      · obtain ⟨hd_y₀, hd_y₀_pos⟩ := hf_pos_deriv y₀ ⟨hy_inf_le, le_rfl⟩ (not_lt.mp hfy₀)
        exact (eventually_lt_nhdsLT_of_hasDerivAt_pos hd_y₀ hd_y₀_pos).mono
          fun _ h ↦ h.le.trans (le_abs_self _)
    obtain ⟨y', hy'F, hy'_lt⟩ := h_left_step ⟨by linarith only [hs_lt, hy₀_pos], hy₀_lt_ys⟩
      le_rfl hy₀_F.2 (by linarith only [(abs_lt.mp hω_y₀_abs).2, hε_C₀])
      (by linarith only [(abs_lt.mp hf_y₀_abs).1, hε_C₁]) hf_hi_ev
    exact (csInf_le hF_bdd hy'F).trans_lt hy'_lt
  have h_strict_at_yinf :
      2 - γ - C₀ * ε < ω y_inf ∧ -C₁ * ε < f y_inf ∧ f y_inf < |f y₀| := by
    have hinv := nonneg_invariant_of_pos_deriv
      (hf_cont_Ioc.mono (hIcc_sub_Ioo.trans Set.Ioo_subset_Ioc_self)) hf_pos_deriv
    have hlc_mono : ∀ {B a b : ℝ}, a ∈ Set.Icc y_inf y₀ → a < b → b ≤ y₀ →
        (∀ z ∈ Set.Icc a b, 0 ≤ deriv (fun t ↦ B * f t + (2 - γ - ω t)) z) →
        B * f a + (2 - γ - ω a) ≤ B * f b + (2 - γ - ω b) :=
      fun ha hab hb hd_nn ↦ le_of_hasDerivAt_nonneg_Icc hab (fun z hz ↦
        have hzI : z ∈ Set.Icc y_inf y₀ := ⟨ha.1.trans hz.1, hz.2.trans hb⟩
        have hd := hasDerivAt_linearComb_farFieldCompF hγ1 hγ2 hIcc_sol (hIcc_nhds hzI)
          (hω_pos z hzI).ne'
        hd.deriv.symm ▸ hd) hd_nn
    have h_absorb : ∀ {y_end : ℝ}, y_inf < y_end → y_end ≤ y₀ →
        (∀ z ∈ Set.Icc y_inf y_end, f z ≤ 0) → 2 - γ - ω y_end < ε → f y_inf < 0 →
        2 - γ - C₀ * ε < ω y_inf ∧ -C₁ * ε < f y_inf ∧ f y_inf < |f y₀| := by
      intro y_end hy_end hy_le_y₀ hf_le0 hd_end hf_neg
      have hy_inf_Icc : y_inf ∈ Set.Icc y_inf y₀ := ⟨le_rfl, hy_inf_lt_y₀.le⟩
      have h_mono : At * f y_inf + (2 - γ - ω y_inf) ≤ At * f y_end + (2 - γ - ω y_end) :=
        hlc_mono hy_inf_Icc hy_end hy_le_y₀ fun z hz ↦
          have hzI : z ∈ Set.Icc y_inf y₀ := ⟨hz.1, hz.2.trans hy_le_y₀⟩
          deriv_linearComb_Atilde_nonneg_of_bounds hγ1 hγ2 hIcc_sol (hIcc_nhds hzI)
            (hIcc_pos hzI) (hω_lt_2g z hzI) (by linarith only [(hy_inf_F.2 z hzI).1, hε_small])
            (by linarith only [(hy_inf_F.2 z hzI).2.1, hC₁ε])
            (hf_le0 z hz) (hG_pos z hzI) (hr_bd z hzI)
      have h_ub : At * f y_inf + (2 - γ - ω y_inf) < ε := by
        linarith only [h_mono,
          mul_nonpos_of_nonneg_of_nonpos hAt_pos.le (hf_le0 y_end ⟨hy_end.le, le_rfl⟩), hd_end]
      have hω_34 : (3 / 4) * (2 - γ) ≤ ω y_inf := (by nlinarith only [hγ2, hε_small] :
        (3 / 4) * (2 - γ) ≤ 2 - γ - C₀ * ε).trans (hy_inf_F.2 y_inf hy_inf_Icc).1
      have hd_nn : 0 ≤ 2 - γ - ω y_inf := sub_nonneg.mpr (hω_lt_2g y_inf hy_inf_Icc).le
      have h_neg_C₂ : -f y_inf < C₂ * (2 - γ - ω y_inf) :=
        (neg_farFieldCompF_lt_of_deriv_omega_pos hγ1 hγ2 hIcc_sol (hIcc_nhds hy_inf_Icc)
          (hIcc_pos hy_inf_Icc) (hω_pos y_inf hy_inf_Icc) (hω_lt_2g y_inf hy_inf_Icc)
          (hdω_pos y_inf hy_inf_Icc) (hG_pos y_inf hy_inf_Icc)).trans_le
          ((div_le_div_of_nonneg_left (mul_nonneg (div_nonneg h43.le h2g.le) hd_nn)
            (by positivity) hω_34).trans_eq (by dsimp [C₂]; ring))
      have hAt_f : At * (-f y_inf) < (3 / 4) * (2 - γ - ω y_inf) :=
        (mul_lt_mul_of_pos_left h_neg_C₂ hAt_pos).trans_le
          ((mul_le_mul_of_nonneg_right hAtC₂.le hd_nn).trans_eq' (by ring))
      have hd_4ε : 2 - γ - ω y_inf < 4 * ε := by linarith only [h_ub, hAt_f]
      exact ⟨by dsimp [C₀]; linarith only [hd_4ε, hε_pos],
        by dsimp [C₁, C₀]; nlinarith only [h_neg_C₂.trans (mul_lt_mul_of_pos_left hd_4ε hC₂_pos),
          hC₂_pos, hε_pos], lt_of_lt_of_le hf_neg (abs_nonneg _)⟩
    by_cases hf₀_le : f y₀ ≤ 0
    · have hf_neg_Ico : ∀ z ∈ Set.Ico y_inf y₀, f z < 0 := fun z hz ↦ by
        by_contra h0; push Not at h0
        linarith only [hinv z hz h0 y₀ ⟨hz.2, le_rfl⟩, h0, hf₀_le]
      exact h_absorb hy_inf_lt_y₀ le_rfl (fun z hz ↦ (eq_or_lt_of_le hz.2).elim
        (fun h ↦ h ▸ hf₀_le) fun h ↦ (hf_neg_Ico z ⟨hz.1, h⟩).le)
        ((le_abs_self _).trans_lt hω_y₀_abs) (hf_neg_Ico y_inf ⟨le_rfl, hy_inf_lt_y₀⟩)
    · push Not at hf₀_le
      let S₁ : Set ℝ := Set.Icc y_inf y₀ ∩ f ⁻¹' Set.Ici 0
      have hS₁_bdd : BddBelow S₁ := ⟨y_inf, fun _ h ↦ h.1.1⟩
      let y₁ := sInf S₁
      have hy₁_S₁ : y₁ ∈ S₁ := ((hf_cont_Ioc.mono
        (hIcc_sub_Ioo.trans Set.Ioo_subset_Ioc_self)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici).csInf_mem ⟨y₀, ⟨⟨hy_inf_lt_y₀.le, le_rfl⟩, hf₀_le.le⟩⟩ hS₁_bdd
      have hy₁_lt_y₀ : y₁ < y₀ := by
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
          (((hf_cont_Ioc.continuousAt (Ioc_mem_nhds (by linarith) hy₀_lt_ys)).eventually
            (lt_mem_nhds hf₀_le)).filter_mono nhdsWithin_le_nhds : ∀ᶠ z in 𝓝[<] y₀, 0 < f z)
        let y' := max y_inf (y₀ - δ / 2)
        have hy'_lt : y' < y₀ := max_lt hy_inf_lt_y₀ (by linarith)
        exact (csInf_le hS₁_bdd ⟨⟨le_max_left _ _, hy'_lt.le⟩, (hδ ⟨by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hy'_lt)]
          linarith only [le_max_right y_inf (y₀ - δ / 2), hδ_pos], hy'_lt⟩).le⟩).trans_lt hy'_lt
      have hf_nonneg_on : ∀ z ∈ Set.Icc y₁ y₀, 0 ≤ f z := fun z hz ↦
        (eq_or_lt_of_le hz.1).elim (fun h ↦ h ▸ hy₁_S₁.2) fun h ↦
          (hy₁_S₁.2.trans_lt (hinv y₁ ⟨hy₁_S₁.1.1, hy₁_lt_y₀⟩ hy₁_S₁.2 z ⟨h, hz.2⟩)).le
      have hd_y₁ : 2 - γ - ω y₁ < ε := by
        have hA_le := hlc_mono hy₁_S₁.1 hy₁_lt_y₀ le_rfl fun z hz ↦
          have hzI : z ∈ Set.Icc y_inf y₀ := ⟨hy₁_S₁.1.1.trans hz.1, hz.2⟩
          deriv_linearComb_A_nonneg_of_bounds hγ1 hγ2 hIcc_sol (hIcc_nhds hzI) (hIcc_pos hzI)
            ⟨hω_pos z hzI, hω_lt_2g z hzI⟩ (hf_nonneg_on z hz)
            ((hy_inf_F.2 z hzI).2.2.trans (hf_y₀_abs.le.trans hε_f))
            (hG_pos z hzI) ((hr_bd z hzI).trans hη_le)
        rw [abs_of_pos hf₀_le] at h_init'
        linarith only [hA_le, mul_nonneg hA_pos.le hy₁_S₁.2, h_init', le_abs_self (2 - γ - ω y₀)]
      rcases eq_or_lt_of_le hy₁_S₁.1.1 with hy₁_eq | hy_inf_lt_y₁
      · refine ⟨by dsimp [C₀]; rw [hy₁_eq]; linarith only [hd_y₁, hε_pos],
          by rw [hy₁_eq]; exact lt_of_lt_of_le (by nlinarith only [hC₁_gt1, hε_pos]) hy₁_S₁.2,
          by rw [abs_of_pos hf₀_le, hy₁_eq]; exact (hinv y₁ ⟨hy₁_S₁.1.1, hy₁_lt_y₀⟩ hy₁_S₁.2 y₀
            ⟨hy₁_lt_y₀, le_rfl⟩)⟩
      · have hf_neg_Ico : ∀ z ∈ Set.Ico y_inf y₁, f z < 0 := fun z hz ↦ by
          by_contra h0; push Not at h0
          exact absurd (csInf_le hS₁_bdd ⟨⟨hz.1, hz.2.le.trans hy₁_lt_y₀.le⟩, h0⟩)
            (not_le_of_gt hz.2)
        have hf_y₁_eq : f y₁ = 0 := by
          have hne : (𝓝[Set.Ico y_inf y₁] y₁).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
            (closure_Ico hy_inf_lt_y₁.ne ▸ ⟨hy_inf_lt_y₁.le, le_rfl⟩)
          have hy₁_Ioo := hIcc_sub_Ioo ⟨hy_inf_lt_y₁.le, hy₁_lt_y₀.le⟩
          exact le_antisymm (le_of_tendsto (hf_cont_Ioc.continuousAt
            (Ioc_mem_nhds hy₁_Ioo.1 hy₁_Ioo.2)).continuousWithinAt
            (eventually_nhdsWithin_of_forall fun z hz ↦ (hf_neg_Ico z hz).le)) hy₁_S₁.2
        exact h_absorb hy_inf_lt_y₁ hy₁_lt_y₀.le (fun z hz ↦ (eq_or_lt_of_le hz.2).elim
          (fun h ↦ h ▸ hf_y₁_eq.le) fun h ↦ (hf_neg_Ico z ⟨hz.1, h⟩).le)
          hd_y₁ (hf_neg_Ico y_inf ⟨le_rfl, hy_inf_lt_y₁⟩)
  have hy_inf_Ioo := hIcc_sub_Ioo ⟨le_rfl, hy_inf_lt_y₀.le⟩
  obtain ⟨y', hy'F, hy'_lt⟩ := h_left_step hy_inf_Ioo hy_inf_lt_y₀.le hy_inf_F.2
    h_strict_at_yinf.1 h_strict_at_yinf.2.1
    ((hf_cont_Ioc.continuousAt (Ioc_mem_nhds hy_inf_Ioo.1 hy_inf_Ioo.2)).eventually
      (gt_mem_nhds h_strict_at_yinf.2.2) |>.filter_mono nhdsWithin_le_nhds |>.mono fun _ h ↦ h.le)
  exact absurd (csInf_le hF_bdd hy'F) (not_le_of_gt hy'_lt)

/-- Strict inequality $y_f(\gamma) < \bar y_*$ between the far-field and critical sonic
points. -/
theorem farFieldSonicPoint_lt_critSonicPoint {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    farFieldSonicPoint γ < critSonicPoint γ :=
  lt_of_le_of_ne (critSonicPoint_mem_Ico hγ1 hγ2).1
    (critSonicPoint_ne_farFieldSonicPoint hγ1 hγ2).symm

/-- Sonic velocity bounds $\frac{4 - 3\gamma}{3} < \omega_0(\gamma, \bar y_*) < 2 - \gamma$ at
the critical sonic point $\bar y_*$. -/
theorem sonicOmega0_critSonicPoint_lt_two_sub_gamma {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    (4 - 3 * γ) / 3 < sonicOmega0 γ (critSonicPoint γ) ∧
      sonicOmega0 γ (critSonicPoint γ) < 2 - γ := by
  have hIco := critSonicPoint_mem_Ico hγ1 hγ2
  have hs := sonicOmega0_strictAntiOn hγ1 hγ2 ⟨hIco.1, hIco.2.le⟩
    ⟨(farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2).le, le_rfl⟩ hIco.2
  rw [sonicOmega0_friedman hγ1 hγ2, friedmanOmega_def] at hs
  exact ⟨hs, sonicOmega0_lt_two_sub_gamma hγ1 hγ2
    ⟨farFieldSonicPoint_lt_critSonicPoint hγ1 hγ2, hIco.2.le⟩⟩

/-- The global left solution at $\bar y_*$ is distinct from the explicit far-field solution. -/
theorem lphLeft_critSonicPoint_ne_farField {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    sonicOmega0 γ (critSonicPoint γ) ≠ farFieldOmega γ ∧
      (∃ y ∈ Set.Ioo 0 (critSonicPoint γ),
        lphLeftOmega γ (critSonicPoint γ) y ≠ farFieldOmega γ) ∧
      (lphLeftRho γ (critSonicPoint γ), lphLeftOmega γ (critSonicPoint γ)) ≠
        (farFieldRho γ, fun _ ↦ farFieldOmega γ) := by
  have h_om := (sonicOmega0_critSonicPoint_lt_two_sub_gamma hγ1 hγ2).2
  have hy_pos : 0 < critSonicPoint γ :=
    (farFieldSonicPoint_pos hγ1 hγ2).trans (farFieldSonicPoint_lt_critSonicPoint hγ1 hγ2)
  let y := critSonicPoint γ / 2
  have hy_Ioo : y ∈ Set.Ioo 0 (critSonicPoint γ) := ⟨half_pos hy_pos, half_lt_self hy_pos⟩
  have h_le := (monotoneOn_lphLeftOmega_critSonicPoint hγ1 hγ2 ⟨hy_Ioo.1, hy_Ioo.2.le⟩
    ⟨hy_pos, le_rfl⟩ hy_Ioo.2.le).trans_eq (lphLeftOmega_self hγ1 hγ2)
  have hy_ne : lphLeftOmega γ (critSonicPoint γ) y ≠ farFieldOmega γ := by
    rw [farFieldOmega_def]; exact (h_le.trans_lt h_om).ne
  exact ⟨by rw [farFieldOmega_def]; exact h_om.ne, ⟨y, hy_Ioo, hy_ne⟩,
    fun heq ↦ hy_ne (congrArg (fun p : (ℝ → ℝ) × (ℝ → ℝ) ↦ p.2 y) heq)⟩

/-- Concrete non-vacuity witness at $\gamma = 7/6$. -/
theorem witness_criticalSonicNotFarField :
    farFieldSonicPoint (7 / 6) < critSonicPoint (7 / 6) ∧
      (4 - 3 * (7 / 6 : ℝ)) / 3 < sonicOmega0 (7 / 6) (critSonicPoint (7 / 6)) ∧
      sonicOmega0 (7 / 6) (critSonicPoint (7 / 6)) < 2 - (7 / 6 : ℝ) ∧
      (lphLeftRho (7 / 6) (critSonicPoint (7 / 6)),
          lphLeftOmega (7 / 6) (critSonicPoint (7 / 6))) ≠
        (farFieldRho (7 / 6), fun _ ↦ farFieldOmega (7 / 6)) :=
  ⟨farFieldSonicPoint_lt_critSonicPoint (by norm_num) (by norm_num),
    (sonicOmega0_critSonicPoint_lt_two_sub_gamma (by norm_num) (by norm_num)).1,
    (sonicOmega0_critSonicPoint_lt_two_sub_gamma (by norm_num) (by norm_num)).2,
    (lphLeft_critSonicPoint_ne_farField (by norm_num) (by norm_num)).2.2⟩

end CriticalSonicNotFarField

end Papers.arxiv_2107_12056
end
