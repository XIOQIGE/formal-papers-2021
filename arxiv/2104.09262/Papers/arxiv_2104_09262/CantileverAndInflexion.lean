module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Jirásek, Emma La Malfa Ribolla,
   Martin Horák, "Efficient formulation of a geometrically nonlinear beam element",
   arXiv:2104.09262v1, https://arxiv.org/abs/2104.09262. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2104_09262.AnalyticalSolution

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Inclined-Force Cantilever Benchmark and Inflection-Point Beam Solutions

Closed-form parametric solution for an axially inextensible cantilever loaded by an arbitrarily
inclined force (Appendix A.5) and analytical solution across an inflection point (Appendix A.6,
including the inflection-point coordinate sign repair and counterexample) from Jirásek,
La Malfa Ribolla, and Horák (`arXiv:2104.09262v1`), under standard Lean axioms.

## Main declarations & source correspondence (`wileyNJD-AMA.tex`)
* Appendix A.5 (`\label{sec:examplecantilever}`, `\label{eq:ex284}`–`\label{eq:ex300}`):
  `cantileverB`, `cantileverD`, `cantileverForce`, `cantileverUa`, `cantileverWa`, `cantileverUF`,
  `cantileverUF_eq`, `cantilever_tip_rotation_zero`, `cantilever_end_displacements_eq`,
  `cantilever_axial_specialization`, `cantilever_buckling_limit`.
* Appendix A.6 (`\label{app:inflex}`, `\label{ee270a}`–`\label{ee270w}`):
  `inflexionCos`, `inflexionCos_eq`, `inflexionLegendreF_eq`, `postInflexionSeparation_eq`,
  `postInflexionEliminatedSum_eq`, `postInflexionAm_eq`, `postInflexionRotation`,
  `postInflexionRotation_of_legendreF`, `postInflexionRotation_eq_superunit`,
  `postInflexionRotation_eq_inextensibleRotationSuperunit`,
  `postInflexionRotation_ode_and_inflexion`, `repairedInflexionCoord`, `repairedInflexionCoord_eq`,
  `inflexionCoord_of_ode`, `sourceInflexionCoord`, `erratum_sourceInflexionCoord_counterexample`.

## Formalization Notes (`arXiv:2104.09262v1`)
* Appendix A.6 (`wileyNJD-AMA.tex`, lines 2366–2369) prints
  `x_in = (2 sgn κ_a / √(c_1 + A)) ((1/k) K(1/k) - F_J((φ_a + α)/2, k))`; substituting
  `\label{ee285w}` into `\label{ee270a}` yields `(2 / √(c_1 + A)) ((1/k) K(1/k) - (sgn κ_a)
  F_J((φ_a + α)/2, k))`. For `κ_a < 0` (`L = 3, EI = 1, X_ab = 1, Z_ab = 0, M_ab = 1, φ_a = 0`),
  the printed formula gives `-K(1/2) < 0` outside `[0, L]`, while the true inflection point is
  `+K(1/2) ∈ (0, 3)`.
-/

@[expose] public section

namespace Papers.arxiv_2104_09262
open _root_.Real Filter MeasureTheory Set TauCeti TauCeti.Real
open scoped Topology

private lemma real_sign_sq_of_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.sign x ^ 2 = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero x hx with h | h <;> simp [h]

private lemma cos_eq_one_sub_two_mul_sin_sq'' (x : ℝ) : cos x = 1 - 2 * sin (x / 2) ^ 2 := by
  have h1 := cos_two_mul (x / 2); have h2 := sin_sq_add_cos_sq (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h1; linarith

/-! ### Appendix A.5: Cantilever loaded by an inclined force -/

/-- Auxiliary function `B(φ)` for the inclined-force cantilever. -/
noncomputable def cantileverB (α φ : ℝ) : ℝ := legendreK (sin ((α + φ) / 2)) -
  legendreF (arcsin √((1 - cos α) / (1 - cos (α + φ)))) (sin ((α + φ) / 2))

/-- Auxiliary function `D(φ)` for the inclined-force cantilever. -/
noncomputable def cantileverD (α φ : ℝ) : ℝ :=
  legendreE (arcsin √((1 - cos α) / (1 - cos (α + φ)))) (sin ((α + φ) / 2))

/-- Applied inclined force `F = (EI / L^2) B(φ_a)^2`. -/
noncomputable def cantileverForce (EI L α φ_a : ℝ) : ℝ := (EI / L ^ 2) * cantileverB α φ_a ^ 2

/-- Left-end axial displacement `u_a = u_s(0)` of the inclined-force cantilever. -/
noncomputable def cantileverUa (L α φ_a : ℝ) : ℝ := L * (1 + cos α) -
  (L * sin α / cantileverB α φ_a) * √(2 * cos α - 2 * cos (α + φ_a)) -
  (2 * L * cos α / cantileverB α φ_a) * (legendreEc (sin ((α + φ_a) / 2)) - cantileverD α φ_a)

/-- Left-end transverse displacement `w_a = w_s(0)` of the inclined-force cantilever. -/
noncomputable def cantileverWa (L α φ_a : ℝ) : ℝ := L * sin α +
  (L * cos α / cantileverB α φ_a) * √(2 * cos α - 2 * cos (α + φ_a)) -
  (2 * L * sin α / cantileverB α φ_a) * (legendreEc (sin ((α + φ_a) / 2)) - cantileverD α φ_a)

/-- End displacement projected onto the direction of the applied force. -/
noncomputable def cantileverUF (L α φ_a : ℝ) : ℝ :=
  cantileverUa L α φ_a * cos α + cantileverWa L α φ_a * sin α

/-- Unfolding identity for `cantileverForce`. -/
theorem cantileverForce_def (EI L α φ_a : ℝ) :
    cantileverForce EI L α φ_a = (EI / L ^ 2) * cantileverB α φ_a ^ 2 := rfl

/-- Unfolding identity for `cantileverUF`. -/
theorem cantileverUF_def (L α φ_a : ℝ) :
    cantileverUF L α φ_a = cantileverUa L α φ_a * cos α + cantileverWa L α φ_a * sin α := rfl

/-- Simplified force-projected displacement `u_F = L (1 + cos α) - (2 L / B(φ_a)) (E - D)`. -/
theorem cantileverUF_eq (L α φ_a : ℝ) :
    cantileverUF L α φ_a = L * (1 + cos α) -
      (2 * L / cantileverB α φ_a) * (legendreEc (sin ((α + φ_a) / 2)) - cantileverD α φ_a) := by
  set B := cantileverB α φ_a; set E_D := legendreEc (sin ((α + φ_a) / 2)) - cantileverD α φ_a
  rw [show cantileverUF L α φ_a =
    L * (cos α + (cos α ^ 2 + sin α ^ 2)) - (2 * L / B) * E_D * (cos α ^ 2 + sin α ^ 2) by
      simp only [cantileverUF, cantileverUa, cantileverWa]; ring, cos_sq_add_sin_sq]; ring

private lemma cantilever_aux {α φ_a : ℝ} (hα : 0 ≤ α) (hφ : 0 < φ_a) (hsum : α + φ_a < π) :
    let k_tilde := sin ((α + φ_a) / 2)
    0 ≤ sin (α / 2) ∧ 0 < k_tilde ∧ k_tilde ^ 2 < 1 ∧ sin (α / 2) / k_tilde ≤ 1 ∧
      √((1 - cos α) / (1 - cos (α + φ_a))) = sin (α / 2) / k_tilde ∧
      0 < cantileverB α φ_a := by
  intro k_tilde
  have hsin0 : 0 ≤ sin (α / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have hsin_lt : sin (α / 2) < k_tilde :=
    strictMonoOn_sin ⟨by linarith [pi_pos], by linarith⟩ ⟨by linarith [pi_pos], by linarith⟩
      (by linarith)
  have hk_pos : 0 < k_tilde := lt_of_le_of_lt hsin0 hsin_lt
  have hk_lt : k_tilde < 1 := by
    simpa [sin_pi_div_two] using strictMonoOn_sin
      ⟨by linarith [pi_pos], by linarith⟩ ⟨by linarith [pi_pos], le_rfl⟩ (by linarith)
  have hk_sq : k_tilde ^ 2 < 1 := by nlinarith
  have hsqrt : √((1 - cos α) / (1 - cos (α + φ_a))) = sin (α / 2) / k_tilde := by
    rw [show (1 - cos α) / (1 - cos (α + φ_a)) = (sin (α / 2) / k_tilde) ^ 2 by
      rw [cos_eq_one_sub_two_mul_sin_sq'' α, cos_eq_one_sub_two_mul_sin_sq'' (α + φ_a)]
      change (1 - (1 - 2 * sin (α / 2) ^ 2)) / (1 - (1 - 2 * k_tilde ^ 2)) = _
      field_simp [hk_pos.ne']; ring]
    exact sqrt_sq (div_nonneg hsin0 hk_pos.le)
  refine ⟨hsin0, hk_pos, hk_sq, (div_le_one hk_pos).2 hsin_lt.le, hsqrt, ?_⟩
  rw [cantileverB, hsqrt, legendreK_def, sub_pos]
  exact strictMono_legendreF hk_sq (arcsin_lt_pi_div_two.2 ((div_lt_one hk_pos).2 hsin_lt))

/-- Positivity `0 < cantileverB α φ_a` for admissible tip rotations `0 ≤ α`, `0 < φ_a`,
`α + φ_a < π`. -/
theorem cantileverB_pos {α φ_a : ℝ} (hα : 0 ≤ α) (hφ : 0 < φ_a) (hsum : α + φ_a < π) :
    0 < cantileverB α φ_a :=
  (cantilever_aux hα hφ hsum).2.2.2.2.2

private lemma cantilever_b_eq {α φ_a L EI : ℝ} (hL : 0 < L) (hEI : 0 < EI)
    (hB : 0 < cantileverB α φ_a) :
    -√(cantileverForce EI L α φ_a / EI) = -cantileverB α φ_a / L := by
  rw [cantileverForce, show (EI / L ^ 2) * cantileverB α φ_a ^ 2 / EI =
    (cantileverB α φ_a / L) ^ 2 by field_simp [hEI.ne'], sqrt_sq (div_nonneg hB.le hL.le)]; ring

private lemma cantilever_cn_end {α φ_a : ℝ} (hα : 0 ≤ α) (hφ : 0 < φ_a) (hsum : α + φ_a < π) :
    let k_tilde := sin ((α + φ_a) / 2)
    jacobiCnExt k_tilde (legendreF (arcsin (sin (α / 2) / k_tilde)) k_tilde) =
      √(2 * cos α - 2 * cos (α + φ_a)) / (2 * k_tilde) := by
  intro k_tilde
  obtain ⟨hsin0, hk_pos, hk_sq, hdiv_le, _, _⟩ := cantilever_aux hα hφ hsum
  set ψ := arcsin (sin (α / 2) / k_tilde)
  rw [jacobiCnExt_of_sq_lt_one hk_sq, jacobiCn_def, jacobiAm_legendreF hk_sq]
  have hsq : 2 * cos α - 2 * cos (α + φ_a) = (2 * k_tilde * cos ψ) ^ 2 := by
    have hk_def : k_tilde = sin ((α + φ_a) / 2) := rfl
    have hsinψ : sin ψ = sin (α / 2) / k_tilde :=
      sin_arcsin (by linarith [div_nonneg hsin0 hk_pos.le]) hdiv_le
    have hpyth := sin_sq_add_cos_sq ψ; have hkt : k_tilde ≠ 0 := hk_pos.ne'
    rw [cos_eq_one_sub_two_mul_sin_sq'' α, cos_eq_one_sub_two_mul_sin_sq'' (α + φ_a), ← hk_def]
    have h4 : (4 : ℝ) * (1 - sin ψ ^ 2) = 4 * cos ψ ^ 2 := by linear_combination -4 * hpyth
    calc 2 * (1 - 2 * sin (α / 2) ^ 2) - 2 * (1 - 2 * k_tilde ^ 2)
        = 4 * (k_tilde ^ 2 - sin (α / 2) ^ 2) := by ring
      _ = k_tilde ^ 2 * (4 * (1 - sin ψ ^ 2)) := by rw [hsinψ]; field_simp [hkt]
      _ = (2 * k_tilde * cos ψ) ^ 2 := by rw [h4]; ring
  have hcos0 : 0 ≤ cos ψ :=
    cos_nonneg_of_neg_pi_div_two_le_of_le (neg_pi_div_two_le_arcsin _) (arcsin_le_pi_div_two _)
  rw [hsq, sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) hk_pos.le) hcos0),
    mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hk_pos.ne')]

/-- Clamped right-end rotation condition `φ(L) = 0` for `0 ≤ α, 0 < φ_a, α + φ_a < π`. -/
theorem cantilever_tip_rotation_zero {α φ_a L EI : ℝ} (hα : 0 ≤ α) (hφ : 0 < φ_a)
    (hsum : α + φ_a < π) (hL : 0 < L) (hEI : 0 < EI) :
    let k_tilde := sin ((α + φ_a) / 2)
    let a_tilde := legendreK k_tilde; let b_tilde := -√(cantileverForce EI L α φ_a / EI)
    inextensibleRotationSuperunit k_tilde a_tilde b_tilde α L = 0 := by
  intro k_tilde a_tilde b_tilde
  obtain ⟨hsin0, hk_pos, hk_sq, hdiv_le, hsqrt, hB_pos⟩ := cantilever_aux hα hφ hsum
  rw [inextensibleRotationSuperunit_def, show a_tilde + b_tilde * L =
    legendreF (arcsin (sin (α / 2) / k_tilde)) k_tilde by
      dsimp only [a_tilde, b_tilde]
      rw [cantilever_b_eq hL hEI hB_pos, cantileverB, hsqrt]; field_simp [hL.ne']; ring,
    jacobiSnExt_of_sq_lt_one hk_sq, jacobiSn_def, jacobiAm_legendreF hk_sq,
    sin_arcsin (by linarith [div_nonneg hsin0 hk_pos.le]) hdiv_le,
    mul_div_cancel₀ _ hk_pos.ne', arcsin_sin (by linarith [pi_pos]) (by linarith)]; ring

/-- Left-end displacements `u_a` and `w_a` from the superunit displacement formulas. -/
theorem cantilever_end_displacements_eq {α φ_a L EI C_u C_w : ℝ} (hα : 0 ≤ α) (hφ : 0 < φ_a)
    (hsum : α + φ_a < π) (hL : 0 < L) (hEI : 0 < EI)
    (huL : inextensibleDispUSuperunit (sin ((α + φ_a) / 2))
      (legendreK (sin ((α + φ_a) / 2))) (-√(cantileverForce EI L α φ_a / EI)) α C_u L = 0)
    (hwL : inextensibleDispWSuperunit (sin ((α + φ_a) / 2))
      (legendreK (sin ((α + φ_a) / 2))) (-√(cantileverForce EI L α φ_a / EI)) α C_w L = 0) :
    inextensibleDispUSuperunit (sin ((α + φ_a) / 2))
      (legendreK (sin ((α + φ_a) / 2))) (-√(cantileverForce EI L α φ_a / EI)) α C_u 0 =
      cantileverUa L α φ_a ∧
    inextensibleDispWSuperunit (sin ((α + φ_a) / 2))
      (legendreK (sin ((α + φ_a) / 2))) (-√(cantileverForce EI L α φ_a / EI)) α C_w 0 =
      cantileverWa L α φ_a := by
  set k_tilde := sin ((α + φ_a) / 2)
  obtain ⟨_, hk_pos, hk_sq, _, hsqrt, hB_pos⟩ := cantilever_aux hα hφ hsum
  set b_tilde := -√(cantileverForce EI L α φ_a / EI)
  have hb : b_tilde = -cantileverB α φ_a / L := cantilever_b_eq hL hEI hB_pos
  set ψ := arcsin (sin (α / 2) / k_tilde)
  have hargL : legendreK k_tilde + b_tilde * L = legendreF ψ k_tilde := by
    rw [hb, cantileverB, hsqrt]; field_simp [hL.ne']; ring
  have hcn0 : jacobiCnExt k_tilde (legendreK k_tilde + b_tilde * 0) = 0 := by
    rw [mul_zero, add_zero, jacobiCnExt_of_sq_lt_one hk_sq, jacobiCn_def,
      jacobiAm_legendreK hk_sq, cos_pi_div_two]
  have hE0 : legendreE (jacobiAmExt k_tilde (legendreK k_tilde + b_tilde * 0)) k_tilde =
      legendreEc k_tilde := by
    rw [mul_zero, add_zero, jacobiAmExt_of_sq_lt_one hk_sq, jacobiAm_legendreK hk_sq,
      legendreEc_def]
  have hEL : legendreE (jacobiAmExt k_tilde (legendreK k_tilde + b_tilde * L)) k_tilde =
      cantileverD α φ_a := by
    rw [hargL, jacobiAmExt_of_sq_lt_one hk_sq, jacobiAm_legendreF hk_sq, cantileverD, hsqrt]
  have hcnL : jacobiCnExt k_tilde (legendreK k_tilde + b_tilde * L) =
      √(2 * cos α - 2 * cos (α + φ_a)) / (2 * k_tilde) := by
    rw [hargL]; exact cantilever_cn_end hα hφ hsum
  refine ⟨?_, ?_⟩
  · rw [show inextensibleDispUSuperunit k_tilde (legendreK k_tilde) b_tilde α C_u 0 =
      inextensibleDispUSuperunit k_tilde (legendreK k_tilde) b_tilde α C_u 0 -
        inextensibleDispUSuperunit k_tilde (legendreK k_tilde) b_tilde α C_u L by
      rw [huL, sub_zero], inextensibleDispUSuperunit_def, inextensibleDispUSuperunit_def,
      cantileverUa, hcn0, hE0, hEL, hcnL, hb]
    dsimp only [k_tilde] at *; field_simp [hk_pos.ne', hB_pos.ne', hL.ne']; ring
  · rw [show inextensibleDispWSuperunit k_tilde (legendreK k_tilde) b_tilde α C_w 0 =
      inextensibleDispWSuperunit k_tilde (legendreK k_tilde) b_tilde α C_w 0 -
        inextensibleDispWSuperunit k_tilde (legendreK k_tilde) b_tilde α C_w L by
      rw [hwL, sub_zero], inextensibleDispWSuperunit_def, inextensibleDispWSuperunit_def,
      cantileverWa, hcn0, hE0, hEL, hcnL, hb]
    dsimp only [k_tilde] at *; field_simp [hk_pos.ne', hB_pos.ne', hL.ne']; ring

/-- Specialization to an axially compressed cantilever (`α = 0`, `0 < L`, `0 < φ_a < π`). -/
theorem cantilever_axial_specialization {EI L φ_a : ℝ} (hL : 0 < L) (hφ0 : 0 < φ_a)
    (hφπ : φ_a < π) :
    0 < cantileverB 0 φ_a ∧
    cantileverB 0 φ_a = legendreK (sin (φ_a / 2)) ∧ cantileverD 0 φ_a = 0 ∧
    cantileverForce EI L 0 φ_a = (EI / L ^ 2) * legendreK (sin (φ_a / 2)) ^ 2 ∧
    cantileverUa L 0 φ_a =
      2 * L * (1 - legendreEc (sin (φ_a / 2)) / legendreK (sin (φ_a / 2))) ∧
    cantileverWa L 0 φ_a = (2 * L * sin (φ_a / 2)) / legendreK (sin (φ_a / 2)) := by
  have hBpos : 0 < cantileverB 0 φ_a := cantileverB_pos le_rfl hφ0 (by linarith)
  have hB : cantileverB 0 φ_a = legendreK (sin (φ_a / 2)) := by simp [cantileverB]
  have hD : cantileverD 0 φ_a = 0 := by simp [cantileverD]
  have hsin : 0 ≤ sin (φ_a / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have hLne : L ≠ 0 := hL.ne'
  refine ⟨hBpos, hB, hD, by simp [cantileverForce, hB], ?_, ?_⟩
  · simp only [cantileverUa, cos_zero, sin_zero, mul_zero, zero_div, sub_zero, hB, hD, zero_add]
    ring
  · simp only [cantileverWa, sin_zero, cos_zero, mul_one, mul_zero, zero_div, sub_zero, zero_add,
      hB, hD]
    rw [show (2 : ℝ) - 2 * cos φ_a = (2 * sin (φ_a / 2)) ^ 2 by
      rw [cos_eq_one_sub_two_mul_sin_sq'' φ_a]; ring, sqrt_sq (by linarith)]; ring

/-- Euler buckling onset limit (`φ_a → 0⁺`) for `α = 0` and `L > 0`. -/
theorem cantilever_buckling_limit {EI L : ℝ} (hL : 0 < L) :
    Tendsto (cantileverForce EI L 0) (𝓝[>] 0) (𝓝 (EI * π ^ 2 / (4 * L ^ 2))) ∧
    Tendsto (cantileverUa L 0) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (cantileverWa L 0) (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto (fun φ : ℝ ↦ sin (φ / 2)) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_sin.comp (continuous_id.div_const 2)).tendsto 0
  have hK : Tendsto (fun φ : ℝ ↦ legendreK (sin (φ / 2))) (𝓝 0) (𝓝 (π / 2)) := by
    simpa [Function.comp_def, legendreK_zero] using
      ((continuousOn_legendreK 0 (by norm_num)).continuousAt
        ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by norm_num))).tendsto.comp hs
  have hE : Tendsto (fun φ : ℝ ↦ legendreEc (sin (φ / 2))) (𝓝 0) (𝓝 (π / 2)) := by
    simpa [Function.comp_def, legendreEc_zero] using
      continuous_legendreEc.continuousAt.tendsto.comp hs
  have hL2 : L ^ 2 ≠ 0 := (sq_pos_of_pos hL).ne'
  have hlimF : Tendsto (fun φ : ℝ ↦ (EI / L ^ 2) * legendreK (sin (φ / 2)) ^ 2)
      (𝓝 0) (𝓝 (EI * π ^ 2 / (4 * L ^ 2))) := by
    convert (hK.pow 2).const_mul (EI / L ^ 2) using 2; field_simp [hL2]; ring
  refine ⟨(hlimF.mono_left nhdsWithin_le_nhds).congr' ?_, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT pi_pos] with φ hφ
    exact (cantilever_axial_specialization (EI := EI) hL hφ.1 hφ.2).2.2.2.1.symm
  · refine ((((tendsto_const_nhds (x := (1 : ℝ))).sub (hE.div hK (by positivity))).const_mul
      (2 * L)).mono_left nhdsWithin_le_nhds).congr' ?_ |>.trans_eq (by simp [pi_ne_zero])
    filter_upwards [Ioo_mem_nhdsGT pi_pos] with φ hφ
    exact (cantilever_axial_specialization (EI := EI) hL hφ.1 hφ.2).2.2.2.2.1.symm
  · refine ((((hs.const_mul (2 * L)).div hK (by positivity))).mono_left nhdsWithin_le_nhds
      |>.congr' ?_).trans_eq (by simp)
    filter_upwards [Ioo_mem_nhdsGT pi_pos] with φ hφ
    have hspec := cantilever_axial_specialization (EI := EI) hL hφ.1 hφ.2
    exact hspec.2.2.2.2.2.symm

/-! ### Appendix A.6: Analytical solution with an inflexion point -/

/-- Cosine identity at an inflection point (`φ'(x_in) = 0`). -/
noncomputable def inflexionCos (EI X_ab Z_ab φ_a κ_a : ℝ) : ℝ :=
  cos (φ_a + forceAngle X_ab Z_ab) - (EI / (2 * forceResultant X_ab Z_ab)) * κ_a ^ 2

/-- Cosine identity at an inflection point from energy conservation. -/
theorem inflexionCos_eq {EI X_ab Z_ab : ℝ} (hEI : EI ≠ 0)
    (hF : forceResultant X_ab Z_ab ≠ 0) (φ_a κ_a φ_in : ℝ)
    (hen : inextensiblePotential EI X_ab Z_ab φ_in =
      inextensiblePotential EI X_ab Z_ab φ_a + (1 / 2 : ℝ) * κ_a ^ 2) :
    cos (φ_in + forceAngle X_ab Z_ab) = inflexionCos EI X_ab Z_ab φ_a κ_a := by
  have hX := forceResultant_mul_cos_forceAngle X_ab Z_ab
  have hZ := forceResultant_mul_sin_forceAngle X_ab Z_ab
  simp only [inextensiblePotential_def] at hen
  have h1 := congrArg (EI * ·) hen; field_simp [hEI] at h1
  rw [inflexionCos, cos_add, cos_add]
  have hnum : forceResultant X_ab Z_ab *
      (cos φ_in * cos (forceAngle X_ab Z_ab) - sin φ_in * sin (forceAngle X_ab Z_ab)) =
      forceResultant X_ab Z_ab *
        (cos φ_a * cos (forceAngle X_ab Z_ab) - sin φ_a * sin (forceAngle X_ab Z_ab)) -
        (1 / 2 : ℝ) * EI * κ_a ^ 2 := by
    calc forceResultant X_ab Z_ab *
          (cos φ_in * cos (forceAngle X_ab Z_ab) - sin φ_in * sin (forceAngle X_ab Z_ab))
        = (forceResultant X_ab Z_ab * cos (forceAngle X_ab Z_ab)) * cos φ_in -
            (forceResultant X_ab Z_ab * sin (forceAngle X_ab Z_ab)) * sin φ_in := by ring
      _ = X_ab * cos φ_in - Z_ab * sin φ_in := by rw [hX, hZ]
      _ = X_ab * cos φ_a - Z_ab * sin φ_a - (1 / 2 : ℝ) * EI * κ_a ^ 2 := by
          linear_combination -(1 / 2 : ℝ) * h1
      _ = (forceResultant X_ab Z_ab * cos (forceAngle X_ab Z_ab)) * cos φ_a -
            (forceResultant X_ab Z_ab * sin (forceAngle X_ab Z_ab)) * sin φ_a -
            (1 / 2 : ℝ) * EI * κ_a ^ 2 := by rw [hX, hZ]
      _ = _ := by ring
  calc cos φ_in * cos (forceAngle X_ab Z_ab) - sin φ_in * sin (forceAngle X_ab Z_ab)
      = (forceResultant X_ab Z_ab *
          (cos φ_in * cos (forceAngle X_ab Z_ab) - sin φ_in * sin (forceAngle X_ab Z_ab))) /
        forceResultant X_ab Z_ab := by field_simp [hF]
    _ = _ := by rw [hnum]; field_simp [hF]

/-- Elliptic integral at an inflection point: `F_J(sgn κ_a * arcsin(1/k), k)`. -/
theorem inflexionLegendreF_eq {k κ_a : ℝ} (hk : 1 < k) (hκ : κ_a ≠ 0) :
    legendreF (Real.sign κ_a * arcsin (1 / k)) k = (Real.sign κ_a / k) * legendreK (1 / k) := by
  have hk0 : 0 < k := by linarith
  have hpos : legendreF (arcsin (1 / k)) k = (1 / k) * legendreK (1 / k) := by
    have hφ_abs : |arcsin (1 / k)| ≤ arcsin (1 / k) :=
      by rw [abs_of_nonneg (arcsin_nonneg.2 (by positivity))]
    rw [legendreF_eq_inv_mul_legendreF hk hφ_abs,
      sin_arcsin (by linarith [show (0 : ℝ) < 1 / k by positivity]) ((div_le_one hk0).2 hk.le),
      mul_one_div_cancel hk0.ne', arcsin_one, legendreK_def]
  rcases lt_or_gt_of_ne hκ with hlt | hgt
  · rw [Real.sign_of_neg hlt, neg_one_mul, legendreF_neg, hpos]; ring
  · rw [Real.sign_of_pos hgt, one_mul, hpos]

private lemma uIcc_zero_fst_subset (a b : ℝ) :
    uIcc 0 a ⊆ uIcc (min 0 (min a b)) (max 0 (max a b)) := by
  have hI_eq : uIcc (min (0 : ℝ) (min a b)) (max 0 (max a b)) =
      Icc (min 0 (min a b)) (max 0 (max a b)) :=
    uIcc_of_le (le_trans (min_le_left _ _) (le_max_left _ _))
  exact uIcc_subset_uIcc
    (hI_eq ▸ ⟨min_le_left _ _, le_max_left _ _⟩)
    (hI_eq ▸ ⟨(min_le_right _ _).trans (min_le_left _ _),
      (le_max_left _ _).trans (le_max_right _ _)⟩)

private lemma uIcc_zero_snd_subset (a b : ℝ) :
    uIcc 0 b ⊆ uIcc (min 0 (min a b)) (max 0 (max a b)) := by
  have hI_eq : uIcc (min (0 : ℝ) (min a b)) (max 0 (max a b)) =
      Icc (min 0 (min a b)) (max 0 (max a b)) :=
    uIcc_of_le (le_trans (min_le_left _ _) (le_max_left _ _))
  exact uIcc_subset_uIcc
    (hI_eq ▸ ⟨min_le_left _ _, le_max_left _ _⟩)
    (hI_eq ▸ ⟨(min_le_right _ _).trans (min_le_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩)

/-- Post-inflection separation-of-variables coordinate identity on `[x_in, x]` after curvature
sign reversal `sgn φ' = -sgn κ_a`. -/
theorem postInflexionSeparation_eq {EI : ℝ} (hEI : 0 < EI)
    (X_ab Z_ab φ_a κ_a x_in x : ℝ) (hκ : κ_a ≠ 0)
    (hden : 0 < 2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2)
    (hk : 1 < ellipticModulus EI X_ab Z_ab φ_a κ_a)
    (hbound0 : |(φ_a + forceAngle X_ab Z_ab) / 2| ≤
      arcsin (1 / ellipticModulus EI X_ab Z_ab φ_a κ_a))
    {φ φ' : ℝ → ℝ}
    (hφ : ∀ t ∈ uIcc (min 0 (min x_in x)) (max 0 (max x_in x)), HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ uIcc (min 0 (min x_in x)) (max 0 (max x_in x)),
      HasDerivAt φ' (-(X_ab * sin (φ t) + Z_ab * cos (φ t)) / EI) t)
    (h0 : φ 0 = φ_a) (h0' : φ' 0 = κ_a)
    (hsign : ∀ t ∈ uIoo x_in x, 0 < (-Real.sign κ_a) * φ' t) :
    let F_ab := forceResultant X_ab Z_ab; let N_ab := leftNormalForce X_ab Z_ab φ_a
    let α := forceAngle X_ab Z_ab; let c₁ := κ_a ^ 2 + 2 * N_ab / EI
    let A := 2 * F_ab / EI; let k := ellipticModulus EI X_ab Z_ab φ_a κ_a;
    -(2 * Real.sign κ_a / √(c₁ + A)) *
      (legendreF ((φ x + α) / 2) k - legendreF ((φ x_in + α) / 2) k) = x - x_in := by
  intro F_ab N_ab α c₁ A k
  have hs : -Real.sign κ_a = 1 ∨ -Real.sign κ_a = -1 := by
    rcases Real.sign_apply_eq_of_ne_zero κ_a hκ with h | h <;> [left; right] <;> simp [h]
  have h1 := inextensibleLegendreF_sub_eq_coord hEI X_ab Z_ab φ_a κ_a x_in x (-Real.sign κ_a) hs
    hden hφ hφ' h0 h0' hsign (Or.inr ⟨hk,
      abs_half_add_forceAngle_le_arcsin hEI X_ab Z_ab φ_a κ_a x_in hden hk
        (fun t ht ↦ hφ t (uIcc_zero_fst_subset x_in x ht))
        (fun t ht ↦ hφ' t (uIcc_zero_fst_subset x_in x ht)) h0 h0' hbound0,
      abs_half_add_forceAngle_le_arcsin hEI X_ab Z_ab φ_a κ_a x hden hk
        (fun t ht ↦ hφ t (uIcc_zero_snd_subset x_in x ht))
        (fun t ht ↦ hφ' t (uIcc_zero_snd_subset x_in x ht)) h0 h0' hbound0⟩)
  dsimp only at h1
  rwa [show 2 * (-Real.sign κ_a) / √(c₁ + A) = -(2 * Real.sign κ_a / √(c₁ + A)) by ring] at h1

/-- Eliminated sum identity combining pre-inflection (`0..x_in`) and post-inflection (`x_in..x`)
separation relations to express `x` without `x_in`. -/
theorem postInflexionEliminatedSum_eq {EI : ℝ} (hEI : 0 < EI)
    (X_ab Z_ab φ_a κ_a x_in x : ℝ) (hκ : κ_a ≠ 0)
    (hden : 0 < 2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2)
    (hk : 1 < ellipticModulus EI X_ab Z_ab φ_a κ_a)
    (hbound0 : |(φ_a + forceAngle X_ab Z_ab) / 2| ≤
      arcsin (1 / ellipticModulus EI X_ab Z_ab φ_a κ_a))
    {φ φ' : ℝ → ℝ}
    (hφ : ∀ t ∈ uIcc (min 0 (min x_in x)) (max 0 (max x_in x)), HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ uIcc (min 0 (min x_in x)) (max 0 (max x_in x)),
      HasDerivAt φ' (-(X_ab * sin (φ t) + Z_ab * cos (φ t)) / EI) t)
    (h0 : φ 0 = φ_a) (h0' : φ' 0 = κ_a)
    (hsign1 : ∀ t ∈ uIoo 0 x_in, 0 < Real.sign κ_a * φ' t)
    (hsign2 : ∀ t ∈ uIoo x_in x, 0 < (-Real.sign κ_a) * φ' t) :
    let F_ab := forceResultant X_ab Z_ab; let N_ab := leftNormalForce X_ab Z_ab φ_a
    let α := forceAngle X_ab Z_ab; let c₁ := κ_a ^ 2 + 2 * N_ab / EI
    let A := 2 * F_ab / EI; let k := ellipticModulus EI X_ab Z_ab φ_a κ_a
    (2 * Real.sign κ_a / √(c₁ + A)) * (2 * legendreF ((φ x_in + α) / 2) k -
      legendreF ((φ x + α) / 2) k - legendreF ((φ_a + α) / 2) k) = x := by
  intro F_ab N_ab α c₁ A k
  have h1 := inextensibleLegendreF_eq_coord hEI X_ab Z_ab φ_a κ_a x_in hκ hden
    (fun t ht ↦ hφ t (uIcc_zero_fst_subset x_in x ht))
    (fun t ht ↦ hφ' t (uIcc_zero_fst_subset x_in x ht)) h0 h0' hsign1 (Or.inr ⟨hk, hbound0⟩)
  have h2 := postInflexionSeparation_eq hEI X_ab Z_ab φ_a κ_a x_in x hκ hden hk hbound0 hφ hφ'
    h0 h0' hsign2
  dsimp only at h1 h2; linear_combination h1 + h2

/-- Post-inflection analytical rotation formula for `x ∈ [x_in, L]`. -/
noncomputable def postInflexionRotation (k φ_a κ_a α c₁ A x : ℝ) : ℝ :=
  2 * jacobiAmExt k ((2 * Real.sign κ_a / k) * legendreK (1 / k) - legendreF ((φ_a + α) / 2) k -
    Real.sign κ_a * (√(c₁ + A) / 2) * x) - α

private lemma c1_add_A_pos'' {EI : ℝ} (hEI : 0 < EI) (X_ab Z_ab φ_a κ_a : ℝ)
    (hden : 0 < 2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2) :
    0 < (κ_a ^ 2 + 2 * leftNormalForce X_ab Z_ab φ_a / EI) + 2 * forceResultant X_ab Z_ab / EI := by
  rw [show (κ_a ^ 2 + 2 * leftNormalForce X_ab Z_ab φ_a / EI) + 2 * forceResultant X_ab Z_ab / EI
    = (2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2) / EI by
      field_simp; ring]
  exact div_pos hden hEI

private lemma inflexionHalfAngle_eq {EI : ℝ} (hEI : 0 < EI)
    (X_ab Z_ab φ_a κ_a x_in : ℝ) (hκ : κ_a ≠ 0) (hx_in : 0 < x_in)
    (hden : 0 < 2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2)
    (hk : 1 < ellipticModulus EI X_ab Z_ab φ_a κ_a)
    (hbound0 : |(φ_a + forceAngle X_ab Z_ab) / 2| ≤
      arcsin (1 / ellipticModulus EI X_ab Z_ab φ_a κ_a))
    {φ φ' : ℝ → ℝ} (hφ : ∀ t ∈ uIcc 0 x_in, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ uIcc 0 x_in, HasDerivAt φ' (-(X_ab * sin (φ t) + Z_ab * cos (φ t)) / EI) t)
    (h0 : φ 0 = φ_a) (h0' : φ' 0 = κ_a) (hφ'_in : φ' x_in = 0)
    (hsign1 : ∀ t ∈ uIoo 0 x_in, 0 < Real.sign κ_a * φ' t) :
    (φ x_in + forceAngle X_ab Z_ab) / 2 =
      Real.sign κ_a * arcsin (1 / ellipticModulus EI X_ab Z_ab φ_a κ_a) := by
  set α := forceAngle X_ab Z_ab
  set k := ellipticModulus EI X_ab Z_ab φ_a κ_a
  have hk0 : 0 < k := by linarith
  have hcA := c1_add_A_pos'' hEI X_ab Z_ab φ_a κ_a hden
  have hfi := firstIntegral_inextensible hEI X_ab Z_ab φ_a κ_a x_in hden hφ hφ' h0 h0'
  dsimp only at hfi
  rw [hφ'_in, sq, mul_zero] at hfi
  have h1m : 1 - k ^ 2 * sin ((φ x_in + α) / 2) ^ 2 = 0 := by
    nlinarith [hfi.symm]
  have hsin_sq : sin ((φ x_in + α) / 2) ^ 2 = (1 / k) ^ 2 := by
    have hmul : k ^ 2 * sin ((φ x_in + α) / 2) ^ 2 = 1 := by linarith
    field_simp [hk0.ne']; linarith
  have hsin_abs : |sin ((φ x_in + α) / 2)| = 1 / k := by
    rw [← sqrt_sq_eq_abs, hsin_sq, sqrt_sq (div_nonneg zero_le_one hk0.le)]
  have habs_le := abs_half_add_forceAngle_le_arcsin hEI X_ab Z_ab φ_a κ_a x_in hden hk hφ hφ'
    h0 h0' hbound0
  have harc_lt : arcsin (1 / k) < π / 2 := arcsin_lt_pi_div_two.2 ((div_lt_one hk0).2 hk)
  have hu_pi : |(φ x_in + α) / 2| ≤ π / 2 := habs_le.trans harc_lt.le
  have harc_sin : arcsin (sin ((φ x_in + α) / 2)) = (φ x_in + α) / 2 :=
    arcsin_sin (neg_le_of_abs_le hu_pi) (le_of_abs_le hu_pi)
  have hcont_φ : ContinuousOn φ (Icc 0 x_in) := fun t ht ↦
    (hφ t (uIcc_of_le hx_in.le ▸ ht)).continuousAt.continuousWithinAt
  rcases eq_or_eq_neg_of_abs_eq hsin_abs with hpos | hneg
  · have hu_eq : (φ x_in + α) / 2 = arcsin (1 / k) := by rw [← harc_sin, hpos]
    rcases lt_or_gt_of_ne hκ with hκ_neg | hκ_pos
    · exfalso
      have hderiv_neg : ∀ t ∈ interior (Icc 0 x_in), deriv φ t < 0 := fun t ht ↦ by
        rw [interior_Icc] at ht
        have ht' : t ∈ uIoo 0 x_in := uIoo_of_lt hx_in ▸ ht
        have hdt := (hφ t (uIoo_subset_uIcc_self ht')).deriv
        have hs := hsign1 t ht'
        rw [Real.sign_of_neg hκ_neg, neg_one_mul, neg_pos] at hs
        rwa [hdt]
      have hanti := strictAntiOn_of_deriv_neg (convex_Icc 0 x_in) hcont_φ hderiv_neg
      have hlt : φ x_in < φ 0 := hanti (left_mem_Icc.2 hx_in.le) (right_mem_Icc.2 hx_in.le) hx_in
      have h0_le := (abs_le.1 hbound0).2
      rw [← h0] at h0_le
      linarith
    · rw [Real.sign_of_pos hκ_pos, one_mul, hu_eq]
  · have hu_eq : (φ x_in + α) / 2 = -arcsin (1 / k) := by
      rw [← harc_sin, hneg, arcsin_neg]
    rcases lt_or_gt_of_ne hκ with hκ_neg | hκ_pos
    · rw [Real.sign_of_neg hκ_neg, neg_one_mul, hu_eq]
    · exfalso
      have hderiv_pos : ∀ t ∈ interior (Icc 0 x_in), 0 < deriv φ t := fun t ht ↦ by
        rw [interior_Icc] at ht
        have ht' : t ∈ uIoo 0 x_in := uIoo_of_lt hx_in ▸ ht
        have hdt := (hφ t (uIoo_subset_uIcc_self ht')).deriv
        have hs := hsign1 t ht'
        rw [Real.sign_of_pos hκ_pos, one_mul] at hs
        rwa [hdt]
      have hmono := strictMonoOn_of_deriv_pos (convex_Icc 0 x_in) hcont_φ hderiv_pos
      have hlt : φ 0 < φ x_in := hmono (left_mem_Icc.2 hx_in.le) (right_mem_Icc.2 hx_in.le) hx_in
      have h0_ge := (abs_le.1 hbound0).1
      rw [← h0] at h0_ge
      linarith

/-- Post-inflection Jacobi-amplitude inversion in terms of `φ(x_in)` before substituting
`F_J((φ_in + α)/2, k)`. -/
theorem postInflexionAm_eq {EI : ℝ} (hEI : 0 < EI)
    (X_ab Z_ab φ_a κ_a x_in x : ℝ) (hκ : κ_a ≠ 0)
    (hden : 0 < 2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2)
    (hk : 1 < ellipticModulus EI X_ab Z_ab φ_a κ_a)
    (hbound0 : |(φ_a + forceAngle X_ab Z_ab) / 2| ≤
      arcsin (1 / ellipticModulus EI X_ab Z_ab φ_a κ_a))
    {φ φ' : ℝ → ℝ}
    (hφ : ∀ t ∈ uIcc (min 0 (min x_in x)) (max 0 (max x_in x)), HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ uIcc (min 0 (min x_in x)) (max 0 (max x_in x)),
      HasDerivAt φ' (-(X_ab * sin (φ t) + Z_ab * cos (φ t)) / EI) t)
    (h0 : φ 0 = φ_a) (h0' : φ' 0 = κ_a)
    (hsign1 : ∀ t ∈ uIoo 0 x_in, 0 < Real.sign κ_a * φ' t)
    (hsign2 : ∀ t ∈ uIoo x_in x, 0 < (-Real.sign κ_a) * φ' t) :
    let F_ab := forceResultant X_ab Z_ab; let N_ab := leftNormalForce X_ab Z_ab φ_a
    let α := forceAngle X_ab Z_ab; let c₁ := κ_a ^ 2 + 2 * N_ab / EI
    let A := 2 * F_ab / EI; let k := ellipticModulus EI X_ab Z_ab φ_a κ_a
    φ x = 2 * jacobiAmExt k (2 * legendreF ((φ x_in + α) / 2) k - legendreF ((φ_a + α) / 2) k -
      Real.sign κ_a * (√(c₁ + A) / 2) * x) - α := by
  intro F_ab N_ab α c₁ A k
  have hcA : 0 < c₁ + A := c1_add_A_pos'' hEI X_ab Z_ab φ_a κ_a hden
  have hsum := postInflexionEliminatedSum_eq hEI X_ab Z_ab φ_a κ_a x_in x hκ hden hk hbound0
    hφ hφ' h0 h0' hsign1 hsign2
  dsimp only at hsum
  have h1 : (√(c₁ + A) / 2 * Real.sign κ_a) * (2 * Real.sign κ_a / √(c₁ + A)) = 1 := by
    rw [show (√(c₁ + A) / 2 * Real.sign κ_a) * (2 * Real.sign κ_a / √(c₁ + A)) =
        (√(c₁ + A) / √(c₁ + A)) * Real.sign κ_a ^ 2 by ring,
      div_self (sqrt_pos.2 hcA).ne', real_sign_sq_of_ne_zero hκ, mul_one]
  have hmul := congrArg ((√(c₁ + A) / 2 * Real.sign κ_a) * ·) hsum
  rw [← mul_assoc, h1, one_mul] at hmul
  have hF_eq : legendreF ((φ x + α) / 2) k = 2 * legendreF ((φ x_in + α) / 2) k -
      legendreF ((φ_a + α) / 2) k - Real.sign κ_a * (√(c₁ + A) / 2) * x := by linarith
  have ham := jacobiAmExt_legendreF hk
    (abs_half_add_forceAngle_le_arcsin hEI X_ab Z_ab φ_a κ_a x hden hk
      (fun t ht ↦ hφ t (uIcc_zero_snd_subset x_in x ht))
      (fun t ht ↦ hφ' t (uIcc_zero_snd_subset x_in x ht)) h0 h0' hbound0)
  rw [← hF_eq, ham]; ring

/-- Closed-form post-inflection rotation `φ(x) = postInflexionRotation k φ_a κ_a α c₁ A x` on
`[x_in, L]` obtained by deriving `(φ x_in + α) / 2 = sgn κ_a arcsin(1/k)` from `φ'(x_in) = 0`. -/
theorem postInflexionRotation_of_legendreF {EI : ℝ} (hEI : 0 < EI)
    (X_ab Z_ab φ_a κ_a x_in x : ℝ) (hκ : κ_a ≠ 0) (hx_in : 0 < x_in)
    (hden : 0 < 2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2)
    (hk : 1 < ellipticModulus EI X_ab Z_ab φ_a κ_a)
    (hbound0 : |(φ_a + forceAngle X_ab Z_ab) / 2| ≤
      arcsin (1 / ellipticModulus EI X_ab Z_ab φ_a κ_a))
    {φ φ' : ℝ → ℝ}
    (hφ : ∀ t ∈ uIcc (min 0 (min x_in x)) (max 0 (max x_in x)), HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ uIcc (min 0 (min x_in x)) (max 0 (max x_in x)),
      HasDerivAt φ' (-(X_ab * sin (φ t) + Z_ab * cos (φ t)) / EI) t)
    (h0 : φ 0 = φ_a) (h0' : φ' 0 = κ_a) (hφ'_in : φ' x_in = 0)
    (hsign1 : ∀ t ∈ uIoo 0 x_in, 0 < Real.sign κ_a * φ' t)
    (hsign2 : ∀ t ∈ uIoo x_in x, 0 < (-Real.sign κ_a) * φ' t) :
    let F_ab := forceResultant X_ab Z_ab; let N_ab := leftNormalForce X_ab Z_ab φ_a
    let α := forceAngle X_ab Z_ab; let c₁ := κ_a ^ 2 + 2 * N_ab / EI
    let A := 2 * F_ab / EI; let k := ellipticModulus EI X_ab Z_ab φ_a κ_a
    φ x = postInflexionRotation k φ_a κ_a α c₁ A x := by
  intro F_ab N_ab α c₁ A k
  have hφ_in := inflexionHalfAngle_eq hEI X_ab Z_ab φ_a κ_a x_in hκ hx_in hden hk hbound0
    (fun t ht ↦ hφ t (uIcc_zero_fst_subset x_in x ht))
    (fun t ht ↦ hφ' t (uIcc_zero_fst_subset x_in x ht)) h0 h0' hφ'_in hsign1
  have ham := postInflexionAm_eq hEI X_ab Z_ab φ_a κ_a x_in x hκ hden hk hbound0 hφ hφ' h0 h0'
    hsign1 hsign2
  dsimp only at ham
  rw [ham, hφ_in, inflexionLegendreF_eq hk hκ, postInflexionRotation, show 2 * (Real.sign κ_a / k *
    legendreK (1 / k)) = (2 * Real.sign κ_a / k) * legendreK (1 / k) by ring]

/-- Reciprocal-modulus form of `postInflexionRotation` for `k > 1`. -/
theorem postInflexionRotation_eq_superunit {k : ℝ} (hk : 1 < k) (φ_a κ_a α c₁ A x : ℝ) :
    postInflexionRotation k φ_a κ_a α c₁ A x =
      2 * arcsin ((1 / k) * jacobiSnExt (1 / k)
        (2 * Real.sign κ_a * legendreK (1 / k) - k * legendreF ((φ_a + α) / 2) k -
          Real.sign κ_a * k * (√(c₁ + A) / 2) * x)) - α := by
  have hk0 : 0 < k := by linarith
  have hk2 : 1 < k ^ 2 := by nlinarith
  rw [postInflexionRotation, jacobiAmExt_of_one_lt_sq hk2,
    jacobiSnExt_of_sq_lt_one (by rw [one_div, inv_pow]; exact inv_lt_one_of_one_lt₀ hk2), one_div]
  congr 3; field_simp [hk0.ne']

/-- Exact equivalence of `postInflexionRotation` and `inextensibleRotationSuperunit` on all `ℝ`:
`postInflexionRotation k φ_a κ_a α c₁ A x = inextensibleRotationSuperunit (1/k) (k*a) (k*b) α x`
by `sn(2 K - w, k̃) = sn(w, k̃)` and `sn(-2 K - w, k̃) = sn(w, k̃)`. -/
theorem postInflexionRotation_eq_inextensibleRotationSuperunit {k : ℝ} (hk : 1 < k)
    {κ_a : ℝ} (hκ : κ_a ≠ 0) (φ_a α c₁ A x : ℝ) :
    postInflexionRotation k φ_a κ_a α c₁ A x =
      inextensibleRotationSuperunit (1 / k) (k * subunitInitA φ_a α k)
        (k * subunitRateB c₁ A κ_a) α x := by
  have hk0 : 0 < k := by linarith
  have hkinv : (1 / k) ^ 2 < 1 := by
    rw [one_div, inv_pow]; exact inv_lt_one_of_one_lt₀ (by nlinarith)
  rw [postInflexionRotation_eq_superunit hk, inextensibleRotationSuperunit_def,
    subunitInitA_def, subunitRateB_def]
  set k_tilde := 1 / k
  set w := k * legendreF ((φ_a + α) / 2) k + k * (√(c₁ + A) / 2 * Real.sign κ_a) * x
  change 2 * arcsin (k_tilde * jacobiSnExt k_tilde (2 * Real.sign κ_a * legendreK k_tilde -
      k * legendreF ((φ_a + α) / 2) k - Real.sign κ_a * k * (√(c₁ + A) / 2) * x)) - α =
    2 * arcsin (k_tilde * jacobiSnExt k_tilde w) - α
  have hsn : jacobiSnExt k_tilde (2 * Real.sign κ_a * legendreK k_tilde -
      k * legendreF ((φ_a + α) / 2) k - Real.sign κ_a * k * (√(c₁ + A) / 2) * x) =
      jacobiSnExt k_tilde w := by
    rw [jacobiSnExt_of_sq_lt_one hkinv, jacobiSnExt_of_sq_lt_one hkinv]
    rcases Real.sign_apply_eq_of_ne_zero κ_a hκ with hs | hs
    · rw [hs]
      have harg : 2 * (-1 : ℝ) * legendreK k_tilde - k * legendreF ((φ_a + α) / 2) k -
          (-1) * k * (√(c₁ + A) / 2) * x = -(w + 2 * legendreK k_tilde) := by
        dsimp only [w]; rw [hs]; ring
      rw [harg, jacobiSn_neg, (jacobiSn_antiperiodic hkinv) w, neg_neg]
    · rw [hs]
      have harg : 2 * (1 : ℝ) * legendreK k_tilde - k * legendreF ((φ_a + α) / 2) k -
          1 * k * (√(c₁ + A) / 2) * x = (-w) + 2 * legendreK k_tilde := by
        dsimp only [w]; rw [hs]; ring
      rw [harg, (jacobiSn_antiperiodic hkinv) (-w), jacobiSn_neg, neg_neg]
  rw [hsn]

/-- Repaired inflection-point coordinate `x_in` obtained by substituting the turning-point integral
into the pre-inflection separation identity. -/
noncomputable def repairedInflexionCoord (k φ_a α c₁ A κ_a : ℝ) : ℝ :=
  (2 / √(c₁ + A)) * ((1 / k) * legendreK (1 / k) - Real.sign κ_a * legendreF ((φ_a + α) / 2) k)

/-- Global ODE satisfaction, continuity at `x_in`, and inflection condition `φ'(x_in) = 0` for
`postInflexionRotation` on `ℝ`. -/
theorem postInflexionRotation_ode_and_inflexion {EI X_ab Z_ab φ_a κ_a : ℝ}
    (hEI : 0 < EI) (hκ : κ_a ≠ 0)
    (hden : 0 < 2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2)
    (hk : 1 < ellipticModulus EI X_ab Z_ab φ_a κ_a) :
    let F_ab := forceResultant X_ab Z_ab; let N_ab := leftNormalForce X_ab Z_ab φ_a
    let α := forceAngle X_ab Z_ab; let c₁ := κ_a ^ 2 + 2 * N_ab / EI
    let A := 2 * F_ab / EI; let k := ellipticModulus EI X_ab Z_ab φ_a κ_a
    let a := subunitInitA φ_a α k; let b := subunitRateB c₁ A κ_a
    let x_in := repairedInflexionCoord k φ_a α c₁ A κ_a
    let φ : ℝ → ℝ := postInflexionRotation k φ_a κ_a α c₁ A
    (∀ x : ℝ, EI * deriv (deriv φ) x + X_ab * sin (φ x) + Z_ab * cos (φ x) = 0) ∧
      φ x_in = inextensibleRotationSubunit k a b α x_in ∧
      deriv φ x_in = 0 := by
  intro F_ab N_ab α c₁ A k a b x_in φ
  have hcA : 0 < c₁ + A := c1_add_A_pos'' hEI X_ab Z_ab φ_a κ_a hden
  have hk0 : 0 < k := by linarith
  have hkinv : (1 / k) ^ 2 < 1 := by
    rw [one_div, inv_pow]; exact inv_lt_one_of_one_lt₀ (by nlinarith)
  have hφ_eq : φ = inextensibleRotationSuperunit (1 / k) (k * a) (k * b) α := funext fun x ↦
    postInflexionRotation_eq_inextensibleRotationSuperunit hk hκ φ_a α c₁ A x
  have hd1 : ∀ x : ℝ, HasDerivAt φ
      (2 * (k * b) * (1 / k) * jacobiCnExt (1 / k) (k * a + (k * b) * x)) x := fun x ↦ by
    rw [hφ_eq]; exact hasDerivAt_inextensibleRotationSuperunit hkinv (k * a) (k * b) α x
  have hd2 : ∀ x : ℝ, deriv φ x =
      2 * (k * b) * (1 / k) * jacobiCnExt (1 / k) (k * a + (k * b) * x) :=
    fun x ↦ (hd1 x).deriv
  have hF_pos : 0 < F_ab := by
    by_contra hle; push Not at hle
    have hF0 : F_ab = 0 := le_antisymm hle (sqrt_nonneg _)
    have hk_eq : k = √(4 * F_ab / (2 * (F_ab + N_ab) + EI * κ_a ^ 2)) := ellipticModulus_def ..
    rw [hF0, mul_zero, zero_div, sqrt_zero] at hk_eq; linarith
  have hbt : (k * b) ^ 2 = F_ab / EI := by
    have htb := superunit_tildeB_eq hEI X_ab Z_ab φ_a κ_a hden
    dsimp only at htb; change k * b = √(F_ab / EI) * Real.sign κ_a at htb
    rw [htb, mul_pow, sq_sqrt (div_nonneg hF_pos.le hEI.le), real_sign_sq_of_ne_zero hκ, mul_one]
  refine ⟨fun x ↦ ?_, ?_, ?_⟩
  · have hd2_fn : deriv φ = fun t ↦
        2 * (k * b) * (1 / k) * jacobiCnExt (1 / k) (k * a + (k * b) * t) := funext hd2
    have hdd : HasDerivAt (deriv φ)
        (-(k * b) ^ 2 * sin (inextensibleRotationSuperunit (1 / k) (k * a) (k * b) α x + α)) x := by
      rw [hd2_fn]; exact hasDerivAt_snd_inextensibleRotationSuperunit hkinv (k * a) (k * b) α x
    have hode := inextensibleRotationSuperunit_ode hEI X_ab Z_ab (1 / k) (k * a) (k * b) x hbt
    dsimp only at hode; rw [hdd.deriv, hφ_eq]; exact hode
  · rw [hφ_eq, inextensibleRotationSuperunit_eq_subunit hk]
  · have harg : k * a + (k * b) * x_in = Real.sign κ_a * legendreK (1 / k) := by
      dsimp only [a, b, x_in, repairedInflexionCoord]
      rw [subunitInitA_def, subunitRateB_def]
      have hs_sq : Real.sign κ_a ^ 2 = 1 := real_sign_sq_of_ne_zero hκ
      have hsq_cA : √(c₁ + A) ≠ 0 := (sqrt_pos.2 hcA).ne'
      calc k * legendreF ((φ_a + α) / 2) k + (k * (√(c₁ + A) / 2 * Real.sign κ_a)) *
            ((2 / √(c₁ + A)) * ((1 / k) * legendreK (1 / k) -
              Real.sign κ_a * legendreF ((φ_a + α) / 2) k))
          = k * legendreF ((φ_a + α) / 2) k + (√(c₁ + A) / √(c₁ + A)) * Real.sign κ_a *
              (k * (1 / k)) * legendreK (1 / k) - k * (√(c₁ + A) / √(c₁ + A)) * Real.sign κ_a ^ 2
              * legendreF ((φ_a + α) / 2) k := by ring
        _ = Real.sign κ_a * legendreK (1 / k) := by
          rw [div_self hsq_cA, mul_one_div_cancel hk0.ne', hs_sq]; ring
    rw [hd2, harg, jacobiCnExt_of_sq_lt_one hkinv]
    rcases Real.sign_apply_eq_of_ne_zero κ_a hκ with hs | hs
    · rw [hs, neg_one_mul, jacobiCn_neg, jacobiCn_legendreK hkinv]; ring
    · rw [hs, one_mul, jacobiCn_legendreK hkinv]; ring

/-- Algebraic formula for `repairedInflexionCoord` from `1 < k` and `κ_a ≠ 0`. -/
theorem repairedInflexionCoord_eq {k φ_a α c₁ A κ_a : ℝ} (hk : 1 < k) (hκ : κ_a ≠ 0) :
    (2 * Real.sign κ_a / √(c₁ + A)) *
      (legendreF (Real.sign κ_a * arcsin (1 / k)) k - legendreF ((φ_a + α) / 2) k) =
      repairedInflexionCoord k φ_a α c₁ A κ_a := by
  rw [inflexionLegendreF_eq hk hκ, show (2 * Real.sign κ_a / √(c₁ + A)) *
    ((Real.sign κ_a / k) * legendreK (1 / k) - legendreF ((φ_a + α) / 2) k) =
    (2 / √(c₁ + A)) * (Real.sign κ_a ^ 2 * ((1 / k) * legendreK (1 / k)) -
      Real.sign κ_a * legendreF ((φ_a + α) / 2) k) by ring,
    real_sign_sq_of_ne_zero hκ, one_mul, repairedInflexionCoord]

/-- Derivation of `x_in = repairedInflexionCoord k φ_a α c₁ A κ_a` directly from an inextensible
beam ODE trajectory on `uIcc 0 x_in` reaching an inflection point `φ'(x_in) = 0`. -/
theorem inflexionCoord_of_ode {EI : ℝ} (hEI : 0 < EI)
    (X_ab Z_ab φ_a κ_a x_in : ℝ) (hκ : κ_a ≠ 0) (hx_in : 0 < x_in)
    (hden : 0 < 2 * (forceResultant X_ab Z_ab + leftNormalForce X_ab Z_ab φ_a) + EI * κ_a ^ 2)
    (hk : 1 < ellipticModulus EI X_ab Z_ab φ_a κ_a)
    (hbound0 : |(φ_a + forceAngle X_ab Z_ab) / 2| ≤
      arcsin (1 / ellipticModulus EI X_ab Z_ab φ_a κ_a))
    {φ φ' : ℝ → ℝ} (hφ : ∀ t ∈ uIcc 0 x_in, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ uIcc 0 x_in, HasDerivAt φ' (-(X_ab * sin (φ t) + Z_ab * cos (φ t)) / EI) t)
    (h0 : φ 0 = φ_a) (h0' : φ' 0 = κ_a) (hφ'_in : φ' x_in = 0)
    (hsign : ∀ t ∈ uIoo 0 x_in, 0 < Real.sign κ_a * φ' t) :
    let F_ab := forceResultant X_ab Z_ab; let N_ab := leftNormalForce X_ab Z_ab φ_a
    let α := forceAngle X_ab Z_ab; let c₁ := κ_a ^ 2 + 2 * N_ab / EI
    let A := 2 * F_ab / EI; let k := ellipticModulus EI X_ab Z_ab φ_a κ_a
    x_in = repairedInflexionCoord k φ_a α c₁ A κ_a := by
  intro F_ab N_ab α c₁ A k
  have hφ_in := inflexionHalfAngle_eq hEI X_ab Z_ab φ_a κ_a x_in hκ hx_in hden hk hbound0
    hφ hφ' h0 h0' hφ'_in hsign
  have h1 := inextensibleLegendreF_eq_coord hEI X_ab Z_ab φ_a κ_a x_in hκ hden hφ hφ' h0 h0'
    hsign (Or.inr ⟨hk, hbound0⟩)
  dsimp only at h1; rw [← h1, hφ_in]; exact repairedInflexionCoord_eq hk hκ

/-- Inflection-point coordinate printed in Appendix A.6 (`wileyNJD-AMA.tex`, lines 2366–2369). -/
noncomputable def sourceInflexionCoord (k φ_a α c₁ A κ_a : ℝ) : ℝ :=
  (2 * Real.sign κ_a / √(c₁ + A)) * ((1 / k) * legendreK (1 / k) - legendreF ((φ_a + α) / 2) k)

/-- Counterexample to Appendix A.6 (`wileyNJD-AMA.tex`, lines 2366–2369): for `L = 3, EI = 1,
X_ab = 1, Z_ab = 0, φ_a = 0, κ_a = -1`, `φ(x) = 2 am_ext(2, -x/2)` has inflection point
`x_in = K(1/2) ∈ (0, 3)` (`repairedInflexionCoord`), whereas `sourceInflexionCoord = -K(1/2)`. -/
theorem erratum_sourceInflexionCoord_counterexample :
    let EI : ℝ := 1; let X_ab : ℝ := 1; let Z_ab : ℝ := 0; let L : ℝ := 3
    let φ_a : ℝ := 0; let κ_a : ℝ := -1
    let F_ab := forceResultant X_ab Z_ab; let N_ab := leftNormalForce X_ab Z_ab φ_a
    let α := forceAngle X_ab Z_ab; let c₁ := κ_a ^ 2 + 2 * N_ab / EI; let A := 2 * F_ab / EI
    let k := ellipticModulus EI X_ab Z_ab φ_a κ_a
    let φ : ℝ → ℝ := fun x ↦ 2 * jacobiAmExt k (-x / 2)
    let φ' : ℝ → ℝ := fun x ↦ -jacobiDnExt k (-x / 2); let x_in : ℝ := legendreK (1 / 2)
    φ 0 = φ_a ∧ φ' 0 = κ_a ∧
      (∀ x : ℝ, HasDerivAt φ (φ' x) x) ∧
      (∀ x : ℝ, HasDerivAt φ' (-(X_ab * sin (φ x) + Z_ab * cos (φ x)) / EI) x) ∧
      0 < x_in ∧ x_in < L ∧ φ' x_in = 0 ∧
      repairedInflexionCoord k φ_a α c₁ A κ_a = x_in ∧
      sourceInflexionCoord k φ_a α c₁ A κ_a = -x_in ∧
      sourceInflexionCoord k φ_a α c₁ A κ_a ≠ x_in := by
  intro EI X_ab Z_ab L φ_a κ_a F_ab N_ab α c₁ A k φ φ' x_in
  have hF : forceResultant X_ab Z_ab = 1 := by rw [forceResultant_def]; simp [X_ab, Z_ab]
  have hα : α = 0 := by
    dsimp only [α, Z_ab]; rw [forceAngle_of_pos zero_lt_one, zero_div, arctan_zero]
  have hN : leftNormalForce X_ab Z_ab φ_a = -1 := by
    rw [leftNormalForce_def]; simp [X_ab, Z_ab, φ_a]
  have hcA : c₁ + A = 1 := by simp [c₁, A, F_ab, N_ab, hF, hN, EI, κ_a]
  have hk : k = 2 := by
    dsimp only [k]; rw [ellipticModulus_def, hF, hN,
      show (4 : ℝ) * 1 / (2 * (1 + -1) + 1 * (-1) ^ 2) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hkinv : ((1 / 2 : ℝ)) ^ 2 < 1 := by norm_num
  have hsrc : sourceInflexionCoord k φ_a α c₁ A κ_a = -x_in := by
    simp [sourceInflexionCoord, hk, hcA, φ_a, hα, κ_a, x_in,
      Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)]
  refine ⟨by simp [φ, hk, jacobiAmExt_of_one_lt_sq (by norm_num : (1 : ℝ) < 2 ^ 2), φ_a],
    by simp [φ', hk, jacobiDnExt_of_one_lt_sq (by norm_num : (1 : ℝ) < 2 ^ 2), κ_a],
    fun x ↦ ?_, fun x ↦ ?_, legendreK_pos hkinv, ?_, ?_,
    by simp [repairedInflexionCoord, hk, hcA, φ_a, hα, κ_a, x_in], hsrc,
    by rw [hsrc]; linarith [legendreK_pos hkinv]⟩
  · have h1 := ((hasDerivAt_jacobiAmExt k (-x / 2)).comp x
      ((hasDerivAt_neg x).div_const (2 : ℝ))).const_mul 2
    exact h1.congr_deriv (by dsimp only [φ']; ring)
  · have h2 := ((hasDerivAt_jacobiDnExt k (-x / 2)).comp x
      ((hasDerivAt_neg x).div_const (2 : ℝ))).neg
    refine h2.congr_deriv ?_
    dsimp only [φ, X_ab, Z_ab, EI]; rw [hk, sin_two_mul, sin_jacobiAmExt, cos_jacobiAmExt]; ring
  · have hsq3 : (3 / 2 : ℝ) < √3 := lt_sqrt_of_sq_lt (by norm_num)
    have hsq : √(1 - (1 / 2 : ℝ) ^ 2) = √3 / 2 := by
      rw [show (1 - (1 / 2 : ℝ) ^ 2) = 3 / 4 by norm_num, sqrt_div (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    exact (legendreK_le_pi_div_two_div_sqrt hkinv).trans_lt (by
      rw [hsq, show π / 2 / (√3 / 2) = π / √3 by ring, div_lt_iff₀ (by positivity)]
      linarith [pi_lt_four, hsq3])
  · dsimp only [φ', x_in]
    rw [hk, jacobiDnExt_of_one_lt_sq (by norm_num : (1 : ℝ) < 2 ^ 2),
      show (2 : ℝ) * (-legendreK (1 / 2) / 2) = -legendreK (1 / 2) by ring,
      jacobiCn_def, jacobiAm_neg, show (2⁻¹ : ℝ) = 1 / 2 by norm_num,
      jacobiAm_legendreK hkinv, cos_neg, cos_pi_div_two, neg_zero]

end Papers.arxiv_2104_09262
