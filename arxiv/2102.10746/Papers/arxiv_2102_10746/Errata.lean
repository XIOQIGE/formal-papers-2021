module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Lin, Tiejun Lv, Wei Ni, J. Andrew
   Zhang, Jie Zeng, Ren Ping Liu, "Joint Estimation of Multipath Angles and Delays for
   Millimeter-Wave Cylindrical Arrays with Hybrid Front-ends", arXiv:2102.10746 (v1),
   https://arxiv.org/abs/2102.10746, DOI: https://doi.org/10.1109/TWC.2021.3061159. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10746.MDSIAndESPRIT
public import Papers.arxiv_2102_10746.HorizontalQDFT
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.VecNotation

/-!
# Compiling Counterexamples for Source Discrepancies (`arXiv:2102.10746v1`)

Genuine-carrier counterexamples under standard Lean axioms for every discrepancy in
`README.md#formalization-notes`: Appendix I eqs. (1325), (1339) & line 1345 (`ρ = 1` strict
endpoint), Theorem 1 / Appendix II (`N_H ≥ 2P`), eq. (647) (`U_{sV}` sign flip), eq. (848)
(`1 × N_p` delay-ESPRIT rank collapse), eqs. (895)–(909) (`F₀, F₁` factor-of-2 and `u = η(ũ)`
index typos), eq. (923) (`J_V` Kronecker shape), eq. (939) (missing `c`), and eqs. (1023) &
(1032) (perturbation commutation typo).
-/

public section

namespace Papers.arxiv_2102_10746

open Matrix
open scoped Kronecker ComplexOrder

/-! ### 1. Appendix I Eqs. (1325), (1339), and Line 1345 -/

/-- Counterexample to Appendix I eq. (1325): at `ϑ = 3π / 4 ∈ (0, π)` and `ρ = 1 / 2 ∈ (0, 1]`,
`sin ϑ * cos ϑ = -1 / 2 < 0` gives `g(ϑ, ρ) < (ϑ - sin ϑ * cos ϑ) / D`, breaking the
inequality chain. -/
theorem erratum_appendixI_g_chain_false :
    let ϑ : ℝ := 3 * Real.pi / 4
    let ρ : ℝ := 1 / 2
    let D : ℝ := √(ϑ ^ 2 - ρ ^ 2 * Real.sin ϑ ^ 2)
    let g : ℝ := (ϑ - ρ ^ 2 * Real.sin ϑ * Real.cos ϑ) / D
    ϑ ∈ Set.Ioo 0 Real.pi ∧ ρ ∈ Set.Ioc 0 1 ∧ 0 < D ∧
      Real.sin ϑ * Real.cos ϑ = -1 / 2 ∧ g < (ϑ - Real.sin ϑ * Real.cos ϑ) / D ∧
      ¬ (g ≥ (ϑ - Real.sin ϑ * Real.cos ϑ) / D ∧
          (ϑ - Real.sin ϑ * Real.cos ϑ) / D ≥ (ϑ - Real.sin ϑ) / D) := by
  intro ϑ ρ D g
  have hϑ : ϑ ∈ Set.Ioo 0 Real.pi := by
    dsimp [ϑ]; exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hsin : Real.sin ϑ = √2 / 2 := by
    rw [show ϑ = Real.pi - Real.pi / 4 by dsimp [ϑ]; ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hcos : Real.cos ϑ = -(√2 / 2) := by
    rw [show ϑ = Real.pi - Real.pi / 4 by dsimp [ϑ]; ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsc : Real.sin ϑ * Real.cos ϑ = -1 / 2 := by rw [hsin, hcos]; nlinarith
  have hD : 0 < D :=
    Real.sqrt_pos.mpr (by rw [hsin]; dsimp [ϑ, ρ]; nlinarith [Real.pi_gt_three, hsq2])
  have hlt : g < (ϑ - Real.sin ϑ * Real.cos ϑ) / D := div_lt_div_of_pos_right (by
    rw [show ρ ^ 2 * Real.sin ϑ * Real.cos ϑ = ρ ^ 2 * (Real.sin ϑ * Real.cos ϑ) by ring, hsc]
    dsimp [ρ]; norm_num) hD
  exact ⟨hϑ, by norm_num [ρ], hD, hsc, hlt, fun ⟨hle, _⟩ ↦ not_le_of_gt hlt hle⟩

/-- Counterexample to Appendix I eq. (1339): at `ϑ = π / 4 ∈ (0, π)` and `ρ = 1 / 2 ∈ (0, 1]`,
the printed factor `(1 - ρ cot ϑ)^2` differs from `(1 - ϑ cot ϑ)^2` and disagrees with
`deriv (fun t ↦ Real.watsonExponent t ρ) ϑ`. -/
theorem erratum_appendixI_dFdtheta_typo :
    let ϑ : ℝ := Real.pi / 4
    let ρ : ℝ := 1 / 2
    let paperExpr : ℝ := (1 - ρ * (Real.cos ϑ / Real.sin ϑ)) ^ 2 /
        √(ϑ ^ 2 - ρ ^ 2 * Real.sin ϑ ^ 2) + √(ϑ ^ 2 - ρ ^ 2 * Real.sin ϑ ^ 2)
    ϑ ∈ Set.Ioo 0 Real.pi ∧ ρ ∈ Set.Ioc 0 1 ∧
      (1 - ρ * (Real.cos ϑ / Real.sin ϑ)) ^ 2 ≠ (1 - ϑ * (Real.cos ϑ / Real.sin ϑ)) ^ 2 ∧
      paperExpr ≠ deriv (fun t ↦ Real.watsonExponent t ρ) ϑ := by
  intro ϑ ρ paperExpr
  have hϑ : ϑ ∈ Set.Ioo 0 Real.pi := by
    dsimp [ϑ]; exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hρ : ρ ∈ Set.Ioc 0 1 := by norm_num [ρ]
  have hcot : Real.cos ϑ / Real.sin ϑ = 1 := by
    dsimp [ϑ]; rw [Real.cos_pi_div_four, Real.sin_pi_div_four, div_self (by positivity)]
  have hne_sq : (1 - ρ * (Real.cos ϑ / Real.sin ϑ)) ^ 2 ≠
      (1 - ϑ * (Real.cos ϑ / Real.sin ϑ)) ^ 2 := by
    rw [hcot]; dsimp [ϑ, ρ]; intro h; nlinarith [Real.pi_gt_three, Real.pi_lt_four]
  have hsin : Real.sin ϑ ^ 2 = 1 / 2 := by
    dsimp [ϑ]; rw [Real.sin_pi_div_four]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hD : 0 < √(ϑ ^ 2 - ρ ^ 2 * Real.sin ϑ ^ 2) :=
    Real.sqrt_pos.mpr (by rw [hsin]; dsimp [ϑ, ρ]; nlinarith [Real.pi_gt_three])
  refine ⟨hϑ, hρ, hne_sq, fun heq ↦ hne_sq <| (div_left_inj₀ hD.ne').mp ?_⟩
  rw [(Real.hasDerivAt_watsonExponent_fst hϑ hρ).deriv] at heq; dsimp [paperExpr] at heq; linarith

/-- Counterexample to Appendix I line 1345: strict inequality `J_v(v ρ) < J_v(v)` fails at the
claimed endpoint `ρ = 1 ∈ (0, 1]` (witnessed by `v = 1, ρ = 1`). -/
theorem erratum_appendixI_rho_eq_one_strict :
    let v : ℕ := 1
    let ρ : ℝ := 1
    1 ≤ v ∧ ρ ∈ Set.Ioc 0 1 ∧
      ¬ (Real.besselJ (v : ℝ) ((v : ℝ) * ρ) < Real.besselJ (v : ℝ) v) := by
  intro v ρ
  exact ⟨le_rfl, ⟨zero_lt_one, le_rfl⟩, fun hlt ↦ by simp [v, ρ] at hlt⟩

/-! ### 2. Theorem 1 / Appendix II `N_H ≥ 2 P` Insufficiency -/

/-- Counterexample to Theorem 1 / Appendix II's `N_H ≥ 2 P` condition: for genuine positive
parameters `f₀ = 1`, `r = 5 / (4π)`, `c = 1`, `θ = π / 2 ∈ (0, π)`, `P = 2` and
`N_H = 4 = 2 P`, at `p = 2` (`Fin 5` index `4`), `Q = 1`, `|p - Q N_H| = 2 < 5 / 2`. -/
theorem erratum_thm1_nh_ge_two_P_insufficient :
    let f₀ : ℝ := 1
    let r : ℝ := 5 / (4 * Real.pi)
    let c : ℝ := 1
    let θ : ℝ := Real.pi / 2
    let N_H : ℕ := 4
    let Q : ℤ := 1
    0 < f₀ ∧ 0 < r ∧ 0 < c ∧ 0 < N_H ∧ θ ∈ Set.Ioo 0 Real.pi ∧
      highestPhaseMode f₀ r c = 2 ∧ 2 * highestPhaseMode f₀ r c ≤ N_H ∧
      Q ≠ 0 ∧ phaseModeOrder 2 (4 : Fin 5) = 2 ∧
      |((Q * (N_H : ℤ) - phaseModeOrder 2 (4 : Fin 5) : ℤ) : ℝ)| = 2 ∧
      |2 * Real.pi * f₀ * r * Real.sin θ / c| = 5 / 2 ∧
      |((phaseModeOrder 2 (4 : Fin 5) - Q * (N_H : ℤ) : ℤ) : ℝ)| <
        |2 * Real.pi * f₀ * r * Real.sin θ / c| := by
  intro f₀ r c θ N_H Q
  have hθ : θ ∈ Set.Ioo 0 Real.pi := by
    dsimp [θ]; exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  have harg : 2 * Real.pi * f₀ * r / c = 5 / 2 := by
    dsimp [f₀, r, c]; field_simp [Real.pi_ne_zero]; ring
  have hP : highestPhaseMode f₀ r c = 2 := by
    rw [highestPhaseMode_apply, harg,
      show (⌊(5 / 2 : ℝ)⌋ : ℤ) = 2 from Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩]; rfl
  have hp : phaseModeOrder 2 (4 : Fin 5) = 2 := by simp [phaseModeOrder_apply]
  have hvarpi : |2 * Real.pi * f₀ * r * Real.sin θ / c| = 5 / 2 := by
    rw [show 2 * Real.pi * f₀ * r * Real.sin θ / c = 2 * Real.pi * f₀ * r / c by
      dsimp [θ]; rw [Real.sin_pi_div_two, mul_one], harg]; norm_num
  refine ⟨by norm_num, by positivity, by norm_num, by norm_num, hθ, hP, by omega, by norm_num,
    hp, ?_, hvarpi, ?_⟩ <;> [skip; rw [hvarpi]] <;> rw [hp] <;> dsimp [Q, N_H] <;> norm_num

/-! ### 3. Eq. (647) `U_{sV}` Sign Flip -/

/-- Literal eq. (647) vertical beam entry with reversed sign `((N_V + 1)/2 - (n_V + 1))`. -/
noncomputable def paperEq647SelectedVert (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V)
    (n_V : Fin N_V) (u : Fin N_B) : ℂ :=
  Complex.exp (-Complex.I * ↑(2 * Real.pi / (N_V : ℝ) *
    (((N_V : ℝ) + 1) / 2 - ((n_V : ℝ) + 1)) * (((η u : ℕ) + 1 : ℕ) : ℝ)))
theorem paperEq647SelectedVert_def (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V) :
    paperEq647SelectedVert N_V η = fun (n_V : Fin N_V) u ↦ Complex.exp (-Complex.I *
      ↑(2 * Real.pi / (N_V : ℝ) * (((N_V : ℝ) + 1) / 2 - ((n_V : ℝ) + 1)) *
        (((η u : ℕ) + 1 : ℕ) : ℝ))) := by rfl
@[simp] theorem paperEq647SelectedVert_apply (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V)
    (n_V : Fin N_V) (u : Fin N_B) :
    paperEq647SelectedVert N_V η n_V u = Complex.exp (-Complex.I *
      ↑(2 * Real.pi / (N_V : ℝ) * (((N_V : ℝ) + 1) / 2 - ((n_V : ℝ) + 1)) *
        (((η u : ℕ) + 1 : ℕ) : ℝ))) := by rfl

/-- Counterexample to eq. (647): for `N_V = 4`, `N_B = 2`, `η := Fin.castLE _`, `n_V = 0`,
`u = 0`, eq. (647) differs from `(vertDftMat 4 * beamSelectorMat η) 0 0`. -/
theorem erratum_eq647_selectedVert_sign :
    let η : Fin 2 → Fin 4 := Fin.castLE (by omega)
    paperEq647SelectedVert 4 η 0 0 ≠ (vertDftMat 4 * beamSelectorMat η) 0 0 := by
  intro η heq; rw [vertDftMat_mul_beamSelectorMat] at heq
  have him := congr_arg Complex.im heq
  simp only [paperEq647SelectedVert_apply, selectedVertMat_apply, Fin.val_zero, Nat.cast_zero,
    Fin.val_castLE, zero_add, Nat.cast_one, Nat.cast_ofNat, η] at him
  rw [show (-Complex.I * ↑(2 * Real.pi / 4 * ((4 + 1) / 2 - 1) * 1 : ℝ) : ℂ) =
      ↑(-(3 * Real.pi / 4) : ℝ) * Complex.I by push_cast; ring,
    show (-Complex.I * ↑(2 * Real.pi / 4 * (0 - (4 - 1) / 2) * 1 : ℝ) : ℂ) =
      ↑(3 * Real.pi / 4 : ℝ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg] at him
  linarith [Real.sin_pos_of_pos_of_lt_pi (by positivity : (0 : ℝ) < 3 * Real.pi / 4)
    (by linarith [Real.pi_pos])]

/-! ### 4. Eq. (848) Single-Row Delay-ESPRIT Rank Collapse -/

private lemma matrix_fin2_fin1_mul_det_eq_zero (P : Matrix (Fin 2) (Fin 1) ℂ)
    (Q : Matrix (Fin 1) (Fin 2) ℂ) : (P * Q).det = 0 := by
  simp [Matrix.det_fin_two, Matrix.mul_apply]; ring

/-- Counterexample to Section IV.A.1 eq. (848): on a genuine 32-antenna, 3-subcarrier, 2-path
UCyA signal subspace `E_s = U * T`, extracting a single `1 × 2` subcarrier row `E_{D,m}` yields
`E_{D,1} = E_{D,0} * Ψ_D` with `E_{D,0} ≠ 0` and `Ψ_D.det ≠ 0`, whereas `E_{D,0}† * E_{D,1}` has
rank at most `1` (`det = 0`), so `E_{D,0}† * E_{D,1} ≠ Ψ_D`. -/
theorem erratum_eq848_delay_single_row_rank :
    let A : CylindricalArray :=
      ⟨4, 8, 1, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
    let G : OfdmGrid := ⟨3, 1, 1 / 10, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    let η : Fin 2 → Fin 4 := ![0, 1]
    let paths : Fin 2 → PropagationPath := ![⟨1, 0, 0, 0⟩, ⟨2, 1, Real.pi / 2, Real.pi / 4⟩]
    let T : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if (i : ℕ) ≤ (j : ℕ) then 1 else 0
    let U := spaceTimeResponseMat A G G.numSubcarriers 1 η paths
    let E_s := U * T
    let J_tilde (m : Fin G.numSubcarriers) : Matrix (Fin 1) (Fin G.numSubcarriers) ℂ :=
      Matrix.of fun _ m' ↦ if m' = m then 1 else 0
    let E_D (m : Fin G.numSubcarriers) : Matrix (Fin 1) (Fin 2) ℂ :=
      J_tilde m * (delaySelMat G.numSubcarriers (Fin 2 × Fin (2 * 1 + 1)) * E_s)
    let Ψ_D := T⁻¹ * delayRotMat G paths * T
    0 < A.numVertLayers ∧ 0 < A.numHorizAntennas ∧ paths 0 ≠ paths 1 ∧
      IsUnit T ∧ E_D 0 ≠ 0 ∧ E_D 1 = E_D 0 * Ψ_D ∧
      Ψ_D.det ≠ 0 ∧ ((E_D 0).pinv * E_D 1).det = 0 ∧ (E_D 0).pinv * E_D 1 ≠ Ψ_D := by
  intro A G η paths T U E_s J_tilde E_D Ψ_D
  let TInv : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then 1 else if (i : ℕ) < (j : ℕ) then -1 else 0
  have hT : IsUnit T := by
    refine ⟨⟨T, TInv, ?_, ?_⟩, rfl⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [T, TInv, Matrix.mul_apply, Fin.sum_univ_two])
  have hpaths : paths 0 ≠ paths 1 := fun h ↦ by
    have := congr_arg PropagationPath.delay h; simp [paths] at this
  have hED_row : ∀ m : Fin G.numSubcarriers, ∀ j : Fin 2,
      E_D m 0 j = (delaySelMat G.numSubcarriers (Fin 2 × Fin (2 * 1 + 1)) * E_s) m j :=
    fun m j ↦ by simp [E_D, J_tilde, Matrix.mul_apply]
  have hED0_ne : E_D 0 ≠ 0 := by
    intro hz
    have h00 := congr_fun (congr_fun hz 0) 0
    simp only [Matrix.zero_apply] at h00
    have hU00 : (delaySelMat G.numSubcarriers (Fin 2 × Fin (2 * 1 + 1)) * E_s) 0 0 =
        (delaySelMat G.numSubcarriers (Fin 2 × Fin (2 * 1 + 1)) * U) 0 0 := by
      dsimp [E_s]; rw [← Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_two]; simp [T]
    rw [hED_row 0 0, hU00, delaySubmat_apply A G (M := G.numSubcarriers) (N_B := 2) (N_p := 2)
      1 η paths 0 0] at h00
    have hdelay : delayPhaseMat G (M := G.numSubcarriers) paths 0 0 = 1 := by
      simp [delayPhaseMat_apply, paths]
    have hvert0 : vertTransformedSteering 4 η 1 (1 / 2) 1 0 0 = 0 := by
      have hsin : Real.sin ((2 * Real.pi * 1 * (1 / 2) * Real.cos 0 / 1 -
          2 * Real.pi * (((η 0 : ℕ) + 1 : ℕ) : ℝ) / (4 : ℕ)) / 2) ≠ 0 := by
        simp only [η, Matrix.cons_val_zero, Fin.val_zero, zero_add, Nat.cast_one, Nat.cast_ofNat]
        rw [Real.cos_zero, show (2 * Real.pi * 1 * (1 / 2) * 1 / 1 -
          2 * Real.pi * 1 / 4) / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]; positivity
      rw [vertTransformedSteering_eq_dirichlet (by norm_num : 0 < 4) η 1 (1 / 2) 1 0 0 hsin]
      simp only [η, Matrix.cons_val_zero, Fin.val_zero, zero_add, Nat.cast_one, Nat.cast_ofNat]
      rw [Real.cos_zero, show (4 : ℝ) * (2 * Real.pi * 1 * (1 / 2) * 1 / 1 -
          2 * Real.pi * 1 / 4) / 2 = Real.pi by ring, Real.sin_pi, zero_div, Complex.ofReal_zero]
    have hvert1 : vertTransformedSteering 4 η 1 (1 / 2) 1 0 1 = 4 := by
      have hres := vertTransformedSteering_at_resonance (by norm_num : 0 < 4) η 1 (1 / 2) 1 0 1 0
      simp only [η, Matrix.cons_val_one, Nat.cast_ofNat, Real.cos_zero, zero_mul] at hres
      rw [hres (by norm_num; ring)]; norm_num
    have hhoriz : ∀ p : Fin 3, horizTransformedSteering 8 1 1 1 1 0 0 p =
        if p = 1 then 1 else 0 := fun p ↦ by
      rw [horizTransformedSteering_apply]
      have hterm : ∀ n_H : Fin 8, Complex.exp (-Complex.I * ↑(2 * Real.pi * (n_H : ℝ) *
          ((p : ℝ) - ((1 : ℕ) : ℝ)) / ((8 : ℕ) : ℝ) : ℝ)) * ((Real.sqrt (8 : ℕ) : ℂ)⁻¹ *
            Complex.exp (Complex.I * ↑(2 * Real.pi * 1 * 1 * Real.sin 0 *
              Real.cos (0 - 2 * Real.pi * (n_H : ℝ) / ((8 : ℕ) : ℝ)) / 1 : ℝ))) =
          (Real.sqrt (8 : ℕ) : ℂ)⁻¹ * Complex.exp (-Complex.I *
            ↑(2 * Real.pi * (n_H : ℝ) / (8 : ℕ)) * (phaseModeOrder 1 p : ℂ)) := fun n_H ↦ by
        rw [Real.sin_zero, mul_zero, zero_mul, zero_div, Complex.ofReal_zero, mul_zero,
          Complex.exp_zero, mul_one, mul_comm]
        congr 2; rw [phaseModeOrder_apply]; push_cast; ring
      simp_rw [hterm, ← Finset.mul_sum,
        sum_exp_ucaAngle_mul_int (by norm_num : 0 < 8) (phaseModeOrder 1 p),
        ← mul_assoc]
      have hsqrt_sq : (Real.sqrt (8 : ℕ) : ℂ)⁻¹ * (Real.sqrt (8 : ℕ) : ℂ)⁻¹ = (8 : ℂ)⁻¹ := by
        rw [← mul_inv]; congr 1
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ (8 : ℕ))
      rw [hsqrt_sq]
      fin_cases p <;> simp [phaseModeOrder_apply]
    have hsum_ref : ∑ pq : Fin 2 × Fin 3, refSteeringMat A G 1 η paths pq 0 = 4 := by
      rw [Fintype.sum_prod_type]
      simp_rw [refSteeringMat_apply, paths, Matrix.cons_val_zero, ← Finset.mul_sum]
      rw [← Finset.sum_mul, Fin.sum_univ_two, Fin.sum_univ_three]
      change (vertTransformedSteering 4 η 1 (1 / 2) 1 0 0 +
          vertTransformedSteering 4 η 1 (1 / 2) 1 0 1) *
        (horizTransformedSteering 8 1 1 1 1 0 0 0 + horizTransformedSteering 8 1 1 1 1 0 0 1 +
          horizTransformedSteering 8 1 1 1 1 0 0 2) = 4
      rw [hvert0, hvert1, hhoriz 0, hhoriz 1, hhoriz 2]; norm_num
    rw [hdelay, one_mul, hsum_ref] at h00; norm_num at h00
  have hshift : E_D 1 = E_D 0 * Ψ_D := by
    have hrow := signalSubspace_delay_shift A G (M := G.numSubcarriers) 1 η paths hT rfl
      (by norm_num : 0 + 1 < G.numSubcarriers)
    ext i j; fin_cases i
    change E_D 1 0 j = (E_D 0 * Ψ_D) 0 j
    rw [hED_row 1 j]
    conv_rhs => rw [Matrix.mul_apply, Fin.sum_univ_two, hED_row 0 0, hED_row 0 1]
    have hj := congr_fun hrow j
    simp only [Matrix.row_apply] at hj
    change (delaySelMat G.numSubcarriers (Fin 2 × Fin (2 * 1 + 1)) * E_s) 1 j =
      ((delaySelMat G.numSubcarriers (Fin 2 × Fin (2 * 1 + 1)) * E_s) * Ψ_D) 0 j at hj
    rw [hj]; conv_lhs => rw [Matrix.mul_apply, Fin.sum_univ_two]
  have hdet_psi : Ψ_D.det ≠ 0 := by
    have hTdet : T.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det T).mp hT |>.ne_zero
    have hTinv_det : T⁻¹.det ≠ 0 := by
      have h1 : (T⁻¹ * T).det = 1 := by
        rw [Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det T).mp hT), Matrix.det_one]
      rw [Matrix.det_mul] at h1; exact left_ne_zero_of_mul_eq_one h1
    have hrot_det : (delayRotMat G paths).det ≠ 0 := by
      rw [delayRotMat_def, Matrix.det_diagonal, Fin.prod_univ_two]
      exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    dsimp [Ψ_D]; rw [Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero hTinv_det hrot_det) hTdet
  have hdet_pinv : ((E_D 0).pinv * E_D 1).det = 0 :=
    matrix_fin2_fin1_mul_det_eq_zero (E_D 0).pinv (E_D 1)
  exact ⟨by norm_num, by norm_num, hpaths, hT, hED0_ne, hshift, hdet_psi, hdet_pinv,
    fun heq ↦ hdet_psi (heq ▸ hdet_pinv)⟩

/-! ### 5. Eqs. (895)–(909) (`F₀, F₁`), Eq. (923) (`J_V`), and Eq. (939) (Missing `c`) -/

/-- Factor-of-2 isolation of eqs. (895)–(901) pencil matrix `F₀` using the erroneous `2π k / N_V`
angle on contiguous column indices `(u : ℕ) = (ut : ℕ)` and `(u : ℕ) = (ut : ℕ) + 1` (matching the
literal eqs. (895)–(901) condition `u = η(ũ)` on `η = Fin.castLE _`). See
`paperLiteralEq895PencilF0` for the literal `u = η(ũ)` index condition. -/
noncomputable def paperEq895PencilF0 (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V) :
    Matrix (Fin (N_B - 1)) (Fin N_B) ℂ :=
  Matrix.of fun ut u ↦ if (u : ℕ) = (ut : ℕ) then (((-1 : ℝ) ^ ((η u : ℕ) + 1) *
      Real.cos (2 * Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ)
    else if (u : ℕ) = (ut : ℕ) + 1 then (((-1 : ℝ) ^ (((η u : ℕ) + 1) + 1) *
      Real.cos (2 * Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ) else 0
theorem paperEq895PencilF0_def (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V) :
    paperEq895PencilF0 N_V η = Matrix.of fun (ut : Fin (N_B - 1)) (u : Fin N_B) ↦
      if (u : ℕ) = (ut : ℕ) then (((-1 : ℝ) ^ ((η u : ℕ) + 1) *
        Real.cos (2 * Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ)
      else if (u : ℕ) = (ut : ℕ) + 1 then (((-1 : ℝ) ^ (((η u : ℕ) + 1) + 1) *
        Real.cos (2 * Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ) else 0 := by rfl
@[simp] theorem paperEq895PencilF0_apply (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V)
    (ut : Fin (N_B - 1)) (u : Fin N_B) : paperEq895PencilF0 N_V η ut u =
      if (u : ℕ) = (ut : ℕ) then (((-1 : ℝ) ^ ((η u : ℕ) + 1) *
        Real.cos (2 * Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ)
      else if (u : ℕ) = (ut : ℕ) + 1 then (((-1 : ℝ) ^ (((η u : ℕ) + 1) + 1) *
        Real.cos (2 * Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ) else 0 := by rfl

/-- Factor-of-2 isolation of eqs. (903)–(909) pencil matrix `F₁` using the erroneous `2π k / N_V`
angle on contiguous column indices `(u : ℕ) = (ut : ℕ)` and `(u : ℕ) = (ut : ℕ) + 1` (matching the
literal eqs. (903)–(909) condition `u = η(ũ)` on `η = Fin.castLE _`). See
`paperLiteralEq895PencilF1` for the literal `u = η(ũ)` index condition. -/
noncomputable def paperEq895PencilF1 (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V) :
    Matrix (Fin (N_B - 1)) (Fin N_B) ℂ :=
  Matrix.of fun ut u ↦ if (u : ℕ) = (ut : ℕ) then (((-1 : ℝ) ^ ((η u : ℕ) + 1) *
      Real.sin (2 * Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ)
    else if (u : ℕ) = (ut : ℕ) + 1 then (((-1 : ℝ) ^ (((η u : ℕ) + 1) + 1) *
      Real.sin (2 * Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ) else 0
theorem paperEq895PencilF1_def (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V) :
    paperEq895PencilF1 N_V η = Matrix.of fun (ut : Fin (N_B - 1)) (u : Fin N_B) ↦
      if (u : ℕ) = (ut : ℕ) then (((-1 : ℝ) ^ ((η u : ℕ) + 1) *
        Real.sin (2 * Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ)
      else if (u : ℕ) = (ut : ℕ) + 1 then (((-1 : ℝ) ^ (((η u : ℕ) + 1) + 1) *
        Real.sin (2 * Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ) else 0 := by rfl
@[simp] theorem paperEq895PencilF1_apply (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V)
    (ut : Fin (N_B - 1)) (u : Fin N_B) : paperEq895PencilF1 N_V η ut u =
      if (u : ℕ) = (ut : ℕ) then (((-1 : ℝ) ^ ((η u : ℕ) + 1) *
        Real.sin (2 * Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ)
      else if (u : ℕ) = (ut : ℕ) + 1 then (((-1 : ℝ) ^ (((η u : ℕ) + 1) + 1) *
        Real.sin (2 * Real.pi * (((η u : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ) else 0 := by rfl

/-- Literal eqs. (895)–(901) pencil matrix `F₀` with both the printed `2π η(·) / N_V` angle and
the literal column-index condition `u = η(ũ)` / `u = η(ũ + 1)`. -/
noncomputable def paperLiteralEq895PencilF0 (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V) :
    Matrix (Fin (N_B - 1)) (Fin N_B) ℂ :=
  Matrix.of fun ut u ↦
    let i₀ := η ⟨(ut : ℕ), Nat.lt_of_lt_pred ut.isLt⟩
    let i₁ := η ⟨(ut : ℕ) + 1, Nat.add_lt_of_lt_sub ut.isLt⟩
    if (u : ℕ) = (i₀ : ℕ) then (((-1 : ℝ) ^ ((i₀ : ℕ) + 1) *
        Real.cos (2 * Real.pi * (((i₀ : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ)
    else if (u : ℕ) = (i₁ : ℕ) then (((-1 : ℝ) ^ (((i₁ : ℕ) + 1) + 1) *
        Real.cos (2 * Real.pi * (((i₁ : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ) else 0
theorem paperLiteralEq895PencilF0_def (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V) :
    paperLiteralEq895PencilF0 N_V η = Matrix.of fun (ut : Fin (N_B - 1)) (u : Fin N_B) ↦
      let i₀ := η ⟨(ut : ℕ), Nat.lt_of_lt_pred ut.isLt⟩
      let i₁ := η ⟨(ut : ℕ) + 1, Nat.add_lt_of_lt_sub ut.isLt⟩
      if (u : ℕ) = (i₀ : ℕ) then (((-1 : ℝ) ^ ((i₀ : ℕ) + 1) *
          Real.cos (2 * Real.pi * (((i₀ : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ)
      else if (u : ℕ) = (i₁ : ℕ) then (((-1 : ℝ) ^ (((i₁ : ℕ) + 1) + 1) *
          Real.cos (2 * Real.pi * (((i₁ : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ) else 0 := by rfl
@[simp] theorem paperLiteralEq895PencilF0_apply (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V)
    (ut : Fin (N_B - 1)) (u : Fin N_B) : paperLiteralEq895PencilF0 N_V η ut u =
      let i₀ := η ⟨(ut : ℕ), Nat.lt_of_lt_pred ut.isLt⟩
      let i₁ := η ⟨(ut : ℕ) + 1, Nat.add_lt_of_lt_sub ut.isLt⟩
      if (u : ℕ) = (i₀ : ℕ) then (((-1 : ℝ) ^ ((i₀ : ℕ) + 1) *
          Real.cos (2 * Real.pi * (((i₀ : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ)
      else if (u : ℕ) = (i₁ : ℕ) then (((-1 : ℝ) ^ (((i₁ : ℕ) + 1) + 1) *
          Real.cos (2 * Real.pi * (((i₁ : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ) else 0 := by rfl

/-- Literal eqs. (903)–(909) pencil matrix `F₁` with both the printed `2π η(·) / N_V` angle and
the literal column-index condition `u = η(ũ)` / `u = η(ũ + 1)`. -/
noncomputable def paperLiteralEq895PencilF1 (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V) :
    Matrix (Fin (N_B - 1)) (Fin N_B) ℂ :=
  Matrix.of fun ut u ↦
    let i₀ := η ⟨(ut : ℕ), Nat.lt_of_lt_pred ut.isLt⟩
    let i₁ := η ⟨(ut : ℕ) + 1, Nat.add_lt_of_lt_sub ut.isLt⟩
    if (u : ℕ) = (i₀ : ℕ) then (((-1 : ℝ) ^ ((i₀ : ℕ) + 1) *
        Real.sin (2 * Real.pi * (((i₀ : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ)
    else if (u : ℕ) = (i₁ : ℕ) then (((-1 : ℝ) ^ (((i₁ : ℕ) + 1) + 1) *
        Real.sin (2 * Real.pi * (((i₁ : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ) else 0
theorem paperLiteralEq895PencilF1_def (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V) :
    paperLiteralEq895PencilF1 N_V η = Matrix.of fun (ut : Fin (N_B - 1)) (u : Fin N_B) ↦
      let i₀ := η ⟨(ut : ℕ), Nat.lt_of_lt_pred ut.isLt⟩
      let i₁ := η ⟨(ut : ℕ) + 1, Nat.add_lt_of_lt_sub ut.isLt⟩
      if (u : ℕ) = (i₀ : ℕ) then (((-1 : ℝ) ^ ((i₀ : ℕ) + 1) *
          Real.sin (2 * Real.pi * (((i₀ : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ)
      else if (u : ℕ) = (i₁ : ℕ) then (((-1 : ℝ) ^ (((i₁ : ℕ) + 1) + 1) *
          Real.sin (2 * Real.pi * (((i₁ : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ) else 0 := by rfl
@[simp] theorem paperLiteralEq895PencilF1_apply (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V)
    (ut : Fin (N_B - 1)) (u : Fin N_B) : paperLiteralEq895PencilF1 N_V η ut u =
      let i₀ := η ⟨(ut : ℕ), Nat.lt_of_lt_pred ut.isLt⟩
      let i₁ := η ⟨(ut : ℕ) + 1, Nat.add_lt_of_lt_sub ut.isLt⟩
      if (u : ℕ) = (i₀ : ℕ) then (((-1 : ℝ) ^ ((i₀ : ℕ) + 1) *
          Real.sin (2 * Real.pi * (((i₀ : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ)
      else if (u : ℕ) = (i₁ : ℕ) then (((-1 : ℝ) ^ (((i₁ : ℕ) + 1) + 1) *
          Real.sin (2 * Real.pi * (((i₁ : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ) else 0 := by rfl

/-- Angle-corrected eqs. (895)–(901) pencil matrix `F₀` (`π η(·) / N_V`) isolating only the
literal column-index typo `u = η(ũ)` / `u = η(ũ + 1)`. -/
noncomputable def paperIndexOnlyEq895PencilF0 (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V) :
    Matrix (Fin (N_B - 1)) (Fin N_B) ℂ :=
  Matrix.of fun ut u ↦
    let i₀ := η ⟨(ut : ℕ), Nat.lt_of_lt_pred ut.isLt⟩
    let i₁ := η ⟨(ut : ℕ) + 1, Nat.add_lt_of_lt_sub ut.isLt⟩
    if (u : ℕ) = (i₀ : ℕ) then (((-1 : ℝ) ^ ((i₀ : ℕ) + 1) *
        Real.cos (Real.pi * (((i₀ : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ)
    else if (u : ℕ) = (i₁ : ℕ) then (((-1 : ℝ) ^ (((i₁ : ℕ) + 1) + 1) *
        Real.cos (Real.pi * (((i₁ : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ) else 0
theorem paperIndexOnlyEq895PencilF0_def (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V) :
    paperIndexOnlyEq895PencilF0 N_V η = Matrix.of fun (ut : Fin (N_B - 1)) (u : Fin N_B) ↦
      let i₀ := η ⟨(ut : ℕ), Nat.lt_of_lt_pred ut.isLt⟩
      let i₁ := η ⟨(ut : ℕ) + 1, Nat.add_lt_of_lt_sub ut.isLt⟩
      if (u : ℕ) = (i₀ : ℕ) then (((-1 : ℝ) ^ ((i₀ : ℕ) + 1) *
          Real.cos (Real.pi * (((i₀ : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ)
      else if (u : ℕ) = (i₁ : ℕ) then (((-1 : ℝ) ^ (((i₁ : ℕ) + 1) + 1) *
          Real.cos (Real.pi * (((i₁ : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ) else 0 := by rfl
@[simp] theorem paperIndexOnlyEq895PencilF0_apply (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V)
    (ut : Fin (N_B - 1)) (u : Fin N_B) : paperIndexOnlyEq895PencilF0 N_V η ut u =
      let i₀ := η ⟨(ut : ℕ), Nat.lt_of_lt_pred ut.isLt⟩
      let i₁ := η ⟨(ut : ℕ) + 1, Nat.add_lt_of_lt_sub ut.isLt⟩
      if (u : ℕ) = (i₀ : ℕ) then (((-1 : ℝ) ^ ((i₀ : ℕ) + 1) *
          Real.cos (Real.pi * (((i₀ : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ)
      else if (u : ℕ) = (i₁ : ℕ) then (((-1 : ℝ) ^ (((i₁ : ℕ) + 1) + 1) *
          Real.cos (Real.pi * (((i₁ : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ) else 0 := by rfl

/-- Angle-corrected eqs. (903)–(909) pencil matrix `F₁` (`π η(·) / N_V`) isolating only the
literal column-index typo `u = η(ũ)` / `u = η(ũ + 1)`. -/
noncomputable def paperIndexOnlyEq895PencilF1 (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V) :
    Matrix (Fin (N_B - 1)) (Fin N_B) ℂ :=
  Matrix.of fun ut u ↦
    let i₀ := η ⟨(ut : ℕ), Nat.lt_of_lt_pred ut.isLt⟩
    let i₁ := η ⟨(ut : ℕ) + 1, Nat.add_lt_of_lt_sub ut.isLt⟩
    if (u : ℕ) = (i₀ : ℕ) then (((-1 : ℝ) ^ ((i₀ : ℕ) + 1) *
        Real.sin (Real.pi * (((i₀ : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ)
    else if (u : ℕ) = (i₁ : ℕ) then (((-1 : ℝ) ^ (((i₁ : ℕ) + 1) + 1) *
        Real.sin (Real.pi * (((i₁ : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ) else 0
theorem paperIndexOnlyEq895PencilF1_def (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V) :
    paperIndexOnlyEq895PencilF1 N_V η = Matrix.of fun (ut : Fin (N_B - 1)) (u : Fin N_B) ↦
      let i₀ := η ⟨(ut : ℕ), Nat.lt_of_lt_pred ut.isLt⟩
      let i₁ := η ⟨(ut : ℕ) + 1, Nat.add_lt_of_lt_sub ut.isLt⟩
      if (u : ℕ) = (i₀ : ℕ) then (((-1 : ℝ) ^ ((i₀ : ℕ) + 1) *
          Real.sin (Real.pi * (((i₀ : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ)
      else if (u : ℕ) = (i₁ : ℕ) then (((-1 : ℝ) ^ (((i₁ : ℕ) + 1) + 1) *
          Real.sin (Real.pi * (((i₁ : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ) else 0 := by rfl
@[simp] theorem paperIndexOnlyEq895PencilF1_apply (N_V : ℕ) {N_B : ℕ} (η : Fin N_B → Fin N_V)
    (ut : Fin (N_B - 1)) (u : Fin N_B) : paperIndexOnlyEq895PencilF1 N_V η ut u =
      let i₀ := η ⟨(ut : ℕ), Nat.lt_of_lt_pred ut.isLt⟩
      let i₁ := η ⟨(ut : ℕ) + 1, Nat.add_lt_of_lt_sub ut.isLt⟩
      if (u : ℕ) = (i₀ : ℕ) then (((-1 : ℝ) ^ ((i₀ : ℕ) + 1) *
          Real.sin (Real.pi * (((i₀ : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ)
      else if (u : ℕ) = (i₁ : ℕ) then (((-1 : ℝ) ^ (((i₁ : ℕ) + 1) + 1) *
          Real.sin (Real.pi * (((i₁ : ℕ) + 1 : ℕ) : ℝ) / N_V) : ℝ) : ℂ) else 0 := by rfl

private lemma pencil_row0_eq (trig : ℝ → ℝ) (α : ℝ) (η : Fin 2 → Fin 4)
    (h0 : (η 0 : ℕ) = 0) (h1 : (η 1 : ℕ) = 1) (M : Matrix (Fin 1) (Fin 2) ℂ)
    (hM : ∀ u : Fin 2, M 0 u =
      if (u : ℕ) = 0 then (((-1 : ℝ) ^ ((η u : ℕ) + 1) *
        trig (α * (((η u : ℕ) + 1 : ℕ) : ℝ) / (4 : ℕ)) : ℝ) : ℂ)
      else if (u : ℕ) = 1 then (((-1 : ℝ) ^ (((η u : ℕ) + 1) + 1) *
        trig (α * (((η u : ℕ) + 1 : ℕ) : ℝ) / (4 : ℕ)) : ℝ) : ℂ) else 0)
    (a : Fin 2 → ℂ) :
    (M *ᵥ a) 0 = -((trig (α / 4) : ℝ) : ℂ) * a 0 - ((trig (α / 2) : ℝ) : ℂ) * a 1 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM, Fin.val_zero, Fin.val_one,
    ↓reduceIte, one_ne_zero, h0, h1, zero_add, Nat.cast_one, Nat.cast_ofNat]
  rw [show α * ((1 + 1 : ℕ) : ℝ) / 4 = α / 2 by push_cast; ring]; norm_num; ring

private lemma vertSteering_pi4_u0_ne_zero (η : Fin 2 → Fin 4) :
    vertTransformedSteering 4 η 1 (1 / 2) 1 (Real.pi / 4) 0 ≠ 0 := by
  set g := vertBeamPhaseAngle 1 (1 / 2) 1 (Real.pi / 4)
  have hg_eq : g = Real.pi * (√2 / 2) := by
    dsimp [g]; rw [vertBeamPhaseAngle_apply, Real.cos_pi_div_four]; ring
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt1 : 1 < √2 := by nlinarith [Real.sqrt_nonneg 2]
  have hlt2 : √2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  intro ha0
  have hsm := vertTransformedSteering_sin_mul (by norm_num : 0 < 4) η 1 (1 / 2) 1 (Real.pi / 4) 0
  change _ * vertTransformedSteering 4 η 1 (1 / 2) 1 (Real.pi / 4) 0 =
    (Real.sin (4 * g / 2) : ℂ) at hsm
  rw [ha0, mul_zero, show (4 : ℝ) * g / 2 = (2 * g - Real.pi) + Real.pi by ring,
    Real.sin_add_pi] at hsm
  have hs := Real.sin_pos_of_mem_Ioo (⟨by rw [hg_eq]; nlinarith [Real.pi_pos],
    by rw [hg_eq]; nlinarith [Real.pi_pos]⟩ : 2 * g - Real.pi ∈ Set.Ioo 0 Real.pi)
  linarith [Complex.ofReal_eq_zero.mp hsm.symm]

private lemma tan_vertBeamPhaseAngle_pi4_gt_one :
    1 < Real.tan (vertBeamPhaseAngle 1 (1 / 2) 1 (Real.pi / 4) / 2) ∧
      0 < Real.cos (vertBeamPhaseAngle 1 (1 / 2) 1 (Real.pi / 4) / 2) := by
  set g := vertBeamPhaseAngle 1 (1 / 2) 1 (Real.pi / 4)
  have hg_eq : g = Real.pi * (√2 / 2) := by
    dsimp [g]; rw [vertBeamPhaseAngle_apply, Real.cos_pi_div_four]; ring
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt1 : 1 < √2 := by nlinarith [Real.sqrt_nonneg 2]
  have hlt2 : √2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hlo : Real.pi / 4 < g / 2 := by rw [hg_eq]; nlinarith [Real.pi_pos]
  have hhi : g / 2 < Real.pi / 2 := by rw [hg_eq]; nlinarith [Real.pi_pos]
  refine ⟨?_, Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhi⟩⟩
  rw [← Real.tan_pi_div_four]
  exact Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], hhi⟩ hlo

/-- Counterexample to eqs. (895)–(909) (`2π` factor discrepancy): for `N_V = 4`, `N_B = 2`,
`η := Fin.castLE _`, `f₀ = 1`, `h = 1 / 2`, `c = 1`, `θ = π / 4`, `paperLiteralEq895PencilF0/1`
coincide with `paperEq895PencilF0/1`, differ from `pencilF0`, and violate eq. (891)'s generalized
eigenvalue equation `tan(g/2) • (F₀ *ᵥ ã_V) = F₁ *ᵥ ã_V`. -/
theorem erratum_eq895_pencil_factor_two :
    let η : Fin 2 → Fin 4 := Fin.castLE (by omega)
    let f₀ : ℝ := 1
    let h : ℝ := 1 / 2
    let c : ℝ := 1
    let θ : ℝ := Real.pi / 4
    paperLiteralEq895PencilF0 4 η = paperEq895PencilF0 4 η ∧
      paperLiteralEq895PencilF1 4 η = paperEq895PencilF1 4 η ∧
      paperEq895PencilF0 4 η ≠ pencilF0 4 η ∧
      Real.tan (vertBeamPhaseAngle f₀ h c θ / 2) •
          (paperEq895PencilF0 4 η *ᵥ vertTransformedSteering 4 η f₀ h c θ) ≠
        paperEq895PencilF1 4 η *ᵥ vertTransformedSteering 4 η f₀ h c θ := by
  intro η f₀ h c θ
  have hlit0 : paperLiteralEq895PencilF0 4 η = paperEq895PencilF0 4 η := by
    ext ut u; fin_cases ut; fin_cases u <;> simp [paperLiteralEq895PencilF0_apply, η]
  have hlit1 : paperLiteralEq895PencilF1 4 η = paperEq895PencilF1 4 η := by
    ext ut u; fin_cases ut; fin_cases u <;> simp [paperLiteralEq895PencilF1_apply, η]
  have hF0_ne : paperEq895PencilF0 4 η ≠ pencilF0 4 η := by
    intro heq; have h00 := congr_fun (congr_fun heq 0) 0
    simp only [paperEq895PencilF0_apply, pencilF0_apply, Fin.val_zero, ↓reduceIte,
      Fin.val_castLE, zero_add, Nat.cast_one, Nat.cast_ofNat, η] at h00
    rw [show (2 * Real.pi * 1 / 4 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two, mul_zero,
      Complex.ofReal_zero, show (Real.pi * 1 / 4 : ℝ) = Real.pi / 4 by ring,
      Real.cos_pi_div_four] at h00
    nlinarith [Complex.ofReal_eq_zero.mp h00.symm, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  refine ⟨hlit0, hlit1, hF0_ne, ?_⟩
  set g : ℝ := vertBeamPhaseAngle f₀ h c θ
  set a : Fin 2 → ℂ := vertTransformedSteering 4 η f₀ h c θ
  let t : ℝ := Real.tan (g / 2)
  obtain ⟨htan_gt, hcos_pos⟩ := tan_vertBeamPhaseAngle_pi4_gt_one
  have ha0_ne : a 0 ≠ 0 := vertSteering_pi4_u0_ne_zero η
  have hp0 : (paperEq895PencilF0 4 η *ᵥ a) 0 = a 1 := by
    rw [pencil_row0_eq Real.cos (2 * Real.pi) η rfl rfl _
      (fun u ↦ by simp only [paperEq895PencilF0_apply, Fin.val_zero, zero_add]),
      show 2 * Real.pi / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two,
      show 2 * Real.pi / 2 = Real.pi by ring, Real.cos_pi]; norm_num
  have hp1 : (paperEq895PencilF1 4 η *ᵥ a) 0 = -a 0 := by
    rw [pencil_row0_eq Real.sin (2 * Real.pi) η rfl rfl _
      (fun u ↦ by simp only [paperEq895PencilF1_apply, Fin.val_zero, zero_add]),
      show 2 * Real.pi / 4 = Real.pi / 2 by ring, Real.sin_pi_div_two,
      show 2 * Real.pi / 2 = Real.pi by ring, Real.sin_pi]; norm_num
  have ht0 : (pencilF0 4 η *ᵥ a) 0 = -((√2 / 2 : ℝ) : ℂ) * a 0 := by
    rw [pencil_row0_eq Real.cos Real.pi η rfl rfl _
      (fun u ↦ by simp only [pencilF0_apply, Fin.val_zero, zero_add]),
      Real.cos_pi_div_four, Real.cos_pi_div_two]; norm_num
  have ht1 : (pencilF1 4 η *ᵥ a) 0 = -((√2 / 2 : ℝ) : ℂ) * a 0 - a 1 := by
    rw [pencil_row0_eq Real.sin Real.pi η rfl rfl _
      (fun u ↦ by simp only [pencilF1_apply, Fin.val_zero, zero_add]),
      Real.sin_pi_div_four, Real.sin_pi_div_two]; norm_num
  have htrue := congr_fun (tan_smul_pencilF0_mulVec_vertTransformedSteering 4 η f₀ h c θ
    hcos_pos.ne') 0
  rw [Pi.smul_apply, Complex.real_smul, ht0, ht1] at htrue; change (t : ℂ) * _ = _ at htrue
  have ha1 : a 1 = ((t - 1 : ℝ) : ℂ) * ((√2 / 2 : ℝ) : ℂ) * a 0 := by
    rw [Complex.ofReal_sub, Complex.ofReal_one]; linear_combination htrue
  intro heq; have hrow := congr_fun heq 0
  rw [Pi.smul_apply, Complex.real_smul, hp0, hp1, ha1] at hrow; change (t : ℂ) * _ = _ at hrow
  have hcomb : (((t * (t - 1) * (√2 / 2) + 1 : ℝ) : ℂ)) * a 0 = 0 := by
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one]
    linear_combination hrow
  rcases mul_eq_zero.mp hcomb with hz | ha0
  · have := Complex.ofReal_eq_zero.mp hz
    have : 0 < t * (t - 1) * (√2 / 2) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by positivity)
    linarith
  · exact ha0_ne ha0

/-- Counterexample to the column-index condition `u = η(ũ)` / `u = η(ũ + 1)` in eqs. (895)–(909):
on `N_V = 4, N_B = 2`,
(1) for `η₁ = ![2, 3]`, both literal eqs. (895)–(909) and its `π`-corrected index-only variant
collapse identically to `0`, whereas `pencilF0 4 η₁ ≠ 0` and `pencilF1 4 η₁ ≠ 0`;
(2) for non-contiguous `η₂ = ![0, 2]` at `f₀ = 1, h = 1/2, c = 1, θ = π/4`, both `u = η(ũ)` models
are nonzero yet fail eq. (891)'s pencil identity `tan(g/2) • (F₀ *ᵥ ã_V) = F₁ *ᵥ ã_V`. -/
theorem erratum_eq895_pencil_index_typo :
    let η₁ : Fin 2 → Fin 4 := ![2, 3]
    let η₂ : Fin 2 → Fin 4 := ![0, 2]
    let f₀ : ℝ := 1
    let h : ℝ := 1 / 2
    let c : ℝ := 1
    let θ : ℝ := Real.pi / 4
    paperLiteralEq895PencilF0 4 η₁ = 0 ∧ paperLiteralEq895PencilF1 4 η₁ = 0 ∧
      paperIndexOnlyEq895PencilF0 4 η₁ = 0 ∧ paperIndexOnlyEq895PencilF1 4 η₁ = 0 ∧
      pencilF0 4 η₁ ≠ 0 ∧ pencilF1 4 η₁ ≠ 0 ∧
      paperLiteralEq895PencilF1 4 η₂ ≠ 0 ∧ paperIndexOnlyEq895PencilF0 4 η₂ ≠ 0 ∧
      Real.tan (vertBeamPhaseAngle f₀ h c θ / 2) •
          (paperLiteralEq895PencilF0 4 η₂ *ᵥ vertTransformedSteering 4 η₂ f₀ h c θ) ≠
        paperLiteralEq895PencilF1 4 η₂ *ᵥ vertTransformedSteering 4 η₂ f₀ h c θ ∧
      Real.tan (vertBeamPhaseAngle f₀ h c θ / 2) •
          (paperIndexOnlyEq895PencilF0 4 η₂ *ᵥ vertTransformedSteering 4 η₂ f₀ h c θ) ≠
        paperIndexOnlyEq895PencilF1 4 η₂ *ᵥ vertTransformedSteering 4 η₂ f₀ h c θ := by
  intro η₁ η₂ f₀ h c θ
  have hl0 : paperLiteralEq895PencilF0 4 η₁ = 0 := by
    ext ut u; fin_cases ut; fin_cases u <;> simp [paperLiteralEq895PencilF0_apply, η₁]
  have hl1 : paperLiteralEq895PencilF1 4 η₁ = 0 := by
    ext ut u; fin_cases ut; fin_cases u <;> simp [paperLiteralEq895PencilF1_apply, η₁]
  have hi0 : paperIndexOnlyEq895PencilF0 4 η₁ = 0 := by
    ext ut u; fin_cases ut; fin_cases u <;> simp [paperIndexOnlyEq895PencilF0_apply, η₁]
  have hi1 : paperIndexOnlyEq895PencilF1 4 η₁ = 0 := by
    ext ut u; fin_cases ut; fin_cases u <;> simp [paperIndexOnlyEq895PencilF1_apply, η₁]
  have hp0_ne : pencilF0 4 η₁ ≠ 0 := by
    intro h0; have h00 := congr_fun (congr_fun h0 0) 0
    simp only [pencilF0_apply, Fin.val_zero, ↓reduceIte, Matrix.zero_apply, η₁,
      Matrix.cons_val_zero, Fin.val_two, Nat.cast_ofNat] at h00
    rw [show Real.pi * (((2 : ℕ) + 1 : ℕ) : ℝ) / 4 = Real.pi - Real.pi / 4 by
        push_cast; ring, Real.cos_pi_sub, Real.cos_pi_div_four] at h00
    have hr := Complex.ofReal_eq_zero.mp h00
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hp1_ne : pencilF1 4 η₁ ≠ 0 := by
    intro h0; have h00 := congr_fun (congr_fun h0 0) 0
    simp only [pencilF1_apply, Fin.val_zero, ↓reduceIte, Matrix.zero_apply, η₁,
      Matrix.cons_val_zero, Fin.val_two, Nat.cast_ofNat] at h00
    rw [show Real.pi * (((2 : ℕ) + 1 : ℕ) : ℝ) / 4 = Real.pi - Real.pi / 4 by
        push_cast; ring, Real.sin_pi_sub, Real.sin_pi_div_four] at h00
    have hr := Complex.ofReal_eq_zero.mp h00
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have h2l0_0 : paperLiteralEq895PencilF0 4 η₂ 0 0 = 0 := by
    dsimp only [η₂]
    simp only [paperLiteralEq895PencilF0_apply, Fin.val_zero, Fin.zero_eta,
      Matrix.cons_val_zero, ↓reduceIte, zero_add, pow_one, neg_mul, one_mul, Nat.cast_one,
      Nat.cast_ofNat, mul_one]
    rw [show (2 * Real.pi / 4 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two, neg_zero,
      Complex.ofReal_zero]
  have h2l0_1 : paperLiteralEq895PencilF0 4 η₂ 0 1 = 0 := by
    simp [paperLiteralEq895PencilF0_apply, η₂]
  have h2l1_0 : paperLiteralEq895PencilF1 4 η₂ 0 0 = -1 := by
    dsimp only [η₂]
    simp only [paperLiteralEq895PencilF1_apply, Fin.val_zero, Fin.zero_eta,
      Matrix.cons_val_zero, ↓reduceIte, zero_add, pow_one, neg_mul, one_mul, Nat.cast_one,
      Nat.cast_ofNat, mul_one]
    rw [show (2 * Real.pi / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, Complex.ofReal_neg,
      Complex.ofReal_one]
  have h2l1_ne : paperLiteralEq895PencilF1 4 η₂ ≠ 0 := by
    intro h0; have h00 := congr_fun (congr_fun h0 0) 0; rw [h2l1_0] at h00; norm_num at h00
  have h2i0_ne : paperIndexOnlyEq895PencilF0 4 η₂ ≠ 0 := by
    intro h0; have h00 := congr_fun (congr_fun h0 0) 0
    simp [paperIndexOnlyEq895PencilF0_apply, η₂] at h00
  obtain ⟨htan_gt, _⟩ := tan_vertBeamPhaseAngle_pi4_gt_one
  have ha0_ne : vertTransformedSteering 4 η₂ f₀ h c θ 0 ≠ 0 :=
    vertSteering_pi4_u0_ne_zero η₂
  have h2l1_1 : paperLiteralEq895PencilF1 4 η₂ 0 1 = 0 := by
    simp [paperLiteralEq895PencilF1_apply, η₂]
  have h2i0_0 : paperIndexOnlyEq895PencilF0 4 η₂ 0 0 = -((√2 / 2 : ℝ) : ℂ) := by
    simp only [paperIndexOnlyEq895PencilF0_apply, η₂]; norm_num
  have h2i0_1 : paperIndexOnlyEq895PencilF0 4 η₂ 0 1 = 0 := by
    simp [paperIndexOnlyEq895PencilF0_apply, η₂]
  have h2i1_0 : paperIndexOnlyEq895PencilF1 4 η₂ 0 0 = -((√2 / 2 : ℝ) : ℂ) := by
    simp only [paperIndexOnlyEq895PencilF1_apply, η₂]; norm_num
  have h2i1_1 : paperIndexOnlyEq895PencilF1 4 η₂ 0 1 = 0 := by
    simp [paperIndexOnlyEq895PencilF1_apply, η₂]
  refine ⟨hl0, hl1, hi0, hi1, hp0_ne, hp1_ne, h2l1_ne, h2i0_ne, ?_, ?_⟩
  · intro heq; have hrow := congr_fun heq 0
    simp only [Pi.smul_apply, Complex.real_smul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      h2l0_0, h2l0_1, h2l1_0, h2l1_1, zero_mul, mul_zero, add_zero] at hrow
    exact ha0_ne (by linear_combination hrow)
  · intro heq; have hrow := congr_fun heq 0
    simp only [Pi.smul_apply, Complex.real_smul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      h2i0_0, h2i0_1, h2i1_0, h2i1_1, zero_mul, add_zero] at hrow
    set t := Real.tan (vertBeamPhaseAngle f₀ h c θ / 2)
    have hcomb : (((-(t - 1) * (√2 / 2) : ℝ) : ℂ)) *
        vertTransformedSteering 4 η₂ f₀ h c θ 0 = 0 := by
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one]
      linear_combination hrow
    rcases mul_eq_zero.mp hcomb with hz | ha0
    · have := Complex.ofReal_eq_zero.mp hz
      have : 0 < (t - 1) * (√2 / 2) := mul_pos (by linarith) (by positivity)
      linarith
    · exact ha0_ne ha0

/-- Counterexample to eq. (923): `I_{2P+1} ⊗ 1_{N_B}^T` has row dimension `2P + 1` rather than
`N_B` when `2P + 1 ≠ N_B` (witnessed by `P = 1, N_B = 2`). -/
theorem erratum_eq923_JV_shape :
    let P : ℕ := 1
    let N_B : ℕ := 2
    let paperJV : Matrix (Fin (2 * P + 1) × Fin 1) (Fin (2 * P + 1) × Fin N_B) ℂ :=
      (1 : Matrix (Fin (2 * P + 1)) (Fin (2 * P + 1)) ℂ) ⊗ₖ
        Matrix.of (fun (_ : Fin 1) (_ : Fin N_B) ↦ (1 : ℂ))
    0 < P ∧ 2 ≤ N_B ∧ Fintype.card (Fin (2 * P + 1) × Fin 1) ≠ Fintype.card (Fin N_B) ∧
      IsEmpty (Fin (2 * P + 1) × Fin 1 ≃ Fin N_B) ∧ paperJV (0, 0) (0, 0) = 1 := by
  intro P N_B paperJV
  refine ⟨by norm_num, by norm_num, by norm_num, ⟨fun e ↦ ?_⟩, by simp [paperJV]⟩
  have := Fintype.card_congr e; norm_num at this

/-- Counterexample to eq. (939): for `f₀ = 3e10`, `h = 0.005`, `c = 3e8`, `θ = π / 3 ∈ (0, π)`,
omitting `c` gives `arctan(tan(π f₀ h cos θ / c)) / (π f₀ h) = 1 / 6e8 ≠ 1 / 2 = cos θ`, whereas
restoring `c` recovers `θ`. -/
theorem erratum_eq939_missing_c :
    let f₀ : ℝ := 3e10
    let h : ℝ := 0.005
    let c : ℝ := 3e8
    let θ : ℝ := Real.pi / 3
    0 < f₀ ∧ 0 < h ∧ 0 < c ∧ θ ∈ Set.Ioo 0 Real.pi ∧
      Real.arctan (Real.tan (Real.pi * f₀ * h * Real.cos θ / c)) / (Real.pi * f₀ * h) ≠
        Real.cos θ ∧
      Real.arccos (Real.arctan (Real.tan (Real.pi * f₀ * h * Real.cos θ / c)) /
        (Real.pi * f₀ * h)) ≠ θ ∧
      Real.arccos (c * Real.arctan (Real.tan (Real.pi * f₀ * h * Real.cos θ / c)) /
        (Real.pi * f₀ * h)) = θ := by
  intro f₀ h c θ
  have hθ : θ ∈ Set.Ioo 0 Real.pi := by
    dsimp [θ]; exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hcos : Real.cos θ = 1 / 2 := Real.cos_pi_div_three
  have htan : Real.arctan (Real.tan (Real.pi * f₀ * h * Real.cos θ / c)) = Real.pi / 4 := by
    rw [show Real.pi * f₀ * h * Real.cos θ / c = Real.pi / 4 by rw [hcos]; dsimp [f₀, h, c]; ring,
      Real.tan_pi_div_four, Real.arctan_one]
  have hpaper : Real.arctan (Real.tan (Real.pi * f₀ * h * Real.cos θ / c)) / (Real.pi * f₀ * h) =
      1 / 6e8 := by rw [htan]; dsimp [f₀, h]; field_simp [Real.pi_ne_zero]; norm_num
  have hfix : c * Real.arctan (Real.tan (Real.pi * f₀ * h * Real.cos θ / c)) /
      (Real.pi * f₀ * h) = 1 / 2 := by
    rw [htan]; dsimp [f₀, h, c]; field_simp [Real.pi_ne_zero]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, hθ, by rw [hpaper, hcos]; norm_num,
    fun heq ↦ ?_, by rw [hfix, ← hcos, Real.arccos_cos hθ.1.le hθ.2.le]⟩
  have hcos_eq := congr_arg Real.cos heq
  rw [hpaper, Real.cos_arccos (by norm_num) (by norm_num), hcos] at hcos_eq; norm_num at hcos_eq

/-! ### 6. Eqs. (1023) and (1032) Perturbation Commutation Constraint -/

/-- Counterexample to eqs. (1023) & (1032): explicit invertible `2 × 2` complex matrices
`Ψ_D, Ψ_V` and perturbation `P_D` (with `P_V = 0`) satisfying
`(Ψ_D + P_D) * Ψ_V = Ψ_V * (Ψ_D + P_D)` and the Sylvester equation (1045), while violating both
eq. (1023) and eq. (1032). -/
theorem erratum_eq1023_commutation_typo :
    let Ψ_D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
      if (i : ℕ) = 0 then (if (j : ℕ) = 0 then 1 else -(1 / 10 : ℂ))
      else (if (j : ℕ) = 0 then 0 else -1)
    let Ψ_V : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
      if (i : ℕ) = (j : ℕ) then (if (i : ℕ) = 0 then 1 else -1) else 0
    let P_D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then (1 / 10 : ℂ) else 0
    let P_V : Matrix (Fin 2) (Fin 2) ℂ := 0
    Ψ_D.det ≠ 0 ∧ Ψ_V.det ≠ 0 ∧ (Ψ_D + P_D).det ≠ 0 ∧
      (Ψ_D + P_D) * (Ψ_V + P_V) = (Ψ_V + P_V) * (Ψ_D + P_D) ∧
      P_D * Ψ_V - Ψ_V * P_D = Ψ_V * Ψ_D - Ψ_D * Ψ_V ∧
      ((Ψ_Vᵀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Ψ_V) *ᵥ (fun p ↦ P_D p.2 p.1)) =
        (fun p ↦ (Ψ_V * Ψ_D - Ψ_D * Ψ_V) p.2 p.1) ∧
      (Ψ_D + P_D) * (Ψ_V + P_V) ≠ (Ψ_D + P_V) * (Ψ_V + P_D) ∧
      P_D * P_V - P_V * P_D ≠ Ψ_D * Ψ_V + P_V * Ψ_V + Ψ_D * P_D -
        Ψ_D * Ψ_V - Ψ_D * P_V - P_D * Ψ_V := by
  intro Ψ_D Ψ_V P_D P_V
  refine ⟨by simp [Ψ_D, Matrix.det_fin_two], by simp [Ψ_V, Matrix.det_fin_two],
    by simp [Ψ_D, P_D, Matrix.det_fin_two], ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ψ_D, Ψ_V, P_D, P_V, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ψ_D, Ψ_V, P_D, Matrix.mul_apply, Fin.sum_univ_two]
  · ext ⟨j, i⟩
    (fin_cases j <;> fin_cases i <;>
      simp [Ψ_D, Ψ_V, P_D, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.mul_apply])
    ring
  · intro heq; have h01 := congr_fun (congr_fun heq 0) 1
    simp [Ψ_D, Ψ_V, P_D, P_V, Matrix.mul_apply, Fin.sum_univ_two] at h01; norm_num at h01
  · intro heq; have h01 := congr_fun (congr_fun heq 0) 1
    simp [Ψ_D, Ψ_V, P_D, P_V, Matrix.mul_apply, Fin.sum_univ_two] at h01; norm_num at h01

end Papers.arxiv_2102_10746
