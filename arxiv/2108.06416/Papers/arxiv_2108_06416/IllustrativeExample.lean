module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Ignacio Huerta, Gonzalo
   Robledo, "An application of a nonuniform global stability problem to the study of
   parametrized polynomial automorphisms", arXiv:2108.06416 (v8),
   https://arxiv.org/abs/2108.06416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06416.PolynomialAutomorphisms

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Papers.arxiv_2108_06416.KarafyllisStability
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Illustrative Complex Two-Dimensional Cubic Automorphism Witness (`arXiv:2108.06416v8` §4.2)

Formalization of the complex 2D nonautonomous polynomial family `N_t` from §4.2 of
`arXiv:2108.06416v8`: `N_t(X, Y) = (λ X - e^{-t} (X + Y)³, λ Y + e^{-t} (X + Y)³)` (`λ < 0`),
its polynomial inverse `ejemploNInv`, properties `(i)`–`(iv)`, exact Jacobian operator norm
`‖JH(t, z)‖ = 6 e^{-t} ‖z₀ + z₁‖²`, shifted-ODE integration and `ODE.IsClassKInf` exponential
decay, `IsGUAS`, `SatisfiesBNNMYC` on every shift, and joint non-vacuity of `theorem_two_of_shifts`
(`\label{FT}`), all proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_06416.ejemploNH`, `ejemploN`, `ejemploNInv`, `isPolyInverse_ejemploN`:
  cubic perturbation, shifted family `N_t`, explicit polynomial inverse, and inverse witness.
* `satisfiesPolyPropI_ejemploNH`–`satisfiesPolyPropIV_ejemploNH`, `jacobiMatrixAt_ejemploNH`,
  `sq_jacobiMatrixAt_ejemploNH`, `norm_fderiv_ejemploNH_eq`: `(i)`–`(iv)` and Jacobian norm.
* `ejemploNShiftSolC`, `ejemploNGain`, `isShiftForwardComplete_ejemploN`, `isGUAS_ejemploN`,
  `joint_nonvacuity_theorem_two_illustrative`: integration, gain, `IsGUAS`, and Theorem 2.

## Source correspondence

* `main.tex` (`arXiv:2108.06416v8`, §4.2, `1223–1380`; `1328–1338`).

## Formalization Notes

* `main.tex:1328–1338` associates `N_t(X, Y) = (λ X - e^{-t}(X + Y)³, λ Y + e^{-t}(X + Y)³)` and
  `N_t^{-1}` with 4D real `\eqref{ejemploM}` (`main.tex:1227–1235`); under `X = x + i y,
  Y = z + i w`, `-e^{-t}(X + Y)³` yields `e^{-t}(3(w + y)²(x + z) - (x + z)³)` and
  `e^{-t}((w + y)³ - 3(x + z)²(w + y))`, differing in internal signs from `\eqref{ejemploM}`
  (`IllustrativeRealExample.lean`).
* `H3)` (`\label{robustez}`, `main.tex:1306–1307`, `SatisfiesPolyPropIV`) holds for any
  `0 < ε < 1` since `‖JH(t, z)‖ = 6 e^{-t} ‖z₀ + z₁‖²` decays as `e^{-t}` (`ε = 1 / 2` here).
-/

public section

namespace Papers.arxiv_2108_06416

open Filter Function MeasureTheory Matrix MvPolynomial Set
open scoped NNReal Topology

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
local notation "CEuc " n:arg => EuclideanSpace ℂ (Fin n)

/-! ### 1. Polynomial Families, Explicit Inverse, and Injectivity -/

section PolynomialAndInverse

/-- Homogeneous cubic perturbation `H(t, X, Y) = (-e^{-t} (X + Y)³, e^{-t} (X + Y)³)` of §4.2. -/
noncomputable def ejemploNH (t : ℝ) : Fin 2 → MvPolynomial (Fin 2) ℂ :=
  ![-MvPolynomial.C (Real.exp (-t) : ℂ) * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 3,
    MvPolynomial.C (Real.exp (-t) : ℂ) * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 3]

theorem ejemploNH_def (t : ℝ) : ejemploNH t =
    ![-MvPolynomial.C (Real.exp (-t) : ℂ) * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 3,
      MvPolynomial.C (Real.exp (-t) : ℂ) * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 3] := by rfl

@[simp, grind =] theorem ejemploNH_apply_zero (t : ℝ) :
    ejemploNH t 0 = -C (Real.exp (-t) : ℂ) * (X 0 + X 1) ^ 3 := by rfl

@[simp, grind =] theorem ejemploNH_apply_one (t : ℝ) :
    ejemploNH t 1 = C (Real.exp (-t) : ℂ) * (X 0 + X 1) ^ 3 := by rfl

@[grind =] theorem evalPolyFamily_ejemploNH_apply_zero (t : ℝ) (z : CEuc 2) :
    evalPolyFamily ejemploNH t z 0 = -(Real.exp (-t) : ℂ) * (z 0 + z 1) ^ 3 := by simp

@[grind =] theorem evalPolyFamily_ejemploNH_apply_one (t : ℝ) (z : CEuc 2) :
    evalPolyFamily ejemploNH t z 1 = (Real.exp (-t) : ℂ) * (z 0 + z 1) ^ 3 := by simp

/-- Shifted linear-cubic family `N_t(X, Y) = (λ X - e^{-t}(X + Y)³, λ Y + e^{-t}(X + Y)³)`. -/
noncomputable def ejemploN (lam : ℝ) : ℝ → Fin 2 → MvPolynomial (Fin 2) ℂ :=
  shiftedLinearCubicPoly lam ejemploNH

theorem ejemploN_def (lam : ℝ) : ejemploN lam = shiftedLinearCubicPoly lam ejemploNH := by rfl

@[simp, grind =] theorem ejemploN_apply (lam t : ℝ) (i : Fin 2) :
    ejemploN lam t i = shiftedLinearCubicPoly lam ejemploNH t i := by rfl

@[grind =] theorem evalPolyFamily_ejemploN_apply_zero (lam t : ℝ) (z : CEuc 2) :
    evalPolyFamily (ejemploN lam) t z 0 =
      (lam : ℂ) * z 0 - (Real.exp (-t) : ℂ) * (z 0 + z 1) ^ 3 := by simp [ejemploN, sub_eq_add_neg]

@[grind =] theorem evalPolyFamily_ejemploN_apply_one (lam t : ℝ) (z : CEuc 2) :
    evalPolyFamily (ejemploN lam) t z 1 =
      (lam : ℂ) * z 1 + (Real.exp (-t) : ℂ) * (z 0 + z 1) ^ 3 := by simp [ejemploN]

/-- Explicit polynomial inverse `N_t⁻¹ = (N_{1_t}, N_{2_t})` (`main.tex:1335–1336`). -/
noncomputable def ejemploNInv (lam t : ℝ) : Fin 2 → MvPolynomial (Fin 2) ℂ :=
  ![C ((lam⁻¹ : ℝ) : ℂ) * (X 0 + C ((Real.exp (-t) * lam⁻¹ ^ 3 : ℝ) : ℂ) * (X 0 + X 1) ^ 3),
    C ((lam⁻¹ : ℝ) : ℂ) * (X 1 - C ((Real.exp (-t) * lam⁻¹ ^ 3 : ℝ) : ℂ) * (X 0 + X 1) ^ 3)]

theorem ejemploNInv_def (lam t : ℝ) : ejemploNInv lam t =
    ![C ((lam⁻¹ : ℝ) : ℂ) * (X 0 + C ((Real.exp (-t) * lam⁻¹ ^ 3 : ℝ) : ℂ) * (X 0 + X 1) ^ 3),
      C ((lam⁻¹ : ℝ) : ℂ) *
        (X 1 - C ((Real.exp (-t) * lam⁻¹ ^ 3 : ℝ) : ℂ) * (X 0 + X 1) ^ 3)] := by rfl

@[simp, grind =] theorem ejemploNInv_apply_zero (lam t : ℝ) : ejemploNInv lam t 0 =
    C ((lam⁻¹ : ℝ) : ℂ) *
      (X 0 + C ((Real.exp (-t) * lam⁻¹ ^ 3 : ℝ) : ℂ) * (X 0 + X 1) ^ 3) := by rfl

@[simp, grind =] theorem ejemploNInv_apply_one (lam t : ℝ) : ejemploNInv lam t 1 =
    C ((lam⁻¹ : ℝ) : ℂ) *
      (X 1 - C ((Real.exp (-t) * lam⁻¹ ^ 3 : ℝ) : ℂ) * (X 0 + X 1) ^ 3) := by rfl

/-- For `lam ≠ 0`, `ejemploNInv lam t` is a two-sided formal inverse of `ejemploN lam t`. -/
theorem isPolyInverse_ejemploN {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    MvPolynomial.IsPolyInverse (ejemploN lam t) (ejemploNInv lam t) := by
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  rw [MvPolynomial.isPolyInverse_iff_eval]
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩ <;>
    (ext i; fin_cases i <;>
      simp [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_pow, sub_eq_add_neg] <;>
      field_simp [hlamC] <;> ring)

/-- For `lam ≠ 0` and `t : ℝ`, `ejemploN lam t` admits a polynomial inverse. -/
theorem hasPolyInverse_ejemploN {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    MvPolynomial.HasPolyInverse (ejemploN lam t) :=
  (MvPolynomial.hasPolyInverse_def _).mpr ⟨ejemploNInv lam t, isPolyInverse_ejemploN hlam t⟩

/-- For `lam ≠ 0` and `t : ℝ`, `evalPolyFamily (ejemploN lam) t` is injective on `ℂ²`. -/
theorem injective_evalPolyFamily_ejemploN {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    Function.Injective (evalPolyFamily (ejemploN lam) t) := by
  have hinv := (MvPolynomial.isPolyInverse_iff_eval _ _).mp (isPolyInverse_ejemploN hlam t)
  intro z₁ z₂ hz
  have hfe : (fun j ↦ eval z₁.ofLp (ejemploN lam t j)) = fun j ↦ eval z₂.ofLp (ejemploN lam t j) :=
    funext fun j ↦ by simpa only [evalPolyFamily_apply] using congrArg (fun v : CEuc 2 ↦ v j) hz
  ext i; exact (congrFun (hinv.1 z₁.ofLp) i).symm.trans
    ((congrArg (fun u ↦ eval u (ejemploNInv lam t i)) hfe).trans (congrFun (hinv.1 z₂.ofLp) i))

/-- For `lam ≠ 0`, `evalPolyFamily (ejemploN lam)` is eventually injective. -/
theorem isEventuallyInjective_ejemploN {lam : ℝ} (hlam : lam ≠ 0) :
    IsEventuallyInjective (evalPolyFamily (ejemploN lam)) :=
  isEventuallyInjective_iff.mpr ⟨0, le_rfl, fun t _ ↦ injective_evalPolyFamily_ejemploN hlam t⟩

/-- For `lam ≠ 0`, `evalPolyFamily (ejemploN lam)` is partially injective. -/
theorem isPartiallyInjective_ejemploN {lam : ℝ} (hlam : lam ≠ 0) :
    IsPartiallyInjective (evalPolyFamily (ejemploN lam)) :=
  (isEventuallyInjective_ejemploN hlam).isPartiallyInjective

end PolynomialAndInverse

/-! ### 2. Verification of Properties `(i)`–`(iv)` and Exact Jacobian Operator Norm -/

section PropertiesItoIV

/-- Property `(i)` holds for `ejemploN lam` for every `lam : ℝ`. -/
theorem satisfiesPolyPropI_ejemploNH (lam : ℝ) : SatisfiesPolyPropI lam ejemploNH := by
  rw [satisfiesPolyPropI_iff]; intro z
  rw [show (fun t : ℝ ↦ evalPolyFamily (shiftedLinearCubicPoly lam ejemploNH) t z) =
      (EuclideanSpace.equiv (Fin 2) ℂ).symm ∘ fun t : ℝ ↦
        ![(lam : ℂ) * z 0 - (Real.exp (-t) : ℂ) * (z 0 + z 1) ^ 3,
          (lam : ℂ) * z 1 + (Real.exp (-t) : ℂ) * (z 0 + z 1) ^ 3] by
    ext t i; fin_cases i <;> simp [sub_eq_add_neg]]
  exact ((EuclideanSpace.equiv (Fin 2) ℂ).symm.continuous.comp (continuous_pi_iff.mpr fun i ↦ by
    fin_cases i <;> dsimp only <;> fun_prop)).continuousOn

/-- Explicit `2 × 2` complex Jacobian matrix of `ejemploNH t` at `z`. -/
theorem jacobiMatrixAt_ejemploNH (t : ℝ) (z : Fin 2 → ℂ) :
    TauCeti.jacobiMatrixAt (ejemploNH t) z =
      (3 * (Real.exp (-t) : ℂ) * (z 0 + z 1) ^ 2) • !![(-1 : ℂ), -1; 1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.jacobiMatrixAt_apply, pderiv_X] <;> ring

/-- Nilpotency of `TauCeti.jacobiMatrixAt (ejemploNH t) z` of index `2`: `JH(t, z)² = 0`. -/
theorem sq_jacobiMatrixAt_ejemploNH (t : ℝ) (z : Fin 2 → ℂ) :
    (TauCeti.jacobiMatrixAt (ejemploNH t) z) ^ 2 = 0 := by
  rw [jacobiMatrixAt_ejemploNH, smul_pow, show (!![(-1 : ℂ), -1; 1, 1] :
      Matrix (Fin 2) (Fin 2) ℂ) ^ 2 = 0 by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    smul_zero]

/-- Property `(ii)` holds for `ejemploNH`. -/
theorem satisfiesPolyPropII_ejemploNH : SatisfiesPolyPropII ejemploNH := by
  rw [satisfiesPolyPropII_iff]
  refine fun t _ ↦ ⟨fun z ↦ ⟨2, sq_jacobiMatrixAt_ejemploNH t z⟩, fun i ↦ ?_⟩
  have hp : ((X 0 + X 1 : MvPolynomial (Fin 2) ℂ) ^ 3).IsHomogeneous 3 := by
    simpa using ((isHomogeneous_X ℂ (0 : Fin 2)).add (isHomogeneous_X ℂ (1 : Fin 2))).pow 3
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · exact Or.inr (by rw [ejemploNH_apply_zero, ← C_neg]; exact hp.C_mul _)
  · exact Or.inr (hp.C_mul _)

private lemma norm_add_sq_le_two_sum_sq {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_add_le u v)
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

/-- Explicit cubic norm bound `‖H(t, z)‖ ≤ 4 e^{-t} ‖z‖³` for all `t : ℝ` and `z : ℂ²`. -/
theorem norm_evalPolyFamily_ejemploNH_le (t : ℝ) (z : CEuc 2) :
    ‖evalPolyFamily ejemploNH t z‖ ≤ 4 * Real.exp (-t) * ‖z‖ ^ 3 := by
  have he : 0 ≤ Real.exp (-t) := Real.exp_nonneg _
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h01 : ‖z 0 + z 1‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 :=
    (norm_add_sq_le_two_sum_sq _ _).trans_eq (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two])
  have hp01 : ‖z 0 + z 1‖ ^ 6 ≤ 8 * ‖z‖ ^ 6 :=
    ((pow_le_pow_left₀ (sq_nonneg _) h01 3).trans_eq (by ring)).trans_eq' (by ring)
  change ‖evalPolyFamily ejemploNH t z 0‖ ^ 2 + ‖evalPolyFamily ejemploNH t z 1‖ ^ 2 ≤ _
  rw [evalPolyFamily_ejemploNH_apply_zero, evalPolyFamily_ejemploNH_apply_one, norm_mul, norm_neg]
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg he]
  nlinarith [sq_nonneg (Real.exp (-t)), show (‖z 0 + z 1‖ ^ 3) ^ 2 = ‖z 0 + z 1‖ ^ 6 by ring,
    show (4 * Real.exp (-t) * ‖z‖ ^ 3) ^ 2 = 16 * Real.exp (-t) ^ 2 * ‖z‖ ^ 6 by ring]

/-- Property `(iii)` holds for `ejemploNH` with `C = 4` and `a(t) = e^{-t}`. -/
theorem satisfiesPolyPropIII_ejemploNH :
    SatisfiesPolyPropIII ejemploNH 4 (fun t ↦ Real.exp (-t)) :=
  satisfiesPolyPropIII_iff.mpr ⟨by norm_num, (Real.continuous_exp.comp continuous_neg).continuousOn,
    ⟨1, fun t ht ↦ Real.exp_le_one_iff.mpr (by linarith)⟩,
    fun t _ z ↦ norm_evalPolyFamily_ejemploNH_le t z⟩

/-- Exact complex Fréchet derivative operator norm formula of §4.2 (`main.tex:1295`):
`‖JH(t, z)‖ = 6 e^{-t} ‖z₀ + z₁‖²`. -/
theorem norm_fderiv_ejemploNH_eq (t : ℝ) (z : CEuc 2) :
    ‖fderiv ℂ (evalPolyFamily ejemploNH t) z‖ = 6 * Real.exp (-t) * ‖z 0 + z 1‖ ^ 2 := by
  let L := fderiv ℂ (evalPolyFamily ejemploNH t) z
  let e : ℝ := Real.exp (-t); let a : ℝ := ‖z 0 + z 1‖ ^ 2
  have he : 0 ≤ e := Real.exp_nonneg _; have ha : 0 ≤ a := sq_nonneg _
  have hL_sq : ∀ w : CEuc 2, ‖L w‖ ^ 2 = 18 * e ^ 2 * a ^ 2 * ‖w 0 + w 1‖ ^ 2 := fun w ↦ by
    have hmv : ∀ i : Fin 2, L w i = (((3 * (e : ℂ) * (z 0 + z 1) ^ 2) •
        !![(-1 : ℂ), -1; 1, 1]).mulVec w.ofLp) i := fun i ↦ by
      dsimp only [L]; rw [fderiv_evalPolyFamily_eq_jacobiMatrixAt, jacobiMatrixAt_ejemploNH]
      change (Matrix.toLpLin 2 2 _ w) i = _; rw [Matrix.toLpLin_apply]
    have h01 : L w 0 = -(3 * (e : ℂ) * (z 0 + z 1) ^ 2 * (w 0 + w 1)) ∧
        L w 1 = 3 * (e : ℂ) * (z 0 + z 1) ^ 2 * (w 0 + w 1) :=
      ⟨by rw [hmv 0]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring,
       by rw [hmv 1]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring⟩
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; change ‖L w 0‖ ^ 2 + ‖L w 1‖ ^ 2 = _
    rw [h01.1, h01.2, norm_neg]; simp only [norm_mul, norm_pow, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg he]; dsimp only [a]; ring
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound L (by positivity) fun w ↦ ?_) ?_
  · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), hL_sq w]
    have hw : ‖w‖ ^ 2 = ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    nlinarith [norm_add_sq_le_two_sum_sq (w 0) (w 1), sq_nonneg (e * a)]
  · let w₀ : CEuc 2 := WithLp.toLp 2 ![1, 1]
    have hw₀ : ‖w₀‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [w₀]; norm_num
    have hLw₀ : ‖L w₀‖ = 6 * e * a * ‖w₀‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), hL_sq w₀, mul_pow, hw₀,
        show w₀ 0 = 1 from rfl, show w₀ 1 = 1 from rfl, show (1 : ℂ) + 1 = 2 by norm_num,
        Complex.norm_ofNat]; ring
    exact le_of_mul_le_mul_right (hLw₀ ▸ L.le_opNorm w₀) (norm_pos_iff.mpr fun h ↦ by
      simpa [w₀] using congrArg (fun v : CEuc 2 ↦ v 0) h)

/-- Property `(iv)` holds for `ejemploN lam` whenever `lam < 0` (with `ε = 1 / 2`). -/
theorem satisfiesPolyPropIV_ejemploNH {lam : ℝ} (hlam : lam < 0) :
    SatisfiesPolyPropIV lam ejemploNH := by
  rw [satisfiesPolyPropIV_iff]; refine ⟨1 / 2, by norm_num, fun ω hω ↦ ?_⟩
  obtain ⟨_, B, hB⟩ := isBoundedPiecewiseContinuous_iff.mp hω
  let B₀ := max B 0; let M := 12 * B₀ ^ 2 + 1; let δ := (-lam) / 2
  have hM : 0 < M := by positivity
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  refine ⟨2 * Real.log (M / δ), δ, by dsimp only [δ]; linarith, fun t ht0 htT ↦ ?_⟩
  have hsq : ‖ω t‖ ^ 2 ≤ B₀ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (le_max_right B 0)).mpr ((hB t ht0).trans (le_max_left B 0))
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
  have h01 : ‖ω t 0 + ω t 1‖ ^ 2 ≤ 2 * B₀ ^ 2 := (norm_add_sq_le_two_sum_sq _ _).trans (by linarith)
  have hM_le : M ≤ δ * Real.exp ((1 / 2 : ℝ) * t) := ((div_le_iff₀ hδ).mp
    ((Real.exp_log (div_pos hM hδ)) ▸ Real.exp_le_exp.mpr (by linarith))).trans_eq (mul_comm _ _)
  calc ‖fderiv ℂ (evalPolyFamily ejemploNH t) (ω t)‖
      = 6 * Real.exp (-t) * ‖ω t 0 + ω t 1‖ ^ 2 := norm_fderiv_ejemploNH_eq t (ω t)
    _ ≤ M * Real.exp (-t) := by
        have hM6 : 6 * (2 * B₀ ^ 2) ≤ M := by dsimp only [M]; linarith
        nlinarith [Real.exp_nonneg (-t)]
    _ ≤ (δ * Real.exp ((1 / 2 : ℝ) * t)) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right hM_le (Real.exp_nonneg _)
    _ = δ * Real.exp (-(1 / 2 : ℝ) * t) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

end PropertiesItoIV

/-! ### 3. Explicit Shifted-System Integration, `IsGUAS`, and Joint Non-Vacuity -/

section ShiftedIntegrationAndStability

/-- Exact sum coordinate `s(t) = z₀(t) + z₁(t) = exp(λ(t - t₀)) (u₀(0) + u₀(1))`. -/
noncomputable def ejemploNShiftSum (lam t₀ : ℝ) (u₀ : CEuc 2) (t : ℝ) : ℂ :=
  (Real.exp (lam * (t - t₀)) : ℂ) * (u₀ 0 + u₀ 1)

theorem ejemploNShiftSum_def (lam t₀ : ℝ) (u₀ : CEuc 2) (t : ℝ) :
    ejemploNShiftSum lam t₀ u₀ t = (Real.exp (lam * (t - t₀)) : ℂ) * (u₀ 0 + u₀ 1) := by rfl

private noncomputable def shiftForcing (lam : ℝ) (c : CEuc 2) (t₀ : ℝ) (u₀ : CEuc 2)
    (τ : ℝ) : ℂ :=
  (Real.exp (-τ) : ℂ) * ((ejemploNShiftSum lam t₀ u₀ τ + c 0 + c 1) ^ 3 - (c 0 + c 1) ^ 3)

private lemma continuous_shiftForcing (lam : ℝ) (c : CEuc 2) (t₀ : ℝ) (u₀ : CEuc 2) :
    Continuous (shiftForcing lam c t₀ u₀) := by unfold shiftForcing ejemploNShiftSum; fun_prop

/-- Explicit first coordinate `z₀(t)` of `z' = N_t(z + c) - N_t(c)`. -/
noncomputable def ejemploNShiftSol₀ (lam : ℝ) (c : CEuc 2) (t₀ : ℝ) (u₀ : CEuc 2) (t : ℝ) : ℂ :=
  (Real.exp (lam * t) : ℂ) * ((Real.exp (-lam * t₀) : ℂ) * u₀ 0 -
    ∫ τ in t₀..t, (Real.exp (-lam * τ) : ℂ) * ((Real.exp (-τ) : ℂ) *
      ((ejemploNShiftSum lam t₀ u₀ τ + c 0 + c 1) ^ 3 - (c 0 + c 1) ^ 3)))

theorem ejemploNShiftSol₀_def (lam : ℝ) (c : CEuc 2) (t₀ : ℝ) (u₀ : CEuc 2) (t : ℝ) :
    ejemploNShiftSol₀ lam c t₀ u₀ t = (Real.exp (lam * t) : ℂ) * ((Real.exp (-lam * t₀) : ℂ) *
      u₀ 0 - ∫ τ in t₀..t, (Real.exp (-lam * τ) : ℂ) * ((Real.exp (-τ) : ℂ) *
        ((ejemploNShiftSum lam t₀ u₀ τ + c 0 + c 1) ^ 3 - (c 0 + c 1) ^ 3))) := by rfl

/-- Explicit second coordinate `z₁(t)` of `z' = N_t(z + c) - N_t(c)`. -/
noncomputable def ejemploNShiftSol₁ (lam : ℝ) (c : CEuc 2) (t₀ : ℝ) (u₀ : CEuc 2) (t : ℝ) : ℂ :=
  (Real.exp (lam * t) : ℂ) * ((Real.exp (-lam * t₀) : ℂ) * u₀ 1 +
    ∫ τ in t₀..t, (Real.exp (-lam * τ) : ℂ) * ((Real.exp (-τ) : ℂ) *
      ((ejemploNShiftSum lam t₀ u₀ τ + c 0 + c 1) ^ 3 - (c 0 + c 1) ^ 3)))

theorem ejemploNShiftSol₁_def (lam : ℝ) (c : CEuc 2) (t₀ : ℝ) (u₀ : CEuc 2) (t : ℝ) :
    ejemploNShiftSol₁ lam c t₀ u₀ t = (Real.exp (lam * t) : ℂ) * ((Real.exp (-lam * t₀) : ℂ) *
      u₀ 1 + ∫ τ in t₀..t, (Real.exp (-lam * τ) : ℂ) * ((Real.exp (-τ) : ℂ) *
        ((ejemploNShiftSum lam t₀ u₀ τ + c 0 + c 1) ^ 3 - (c 0 + c 1) ^ 3))) := by rfl

/-- Explicit global solution `t ↦ z(t) ∈ ℂ²` of `z'(t) = N_t(z(t) + c) - N_t(c)`, `z(t₀) = u₀`. -/
noncomputable def ejemploNShiftSolC (lam : ℝ) (c : CEuc 2) (t₀ : ℝ) (u₀ : CEuc 2)
    (t : ℝ) : CEuc 2 :=
  WithLp.toLp 2 ![ejemploNShiftSol₀ lam c t₀ u₀ t, ejemploNShiftSol₁ lam c t₀ u₀ t]

theorem ejemploNShiftSolC_def (lam : ℝ) (c : CEuc 2) (t₀ : ℝ) (u₀ : CEuc 2) (t : ℝ) :
    ejemploNShiftSolC lam c t₀ u₀ t =
      WithLp.toLp 2 ![ejemploNShiftSol₀ lam c t₀ u₀ t, ejemploNShiftSol₁ lam c t₀ u₀ t] := by rfl

@[simp, grind =] theorem ejemploNShiftSolC_apply_zero (lam : ℝ) (c : CEuc 2) (t₀ : ℝ)
    (u₀ : CEuc 2) (t : ℝ) :
    ejemploNShiftSolC lam c t₀ u₀ t 0 = ejemploNShiftSol₀ lam c t₀ u₀ t := by rfl

@[simp, grind =] theorem ejemploNShiftSolC_apply_one (lam : ℝ) (c : CEuc 2) (t₀ : ℝ)
    (u₀ : CEuc 2) (t : ℝ) :
    ejemploNShiftSolC lam c t₀ u₀ t 1 = ejemploNShiftSol₁ lam c t₀ u₀ t := by rfl

private lemma ofReal_exp_mul_exp_neg (a : ℝ) : (Real.exp a : ℂ) * (Real.exp (-a) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]

/-- Initial condition `ejemploNShiftSolC lam c t₀ u₀ t₀ = u₀`. -/
@[simp] theorem ejemploNShiftSolC_initial (lam : ℝ) (c : CEuc 2) (t₀ : ℝ) (u₀ : CEuc 2) :
    ejemploNShiftSolC lam c t₀ u₀ t₀ = u₀ := by
  ext i; rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp only [ejemploNShiftSolC_apply_zero, ejemploNShiftSolC_apply_one, ejemploNShiftSol₀_def,
      ejemploNShiftSol₁_def, intervalIntegral.integral_same, sub_zero, add_zero, neg_mul,
      ← mul_assoc, ofReal_exp_mul_exp_neg, one_mul]

/-- Exact sum identity `z₀(t) + z₁(t) = exp(λ(t - t₀)) (u₀(0) + u₀(1))`. -/
theorem ejemploNShiftSolC_zero_add_one (lam : ℝ) (c : CEuc 2) (t₀ : ℝ) (u₀ : CEuc 2) (t : ℝ) :
    ejemploNShiftSolC lam c t₀ u₀ t 0 + ejemploNShiftSolC lam c t₀ u₀ t 1 =
      ejemploNShiftSum lam t₀ u₀ t := by
  rw [ejemploNShiftSolC_apply_zero, ejemploNShiftSolC_apply_one, ejemploNShiftSol₀_def,
    ejemploNShiftSol₁_def, ejemploNShiftSum_def, ← show
      (Real.exp (lam * t) : ℂ) * (Real.exp (-lam * t₀) : ℂ) =
        (Real.exp (lam * (t - t₀)) : ℂ) by rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring]
  ring

private lemma hasDerivAt_duhamel (lam : ℝ) (sgn : ℂ) {g : ℝ → ℂ} (hg : Continuous g) (t₀ : ℝ)
    (u : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Real.exp (lam * s) : ℂ) * ((Real.exp (-lam * t₀) : ℂ) * u +
        sgn * ∫ τ in t₀..s, (Real.exp (-lam * τ) : ℂ) * g τ))
      ((lam : ℂ) * ((Real.exp (lam * t) : ℂ) * ((Real.exp (-lam * t₀) : ℂ) * u +
        sgn * ∫ τ in t₀..t, (Real.exp (-lam * τ) : ℂ) * g τ)) + sgn * g t) t := by
  let f : ℝ → ℂ := fun τ ↦ (Real.exp (-lam * τ) : ℂ) * g τ
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hexp : HasDerivAt (fun s : ℝ ↦ (Real.exp (lam * s) : ℂ))
      ((lam : ℂ) * (Real.exp (lam * t) : ℂ)) t := by
    simpa [mul_comm, Complex.ofReal_mul] using (((hasDerivAt_id' t).const_mul lam).exp).ofReal_comp
  have hI := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable t₀ t)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  refine (hexp.mul (((hasDerivAt_const t ((Real.exp (-lam * t₀) : ℂ) * u)).add
    (hI.const_mul sgn)).congr_deriv (zero_add _))).congr_deriv ?_
  have hinv : (Real.exp (lam * t) : ℂ) * (Real.exp (-lam * t) : ℂ) = 1 := by
    simpa [neg_mul] using ofReal_exp_mul_exp_neg (lam * t)
  simp only [f, Pi.add_apply]; linear_combination (sgn * g t) * hinv

/-- Exact derivative: `ejemploNShiftSolC lam c t₀ u₀` solves `z' = N_t(z + c) - N_t(c)`. -/
theorem hasDerivAt_ejemploNShiftSolC (lam : ℝ) (c : CEuc 2) (t₀ : ℝ) (u₀ : CEuc 2) (t : ℝ) :
    HasDerivAt (ejemploNShiftSolC lam c t₀ u₀)
      (evalPolyFamily (ejemploN lam) t (ejemploNShiftSolC lam c t₀ u₀ t + c) -
        evalPolyFamily (ejemploN lam) t c) t := by
  have hd0 : HasDerivAt (ejemploNShiftSol₀ lam c t₀ u₀)
      ((lam : ℂ) * ejemploNShiftSol₀ lam c t₀ u₀ t - shiftForcing lam c t₀ u₀ t) t := by
    have h := hasDerivAt_duhamel lam (-1) (continuous_shiftForcing lam c t₀ u₀) t₀ (u₀ 0) t
    simp only [neg_one_mul, ← sub_eq_add_neg] at h; exact h
  have hd1 : HasDerivAt (ejemploNShiftSol₁ lam c t₀ u₀)
      ((lam : ℂ) * ejemploNShiftSol₁ lam c t₀ u₀ t + shiftForcing lam c t₀ u₀ t) t := by
    have h := hasDerivAt_duhamel lam 1 (continuous_shiftForcing lam c t₀ u₀) t₀ (u₀ 1) t
    simp only [one_mul] at h; exact h
  let d : Fin 2 → ℂ := ![(lam : ℂ) * ejemploNShiftSol₀ lam c t₀ u₀ t - shiftForcing lam c t₀ u₀ t,
    (lam : ℂ) * ejemploNShiftSol₁ lam c t₀ u₀ t + shiftForcing lam c t₀ u₀ t]
  have hpi : HasDerivAt (fun s (i : Fin 2) ↦
      ![ejemploNShiftSol₀ lam c t₀ u₀, ejemploNShiftSol₁ lam c t₀ u₀] i s) d t :=
    ((hasFDerivAt_pi (𝕜 := ℝ) (x := t) (φ' := fun i ↦
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (d i))).mpr (fun i ↦ by
        fin_cases i <;> [exact hd0.hasFDerivAt; exact hd1.hasFDerivAt])).hasDerivAt.congr_deriv
      (by ext i; simp)
  have hcomp : HasDerivAt ((EuclideanSpace.equiv (Fin 2) ℂ).symm ∘ _)
      ((EuclideanSpace.equiv (Fin 2) ℂ).symm d) t :=
    ((EuclideanSpace.equiv (Fin 2) ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap
      |>.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hpi
  rw [← show ejemploNShiftSolC lam c t₀ u₀ = (EuclideanSpace.equiv (Fin 2) ℂ).symm ∘
      fun s (i : Fin 2) ↦ ![ejemploNShiftSol₀ lam c t₀ u₀, ejemploNShiftSol₁ lam c t₀ u₀] i s by
    ext s i; fin_cases i <;> rfl] at hcomp
  refine hcomp.congr_deriv ?_
  have hs_eq : ejemploNShiftSol₀ lam c t₀ u₀ t + c 0 + (ejemploNShiftSol₁ lam c t₀ u₀ t + c 1) =
      ejemploNShiftSum lam t₀ u₀ t + c 0 + c 1 := by
    have h := ejemploNShiftSolC_zero_add_one lam c t₀ u₀ t
    rw [ejemploNShiftSolC_apply_zero, ejemploNShiftSolC_apply_one] at h; rw [← h]; ring
  ext i; simp only [PiLp.sub_apply]
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
    [ (change d 0 = _; rw [evalPolyFamily_ejemploN_apply_zero, evalPolyFamily_ejemploN_apply_zero]);
      (change d 1 = _; rw [evalPolyFamily_ejemploN_apply_one,
        evalPolyFamily_ejemploN_apply_one]) ] <;>
    (dsimp only [d]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
      ejemploNShiftSolC_apply_zero, ejemploNShiftSolC_apply_one, shiftForcing]; rw [hs_eq]; ring)

/-- Polynomial `ODE.IsClassKInf` norm gain `2 ((1 + 24 R²) r + 24 R r² + 8 r³)`. -/
noncomputable def ejemploNGain (R r : ℝ) : ℝ :=
  2 * ((1 + 24 * R ^ 2) * r + 24 * R * r ^ 2 + 8 * r ^ 3)

theorem ejemploNGain_def (R r : ℝ) :
    ejemploNGain R r = 2 * ((1 + 24 * R ^ 2) * r + 24 * R * r ^ 2 + 8 * r ^ 3) := by rfl

theorem isClassKInf_ejemploNGain {R : ℝ} (hR : 0 ≤ R) : ODE.IsClassKInf (ejemploNGain R) := by
  rw [ODE.isClassKInf_iff]
  refine ⟨⟨by unfold ejemploNGain; fun_prop, by simp [ejemploNGain], fun a ha b _ hab ↦ ?_⟩, ?_⟩
  · dsimp only [ejemploNGain]
    have := pow_lt_pow_left₀ hab ha (by decide : 3 ≠ 0)
    have : 24 * R * a ^ 2 ≤ 24 * R * b ^ 2 := by gcongr
    nlinarith [sq_nonneg R]
  · refine Filter.tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    dsimp only [ejemploNGain, id]; nlinarith [sq_nonneg R, sq_nonneg r, mul_nonneg hR (sq_nonneg r)]

private lemma norm_ejemploNShiftSol_coord_le {lam : ℝ} (hlam : lam < 0) (c : CEuc 2) {t₀ t : ℝ}
    (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) (u₀ : CEuc 2) (i : Fin 2) :
    ‖ejemploNShiftSolC lam c t₀ u₀ t i‖ ≤
      ((1 + 24 * ‖c‖ ^ 2) * ‖u₀‖ + 24 * ‖c‖ * ‖u₀‖ ^ 2 + 8 * ‖u₀‖ ^ 3) *
        Real.exp (lam * (t - t₀)) := by
  let r := ‖u₀‖; let R := ‖c‖; let M := 2 * r * (4 * r ^ 2 + 12 * R * r + 12 * R ^ 2)
  have hr : 0 ≤ r := norm_nonneg _; have hR : 0 ≤ R := norm_nonneg _
  let bnd : ℝ → ℝ := fun τ ↦ Real.exp (-lam * t₀) * M * Real.exp (-τ)
  have hbnd : ∀ τ ∈ Ioc t₀ t,
      ‖(Real.exp (-lam * τ) : ℂ) * shiftForcing lam c t₀ u₀ τ‖ ≤ bnd τ := fun τ hτ ↦ by
    let w := ejemploNShiftSum lam t₀ u₀ τ; let a := c 0 + c 1
    have hsum_le : ∀ v : CEuc 2, ‖v 0 + v 1‖ ≤ 2 * ‖v‖ := fun v ↦
      (norm_add_le _ _).trans (by linarith [PiLp.norm_apply_le v 0, PiLp.norm_apply_le v 1])
    have hs_norm : ‖w‖ ≤ Real.exp (lam * (τ - t₀)) * (2 * r) := by
      dsimp only [w]; rw [ejemploNShiftSum_def, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hsum_le u₀) (Real.exp_nonneg _)
    have hs_le : ‖w‖ ≤ 2 * r := hs_norm.trans (mul_le_of_le_one_left (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hlam.le (sub_nonneg.mpr hτ.1.le))))
    have ha_le : ‖a‖ ≤ 2 * R := hsum_le c
    have hq : ‖w ^ 2 + 3 * a * w + 3 * a ^ 2‖ ≤ 4 * r ^ 2 + 12 * R * r + 12 * R ^ 2 := by
      have htri : ‖w ^ 2 + 3 * a * w + 3 * a ^ 2‖ ≤ ‖w‖ ^ 2 + 3 * ‖a‖ * ‖w‖ + 3 * ‖a‖ ^ 2 :=
        ((norm_add_le (w ^ 2 + 3 * a * w) (3 * a ^ 2)).trans (add_le_add (norm_add_le _ _)
          le_rfl)).trans_eq (by simp only [norm_mul, norm_pow, Complex.norm_ofNat])
      nlinarith [norm_nonneg w, norm_nonneg a]
    have hcube : ‖(w + a) ^ 3 - a ^ 3‖ ≤ Real.exp (lam * (τ - t₀)) * M := by
      rw [show (w + a) ^ 3 - a ^ 3 = w * (w ^ 2 + 3 * a * w + 3 * a ^ 2) by ring, norm_mul]
      exact (mul_le_mul hs_norm hq (norm_nonneg _)
        (by positivity)).trans_eq (by dsimp only [M]; ring)
    have hexp_eq : Real.exp (-lam * τ) * Real.exp (lam * (τ - t₀)) = Real.exp (-lam * t₀) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [shiftForcing]; rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _), add_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcube (Real.exp_nonneg _))
      (Real.exp_nonneg _)).trans_eq (by dsimp only [bnd]; rw [← hexp_eq]; ring)
  have hint_bnd : ‖∫ τ in t₀..t, (Real.exp (-lam * τ) : ℂ) * shiftForcing lam c t₀ u₀ τ‖ ≤
      Real.exp (-lam * t₀) * M := by
    have hd : ∀ τ ∈ uIcc t₀ t,
        HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-τ)) τ := fun τ _ ↦
      ((hasDerivAt_id' τ).neg.exp.neg).congr_deriv (by simp)
    have hint_exp : ∫ τ in t₀..t, Real.exp (-τ) ≤ 1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_exp.comp continuous_neg).intervalIntegrable t₀ t)]
      linarith [Real.exp_le_one_iff.mpr (by linarith : -t₀ ≤ 0), Real.exp_nonneg (-t)]
    refine (intervalIntegral.norm_integral_le_of_norm_le ht (Eventually.of_forall hbnd)
      (((Real.continuous_exp.comp continuous_neg).const_mul _).intervalIntegrable t₀ t)).trans ?_
    dsimp only [bnd]; rw [intervalIntegral.integral_const_mul]
    exact mul_le_of_le_one_right (by dsimp only [M]; positivity) hint_exp
  have hu : ‖(Real.exp (-lam * t₀) : ℂ) * u₀ i‖ ≤ Real.exp (-lam * t₀) * r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u₀ i) (Real.exp_nonneg _)
  have hcomb := (add_le_add hu hint_bnd).trans_eq (show Real.exp (-lam * t₀) * r +
      Real.exp (-lam * t₀) * M = Real.exp (-lam * t₀) * ((1 + 24 * R ^ 2) * r +
        24 * R * r ^ 2 + 8 * r ^ 3) by dsimp only [M]; ring)
  have hexp_ts : Real.exp (lam * t) * Real.exp (-lam * t₀) = Real.exp (lam * (t - t₀)) := by
    rw [← Real.exp_add]; congr 1; ring
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
    (first | rw [ejemploNShiftSolC_apply_zero, ejemploNShiftSol₀_def]
           | rw [ejemploNShiftSolC_apply_one, ejemploNShiftSol₁_def]
     rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
     exact ((mul_le_mul_of_nonneg_left (by first | exact norm_sub_le _ _ | exact norm_add_le _ _)
       (Real.exp_nonneg _)).trans (mul_le_mul_of_nonneg_left hcomb
       (Real.exp_nonneg _))).trans_eq (by rw [← hexp_ts]; ring))

/-- Total Euclidean norm decay bound for `ejemploNShiftSolC` when `lam < 0` and `0 ≤ t₀ ≤ t`. -/
theorem norm_ejemploNShiftSolC_le {lam : ℝ} (hlam : lam < 0) (c : CEuc 2) {t₀ t : ℝ}
    (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) (u₀ : CEuc 2) :
    ‖ejemploNShiftSolC lam c t₀ u₀ t‖ ≤ ejemploNGain ‖c‖ ‖u₀‖ * Real.exp (lam * (t - t₀)) := by
  let z := ejemploNShiftSolC lam c t₀ u₀ t
  have h0 := norm_ejemploNShiftSol_coord_le hlam c ht₀ ht u₀ 0
  have h1 := norm_ejemploNShiftSol_coord_le hlam c ht₀ ht u₀ 1
  have hsq : ‖z‖ ≤ ‖z 0‖ + ‖z 1‖ := by
    rw [← sq_le_sq₀ (norm_nonneg z) (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    nlinarith [norm_nonneg (z 0), norm_nonneg (z 1)]
  exact hsq.trans (by dsimp only [ejemploNGain]; linarith)

private lemma isForwardSol_realify_ejemploNShiftSolC (lam : ℝ) (x : Euc 4) (t₀ : ℝ)
    (y₀ : Euc 4) :
    IsForwardSol (shiftDiffField (realifyFamily (evalPolyFamily (ejemploN lam))) x) t₀ y₀
      (fun t ↦ complexToRealEuclidean 2 (ejemploNShiftSolC lam ((complexToRealEuclidean 2).symm x)
        t₀ ((complexToRealEuclidean 2).symm y₀) t)) := by
  let e := complexToRealEuclidean 2
  refine isForwardSol_iff.mpr ⟨by simp, fun t _ ↦ (e.toContinuousLinearEquiv.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_ejemploNShiftSolC lam (e.symm x) t₀ (e.symm y₀)
      t)).hasDerivWithinAt.congr_deriv ?_⟩
  change e (evalPolyFamily (ejemploN lam) t _ - evalPolyFamily (ejemploN lam) t (e.symm x)) = _
  rw [shiftDiffField_apply, realifyFamily_apply, realifyFamily_apply, map_sub, map_add]
  dsimp only [e]; rw [LinearIsometryEquiv.symm_apply_apply]

/-- Every spatial shift `shiftDiffField` of `ejemploN lam` is forward complete on `[t₀, +∞)`. -/
theorem isShiftForwardComplete_ejemploN (lam : ℝ) :
    IsShiftForwardComplete (realifyFamily (evalPolyFamily (ejemploN lam))) :=
  isShiftForwardComplete_iff.mpr fun x t₀ _ y₀ ↦
    ⟨_, isForwardSol_realify_ejemploNShiftSolC lam x t₀ y₀⟩

private lemma satisfiesG2_ejemploN (lam : ℝ) :
    SatisfiesG2 (realifyFamily (evalPolyFamily (ejemploN lam))) := by
  rw [ejemploN_def]; exact satisfiesG2_realify_shiftedLinearCubic lam satisfiesPolyPropII_ejemploNH

private lemma isForwardSol_shift0_of_isForwardSol (lam : ℝ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {x₀ : Euc 4}
    {x : ℝ → Euc 4} (hx : IsForwardSol (realifyFamily (evalPolyFamily (ejemploN lam))) t₀ x₀ x) :
    IsForwardSol (shiftDiffField (realifyFamily (evalPolyFamily (ejemploN lam))) 0) t₀ x₀ x :=
  isForwardSol_iff.mpr ⟨hx.initial, fun t ht ↦ (hx.hasDerivWithinAt ht).congr_deriv (by
    rw [shiftDiffField_apply, add_zero, satisfiesG2_iff.mp (satisfiesG2_ejemploN lam) t
      (ht₀.trans ht), sub_zero])⟩

/-- For every `lam < 0` and every shift `x : Euc 4`, `shiftDiffField ... x` is `IsGUAS`. -/
theorem isGUAS_shiftDiffField_ejemploN {lam : ℝ} (hlam : lam < 0) (x : Euc 4) :
    IsGUAS (shiftDiffField (realifyFamily (evalPolyFamily (ejemploN lam))) x) := by
  have hI := satisfiesPolyPropI_ejemploNH lam; have hII := satisfiesPolyPropII_ejemploNH
  have hG1 : SatisfiesG1 (realifyFamily (evalPolyFamily (ejemploN lam))) :=
    satisfiesG1_iff.mpr ⟨by rw [ejemploN_def]; exact
        continuousOn_uncurry_realify_shiftedLinearCubicPoly hI hII,
      fun t _ ↦ (contDiff_realify_evalPolyFamily _ t).of_le le_top,
      by rw [ejemploN_def]; exact continuousOn_fderiv_realify_shiftedLinearCubicPoly hI hII,
      fun t₀ ht₀ x₀ ↦ by
        obtain ⟨z, hz⟩ := isShiftForwardComplete_iff.mp (isShiftForwardComplete_ejemploN lam) 0
          t₀ ht₀ x₀
        exact ⟨z, isForwardSol_iff.mpr ⟨hz.initial, fun t ht ↦ (hz.hasDerivWithinAt ht).congr_deriv
          (by rw [shiftDiffField_apply, add_zero, satisfiesG2_iff.mp (satisfiesG2_ejemploN lam) t
            (ht₀.trans ht), sub_zero])⟩⟩⟩
  have huniq := (satisfiesG1_shiftDiffField_of_forwardExists hG1 (isShiftForwardComplete_iff.mp
    (isShiftForwardComplete_ejemploN lam) x)).hasUniqueGlobalForwardSolutions
  have hKL : ODE.IsClassKL (fun r s : ℝ ↦ ejemploNGain ‖x‖ r * Real.exp (lam * s)) := by
    simpa only [one_mul, neg_neg] using
      (ODE.isClassKL_mul_exp zero_lt_one (neg_pos.mpr hlam)).comp_left
        (isClassKInf_ejemploNGain (norm_nonneg x)).isClassK
  refine isGUAS_of_kl_bound_const_one hKL fun t₀ ht₀ y₀ y hy t ht ↦ ?_
  rw [(eqOn_forwardSol_of_isForwardSol huniq ht₀ hy).trans (eqOn_forwardSol_of_isForwardSol huniq
    ht₀ (isForwardSol_realify_ejemploNShiftSolC lam x t₀ y₀)).symm ht,
    LinearIsometryEquiv.norm_map]
  simpa only [LinearIsometryEquiv.norm_map] using norm_ejemploNShiftSolC_le hlam
    ((complexToRealEuclidean 2).symm x) ht₀ ht ((complexToRealEuclidean 2).symm y₀)

/-- For every `lam < 0` and every shift `x : Euc 4`, `shiftDiffField ... x` is `IsGNUAS`. -/
theorem isGNUAS_shiftDiffField_ejemploN {lam : ℝ} (hlam : lam < 0) (x : Euc 4) :
    IsGNUAS (shiftDiffField (realifyFamily (evalPolyFamily (ejemploN lam))) x) :=
  (isGUAS_shiftDiffField_ejemploN hlam x).isGNUAS

/-- For every `lam < 0` and every shift `x : Euc 4`, `SatisfiesBNNMYC` holds on the shift. -/
theorem satisfiesBNNMYC_shiftDiffField_ejemploN {lam : ℝ} (hlam : lam < 0) (x : Euc 4) :
    SatisfiesBNNMYC (shiftDiffField (realifyFamily (evalPolyFamily (ejemploN lam))) x) :=
  satisfiesBNNMYC_iff.mpr fun _ _ _ ↦ isGNUAS_shiftDiffField_ejemploN hlam x

/-- For every `lam < 0`, `realifyFamily (evalPolyFamily (ejemploN lam))` is `IsGUAS`. -/
theorem isGUAS_ejemploN {lam : ℝ} (hlam : lam < 0) :
    IsGUAS (realifyFamily (evalPolyFamily (ejemploN lam))) := by
  have h0 := isGUAS_shiftDiffField_ejemploN hlam 0; rw [isGUAS_iff] at h0 ⊢
  exact ⟨fun η hη ↦ let ⟨δ, hδ, hb⟩ := h0.1 η hη; ⟨δ, hδ, fun t₀ ht₀ x₀ hx₀ x hx t ht ↦
      hb t₀ ht₀ x₀ hx₀ x (isForwardSol_shift0_of_isForwardSol lam ht₀ hx) t ht⟩,
    fun t₀ ht₀ x₀ x hx ↦ h0.2 t₀ ht₀ x₀ x (isForwardSol_shift0_of_isForwardSol lam ht₀ hx)⟩

/-- For every `lam < 0`, `realifyFamily (evalPolyFamily (ejemploN lam))` is `IsGNUAS`. -/
theorem isGNUAS_ejemploN {lam : ℝ} (hlam : lam < 0) :
    IsGNUAS (realifyFamily (evalPolyFamily (ejemploN lam))) := (isGUAS_ejemploN hlam).isGNUAS

/-- For every `lam < 0`, `SatisfiesBNNMYC` holds on the realified `ejemploN lam` system. -/
theorem satisfiesBNNMYC_ejemploN {lam : ℝ} (hlam : lam < 0) :
    SatisfiesBNNMYC (realifyFamily (evalPolyFamily (ejemploN lam))) :=
  satisfiesBNNMYC_iff.mpr fun _ _ _ ↦ isGNUAS_ejemploN hlam

/-- Joint non-vacuity witness for `theorem_two_of_shifts` (`\label{FT}`) on `(lam, ejemploNH)`
for every `lam < 0`, together with `IsPartiallyInjective` and
`∀ t ≥ 0, MvPolynomial.HasPolyInverse (ejemploN lam t)`. -/
theorem joint_nonvacuity_theorem_two_illustrative {lam : ℝ} (hlam : lam < 0) :
    let M_bar := realifyFamily (evalPolyFamily (ejemploN lam))
    SatisfiesPolyPropI lam ejemploNH ∧ SatisfiesPolyPropII ejemploNH ∧
    SatisfiesPolyPropIII ejemploNH 4 (fun t ↦ Real.exp (-t)) ∧ SatisfiesPolyPropIV lam ejemploNH ∧
    IsShiftForwardComplete M_bar ∧ (∀ x : Euc 4, SatisfiesBNNMYC (shiftDiffField M_bar x)) ∧
    (∃ B > 0, ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc 4, ‖x₀‖ < B →
      ∀ x, IsForwardSol M_bar t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ ≤ ‖x₀‖) ∧
    (SatisfiesG1 M_bar ∧ SatisfiesG2 M_bar ∧ SatisfiesG3Star M_bar ∧ IsGNUAS M_bar) ∧
    IsPseudoPartiallyInjective (evalPolyFamily (ejemploN lam)) ∧
    (∀ t : ℝ, 0 ≤ t → Function.Injective (evalPolyFamily (ejemploN lam) t) →
      MvPolynomial.HasPolyInverse (ejemploN lam t)) ∧
    IsPartiallyInjective (evalPolyFamily (ejemploN lam)) ∧
    (∀ t : ℝ, 0 ≤ t → MvPolynomial.HasPolyInverse (ejemploN lam t)) := by
  have hI := satisfiesPolyPropI_ejemploNH lam; have hII := satisfiesPolyPropII_ejemploNH
  have hIII := satisfiesPolyPropIII_ejemploNH; have hIV := satisfiesPolyPropIV_ejemploNH hlam
  have hfc := isShiftForwardComplete_ejemploN lam
  have hb := satisfiesBNNMYC_shiftDiffField_ejemploN hlam
  have hT2 := theorem_two_of_shifts hlam hI hII hIII hIV
    (by simpa only [← ejemploN_def] using hfc) (by simpa only [← ejemploN_def] using hb)
  simp only [← ejemploN_def] at hT2
  exact ⟨hI, hII, hIII, hIV, hfc, hb, hT2.1, hT2.2.1, hT2.2.2.1, hT2.2.2.2,
    isPartiallyInjective_ejemploN hlam.ne, fun t _ ↦ hasPolyInverse_ejemploN hlam.ne t⟩

/-- Closed specialization of `joint_nonvacuity_theorem_two_illustrative` at `lam = -1`. -/
theorem joint_nonvacuity_theorem_two_illustrative_neg_one :
    let M_bar := realifyFamily (evalPolyFamily (ejemploN (-1)))
    SatisfiesPolyPropI (-1) ejemploNH ∧ SatisfiesPolyPropII ejemploNH ∧
    SatisfiesPolyPropIII ejemploNH 4 (fun t ↦ Real.exp (-t)) ∧ SatisfiesPolyPropIV (-1) ejemploNH ∧
    IsShiftForwardComplete M_bar ∧ (∀ x : Euc 4, SatisfiesBNNMYC (shiftDiffField M_bar x)) ∧
    (∃ B > 0, ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc 4, ‖x₀‖ < B →
      ∀ x, IsForwardSol M_bar t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ ≤ ‖x₀‖) ∧
    (SatisfiesG1 M_bar ∧ SatisfiesG2 M_bar ∧ SatisfiesG3Star M_bar ∧ IsGNUAS M_bar) ∧
    IsPseudoPartiallyInjective (evalPolyFamily (ejemploN (-1))) ∧
    (∀ t : ℝ, 0 ≤ t → Function.Injective (evalPolyFamily (ejemploN (-1)) t) →
      MvPolynomial.HasPolyInverse (ejemploN (-1) t)) ∧
    IsPartiallyInjective (evalPolyFamily (ejemploN (-1))) ∧
    (∀ t : ℝ, 0 ≤ t → MvPolynomial.HasPolyInverse (ejemploN (-1) t)) :=
  joint_nonvacuity_theorem_two_illustrative (by norm_num)

end ShiftedIntegrationAndStability

end Papers.arxiv_2108_06416
