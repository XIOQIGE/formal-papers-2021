module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinrich Freistuhler, "Non-Existence and
   Existence of Shock Profiles in the Bemfica-Disconzi-Noronha Model", arXiv:2103.16661,
   https://arxiv.org/abs/2103.16661, DOI: https://doi.org/10.1103/PhysRevD.103.124045. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16661.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Rankine–Hugoniot Curves, Lorentz Covariance, and Exact Shock Parametrization

Formalization of Section 2 of Heinrich Freistühler's *"Non-Existence and Existence of Shock Profiles
in the Bemfica-Disconzi-Noronha Model"* (`arXiv:2103.16661`, Phys. Rev. D 103, 124045 (2021)):

* **Orthochronous Lorentz covariance & 1+1D embedding**: matrix characterization of
  `IsOrthochronousLorentz4`, future cone invariance (`mulVec_mem_stateCone4`), tensor covariance of
  `theta4`, `fourVel4`, `stressEnergy4`, `B4`, and `shockVelocityJumpSq`, exact 1+1D jump identity
  `shockVelocityJumpSq_embed`, and profile lifting `isDissipationProfile4_of_isDissipationProfile2`.
* **Rankine–Hugoniot curves & exact shock parametrization (`(2.1)`–`(2.6)`)**: `qtilde`, `theta1`,
  `h1Curve`, `theta0`, `h0Curve`, `vMinusSq`, `vPlusSq`, `vMinus`, `vPlus`, `psiMinus`, `psiPlus`,
  `psiStar`, Vieta identities, Lax shock verification `isRightMovingLaxShock2_psiMinus_psiPlus`,
  repaired classification `stressFlux2_exists_two_iff_repaired`, and literal disproof
  `lemma1_literal_disproof`.
* **Limits, Jacobian eigenvalues, and parity reflection**: asymptotic limits at `3/4` and `1`,
  uniform shock-amplitude bound `exists_qtilde_sub_lt_of_shockVelocityJumpSq_lt`, Jacobian trace,
  determinant, and real eigenvalue signs at `psiMinus` / `psiPlus`, and space-reflection equivalence
  `isDissipationProfile2_leftMoving_of_rightMoving`.

## Source correspondence

`TWRFD_v270321.tex` (§2 L244–411).

## Formalization Notes

* Lemma 1 (L286) writes `(q¹)² < (q⁰)² < (2 / √3) (q¹)²` instead of `(4 / 3) (q¹)²` (forgetting
  to square `2 / √3`); disproved in `lemma1_literal_disproof` and repaired in
  `stressFlux2_exists_two_iff_repaired`.
* L333 prints `16 \tilde q² v² (1 + v²)` (square typo on `\tilde q`, corrected at L334).
* L408 prints `v < 1/2` (missing square for `v² < 1/2`).
-/

public section

namespace Papers.arxiv_2103_16661

open Filter Matrix Set Topology

/-! ### 1. Orthochronous Lorentz Covariance and 1+1D Reduction -/

section LorentzAndEmbedding

/-- 3+1D Minkowski diagonal metric matrix `diag(-1, 1, 1, 1)` on `Fin 4`. -/
def g4Mat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal g4
theorem g4Mat_def : g4Mat = Matrix.diagonal g4 := by rfl
@[simp] theorem g4Mat_apply (i j : Fin 4) : g4Mat i j = if i = j then g4 i else 0 := by
  rw [g4Mat_def, Matrix.diagonal_apply]
@[simp] theorem g4Mat_mul_g4Mat : g4Mat * g4Mat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
@[simp] theorem g4Mat_transpose : g4Matᵀ = g4Mat := by rw [g4Mat_def, Matrix.diagonal_transpose]

private lemma minkowskiInner_eq_dotProduct (x y : Fin 4 → ℝ) :
    PseudoEuclidean.minkowskiInner x y = dotProduct x (g4Mat *ᵥ y) := by
  rw [PseudoEuclidean.minkowskiInner_apply, dotProduct, Fin.sum_univ_four]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, g4Mat_apply, Fin.isValue,
    ↓reduceIte, zero_ne_one, Fin.reduceEq, one_ne_zero, g4_zero, g4_one, g4_two, g4_three]; ring

theorem IsOrthochronousLorentz4.transpose_mul_g4Mat_mul {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΛ : IsOrthochronousLorentz4 Λ) : Λᵀ * g4Mat * Λ = g4Mat := by
  rw [isOrthochronousLorentz4_def] at hΛ; ext i j
  have h := hΛ.1 (Pi.single i 1) (Pi.single j 1)
  rw [minkowskiInner_eq_dotProduct, minkowskiInner_eq_dotProduct] at h
  have hL : (Λ *ᵥ Pi.single i 1) ⬝ᵥ (g4Mat *ᵥ (Λ *ᵥ Pi.single j 1)) = (Λᵀ * g4Mat * Λ) i j := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, g4Mat_apply,
      Pi.single_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, mul_one]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hR : Pi.single i 1 ⬝ᵥ (g4Mat *ᵥ Pi.single j 1) = g4Mat i j := by
    simp only [dotProduct, Matrix.mulVec, g4Mat_apply, Pi.single_apply, mul_ite, mul_zero,
      ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  rw [hL, hR] at h; exact h

theorem IsOrthochronousLorentz4.g4Mat_mul_transpose_mul_left {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΛ : IsOrthochronousLorentz4 Λ) : (g4Mat * Λᵀ * g4Mat) * Λ = 1 := by
  calc g4Mat * Λᵀ * g4Mat * Λ = g4Mat * (Λᵀ * g4Mat * Λ) := by simp only [Matrix.mul_assoc]
    _ = g4Mat * g4Mat := by rw [hΛ.transpose_mul_g4Mat_mul]
    _ = 1 := g4Mat_mul_g4Mat

theorem IsOrthochronousLorentz4.inv_eq {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΛ : IsOrthochronousLorentz4 Λ) : Λ⁻¹ = g4Mat * Λᵀ * g4Mat :=
  Matrix.inv_eq_left_inv hΛ.g4Mat_mul_transpose_mul_left

theorem IsOrthochronousLorentz4.isUnit {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΛ : IsOrthochronousLorentz4 Λ) : IsUnit Λ :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (right_ne_zero_of_mul_eq_one
    (by rw [← Matrix.det_mul, hΛ.g4Mat_mul_transpose_mul_left, Matrix.det_one])).isUnit

theorem IsOrthochronousLorentz4.mul_g4Mat_mul_transpose_right {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΛ : IsOrthochronousLorentz4 Λ) : Λ * (g4Mat * Λᵀ * g4Mat) = 1 := by
  rw [← hΛ.inv_eq]
  exact Matrix.mul_nonsing_inv Λ ((Matrix.isUnit_iff_isUnit_det Λ).mp hΛ.isUnit)

theorem IsOrthochronousLorentz4.mul_g4Mat_mul_transpose {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΛ : IsOrthochronousLorentz4 Λ) : Λ * g4Mat * Λᵀ = g4Mat := by
  calc Λ * g4Mat * Λᵀ = Λ * (g4Mat * Λᵀ * g4Mat) * g4Mat := by
        simp only [Matrix.mul_assoc, g4Mat_mul_g4Mat, Matrix.mul_one]
    _ = g4Mat := by rw [hΛ.mul_g4Mat_mul_transpose_right, Matrix.one_mul]

theorem IsOrthochronousLorentz4.g4Mat_mul_transpose_g4Mat {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΛ : IsOrthochronousLorentz4 Λ) : IsOrthochronousLorentz4 (g4Mat * Λᵀ * g4Mat) := by
  have hmul : Λ * (g4Mat * Λᵀ * g4Mat) = 1 := hΛ.mul_g4Mat_mul_transpose_right
  rw [isOrthochronousLorentz4_def] at hΛ ⊢
  refine ⟨fun x y ↦ ?_, ?_⟩
  · have := (hΛ.1 ((g4Mat * Λᵀ * g4Mat) *ᵥ x) ((g4Mat * Λᵀ * g4Mat) *ᵥ y)).symm
    simpa only [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec] using this
  · have h0 : ((g4Mat * Λᵀ * g4Mat) *ᵥ ![1, 0, 0, 0]) 0 = (Λ *ᵥ ![1, 0, 0, 0]) 0 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.mul_apply]
    rw [h0]; exact hΛ.2

/-- Orthochronous Lorentz transformations preserve the 3+1D future-timelike cone `stateCone4`. -/
theorem mulVec_mem_stateCone4 {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsOrthochronousLorentz4 Λ)
    {ψ : Fin 4 → ℝ} (hψ : ψ ∈ stateCone4) : Λ *ᵥ ψ ∈ stateCone4 := by
  have hΛ' := hΛ.g4Mat_mul_transpose_g4Mat; have hmul := hΛ.mul_g4Mat_mul_transpose_right
  rw [isOrthochronousLorentz4_def] at hΛ hΛ'; obtain ⟨h0, hsq⟩ := mem_stateCone4_iff.mp hψ
  rw [mem_stateCone4_iff]
  refine ⟨?_, by rw [minkowskiSq4_def, hΛ.1 ψ ψ, ← minkowskiSq4_def]; exact hsq⟩
  let e₀ : Fin 4 → ℝ := ![1, 0, 0, 0]; let w : Fin 4 → ℝ := (g4Mat * Λᵀ * g4Mat) *ᵥ e₀
  have hw_mul : Λ *ᵥ w = e₀ := by rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hw0 : 0 < w 0 := hΛ'.2
  have hwin : PseudoEuclidean.minkowskiInner w w = -1 := by rw [hΛ'.1 e₀ e₀]; simp [e₀]
  have hwsq : w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 < w 0 ^ 2 := by
    rw [PseudoEuclidean.minkowskiInner_apply] at hwin; linarith
  have hψsq : ψ 1 ^ 2 + ψ 2 ^ 2 + ψ 3 ^ 2 < ψ 0 ^ 2 := by rw [minkowskiSq4_apply] at hsq; linarith
  have hcs : (w 1 * ψ 1 + w 2 * ψ 2 + w 3 * ψ 3) ^ 2 ≤
      (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) * (ψ 1 ^ 2 + ψ 2 ^ 2 + ψ 3 ^ 2) := by
    nlinarith [sq_nonneg (w 1 * ψ 2 - w 2 * ψ 1), sq_nonneg (w 1 * ψ 3 - w 3 * ψ 1),
      sq_nonneg (w 2 * ψ 3 - w 3 * ψ 2)]
  have hprod_lt : (w 1 * ψ 1 + w 2 * ψ 2 + w 3 * ψ 3) ^ 2 < (w 0 * ψ 0) ^ 2 := by
    have hψ_nn : 0 ≤ ψ 1 ^ 2 + ψ 2 ^ 2 + ψ 3 ^ 2 := by positivity
    calc _ ≤ (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) * (ψ 1 ^ 2 + ψ 2 ^ 2 + ψ 3 ^ 2) := hcs
      _ ≤ w 0 ^ 2 * (ψ 1 ^ 2 + ψ 2 ^ 2 + ψ 3 ^ 2) := mul_le_mul_of_nonneg_right hwsq.le hψ_nn
      _ < w 0 ^ 2 * ψ 0 ^ 2 := mul_lt_mul_of_pos_left hψsq (sq_pos_of_pos hw0)
      _ = (w 0 * ψ 0) ^ 2 := by ring
  have hlt_abs : w 1 * ψ 1 + w 2 * ψ 2 + w 3 * ψ 3 < w 0 * ψ 0 := by nlinarith [mul_pos hw0 h0]
  have hin : PseudoEuclidean.minkowskiInner w ψ = -(Λ *ᵥ ψ) 0 := by
    rw [← hΛ.1 w ψ, hw_mul]; simp [e₀]
  rw [PseudoEuclidean.minkowskiInner_apply] at hin; linarith

theorem theta4_lorentz {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsOrthochronousLorentz4 Λ)
    (ψ : Fin 4 → ℝ) : theta4 (Λ *ᵥ ψ) = theta4 ψ := by
  rw [isOrthochronousLorentz4_def] at hΛ
  rw [theta4_def, theta4_def, minkowskiSq4_def, hΛ.1 ψ ψ, ← minkowskiSq4_def]

theorem fourVel4_lorentz {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsOrthochronousLorentz4 Λ)
    (ψ : Fin 4 → ℝ) : fourVel4 (Λ *ᵥ ψ) = Λ *ᵥ fourVel4 ψ := by
  rw [fourVel4_def, fourVel4_def, theta4_lorentz hΛ, Matrix.mulVec_smul]

private lemma g4Mat_entry_eq (α β : Fin 4) : (if α = β then g4 α else 0) = g4Mat α β :=
  (g4Mat_apply α β).symm

private lemma mul_g4Mat_mul_transpose_entry {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΛ : IsOrthochronousLorentz4 Λ) (α β : Fin 4) :
    (∑ γ : Fin 4, ∑ δ : Fin 4, Λ α γ * Λ β δ * g4Mat γ δ) = g4Mat α β := by
  have h := congrFun (congrFun hΛ.mul_g4Mat_mul_transpose α) β
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at h; simp_rw [Finset.sum_mul] at h
  rw [← h, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma transpose_mul_g4Mat_mul_entry {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΛ : IsOrthochronousLorentz4 Λ) (ε' ζ' : Fin 4) :
    (∑ ε : Fin 4, g4 ε * Λ ε ε' * Λ ε ζ') = g4Mat ε' ζ' := by
  have h := congrFun (congrFun hΛ.transpose_mul_g4Mat_mul ε') ζ'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, g4Mat_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  rw [g4Mat_apply, ← h]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mulVec_mul_mulVec_eq (Λ : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 4 → ℝ) (α β : Fin 4) :
    (Λ *ᵥ u) α * (Λ *ᵥ u) β = ∑ γ : Fin 4, ∑ δ : Fin 4, Λ α γ * Λ β δ * (u γ * u δ) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem stressEnergy4_lorentz {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsOrthochronousLorentz4 Λ)
    (ψ : Fin 4 → ℝ) (α β : Fin 4) :
    stressEnergy4 (Λ *ᵥ ψ) α β =
      ∑ γ : Fin 4, ∑ δ : Fin 4, Λ α γ * Λ β δ * stressEnergy4 ψ γ δ := by
  rw [stressEnergy4_def, theta4_lorentz hΛ, fourVel4_lorentz hΛ,
    mul_assoc ((4 / 3 : ℝ) * theta4 ψ ^ 4), mulVec_mul_mulVec_eq,
    g4Mat_entry_eq, ← mul_g4Mat_mul_transpose_entry hΛ α β]
  simp only [stressEnergy4_def, g4Mat_entry_eq, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma projPi4_lorentz {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsOrthochronousLorentz4 Λ)
    (u : Fin 4 → ℝ) (α γ : Fin 4) :
    projPi4 (Λ *ᵥ u) α γ = ∑ α' : Fin 4, ∑ γ' : Fin 4, Λ α α' * Λ γ γ' * projPi4 u α' γ' := by
  rw [projPi4_apply, g4Mat_entry_eq, ← mul_g4Mat_mul_transpose_entry hΛ α γ, mulVec_mul_mulVec_eq]
  simp only [projPi4_apply, g4Mat_entry_eq, mul_add, ← Finset.sum_add_distrib]

private lemma sum2_mul_sum2 (f g : Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, f a b) * (∑ c : Fin 4, ∑ d : Fin 4, g c d) =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f a b * g c d := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]

private lemma sum4_congr {F G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (h : ∀ a b c d, F a b c d = G a b c d) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, F a b c d) =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, G a b c d :=
  Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ h a b c d

private lemma lorentz_prod2 {Λ : Matrix (Fin 4) (Fin 4) ℝ} {a b c d : Fin 4}
    (F G : Fin 4 → Fin 4 → ℝ) :
    (∑ a', ∑ c', Λ a a' * Λ c c' * F a' c') * (∑ b', ∑ d', Λ b b' * Λ d d' * G b' d') =
      ∑ a', ∑ b', ∑ c', ∑ d', Λ a a' * Λ b b' * Λ c c' * Λ d d' * (F a' c' * G b' d') := by
  rw [sum2_mul_sum2, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  exact sum4_congr fun _ _ _ _ ↦ by ring

private lemma Bvisc4_lorentz {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsOrthochronousLorentz4 Λ)
    (u : Fin 4 → ℝ) (α β γ δ : Fin 4) :
    Bvisc4 (Λ *ᵥ u) α β γ δ =
      ∑ α' : Fin 4, ∑ β' : Fin 4, ∑ γ' : Fin 4, ∑ δ' : Fin 4,
        Λ α α' * Λ β β' * Λ γ γ' * Λ δ δ' * Bvisc4 u α' β' γ' δ' := by
  rw [Bvisc4_def, projPi4_lorentz hΛ u α γ, projPi4_lorentz hΛ u β δ,
    projPi4_lorentz hΛ u α δ, projPi4_lorentz hΛ u β γ, projPi4_lorentz hΛ u α β,
    projPi4_lorentz hΛ u γ δ]
  have t1 := lorentz_prod2 (Λ := Λ) (a := α) (b := β) (c := γ) (d := δ) (projPi4 u) (projPi4 u)
  have t2 : (∑ α', ∑ δ', Λ α α' * Λ δ δ' * projPi4 u α' δ') *
      (∑ β', ∑ γ', Λ β β' * Λ γ γ' * projPi4 u β' γ') = ∑ α', ∑ β', ∑ γ', ∑ δ',
        Λ α α' * Λ β β' * Λ γ γ' * Λ δ δ' * (projPi4 u α' δ' * projPi4 u β' γ') := by
    rw [lorentz_prod2 (Λ := Λ) (a := α) (b := β) (c := δ) (d := γ) (projPi4 u) (projPi4 u)]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have t3 : (2 / 3 : ℝ) * (∑ α', ∑ β', Λ α α' * Λ β β' * projPi4 u α' β') *
      (∑ γ', ∑ δ', Λ γ γ' * Λ δ δ' * projPi4 u γ' δ') = ∑ α', ∑ β', ∑ γ', ∑ δ',
        Λ α α' * Λ β β' * Λ γ γ' * Λ δ δ' *
          ((2 / 3 : ℝ) * projPi4 u α' β' * projPi4 u γ' δ') := by
    rw [mul_assoc, sum2_mul_sum2]; simp_rw [Finset.mul_sum]; exact sum4_congr fun _ _ _ _ ↦ by ring
  rw [t1, t2, t3]
  simp only [Bvisc4_def, mul_sub, mul_add, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

private lemma Bther4_lorentz {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsOrthochronousLorentz4 Λ)
    (u : Fin 4 → ℝ) (α β γ δ : Fin 4) :
    Bther4 (Λ *ᵥ u) α β γ δ =
      ∑ α' : Fin 4, ∑ β' : Fin 4, ∑ γ' : Fin 4, ∑ δ' : Fin 4,
        Λ α α' * Λ β β' * Λ γ γ' * Λ δ δ' * Bther4 u α' β' γ' δ' := by
  have hterm (a b : Fin 4) : 3 * (Λ *ᵥ u) a * (Λ *ᵥ u) b + projPi4 (Λ *ᵥ u) a b =
      ∑ a', ∑ b', Λ a a' * Λ b b' * (3 * u a' * u b' + projPi4 u a' b') := by
    rw [mul_assoc 3, mulVec_mul_mulVec_eq, projPi4_lorentz hΛ u a b, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Bther4_def, hterm α β, hterm γ δ, sum2_mul_sum2]
  exact sum4_congr fun _ _ _ _ ↦ by rw [Bther4_def]; ring

private lemma mulVec_mul_projPi4 {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsOrthochronousLorentz4 Λ)
    (u : Fin 4 → ℝ) (a b e : Fin 4) :
    (Λ *ᵥ u) a * projPi4 (Λ *ᵥ u) b e =
      ∑ a', ∑ b', Λ a a' * Λ b b' * (∑ e', Λ e e' * (u a' * projPi4 u b' e')) := by
  rw [Matrix.mulVec, dotProduct, projPi4_lorentz hΛ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma Bvelo4_lorentz {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsOrthochronousLorentz4 Λ)
    (u : Fin 4 → ℝ) (α β γ δ : Fin 4) :
    Bvelo4 (Λ *ᵥ u) α β γ δ =
      ∑ α' : Fin 4, ∑ β' : Fin 4, ∑ γ' : Fin 4, ∑ δ' : Fin 4,
        Λ α α' * Λ β β' * Λ γ γ' * Λ δ δ' * Bvelo4 u α' β' γ' δ' := by
  let W : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun w a b e ↦ w a * projPi4 w b e + w b * projPi4 w a e
  have hW (a b e : Fin 4) : W (Λ *ᵥ u) a b e =
      ∑ a', ∑ b', Λ a a' * Λ b b' * (∑ e', Λ e e' * W u a' b' e') := by
    have tB := mulVec_mul_projPi4 hΛ u b a e; rw [Finset.sum_comm] at tB
    change (Λ *ᵥ u) a * projPi4 (Λ *ᵥ u) b e + (Λ *ᵥ u) b * projPi4 (Λ *ᵥ u) a e = _
    rw [mulVec_mul_projPi4 hΛ u a b e, tB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [W]; ring
  let V : Fin 4 → Fin 4 → Fin 4 → ℝ := fun a' b' ε ↦ ∑ e', Λ ε e' * W u a' b' e'
  have hWV (a b ε : Fin 4) : W (Λ *ᵥ u) a b ε = ∑ a', ∑ b', Λ a a' * Λ b b' * V a' b' ε :=
    hW a b ε
  have hinner (α' β' γ' δ' : Fin 4) :
      (∑ ε : Fin 4, g4 ε * V α' β' ε * V γ' δ' ε) = Bvelo4 u α' β' γ' δ' := by
    have hexp (ε : Fin 4) : g4 ε * V α' β' ε * V γ' δ' ε =
        ∑ e', ∑ z', g4 ε * Λ ε e' * Λ ε z' * W u α' β' e' * W u γ' δ' z' := by
      dsimp [V]; rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [← mul_assoc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hexp]; rw [Finset.sum_comm]
    calc _ = ∑ e', ∑ z', (∑ ε, g4 ε * Λ ε e' * Λ ε z') * W u α' β' e' * W u γ' δ' z' :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
              simp_rw [← Finset.sum_mul]
      _ = Bvelo4 u α' β' γ' δ' := by
          simp_rw [transpose_mul_g4Mat_mul_entry hΛ, g4Mat_apply]
          rw [Bvelo4_def]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [W]
  have hterm (ε : Fin 4) : g4 ε * W (Λ *ᵥ u) α β ε * W (Λ *ᵥ u) γ δ ε =
      ∑ α', ∑ β', ∑ γ', ∑ δ',
        Λ α α' * Λ β β' * Λ γ γ' * Λ δ δ' * (g4 ε * V α' β' ε * V γ' δ' ε) := by
    rw [hWV α β ε, hWV γ δ ε, mul_assoc, sum2_mul_sum2]
    iterate 4 (rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_)
    ring
  rw [Bvelo4_def]; change (∑ ε, g4 ε * W (Λ *ᵥ u) α β ε * W (Λ *ᵥ u) γ δ ε) = _
  simp_rw [hterm]
  iterate 4 (rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_)
  rw [← hinner, Finset.mul_sum]

theorem B4_lorentz (η μ ν : ℝ) {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsOrthochronousLorentz4 Λ)
    (ψ : Fin 4 → ℝ) (α β γ δ : Fin 4) :
    B4 η μ ν (Λ *ᵥ ψ) α β γ δ =
      ∑ α' : Fin 4, ∑ β' : Fin 4, ∑ γ' : Fin 4, ∑ δ' : Fin 4,
        Λ α α' * Λ β β' * Λ γ γ' * Λ δ δ' * B4 η μ ν ψ α' β' γ' δ' := by
  rw [B4_def, fourVel4_lorentz hΛ, Bvisc4_lorentz hΛ, Bther4_lorentz hΛ, Bvelo4_lorentz hΛ]
  simp only [B4_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact sum4_congr fun _ _ _ _ ↦ by ring

theorem shockVelocityJumpSq_lorentz {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsOrthochronousLorentz4 Λ)
    (ψm ψp : Fin 4 → ℝ) :
    shockVelocityJumpSq (Λ *ᵥ ψm) (Λ *ᵥ ψp) = shockVelocityJumpSq ψm ψp := by
  rw [shockVelocityJumpSq_def, shockVelocityJumpSq_def, fourVel4_lorentz hΛ,
    fourVel4_lorentz hΛ, ← Matrix.mulVec_sub]
  rw [isOrthochronousLorentz4_def] at hΛ
  exact hΛ.1 (fourVel4 ψm - fourVel4 ψp) (fourVel4 ψm - fourVel4 ψp)

private lemma theta4_smul {a : ℝ} (ha : 0 < a) (ψ : Fin 4 → ℝ) :
    theta4 (a • ψ) = a⁻¹ * theta4 ψ := by
  have hsq : minkowskiSq4 (a • ψ) = a ^ 2 * minkowskiSq4 ψ := by
    simp only [minkowskiSq4_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [theta4_def, theta4_def, hsq, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le, mul_inv]

private lemma fourVel4_smul {a : ℝ} (ha : 0 < a) (ψ : Fin 4 → ℝ) :
    fourVel4 (a • ψ) = fourVel4 ψ := by
  ext α; simp only [fourVel4_apply, Pi.smul_apply, smul_eq_mul, theta4_smul ha]; field_simp [ha.ne']

theorem shockVelocityJumpSq_smul {a : ℝ} (ha : 0 < a) (ψm ψp : Fin 4 → ℝ) :
    shockVelocityJumpSq (a • ψm) (a • ψp) = shockVelocityJumpSq ψm ψp := by
  rw [shockVelocityJumpSq_def, shockVelocityJumpSq_def, fourVel4_smul ha, fourVel4_smul ha]

theorem shockVelocityJumpSq_embed {φm φp : ℝ × ℝ} (hφm : φm ∈ TauCeti.futureCone ℝ)
    (hφp : φp ∈ TauCeti.futureCone ℝ) :
    shockVelocityJumpSq ![φm.1, φm.2, 0, 0] ![φp.1, φp.2, 0, 0] =
      2 * ((velUV φm).2 - (velUV φp).2) ^ 2 /
        ((velUV φm).1 * (velUV φp).1 + (velUV φm).2 * (velUV φp).2 + 1) := by
  have huv1 := velUV_sq_sub hφm; have huv2 := velUV_sq_sub hφp
  have hv_lt {φ : ℝ × ℝ} (hφ : φ ∈ TauCeti.futureCone ℝ) : |(velUV φ).2| < (velUV φ).1 :=
    lt_of_pow_lt_pow_left₀ 2 (velUV_fst_pos hφ).le (by
      rw [sq_abs]; linarith [velUV_sq_sub hφ])
  have hden_pos : 0 < (velUV φm).1 * (velUV φp).1 + (velUV φm).2 * (velUV φp).2 + 1 := by
    have hmul : |(velUV φm).2 * (velUV φp).2| < (velUV φm).1 * (velUV φp).1 := by
      rw [abs_mul]; exact mul_lt_mul'' (hv_lt hφm) (hv_lt hφp) (abs_nonneg _) (abs_nonneg _)
    linarith [neg_abs_le ((velUV φm).2 * (velUV φp).2)]
  have hjump : shockVelocityJumpSq ![φm.1, φm.2, 0, 0] ![φp.1, φp.2, 0, 0] =
      2 * ((velUV φm).1 * (velUV φp).1 - (velUV φm).2 * (velUV φp).2 - 1) := by
    rw [shockVelocityJumpSq_def, fourVel4_embed, fourVel4_embed]
    let d : Fin 4 → ℝ := ![(velUV φm).1 - (velUV φp).1, (velUV φm).2 - (velUV φp).2, 0, 0]
    have hd : ![(velUV φm).1, (velUV φm).2, 0, 0] -
        ![(velUV φp).1, (velUV φp).2, 0, 0] = d := by ext i; fin_cases i <;> simp [d]
    rw [hd, PseudoEuclidean.minkowskiInner_apply]
    change -d 0 * d 0 + d 1 * d 1 + d 2 * d 2 + d 3 * d 3 = _
    dsimp [d]; linear_combination -huv1 - huv2
  rw [hjump, eq_div_iff hden_pos.ne']
  have hu1 : (velUV φm).1 ^ 2 = 1 + (velUV φm).2 ^ 2 := by linarith [huv1]
  have hu2 : (velUV φp).1 ^ 2 = 1 + (velUV φp).2 ^ 2 := by linarith [huv2]
  calc _ = 2 * ((velUV φm).1 ^ 2 * (velUV φp).1 ^ 2 -
          ((velUV φm).2 * (velUV φp).2 + 1) ^ 2) := by ring
    _ = 2 * ((velUV φm).2 - (velUV φp).2) ^ 2 := by rw [hu1, hu2]; ring

theorem isDissipationProfile4_embed {η μ ν : ℝ} {φm φp : ℝ × ℝ} {φhat : ℝ → ℝ × ℝ}
    (hprof : IsDissipationProfile2 η μ ν φm φp φhat) :
    IsDissipationProfile4 η μ ν ![0, 1, 0, 0] ![φm.1, φm.2, 0, 0] ![φp.1, φp.2, 0, 0]
      (fun s ↦ ![(φhat s).1, (φhat s).2, 0, 0]) := by
  rw [isDissipationProfile2_def] at hprof; rw [isDissipationProfile4_def]
  rcases hprof with ⟨hcd, hcone, hode, hbot, htop⟩
  let ψhat : ℝ → Fin 4 → ℝ := fun s ↦ ![(φhat s).1, (φhat s).2, 0, 0]
  have hcd4 : ContDiff ℝ 1 ψhat := contDiff_pi.mpr fun i ↦ by
    fin_cases i <;>
      first | exact contDiff_fst.comp hcd | exact contDiff_snd.comp hcd | exact contDiff_const
  refine ⟨hcd4, fun s ↦ embed_mem_stateCone4_iff.mpr (hcone s), fun s α ↦ ?_, ?_, ?_⟩
  · have hsum_lhs : (∑ β, ∑ γ, ∑ δ, ![(0 : ℝ), 1, 0, 0] β * ![(0 : ℝ), 1, 0, 0] δ *
        B4 η μ ν (ψhat s) α β γ δ * (g4 γ * deriv (fun t ↦ ψhat t γ) s)) =
        B4 η μ ν (ψhat s) α 1 0 1 * (g4 0 * deriv (fun t ↦ (φhat t).1) s) +
          B4 η μ ν (ψhat s) α 1 1 1 * (g4 1 * deriv (fun t ↦ (φhat t).2) s) := by
      simp [ψhat, Fin.sum_univ_four]
    have hsum_rhs : (∑ β, ![(0 : ℝ), 1, 0, 0] β * stressEnergy4 (ψhat s) α β) -
          (∑ β, ![(0 : ℝ), 1, 0, 0] β * stressEnergy4 ![φm.1, φm.2, 0, 0] α β) =
        stressEnergy4 (ψhat s) α 1 - stressEnergy4 ![φm.1, φm.2, 0, 0] α 1 := by
      simp [Fin.sum_univ_four]
    rw [hsum_lhs, hsum_rhs]
    have htrans := B4_embed_transverse_block η μ ν (hcone s)
    have hM0 := B2_eq_g2Mat_mul_B4 (η := η) (μ := μ) (ν := ν) (hcone s)
    have hM : g2Mat * B2 η μ ν (φhat s) * g2Mat = Matrix.of fun α γ : Fin 2 ↦
        B4 η μ ν ![(φhat s).1, (φhat s).2, 0, 0] (Fin.castAdd 2 α) 1 (Fin.castAdd 2 γ) 1 := by
      rw [hM0, Matrix.mul_assoc, Matrix.mul_assoc, g2Mat_mul_g2Mat, Matrix.mul_one,
        ← Matrix.mul_assoc, g2Mat_mul_g2Mat, Matrix.one_mul]
    have hB (a c : Fin 2) : B4 η μ ν ![(φhat s).1, (φhat s).2, 0, 0]
        (Fin.castAdd 2 a) 1 (Fin.castAdd 2 c) 1 = (g2Mat * B2 η μ ν (φhat s) * g2Mat) a c :=
      (congrFun (congrFun hM a) c).symm
    have hode0 := congrFun (hode s) 0; have hode1 := congrFun (hode s) 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, F2_fst, F2_snd] at hode0 hode1
    dsimp only [ψhat]
    have hα : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by fin_cases α <;> decide
    rcases hα with rfl | rfl | rfl | rfl
    · have h00 : B4 η μ ν ![(φhat s).1, (φhat s).2, 0, 0] 0 1 0 1 = B2 η μ ν (φhat s) 0 0 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, g2Mat_apply] using hB 0 0
      have h01 : B4 η μ ν ![(φhat s).1, (φhat s).2, 0, 0] 0 1 1 1 = -B2 η μ ν (φhat s) 0 1 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, g2Mat_apply] using hB 0 1
      rw [h00, h01, g4_zero, g4_one, stressEnergy4_embed_0_1, stressEnergy4_embed_0_1]; linarith
    · have h10 : B4 η μ ν ![(φhat s).1, (φhat s).2, 0, 0] 1 1 0 1 = -B2 η μ ν (φhat s) 1 0 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, g2Mat_apply] using hB 1 0
      have h11 : B4 η μ ν ![(φhat s).1, (φhat s).2, 0, 0] 1 1 1 1 = B2 η μ ν (φhat s) 1 1 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, g2Mat_apply] using hB 1 1
      rw [h10, h11, g4_zero, g4_one, stressEnergy4_embed_1_1, stressEnergy4_embed_1_1]; linarith
    · rw [show B4 η μ ν ![(φhat s).1, (φhat s).2, 0, 0] 2 1 0 1 = 0 from htrans.2.1 0 0,
        show B4 η μ ν ![(φhat s).1, (φhat s).2, 0, 0] 2 1 1 1 = 0 from htrans.2.1 0 1,
        stressEnergy4_embed_2_1, stressEnergy4_embed_2_1]; ring
    · rw [show B4 η μ ν ![(φhat s).1, (φhat s).2, 0, 0] 3 1 0 1 = 0 from htrans.2.1 1 0,
        show B4 η μ ν ![(φhat s).1, (φhat s).2, 0, 0] 3 1 1 1 = 0 from htrans.2.1 1 1,
        stressEnergy4_embed_3_1, stressEnergy4_embed_3_1]; ring
  · rw [tendsto_pi_nhds]; intro i; fin_cases i <;>
      [exact (continuous_fst.tendsto φm).comp hbot; exact (continuous_snd.tendsto φm).comp hbot;
       exact tendsto_const_nhds; exact tendsto_const_nhds]
  · rw [tendsto_pi_nhds]; intro i; fin_cases i <;>
      [exact (continuous_fst.tendsto φp).comp htop; exact (continuous_snd.tendsto φp).comp htop;
       exact tendsto_const_nhds; exact tendsto_const_nhds]

private lemma sum_xi_mul_lorentz {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsOrthochronousLorentz4 Λ)
    {c : ℝ} {ξ : Fin 4 → ℝ} (hξ : ∀ β : Fin 4, ξ β = c * g4 β * Λ β 1) (γ' : Fin 4) :
    (∑ β : Fin 4, ξ β * Λ β γ') = if γ' = 1 then c else 0 := by
  calc _ = c * (∑ β : Fin 4, g4 β * Λ β 1 * Λ β γ') := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by rw [hξ β]; ring
    _ = c * g4Mat 1 γ' := by rw [transpose_mul_g4Mat_mul_entry hΛ 1 γ']
    _ = if γ' = 1 then c else 0 := by
        rw [g4Mat_apply]; by_cases h : γ' = 1; · subst h; simp
        · simp [Ne.symm h, h]

private lemma sum4_perm_bdac (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, F a b c d) =
      ∑ b : Fin 4, ∑ d : Fin 4, ∑ a : Fin 4, ∑ c : Fin 4, F a b c d := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]

theorem isDissipationProfile4_of_isDissipationProfile2 {η μ ν : ℝ}
    {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsOrthochronousLorentz4 Λ) {c : ℝ} (hc : 0 < c)
    {ξ : Fin 4 → ℝ} (hξ : ∀ β : Fin 4, ξ β = c * g4 β * Λ β 1)
    {φm φp : ℝ × ℝ} {φhat : ℝ → ℝ × ℝ}
    (hprof : IsDissipationProfile2 η μ ν φm φp φhat) :
    IsDissipationProfile4 η μ ν ξ (Λ *ᵥ ![φm.1, φm.2, 0, 0]) (Λ *ᵥ ![φp.1, φp.2, 0, 0])
      (fun s ↦ Λ *ᵥ ![(φhat (c⁻¹ * s)).1, (φhat (c⁻¹ * s)).2, 0, 0]) := by
  have hemb := isDissipationProfile4_embed hprof
  rw [isDissipationProfile4_def] at hemb ⊢
  rcases hemb with ⟨hcd0, hcone0, hode0, hbot0, htop0⟩
  let ψhat0 : ℝ → Fin 4 → ℝ := fun s ↦ ![(φhat s).1, (φhat s).2, 0, 0]
  let ψhat : ℝ → Fin 4 → ℝ := fun s ↦ Λ *ᵥ ψhat0 (c⁻¹ * s)
  have hcd_scaled : ContDiff ℝ 1 (fun s ↦ ψhat0 (c⁻¹ * s)) :=
    hcd0.comp (contDiff_const.mul contDiff_id)
  have hcd_out : ContDiff ℝ 1 ψhat := contDiff_pi.mpr fun α ↦ by
    have : (fun s ↦ ψhat s α) = fun s ↦ ∑ γ : Fin 4, Λ α γ * ψhat0 (c⁻¹ * s) γ := by
      ext s; simp [ψhat, Matrix.mulVec, dotProduct]
    rw [this]; exact ContDiff.sum fun γ _ ↦ contDiff_const.mul ((contDiff_pi.mp hcd_scaled) γ)
  have hcinv : 0 < c⁻¹ := inv_pos.mpr hc
  have hcont_mv : Continuous (fun v : Fin 4 → ℝ ↦ Λ *ᵥ v) := continuous_pi_iff.mpr fun _ ↦ by
    simp only [Matrix.mulVec, dotProduct]; fun_prop
  refine ⟨hcd_out, fun s ↦ mulVec_mem_stateCone4 hΛ (hcone0 (c⁻¹ * s)), fun s α ↦ ?_,
    (hcont_mv.tendsto _).comp (hbot0.comp (Tendsto.const_mul_atBot hcinv tendsto_id)),
    (hcont_mv.tendsto _).comp (htop0.comp (Tendsto.const_mul_atTop hcinv tendsto_id))⟩
  let d0 : Fin 4 → ℝ := fun γ' ↦ deriv (fun u ↦ ψhat0 u γ') (c⁻¹ * s)
  have hderiv (γ : Fin 4) : deriv (fun t ↦ ψhat t γ) s = c⁻¹ * ∑ γ'', Λ γ γ'' * d0 γ'' := by
    have hterm (γ'' : Fin 4) : HasDerivAt (fun t ↦ Λ γ γ'' * ψhat0 (c⁻¹ * t) γ'')
        (Λ γ γ'' * (d0 γ'' * c⁻¹)) s := by
      have h0 : HasDerivAt (fun u ↦ ψhat0 u γ'') (d0 γ'') (c⁻¹ * s) :=
        ((((contDiff_pi.mp hcd0) γ'').differentiable one_ne_zero).differentiableAt).hasDerivAt
      exact (h0.comp s (by simpa using (hasDerivAt_id s).const_mul c⁻¹)).const_mul (Λ γ γ'')
    have heq : (fun t ↦ ψhat t γ) = fun t ↦ ∑ γ'', Λ γ γ'' * ψhat0 (c⁻¹ * t) γ'' := by
      ext t; simp [ψhat, Matrix.mulVec, dotProduct]
    rw [heq, (HasDerivAt.fun_sum (u := Finset.univ) fun γ'' _ ↦ hterm γ'').deriv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let gd : Fin 4 → ℝ := fun γ ↦ g4 γ * deriv (fun t ↦ ψhat t γ) s
  have hgsum (γ' : Fin 4) : (∑ γ : Fin 4, Λ γ γ' * gd γ) = c⁻¹ * (g4 γ' * d0 γ') := by
    have hgd (γ : Fin 4) : gd γ = c⁻¹ * ∑ γ'', g4 γ * Λ γ γ'' * d0 γ'' := by
      dsimp [gd]; rw [hderiv γ, mul_left_comm, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
    simp_rw [hgd, Finset.mul_sum]; rw [Finset.sum_comm]
    calc _ = c⁻¹ * ∑ γ'', (∑ γ, g4 γ * Λ γ γ' * Λ γ γ'') * d0 γ'' := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = c⁻¹ * (g4 γ' * d0 γ') := by simp_rw [transpose_mul_g4Mat_mul_entry hΛ, g4Mat_apply]; simp
  have hcon (f : Fin 4 → ℝ) : (∑ b : Fin 4, ξ b * ∑ b' : Fin 4, Λ b b' * f b') = c * f 1 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    calc _ = ∑ b', (∑ b, ξ b * Λ b b') * f b' := Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = c * f 1 := by simp_rw [sum_xi_mul_lorentz hΛ hξ]; simp
  let B0 := B4 η μ ν (ψhat0 (c⁻¹ * s))
  have h_beta_delta (γ : Fin 4) : (∑ β, ∑ δ, ξ β * ξ δ * B4 η μ ν (ψhat s) α β γ δ) =
      c * c * ∑ α', Λ α α' * ∑ γ', Λ γ γ' * B0 α' 1 γ' 1 := by
    have hB_exp (β δ : Fin 4) : B4 η μ ν (ψhat s) α β γ δ = ∑ β', Λ β β' *
        ∑ δ', Λ δ δ' * ∑ α', Λ α α' * ∑ γ', Λ γ γ' * B0 α' β' γ' δ' := by
      dsimp [B0]; rw [B4_lorentz η μ ν hΛ _ α β γ δ, sum4_perm_bdac]
      symm; simp_rw [Finset.mul_sum]; exact sum4_congr fun _ _ _ _ ↦ by ring
    calc _ = ∑ δ, ξ δ * ∑ β, ξ β * B4 η μ ν (ψhat s) α β γ δ := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ δ, ξ δ * (c * ∑ δ', Λ δ δ' * ∑ α', Λ α α' * ∑ γ', Λ γ γ' * B0 α' 1 γ' δ') := by
          refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp_rw [hB_exp]; rw [hcon]
      _ = c * c * ∑ α', Λ α α' * ∑ γ', Λ γ γ' * B0 α' 1 γ' 1 := by
          simp_rw [mul_left_comm (ξ _), ← Finset.mul_sum, hcon, mul_assoc]
  have hLHS : (∑ β, ∑ γ, ∑ δ, ξ β * ξ δ * B4 η μ ν (ψhat s) α β γ δ * gd γ) =
      c * ∑ α', Λ α α' * (∑ β', ∑ γ', ∑ δ', ![(0 : ℝ), 1, 0, 0] β' *
        ![(0 : ℝ), 1, 0, 0] δ' * B0 α' β' γ' δ' * (g4 γ' * d0 γ')) := by
    have hswap : (∑ γ, (∑ α', Λ α α' * ∑ γ', Λ γ γ' * B0 α' 1 γ' 1) * gd γ) =
        ∑ α', Λ α α' * ∑ γ', (∑ γ, Λ γ γ' * gd γ) * B0 α' 1 γ' 1 := by
      calc _ = ∑ γ, ∑ α', (Λ α α' * ∑ γ', Λ γ γ' * B0 α' 1 γ' 1) * gd γ :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul ..
        _ = ∑ α', ∑ γ, (Λ α α' * ∑ γ', Λ γ γ' * B0 α' 1 γ' 1) * gd γ := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ by
            simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
    calc _ = ∑ γ, (∑ β, ∑ δ, ξ β * ξ δ * B4 η μ ν (ψhat s) α β γ δ) * gd γ := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [← Finset.sum_mul]
      _ = c * c * ∑ γ, (∑ α', Λ α α' * ∑ γ', Λ γ γ' * B0 α' 1 γ' 1) * gd γ := by
          simp_rw [h_beta_delta, mul_assoc (c * c), ← Finset.mul_sum]
      _ = c * c * ∑ α', Λ α α' * ∑ γ', (c⁻¹ * (g4 γ' * d0 γ')) * B0 α' 1 γ' 1 := by
          rw [hswap]; simp_rw [hgsum]
      _ = c * ∑ α', Λ α α' * ∑ γ', B0 α' 1 γ' 1 * (g4 γ' * d0 γ') := by
          have hc' : c * c * c⁻¹ = c := by field_simp [hc.ne']
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α' _ ↦ Finset.sum_congr rfl
            fun γ' _ ↦ by
              rw [show c * c * (Λ α α' * (c⁻¹ * (g4 γ' * d0 γ') * B0 α' 1 γ' 1)) =
                (c * c * c⁻¹) * (Λ α α' * (B0 α' 1 γ' 1 * (g4 γ' * d0 γ'))) by ring, hc']
      _ = _ := congrArg (c * ·) (Finset.sum_congr rfl fun _ _ ↦
            congrArg _ (by simp [Fin.sum_univ_four]))
  have hRHS_term (u : Fin 4 → ℝ) : (∑ β, ξ β * stressEnergy4 (Λ *ᵥ u) α β) =
      c * ∑ α', Λ α α' * stressEnergy4 u α' 1 := by
    simp_rw [stressEnergy4_lorentz hΛ u, Finset.mul_sum]; rw [Finset.sum_comm]
    calc _ = ∑ γ, Λ α γ * ∑ δ, (∑ β, ξ β * Λ β δ) * stressEnergy4 u γ δ :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ α', c * (Λ α α' * stressEnergy4 u α' 1) := by
          simp_rw [sum_xi_mul_lorentz hΛ hξ]
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hRHS : (∑ β, ξ β * stressEnergy4 (ψhat s) α β) -
        (∑ β, ξ β * stressEnergy4 (Λ *ᵥ ![φm.1, φm.2, 0, 0]) α β) = c * ∑ α', Λ α α' *
        (stressEnergy4 (ψhat0 (c⁻¹ * s)) α' 1 - stressEnergy4 ![φm.1, φm.2, 0, 0] α' 1) := by
    change (∑ β, ξ β * stressEnergy4 (Λ *ᵥ ψhat0 (c⁻¹ * s)) α β) -
      (∑ β, ξ β * stressEnergy4 (Λ *ᵥ ![φm.1, φm.2, 0, 0]) α β) = _
    rw [hRHS_term (ψhat0 (c⁻¹ * s)), hRHS_term ![φm.1, φm.2, 0, 0], ← mul_sub,
      ← Finset.sum_sub_distrib]
    exact congrArg (c * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  change (∑ β, ∑ γ, ∑ δ, ξ β * ξ δ * B4 η μ ν (ψhat s) α β γ δ * gd γ) = _
  rw [hLHS, hRHS]
  refine congrArg (c * ·) (Finset.sum_congr rfl fun α' _ ↦ congrArg (Λ α α' * ·) ?_)
  simpa [ψhat0, d0, B0, Fin.sum_univ_four] using hode0 (c⁻¹ * s) α'

end LorentzAndEmbedding

/-! ### 2. Rankine–Hugoniot Curves and Exact Parametrization (`(2.1)`–`(2.6)`) -/

section RankineHugoniotCurves

private lemma smul_mem_futureCone {a : ℝ} (ha : 0 < a) {ψ : ℝ × ℝ}
    (hψ : ψ ∈ TauCeti.futureCone ℝ) : a • ψ ∈ TauCeti.futureCone ℝ := by
  rw [TauCeti.mem_futureCone] at hψ ⊢; change ‖a * ψ.2‖ < a * ψ.1
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos ha]
  exact mul_lt_mul_of_pos_left hψ (by simpa [Real.norm_eq_abs] using ha)

/-- Dimensionless flux ratio `\tilde q = (q¹ / q⁰)²` (§2 L339). -/
noncomputable def qtilde (q0 q1 : ℝ) : ℝ := (q1 / q0) ^ 2
theorem qtilde_def (q0 q1 : ℝ) : qtilde q0 q1 = (q1 / q0) ^ 2 := by rfl
@[simp] theorem qtilde_apply (q0 q1 : ℝ) : qtilde q0 q1 = (q1 / q0) ^ 2 := by rfl
theorem qtilde_pos {q0 q1 : ℝ} (hq0 : q0 ≠ 0) (hq1 : q1 ≠ 0) : 0 < qtilde q0 q1 :=
  sq_pos_of_ne_zero (div_ne_zero hq1 hq0)

/-- Temperature along `H¹(q¹)`: `θ¹(v, q¹) = (q¹⁻¹ ((4/3) v² + 1/3))^{-1/4}` (§2 L304). -/
noncomputable def theta1 (v q1 : ℝ) : ℝ :=
  (q1⁻¹ * ((4 / 3 : ℝ) * v ^ 2 + 1 / 3)) ^ (-(1 / 4 : ℝ))
theorem theta1_def (v q1 : ℝ) :
    theta1 v q1 = (q1⁻¹ * ((4 / 3 : ℝ) * v ^ 2 + 1 / 3)) ^ (-(1 / 4 : ℝ)) := by rfl
theorem theta1_pos (v : ℝ) {q1 : ℝ} (hq1 : 0 < q1) : 0 < theta1 v q1 :=
  Real.rpow_pos_of_pos (mul_pos (inv_pos.mpr hq1) (by positivity)) _
@[simp] theorem theta1_neg (v q1 : ℝ) : theta1 (-v) q1 = theta1 v q1 := by
  rw [theta1_def, theta1_def, neg_sq]

theorem theta1_pow_four (v : ℝ) {q1 : ℝ} (hq1 : 0 < q1) :
    theta1 v q1 ^ 4 = q1 / ((4 / 3 : ℝ) * v ^ 2 + 1 / 3) := by
  have hx : 0 < q1⁻¹ * ((4 / 3 : ℝ) * v ^ 2 + 1 / 3) := mul_pos (inv_pos.mpr hq1) (by positivity)
  rw [theta1_def, ← Real.rpow_natCast, ← Real.rpow_mul hx.le,
    show (-(1 / 4 : ℝ)) * ((4 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, mul_inv, inv_inv,
    div_eq_mul_inv, mul_comm]; ring

theorem theta1_inv_eq (v : ℝ) {q1 : ℝ} (hq1 : 0 < q1) :
    (theta1 v q1)⁻¹ = q1 ^ (-(1 / 4 : ℝ)) * ((4 / 3 : ℝ) * v ^ 2 + 1 / 3) ^ (1 / 4 : ℝ) := by
  have hpos : 0 < (4 / 3 : ℝ) * v ^ 2 + 1 / 3 := by positivity
  rw [theta1_def, Real.rpow_neg (mul_pos (inv_pos.mpr hq1) hpos).le, inv_inv,
    Real.mul_rpow (inv_pos.mpr hq1).le hpos.le, Real.inv_rpow hq1.le, ← Real.rpow_neg hq1.le]

/-- Parametrization `h¹(v, q¹)` of the curve `H¹(q¹)` (`T^{11}(ψ) = q¹`, §2 L302). -/
noncomputable def h1Curve (v q1 : ℝ) : ℝ × ℝ := stateFromUV (theta1 v q1) v
theorem h1Curve_def (v q1 : ℝ) : h1Curve v q1 = stateFromUV (theta1 v q1) v := by rfl
theorem h1Curve_mem_futureCone (v : ℝ) {q1 : ℝ} (hq1 : 0 < q1) :
    h1Curve v q1 ∈ TauCeti.futureCone ℝ := stateFromUV_mem_futureCone (theta1_pos v hq1) v

theorem h1Curve_smul (v : ℝ) {q1 : ℝ} (hq1 : 0 < q1) :
    h1Curve v q1 = q1 ^ (-(1 / 4 : ℝ)) • h1Curve v 1 := by
  rw [h1Curve_def, h1Curve_def, stateFromUV_def, stateFromUV_def,
    theta1_inv_eq v hq1, theta1_inv_eq v one_pos, Real.one_rpow, one_mul]
  ext <;> simp [mul_assoc]

theorem stressFlux2_h1Curve (v : ℝ) {q1 : ℝ} (hq1 : 0 < q1) :
    (stressFlux2 (h1Curve v q1)).2 = q1 := by
  rw [h1Curve_def, stressFlux2_stateFromUV (theta1_pos v hq1), theta1_pow_four v hq1]
  have hpos : (4 / 3 : ℝ) * v ^ 2 + 1 / 3 ≠ 0 := by positivity
  field_simp [hpos]

/-- Locus `H¹(q¹) = {ψ ∈ Ψ | T^{11}(ψ) = q¹}` (§2 L298). -/
noncomputable def H1 (q1 : ℝ) : Set (ℝ × ℝ) :=
  if 0 < q1 then {ψ : ℝ × ℝ | ∃ v : ℝ, ψ = h1Curve v q1} else ∅
theorem H1_def (q1 : ℝ) :
    H1 q1 = if 0 < q1 then {ψ : ℝ × ℝ | ∃ v : ℝ, ψ = h1Curve v q1} else ∅ := by rfl

theorem stressFlux2_snd_eq_iff {ψ : ℝ × ℝ} (hψ : ψ ∈ TauCeti.futureCone ℝ) (q1 : ℝ) :
    (stressFlux2 ψ).2 = q1 ↔ 0 < q1 ∧ ψ = h1Curve (velUV ψ).2 q1 := by
  have hθ := theta2_pos hψ; have hden : 0 < (4 / 3 : ℝ) * (velUV ψ).2 ^ 2 + 1 / 3 := by positivity
  constructor
  · intro h; rw [stressFlux2_snd] at h
    have hq1 : 0 < q1 := by rw [← h]; positivity
    have hpow : theta2 ψ ^ 4 = theta1 (velUV ψ).2 q1 ^ 4 := by
      rw [theta1_pow_four _ hq1, ← h]; field_simp [hden.ne']
    have hθ_eq := (pow_left_inj₀ hθ.le (theta1_pos _ hq1).le (by norm_num)).mp hpow
    have hst := stateFromUV_velUV hψ; rw [hθ_eq] at hst; exact ⟨hq1, hst.symm⟩
  · rintro ⟨hq1, hψ_eq⟩; conv_lhs => rw [hψ_eq]; exact stressFlux2_h1Curve _ hq1

theorem mem_H1_iff {q1 : ℝ} {ψ : ℝ × ℝ} :
    ψ ∈ H1 q1 ↔ ψ ∈ TauCeti.futureCone ℝ ∧ (stressFlux2 ψ).2 = q1 := by
  rw [H1_def]; split_ifs with hq1
  · exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ ⟨h1Curve_mem_futureCone v hq1, stressFlux2_h1Curve v hq1⟩,
      fun ⟨hψ, h2⟩ ↦ ⟨(velUV ψ).2, ((stressFlux2_snd_eq_iff hψ q1).mp h2).2⟩⟩
  · exact ⟨False.elim, fun ⟨hψ, h2⟩ ↦ hq1 ((stressFlux2_snd_eq_iff hψ q1).mp h2).1⟩

/-- Temperature along `H⁰(q⁰)`: `θ⁰(v, q⁰) = ((4/3)² (1 + v²) v² / (q⁰)²)^{-1/8}` (§2 L318). -/
noncomputable def theta0 (v q0 : ℝ) : ℝ :=
  ((4 / 3 : ℝ) ^ 2 * ((1 + v ^ 2) * v ^ 2) / q0 ^ 2) ^ (-(1 / 8 : ℝ))
theorem theta0_def (v q0 : ℝ) :
    theta0 v q0 = ((4 / 3 : ℝ) ^ 2 * ((1 + v ^ 2) * v ^ 2) / q0 ^ 2) ^ (-(1 / 8 : ℝ)) := by rfl
theorem theta0_pos {v q0 : ℝ} (hv : v ≠ 0) (hq0 : q0 ≠ 0) : 0 < theta0 v q0 :=
  Real.rpow_pos_of_pos (div_pos (mul_pos (by norm_num)
    (mul_pos (by positivity) (sq_pos_of_ne_zero hv))) (sq_pos_of_ne_zero hq0)) _

theorem theta0_pow_eight {v q0 : ℝ} (hv : v ≠ 0) (hq0 : q0 ≠ 0) :
    theta0 v q0 ^ 8 = q0 ^ 2 / ((4 / 3 : ℝ) ^ 2 * ((1 + v ^ 2) * v ^ 2)) := by
  have hx : 0 < (4 / 3 : ℝ) ^ 2 * ((1 + v ^ 2) * v ^ 2) / q0 ^ 2 :=
    div_pos (mul_pos (by norm_num) (mul_pos (by positivity) (sq_pos_of_ne_zero hv)))
      (sq_pos_of_ne_zero hq0)
  rw [theta0_def, ← Real.rpow_natCast, ← Real.rpow_mul hx.le,
    show (-(1 / 8 : ℝ)) * ((8 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, inv_div]

theorem theta0_pow_four {v q0 : ℝ} (hv : v ≠ 0) (hq0 : q0 ≠ 0) :
    theta0 v q0 ^ 4 = |q0| / ((4 / 3 : ℝ) * Real.sqrt (1 + v ^ 2) * |v|) := by
  have hs : Real.sqrt (1 + v ^ 2) ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
  have hden : (4 / 3 : ℝ) ^ 2 * ((1 + v ^ 2) * v ^ 2) ≠ 0 := by positivity
  refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp ?_
  rw [← pow_mul, show 4 * 2 = 8 by rfl, theta0_pow_eight hv hq0]
  conv_rhs => rw [div_pow, mul_pow, mul_pow, hs, sq_abs, sq_abs]
  field_simp [hden]

/-- Parametrization `h⁰(v, q⁰)` of the curve `H⁰(q⁰)` (`T^{01}(ψ) = q⁰`, §2 L316). -/
noncomputable def h0Curve (v q0 : ℝ) : ℝ × ℝ := stateFromUV (theta0 v q0) v
theorem h0Curve_def (v q0 : ℝ) : h0Curve v q0 = stateFromUV (theta0 v q0) v := by rfl
theorem h0Curve_mem_futureCone {v q0 : ℝ} (hv : v ≠ 0) (hq0 : q0 ≠ 0) :
    h0Curve v q0 ∈ TauCeti.futureCone ℝ := stateFromUV_mem_futureCone (theta0_pos hv hq0) v

theorem stressFlux2_h0Curve {v q0 : ℝ} (hqv : 0 < q0 * v) :
    (stressFlux2 (h0Curve v q0)).1 = q0 := by
  have hq0 := left_ne_zero_of_mul hqv.ne'; have hv := right_ne_zero_of_mul hqv.ne'
  rw [h0Curve_def, stressFlux2_stateFromUV (theta0_pos hv hq0), theta0_pow_four hv hq0]
  have hs : 0 < Real.sqrt (1 + v ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have habs : |q0| * v = q0 * |v| := by
    rcases lt_or_gt_of_ne hq0 with hqn | hqp
    · rw [abs_of_neg hqn, abs_of_neg (by nlinarith : v < 0)]; ring
    · rw [abs_of_pos hqp, abs_of_pos (by nlinarith : 0 < v)]
  calc (4 / 3 : ℝ) * (|q0| / ((4 / 3 : ℝ) * Real.sqrt (1 + v ^ 2) * |v|)) *
          Real.sqrt (1 + v ^ 2) * v
      = (|q0| * v) / |v| := by field_simp [hs.ne', abs_ne_zero.mpr hv]
    _ = q0 := by rw [habs]; exact mul_div_cancel_right₀ q0 (abs_ne_zero.mpr hv)

/-- Locus `H⁰(q⁰) = {ψ ∈ Ψ | T^{01}(ψ) = q⁰}` (§2 L310–312). -/
noncomputable def H0 (q0 : ℝ) : Set (ℝ × ℝ) :=
  if q0 = 0 then {ψ : ℝ × ℝ | 0 < ψ.1 ∧ ψ.2 = 0}
  else {ψ : ℝ × ℝ | ∃ v : ℝ, 0 < q0 * v ∧ ψ = h0Curve v q0}
theorem H0_def (q0 : ℝ) :
    H0 q0 = if q0 = 0 then {ψ : ℝ × ℝ | 0 < ψ.1 ∧ ψ.2 = 0}
      else {ψ : ℝ × ℝ | ∃ v : ℝ, 0 < q0 * v ∧ ψ = h0Curve v q0} := by rfl

theorem stressFlux2_fst_eq_zero_iff {ψ : ℝ × ℝ} (hψ : ψ ∈ TauCeti.futureCone ℝ) :
    (stressFlux2 ψ).1 = 0 ↔ ψ.2 = 0 := by
  have hθ := theta2_pos hψ; have hu := velUV_fst_pos hψ; rw [stressFlux2_fst, velUV_apply]; dsimp
  have hpos : (4 / 3 : ℝ) * theta2 ψ ^ 4 * (theta2 ψ * ψ.1) ≠ 0 :=
    mul_ne_zero (by positivity) (ne_of_gt (by simpa [velUV_apply] using hu))
  exact ⟨fun h ↦ (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hpos)).resolve_left hθ.ne',
    fun h2 ↦ by simp [h2]⟩

theorem stressFlux2_fst_eq_iff {ψ : ℝ × ℝ} (hψ : ψ ∈ TauCeti.futureCone ℝ)
    {q0 : ℝ} (hq0 : q0 ≠ 0) :
    (stressFlux2 ψ).1 = q0 ↔ 0 < q0 * (velUV ψ).2 ∧ ψ = h0Curve (velUV ψ).2 q0 := by
  have hθ := theta2_pos hψ; have hu := velUV_fst_eq_sqrt hψ
  have hs : 0 < Real.sqrt (1 + (velUV ψ).2 ^ 2) := Real.sqrt_pos.mpr (by positivity)
  constructor
  · intro h; rw [stressFlux2_fst, hu] at h
    have hv : (velUV ψ).2 ≠ 0 := fun hv0 ↦ by rw [hv0, mul_zero] at h; exact hq0 h.symm
    have hqv : 0 < q0 * (velUV ψ).2 := by
      have hfac : 0 < (4 / 3 : ℝ) * theta2 ψ ^ 4 * Real.sqrt (1 + (velUV ψ).2 ^ 2) := by positivity
      rw [← h]; nlinarith [sq_pos_of_ne_zero hv]
    have hpow : theta2 ψ ^ 8 = theta0 (velUV ψ).2 q0 ^ 8 := by
      rw [theta0_pow_eight hv hq0]
      have hsq : ((4 / 3 : ℝ) * theta2 ψ ^ 4 * Real.sqrt (1 + (velUV ψ).2 ^ 2) *
          (velUV ψ).2) ^ 2 = q0 ^ 2 := by rw [h]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
      have hden : (4 / 3 : ℝ) ^ 2 * ((1 + (velUV ψ).2 ^ 2) * (velUV ψ).2 ^ 2) ≠ 0 :=
        mul_ne_zero (by norm_num) (mul_ne_zero (by positivity) (pow_ne_zero 2 hv))
      exact eq_div_of_mul_eq hden (by linarith)
    have hθ_eq := (pow_left_inj₀ hθ.le (theta0_pos hv hq0).le (by norm_num)).mp hpow
    have hst := stateFromUV_velUV hψ; rw [hθ_eq] at hst; exact ⟨hqv, hst.symm⟩
  · rintro ⟨hqv, hψ_eq⟩; conv_lhs => rw [hψ_eq]; exact stressFlux2_h0Curve hqv

theorem mem_H0_iff {q0 : ℝ} {ψ : ℝ × ℝ} :
    ψ ∈ H0 q0 ↔ ψ ∈ TauCeti.futureCone ℝ ∧ (stressFlux2 ψ).1 = q0 := by
  rw [H0_def]; split_ifs with hq0
  · subst hq0; constructor
    · rintro ⟨h1, h2⟩
      have hc : ψ ∈ TauCeti.futureCone ℝ := by
        rw [TauCeti.mem_futureCone, Real.norm_eq_abs, h2, abs_zero]; exact h1
      exact ⟨hc, (stressFlux2_fst_eq_zero_iff hc).mpr h2⟩
    · rintro ⟨hc, h1⟩
      have hp : 0 < ψ.1 := by
        rw [TauCeti.mem_futureCone, Real.norm_eq_abs] at hc; exact (abs_nonneg _).trans_lt hc
      exact ⟨hp, (stressFlux2_fst_eq_zero_iff hc).mp h1⟩
  · exact ⟨fun ⟨_, hqv, hv⟩ ↦ hv ▸
        ⟨h0Curve_mem_futureCone (right_ne_zero_of_mul hqv.ne') hq0, stressFlux2_h0Curve hqv⟩,
      fun ⟨hc, h1⟩ ↦ let ⟨hqv, hv⟩ := (stressFlux2_fst_eq_iff hc hq0).mp h1
        ⟨(velUV ψ).2, hqv, hv⟩⟩

/-- Squared upstream velocity `v_-²(q̃) = ((2q̃ - 1) + √(q̃(4q̃ - 3))) / (4(1 - q̃))` (§2 L344). -/
noncomputable def vMinusSq (qt : ℝ) : ℝ :=
  ((2 * qt - 1) + Real.sqrt (qt * (4 * qt - 3))) / (4 * (1 - qt))
theorem vMinusSq_def (qt : ℝ) :
    vMinusSq qt = ((2 * qt - 1) + Real.sqrt (qt * (4 * qt - 3))) / (4 * (1 - qt)) := by rfl

/-- Squared downstream velocity `v_+²(q̃) = ((2q̃ - 1) - √(q̃(4q̃ - 3))) / (4(1 - q̃))`
(§2 L344). -/
noncomputable def vPlusSq (qt : ℝ) : ℝ :=
  ((2 * qt - 1) - Real.sqrt (qt * (4 * qt - 3))) / (4 * (1 - qt))
theorem vPlusSq_def (qt : ℝ) :
    vPlusSq qt = ((2 * qt - 1) - Real.sqrt (qt * (4 * qt - 3))) / (4 * (1 - qt)) := by rfl

/-- Upstream velocity `v_-(q̃) = √(v_-²(q̃))` (§2 L344). -/
noncomputable def vMinus (qt : ℝ) : ℝ := Real.sqrt (vMinusSq qt)
theorem vMinus_def (qt : ℝ) : vMinus qt = Real.sqrt (vMinusSq qt) := by rfl

/-- Downstream velocity `v_+(q̃) = √(v_+²(q̃))` (§2 L344). -/
noncomputable def vPlus (qt : ℝ) : ℝ := Real.sqrt (vPlusSq qt)
theorem vPlus_def (qt : ℝ) : vPlus qt = Real.sqrt (vPlusSq qt) := by rfl

/-- Upstream shock end state `ψ_-(q̃)` with `q¹ = 1` (§2 L366). -/
noncomputable def psiMinus (qt : ℝ) : ℝ × ℝ := h1Curve (vMinus qt) 1
theorem psiMinus_def (qt : ℝ) : psiMinus qt = h1Curve (vMinus qt) 1 := by rfl

/-- Downstream shock end state `ψ_+(q̃)` with `q¹ = 1` (§2 L366). -/
noncomputable def psiPlus (qt : ℝ) : ℝ × ℝ := h1Curve (vPlus qt) 1
theorem psiPlus_def (qt : ℝ) : psiPlus qt = h1Curve (vPlus qt) 1 := by rfl

/-- Bifurcation point `ψ_* = (1/√2)(√3, 1)` at `q̃ = 3/4` (§2 L373). -/
noncomputable def psiStar : ℝ × ℝ := (1 / Real.sqrt 2) • (Real.sqrt 3, 1)
theorem psiStar_def : psiStar = (1 / Real.sqrt 2) • (Real.sqrt 3, 1) := by rfl

theorem h1Curve_inv_sqrt_two : h1Curve (1 / Real.sqrt 2) 1 = psiStar := by
  have hsq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hth : theta1 (1 / Real.sqrt 2) 1 = 1 := by rw [theta1_def, inv_one, one_mul, hsq]; norm_num
  have hrt : Real.sqrt (1 + (1 / Real.sqrt 2) ^ 2) = Real.sqrt 3 / Real.sqrt 2 := by
    rw [hsq, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, Real.sqrt_div (by norm_num)]
  rw [h1Curve_def, stateFromUV_def, hth, inv_one, one_mul, one_mul, hrt, psiStar_def]
  ext <;> simp [div_eq_mul_inv, mul_comm]

private lemma one_sub_qt_eq (qt : ℝ) : (2 * qt - 1) ^ 2 - qt * (4 * qt - 3) = 1 - qt := by ring

theorem vPlusSq_eq_inv {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    vPlusSq qt = (4 * ((2 * qt - 1) + Real.sqrt (qt * (4 * qt - 3))))⁻¹ := by
  have hrad : 0 ≤ qt * (4 * qt - 3) := mul_nonneg (by linarith [hqt.1]) (by linarith [hqt.1])
  have h1m : 0 < 1 - qt := sub_pos.mpr hqt.2
  have hnum : ((2 * qt - 1) - Real.sqrt (qt * (4 * qt - 3))) *
      ((2 * qt - 1) + Real.sqrt (qt * (4 * qt - 3))) = 1 - qt := by
    rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hrad]; exact one_sub_qt_eq qt
  rw [vPlusSq_def]; refine eq_inv_of_mul_eq_one_left ?_
  rw [show _ / (4 * (1 - qt)) * _ = 4 * (((2 * qt - 1) - Real.sqrt (qt * (4 * qt - 3))) *
    ((2 * qt - 1) + Real.sqrt (qt * (4 * qt - 3)))) / (4 * (1 - qt)) by ring, hnum]
  exact div_self (by positivity)

theorem vPlusSq_pos {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) : 0 < vPlusSq qt := by
  have : 0 < 2 * qt - 1 := by linarith [hqt.1]
  rw [vPlusSq_eq_inv hqt]; positivity
theorem vMinusSq_pos {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) : 0 < vMinusSq qt := by
  have : 0 < 2 * qt - 1 := by linarith [hqt.1]
  have : 0 < 1 - qt := sub_pos.mpr hqt.2
  rw [vMinusSq_def]; positivity
theorem vPlus_pos {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) : 0 < vPlus qt :=
  Real.sqrt_pos.mpr (vPlusSq_pos hqt)
theorem vMinus_pos {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) : 0 < vMinus qt :=
  Real.sqrt_pos.mpr (vMinusSq_pos hqt)
theorem vPlus_sq {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) : vPlus qt ^ 2 = vPlusSq qt :=
  Real.sq_sqrt (vPlusSq_pos hqt).le
theorem vMinus_sq {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) : vMinus qt ^ 2 = vMinusSq qt :=
  Real.sq_sqrt (vMinusSq_pos hqt).le

theorem vPlusSq_lt_half {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) : vPlusSq qt < (1 / 2 : ℝ) := by
  have h1 : 0 < 2 * qt - 1 := by linarith [hqt.1]
  have hrad : 0 < Real.sqrt (qt * (4 * qt - 3)) :=
    Real.sqrt_pos.mpr (mul_pos (by linarith [hqt.1]) (by linarith [hqt.1]))
  rw [vPlusSq_eq_inv hqt, inv_lt_iff_one_lt_mul₀ (by positivity)]; linarith [hqt.1]

theorem half_lt_vMinusSq {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) : (1 / 2 : ℝ) < vMinusSq qt := by
  have hden : 0 < 4 * (1 - qt) := by linarith [hqt.2]
  have hrad : 0 < Real.sqrt (qt * (4 * qt - 3)) :=
    Real.sqrt_pos.mpr (mul_pos (by linarith [hqt.1]) (by linarith [hqt.1]))
  rw [vMinusSq_def, lt_div_iff₀ hden]; linarith [hqt.1]

theorem eighth_lt_vPlusSq {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) : (1 / 8 : ℝ) < vPlusSq qt := by
  have h1 : 0 < 2 * qt - 1 := by linarith [hqt.1]
  have hden : 0 < 4 * ((2 * qt - 1) + Real.sqrt (qt * (4 * qt - 3))) := by
    linarith [Real.sqrt_nonneg (qt * (4 * qt - 3))]
  have hrad_lt : Real.sqrt (qt * (4 * qt - 3)) < 1 :=
    (Real.sqrt_lt' one_pos).mpr (by nlinarith [hqt.1, hqt.2])
  rw [vPlusSq_eq_inv hqt, one_div, inv_lt_inv₀ (by norm_num) hden]; linarith [hqt.2]

theorem vPlus_lt_inv_sqrt_two {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    vPlus qt < (Real.sqrt 2)⁻¹ := by
  rw [vPlus_def, Real.sqrt_lt' (by positivity), inv_pow, Real.sq_sqrt (by norm_num)]
  linarith [vPlusSq_lt_half hqt]

theorem inv_sqrt_two_lt_vMinus {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    (Real.sqrt 2)⁻¹ < vMinus qt := by
  rw [vMinus_def, Real.lt_sqrt (by positivity), inv_pow, Real.sq_sqrt (by norm_num)]
  linarith [half_lt_vMinusSq hqt]

theorem inv_two_sqrt_two_lt_vPlus {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    (2 * Real.sqrt 2)⁻¹ < vPlus qt := by
  rw [vPlus_def, Real.lt_sqrt (by positivity), inv_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  linarith [eighth_lt_vPlusSq hqt]

theorem vPlus_lt_vMinus {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) : vPlus qt < vMinus qt :=
  (vPlus_lt_inv_sqrt_two hqt).trans (inv_sqrt_two_lt_vMinus hqt)

theorem vPlusSq_add_vMinusSq {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    vPlusSq qt + vMinusSq qt = (2 * qt - 1) / (2 * (1 - qt)) := by
  have h1 : 1 - qt ≠ 0 := sub_ne_zero.mpr hqt.2.ne'
  rw [vPlusSq_def, vMinusSq_def]; field_simp [h1]; ring

theorem vPlusSq_mul_vMinusSq {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    vPlusSq qt * vMinusSq qt = 1 / (16 * (1 - qt)) := by
  have h1 : 1 - qt ≠ 0 := sub_ne_zero.mpr hqt.2.ne'
  have hrad : 0 ≤ qt * (4 * qt - 3) := mul_nonneg (by linarith [hqt.1]) (by linarith [hqt.1])
  have hnum : ((2 * qt - 1) + Real.sqrt (qt * (4 * qt - 3))) *
      ((2 * qt - 1) - Real.sqrt (qt * (4 * qt - 3))) = 1 - qt := by
    rw [← sq_sub_sq, Real.sq_sqrt hrad]; exact one_sub_qt_eq qt
  rw [vPlusSq_def, vMinusSq_def, div_mul_div_comm, mul_comm ((2 * qt - 1) - _), hnum]
  field_simp [h1]; ring

private lemma rhPoly_factor {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) (w : ℝ) :
    (4 * w + 1) ^ 2 - 16 * qt * w * (1 + w) =
      16 * (1 - qt) * (w - vPlusSq qt) * (w - vMinusSq qt) := by
  have h1 : 1 - qt ≠ 0 := sub_ne_zero.mpr hqt.2.ne'; symm
  calc _ = 16 * (1 - qt) * w ^ 2 - (16 * (1 - qt) * (vPlusSq qt + vMinusSq qt)) * w +
          16 * (1 - qt) * (vPlusSq qt * vMinusSq qt) := by ring
    _ = (4 * w + 1) ^ 2 - 16 * qt * w * (1 + w) := by
        rw [vPlusSq_add_vMinusSq hqt, vPlusSq_mul_vMinusSq hqt]; field_simp [h1]; ring

theorem psiMinus_mem_futureCone (qt : ℝ) : psiMinus qt ∈ TauCeti.futureCone ℝ :=
  h1Curve_mem_futureCone (vMinus qt) one_pos
theorem psiPlus_mem_futureCone (qt : ℝ) : psiPlus qt ∈ TauCeti.futureCone ℝ :=
  h1Curve_mem_futureCone (vPlus qt) one_pos
theorem velUV_psiMinus_snd (qt : ℝ) : (velUV (psiMinus qt)).2 = vMinus qt := by
  rw [psiMinus_def, h1Curve_def, velUV_stateFromUV (theta1_pos _ one_pos)]
theorem velUV_psiPlus_snd (qt : ℝ) : (velUV (psiPlus qt)).2 = vPlus qt := by
  rw [psiPlus_def, h1Curve_def, velUV_stateFromUV (theta1_pos _ one_pos)]
theorem psiMinus_ne_psiPlus {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    psiMinus qt ≠ psiPlus qt := fun h ↦
  (vPlus_lt_vMinus hqt).ne' (by rw [← velUV_psiMinus_snd qt, h, velUV_psiPlus_snd qt])

private lemma stressFlux2_h1Curve_one_of_root {qt v : ℝ} (hqt : 0 < qt) (hv : 0 < v)
    (hroot : (4 * v ^ 2 + 1) ^ 2 = 16 * qt * v ^ 2 * (1 + v ^ 2)) :
    stressFlux2 (h1Curve v 1) = ((Real.sqrt qt)⁻¹, 1) := by
  have h2 : (stressFlux2 (h1Curve v 1)).2 = 1 := stressFlux2_h1Curve v one_pos
  have hf1 : (stressFlux2 (h1Curve v 1)).1 =
      (4 / 3 : ℝ) * theta1 v 1 ^ 4 * Real.sqrt (1 + v ^ 2) * v := by
    rw [h1Curve_def, stressFlux2_stateFromUV (theta1_pos v one_pos)]
  have hf1_pos : 0 < (stressFlux2 (h1Curve v 1)).1 := by
    have := theta1_pos v one_pos; rw [hf1]; positivity
  have hden : (4 * v ^ 2 + 1) ≠ 0 := by positivity
  have hsq : ((stressFlux2 (h1Curve v 1)).1) ^ 2 = ((Real.sqrt qt)⁻¹) ^ 2 := by
    rw [hf1, mul_pow, mul_pow, mul_pow, theta1_pow_four v one_pos,
      Real.sq_sqrt (by positivity), inv_pow, Real.sq_sqrt hqt.le]
    have h4 : (1 / ((4 / 3 : ℝ) * v ^ 2 + 1 / 3)) ^ 2 = 9 / (4 * v ^ 2 + 1) ^ 2 := by
      field_simp [hden]; ring
    rw [h4, hroot]; have h4v : 16 * qt * v ^ 2 * (1 + v ^ 2) ≠ 0 := by positivity
    field_simp [h4v]; ring
  exact Prod.ext ((pow_left_inj₀ hf1_pos.le (by positivity) (by norm_num : 2 ≠ 0)).mp hsq) h2

theorem stressFlux2_psiMinus {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    stressFlux2 (psiMinus qt) = ((Real.sqrt qt)⁻¹, 1) := by
  rw [psiMinus_def]
  refine stressFlux2_h1Curve_one_of_root (by linarith [hqt.1]) (vMinus_pos hqt) ?_
  have h := rhPoly_factor hqt (vMinusSq qt); rw [sub_self, mul_zero, ← vMinus_sq hqt] at h; linarith

theorem stressFlux2_psiPlus {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    stressFlux2 (psiPlus qt) = ((Real.sqrt qt)⁻¹, 1) := by
  rw [psiPlus_def]; refine stressFlux2_h1Curve_one_of_root (by linarith [hqt.1]) (vPlus_pos hqt) ?_
  have h := rhPoly_factor hqt (vPlusSq qt)
  rw [sub_self, mul_zero, zero_mul, ← vPlus_sq hqt] at h; linarith

theorem isRightMovingLaxShock2_psiMinus_psiPlus {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    IsRightMovingLaxShock2 (psiMinus qt) (psiPlus qt) := by
  rw [isRightMovingLaxShock2_iff]
  refine ⟨psiMinus_mem_futureCone qt, psiPlus_mem_futureCone qt,
    by rw [stressFlux2_psiMinus hqt, stressFlux2_psiPlus hqt],
    by rw [stressFlux2_psiMinus hqt]; exact inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [hqt.1])),
    by rw [velUV_psiMinus_snd, vMinus_sq hqt]; exact half_lt_vMinusSq hqt,
    by rw [velUV_psiPlus_snd, vPlus_sq hqt]; exact vPlusSq_lt_half hqt⟩

/-- Spatial parity reflection `(p⁰, p¹) ↦ (p⁰, -p¹)` on `ℝ × ℝ`. -/
def reflect2 (p : ℝ × ℝ) : ℝ × ℝ := (p.1, -p.2)
theorem reflect2_def (p : ℝ × ℝ) : reflect2 p = (p.1, -p.2) := by rfl
theorem reflect2_apply (p : ℝ × ℝ) : reflect2 p = (p.1, -p.2) := by rfl
@[simp] theorem reflect2_fst (p : ℝ × ℝ) : (reflect2 p).1 = p.1 := by rfl
@[simp] theorem reflect2_snd (p : ℝ × ℝ) : (reflect2 p).2 = -p.2 := by rfl
@[simp] theorem reflect2_reflect2 (p : ℝ × ℝ) : reflect2 (reflect2 p) = p := by ext <;> simp
theorem reflect2_smul (a : ℝ) (p : ℝ × ℝ) : reflect2 (a • p) = a • reflect2 p := by ext <;> simp
theorem reflect2_mem_futureCone_iff {p : ℝ × ℝ} :
    reflect2 p ∈ TauCeti.futureCone ℝ ↔ p ∈ TauCeti.futureCone ℝ := by
  simp [TauCeti.mem_futureCone, Real.norm_eq_abs]
@[simp] theorem theta2_reflect2 (p : ℝ × ℝ) : theta2 (reflect2 p) = theta2 p := by
  simp [theta2_def, TauCeti.minkowskiNormSq_def, Real.norm_eq_abs]
theorem velUV_reflect2 (p : ℝ × ℝ) : velUV (reflect2 p) = ((velUV p).1, -(velUV p).2) := by
  rw [velUV_apply, velUV_apply, theta2_reflect2]; ext <;> simp
theorem stressFlux2_reflect2 (p : ℝ × ℝ) :
    stressFlux2 (reflect2 p) = (-(stressFlux2 p).1, (stressFlux2 p).2) := by
  ext <;> simp only [stressFlux2_fst, stressFlux2_snd, velUV_reflect2, theta2_reflect2] <;> ring

private lemma rhPoly_complete_square (qt w : ℝ) :
    64 * (1 - qt) * ((4 * w + 1) ^ 2 - 16 * qt * w * (1 + w)) =
      (32 * (1 - qt) * w + 8 * (1 - 2 * qt)) ^ 2 + 64 * qt * (3 - 4 * qt) := by ring

private lemma rhPoly_diff (qt w₁ w₂ : ℝ) :
    ((4 * w₁ + 1) ^ 2 - 16 * qt * w₁ * (1 + w₁)) -
      ((4 * w₂ + 1) ^ 2 - 16 * qt * w₂ * (1 + w₂)) =
      (w₁ - w₂) * (16 * (1 - qt) * (w₁ + w₂) + 8 * (1 - 2 * qt)) := by ring

private lemma rh_eq_to_poly {ψ : ℝ × ℝ} (hψ : ψ ∈ TauCeti.futureCone ℝ) {q0 q1 : ℝ}
    (hq0 : q0 ≠ 0) (hq : stressFlux2 ψ = (q0, q1)) :
    0 < q1 ∧ ψ = h1Curve (velUV ψ).2 q1 ∧ 0 < q0 * (velUV ψ).2 ∧
      (4 * (velUV ψ).2 ^ 2 + 1) ^ 2 - 16 * qtilde q0 q1 * (velUV ψ).2 ^ 2 *
        (1 + (velUV ψ).2 ^ 2) = 0 := by
  obtain ⟨hq1, hψ1⟩ := (stressFlux2_snd_eq_iff hψ q1).mp (congrArg Prod.snd hq)
  obtain ⟨hqv, _⟩ := (stressFlux2_fst_eq_iff hψ hq0).mp (congrArg Prod.fst hq)
  have hv := congrArg Prod.fst hq
  rw [hψ1, h1Curve_def, stressFlux2_stateFromUV (theta1_pos _ hq1)] at hv; dsimp only at hv
  have hsq : ((4 / 3 : ℝ) * theta1 (velUV ψ).2 q1 ^ 4 *
      Real.sqrt (1 + (velUV ψ).2 ^ 2) * (velUV ψ).2) ^ 2 = q0 ^ 2 := by rw [hv]
  have hden : (4 * (velUV ψ).2 ^ 2 + 1) ≠ 0 := by positivity
  rw [mul_pow, mul_pow, mul_pow, theta1_pow_four (velUV ψ).2 hq1,
    Real.sq_sqrt (by positivity)] at hsq
  have h4 : (q1 / ((4 / 3 : ℝ) * (velUV ψ).2 ^ 2 + 1 / 3)) ^ 2 =
      9 * q1 ^ 2 / (4 * (velUV ψ).2 ^ 2 + 1) ^ 2 := by field_simp [hden]; ring
  rw [h4] at hsq; field_simp [hden] at hsq
  refine ⟨hq1, hψ1, hqv, ?_⟩; rw [qtilde_apply, div_pow]; field_simp [hq0]; linarith

theorem stressFlux2_eq_iff_of_qtilde {q0 q1 : ℝ} (hq0 : 0 < q0) (hq1 : 0 < q1)
    (hqt : qtilde q0 q1 ∈ Ioo (3 / 4 : ℝ) 1) {ψ : ℝ × ℝ} :
    (ψ ∈ TauCeti.futureCone ℝ ∧ stressFlux2 ψ = (q0, q1)) ↔
      ψ = q1 ^ (-(1 / 4 : ℝ)) • psiMinus (qtilde q0 q1) ∨
        ψ = q1 ^ (-(1 / 4 : ℝ)) • psiPlus (qtilde q0 q1) := by
  let qt := qtilde q0 q1; let a := q1 ^ (-(1 / 4 : ℝ))
  have ha : 0 < a := Real.rpow_pos_of_pos hq1 _
  have ha_pow : a⁻¹ ^ 4 = q1 := by
    dsimp [a]; rw [← Real.rpow_neg hq1.le, neg_neg, ← Real.rpow_natCast, ← Real.rpow_mul hq1.le,
      show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hq0_eq : a⁻¹ ^ 4 * (Real.sqrt qt)⁻¹ = q0 := by
    rw [ha_pow, show qt = (q1 / q0) ^ 2 by rfl, Real.sqrt_sq (div_pos hq1 hq0).le, inv_div]
    field_simp [hq1.ne']
  constructor
  · rintro ⟨hψ, hq⟩; obtain ⟨_, hψ1, hqv, hpoly⟩ := rh_eq_to_poly hψ hq0.ne' hq
    have hv_pos : 0 < (velUV ψ).2 := by nlinarith
    have hfac := rhPoly_factor hqt ((velUV ψ).2 ^ 2); rw [hpoly] at hfac
    have h16 : 16 * (1 - qt) ≠ 0 := by linarith [hqt.2]
    rcases mul_eq_zero.mp hfac.symm with hL | hR
    · right
      have hv_eq := (pow_left_inj₀ hv_pos.le (vPlus_pos hqt).le (by norm_num : 2 ≠ 0)).mp
        (by rw [sub_eq_zero.mp ((mul_eq_zero.mp hL).resolve_left h16), vPlus_sq hqt])
      rw [hψ1, hv_eq, h1Curve_smul _ hq1, ← psiPlus_def]
    · left
      have hv_eq := (pow_left_inj₀ hv_pos.le (vMinus_pos hqt).le (by norm_num : 2 ≠ 0)).mp
        (by rw [sub_eq_zero.mp hR, vMinus_sq hqt])
      rw [hψ1, hv_eq, h1Curve_smul _ hq1, ← psiMinus_def]
  · rintro (rfl | rfl) <;>
      refine ⟨smul_mem_futureCone ha (by first | exact psiMinus_mem_futureCone qt |
        exact psiPlus_mem_futureCone qt), ?_⟩
    · rw [stressFlux2_smul ha, stressFlux2_psiMinus hqt]
      exact Prod.ext (by rw [Prod.smul_fst, smul_eq_mul, hq0_eq])
        (by rw [Prod.smul_snd, smul_eq_mul, ha_pow, mul_one])
    · rw [stressFlux2_smul ha, stressFlux2_psiPlus hqt]
      exact Prod.ext (by rw [Prod.smul_fst, smul_eq_mul, hq0_eq])
        (by rw [Prod.smul_snd, smul_eq_mul, ha_pow, mul_one])

theorem stressFlux2_eq_iff_of_qtilde_neg {q0 q1 : ℝ} (hq0 : q0 < 0) (hq1 : 0 < q1)
    (hqt : qtilde q0 q1 ∈ Ioo (3 / 4 : ℝ) 1) {ψ : ℝ × ℝ} :
    (ψ ∈ TauCeti.futureCone ℝ ∧ stressFlux2 ψ = (q0, q1)) ↔
      ψ = reflect2 (q1 ^ (-(1 / 4 : ℝ)) • psiMinus (qtilde q0 q1)) ∨
        ψ = reflect2 (q1 ^ (-(1 / 4 : ℝ)) • psiPlus (qtilde q0 q1)) := by
  have hqt' : qtilde (-q0) q1 = qtilde q0 q1 := by simp [qtilde_apply, div_neg]
  have hiff := stressFlux2_eq_iff_of_qtilde (neg_pos.mpr hq0) hq1 (hqt' ▸ hqt) (ψ := reflect2 ψ)
  have hLHS : (reflect2 ψ ∈ TauCeti.futureCone ℝ ∧ stressFlux2 (reflect2 ψ) = (-q0, q1)) ↔
      (ψ ∈ TauCeti.futureCone ℝ ∧ stressFlux2 ψ = (q0, q1)) := by
    rw [reflect2_mem_futureCone_iff, stressFlux2_reflect2, Prod.ext_iff, Prod.ext_iff]
    simp [neg_eq_iff_eq_neg]
  rw [hLHS, hqt'] at hiff; rw [hiff]
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;>
    [exact (by rw [← h, reflect2_reflect2]); exact (by rw [← h, reflect2_reflect2]);
     exact (by rw [h, reflect2_reflect2]); exact (by rw [h, reflect2_reflect2])]

private lemma eq_of_sq_eq_of_mul_pos {x y : ℝ} (hsq : x ^ 2 = y ^ 2)
    (hpos : 0 < x * y) : x = y := by
  have hmul : (x - y) * (x + y) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right fun h ↦ by nlinarith [sq_nonneg x])

private lemma isRightMovingLaxShock2_smul {a : ℝ} (ha : 0 < a) {ψm ψp : ℝ × ℝ}
    (h : IsRightMovingLaxShock2 ψm ψp) : IsRightMovingLaxShock2 (a • ψm) (a • ψp) := by
  rw [isRightMovingLaxShock2_iff] at h ⊢; rcases h with ⟨hm, hp, hfl, hpos, hvm, hvp⟩
  refine ⟨smul_mem_futureCone ha hm, smul_mem_futureCone ha hp,
    by rw [stressFlux2_smul ha, stressFlux2_smul ha, hfl], ?_,
    by rw [velUV_smul ha]; exact hvm, by rw [velUV_smul ha]; exact hvp⟩
  rw [stressFlux2_smul ha, Prod.smul_fst, smul_eq_mul]
  exact mul_pos (pow_pos (inv_pos.mpr ha) 4) hpos

/-- **Repaired Lemma 1** (complete classification, §2 L277–290): when `0 < q.2` and
`q.2² < q.1² < (4/3) q.2²`, `stressFlux2 ψ = q` has exactly two solutions in `TauCeti.futureCone ℝ`,
forming a standing Lax shock (right-moving if `0 < q.1`, left-moving if `q.1 < 0`). -/
theorem lemma1_repaired_classification (q : ℝ × ℝ)
    (hq : 0 < q.2 ∧ q.2 ^ 2 < q.1 ^ 2 ∧ q.1 ^ 2 < (4 / 3 : ℝ) * q.2 ^ 2) :
    ∃ ψm ψp : ℝ × ℝ, ψm ∈ TauCeti.futureCone ℝ ∧ ψp ∈ TauCeti.futureCone ℝ ∧ ψm ≠ ψp ∧
      (∀ ψ ∈ TauCeti.futureCone ℝ, stressFlux2 ψ = q ↔ ψ = ψm ∨ ψ = ψp) ∧
      IsStandingLaxShock2 ψm ψp ∧
      (0 < q.1 → IsRightMovingLaxShock2 ψm ψp) ∧
      (q.1 < 0 → IsLeftMovingLaxShock2 ψm ψp) := by
  rcases hq with ⟨hq2, h1, h2⟩
  have hq0_sq : 0 < q.1 ^ 2 := (sq_nonneg q.2).trans_lt h1
  have hq0 : q.1 ≠ 0 := sq_pos_iff.mp hq0_sq
  have hqt : qtilde q.1 q.2 ∈ Ioo (3 / 4 : ℝ) 1 := by
    simp only [mem_Ioo, qtilde_apply, div_pow]
    exact ⟨(lt_div_iff₀ hq0_sq).mpr (by linarith), (div_lt_one hq0_sq).mpr h1⟩
  let a := q.2 ^ (-(1 / 4 : ℝ)); have ha : 0 < a := Real.rpow_pos_of_pos hq2 _
  have hrlax := isRightMovingLaxShock2_smul ha (isRightMovingLaxShock2_psiMinus_psiPlus hqt)
  rcases lt_or_gt_of_ne hq0 with hqn | hqp
  · have hleft : IsLeftMovingLaxShock2 (reflect2 (a • psiPlus (qtilde q.1 q.2)))
        (reflect2 (a • psiMinus (qtilde q.1 q.2))) := by
      simpa only [isLeftMovingLaxShock2_iff, reflect2_fst, reflect2_snd, neg_neg, Prod.mk.eta]
    refine ⟨reflect2 (a • psiPlus (qtilde q.1 q.2)), reflect2 (a • psiMinus (qtilde q.1 q.2)),
      reflect2_mem_futureCone_iff.mpr (smul_mem_futureCone ha (psiPlus_mem_futureCone _)),
      reflect2_mem_futureCone_iff.mpr (smul_mem_futureCone ha (psiMinus_mem_futureCone _)),
      fun heq ↦ psiMinus_ne_psiPlus hqt (smul_right_injective (ℝ × ℝ) ha.ne'
        (by have := congrArg reflect2 heq; simp only [reflect2_reflect2] at this; exact this.symm)),
      fun ψ hψ ↦ ?_, isStandingLaxShock2_iff.mpr (Or.inr hleft),
      fun hbad ↦ False.elim (lt_asymm hqn hbad), fun _ ↦ hleft⟩
    have hiff := stressFlux2_eq_iff_of_qtilde_neg hqn hq2 hqt (ψ := ψ)
    rw [or_comm] at hiff; exact ⟨fun h ↦ hiff.mp ⟨hψ, h⟩, fun h ↦ (hiff.mpr h).2⟩
  · refine ⟨a • psiMinus (qtilde q.1 q.2), a • psiPlus (qtilde q.1 q.2),
      smul_mem_futureCone ha (psiMinus_mem_futureCone _),
      smul_mem_futureCone ha (psiPlus_mem_futureCone _),
      fun heq ↦ psiMinus_ne_psiPlus hqt (smul_right_injective (ℝ × ℝ) ha.ne' heq),
      fun ψ hψ ↦ ?_, isStandingLaxShock2_iff.mpr (Or.inl hrlax),
      fun _ ↦ hrlax, fun hbad ↦ False.elim (lt_asymm hqp hbad)⟩
    have hiff := stressFlux2_eq_iff_of_qtilde hqp hq2 hqt (ψ := ψ)
    exact ⟨fun h ↦ hiff.mp ⟨hψ, h⟩, fun h ↦ (hiff.mpr h).2⟩

theorem stressFlux2_exists_two_iff_repaired (q : ℝ × ℝ) :
    (∃ ψ₁ ψ₂ : ℝ × ℝ, ψ₁ ∈ TauCeti.futureCone ℝ ∧ ψ₂ ∈ TauCeti.futureCone ℝ ∧
        ψ₁ ≠ ψ₂ ∧ stressFlux2 ψ₁ = q ∧ stressFlux2 ψ₂ = q) ↔
      0 < q.2 ∧ q.2 ^ 2 < q.1 ^ 2 ∧ q.1 ^ 2 < (4 / 3 : ℝ) * q.2 ^ 2 := by
  constructor
  · rintro ⟨ψ₁, ψ₂, hψ₁, hψ₂, hne, h1, h2⟩
    have hq1 : 0 < q.2 := ((stressFlux2_snd_eq_iff hψ₁ q.2).mp (congrArg Prod.snd h1)).1
    have hq0 : q.1 ≠ 0 := fun h0 ↦ hne <| by
      have hv0 {ψ : ℝ × ℝ} (hψ : ψ ∈ TauCeti.futureCone ℝ) (hf : (stressFlux2 ψ).1 = 0) :
          (velUV ψ).2 = 0 := by
        rw [velUV_apply]; dsimp; rw [(stressFlux2_fst_eq_zero_iff hψ).mp hf, mul_zero]
      have h1' := ((stressFlux2_snd_eq_iff hψ₁ q.2).mp (congrArg Prod.snd h1)).2
      have h2' := ((stressFlux2_snd_eq_iff hψ₂ q.2).mp (congrArg Prod.snd h2)).2
      rw [hv0 hψ₁ (h0 ▸ congrArg Prod.fst h1)] at h1'
      rw [hv0 hψ₂ (h0 ▸ congrArg Prod.fst h2)] at h2'
      exact h1'.trans h2'.symm
    obtain ⟨_, hψ₁', hqv₁, hp₁⟩ := rh_eq_to_poly hψ₁ hq0 h1
    obtain ⟨_, hψ₂', hqv₂, hp₂⟩ := rh_eq_to_poly hψ₂ hq0 h2
    set qt := qtilde q.1 q.2; have hqt_pos : 0 < qt := qtilde_pos hq0 hq1.ne'
    have hmul_pos : 0 < (velUV ψ₁).2 * (velUV ψ₂).2 := by
      have := mul_pos hqv₁ hqv₂; nlinarith [sq_pos_of_ne_zero hq0]
    have hgt_34 : (3 / 4 : ℝ) < qt := by
      by_contra hle; push Not at hle
      have hcs := rhPoly_complete_square qt ((velUV ψ₁).2 ^ 2); rw [hp₁, mul_zero] at hcs
      rcases lt_or_eq_of_le hle with hlt | heq
      · have : 0 < 64 * qt * (3 - 4 * qt) := mul_pos (by positivity) (by linarith)
        nlinarith [sq_nonneg (32 * (1 - qt) * (velUV ψ₁).2 ^ 2 + 8 * (1 - 2 * qt))]
      · have hid (v : ℝ) : (32 * (1 - (3 / 4 : ℝ)) * v ^ 2 + 8 * (1 - 2 * (3 / 4))) ^ 2 +
            64 * (3 / 4 : ℝ) * (3 - 4 * (3 / 4 : ℝ)) = (8 * v ^ 2 - 4) ^ 2 := by ring
        have hcs2 := rhPoly_complete_square qt ((velUV ψ₂).2 ^ 2)
        rw [heq, hid] at hcs; rw [hp₂, mul_zero, heq, hid] at hcs2
        have hv1 : (velUV ψ₁).2 ^ 2 = 1 / 2 := by linarith [sq_eq_zero_iff.mp hcs.symm]
        have hv2 : (velUV ψ₂).2 ^ 2 = 1 / 2 := by linarith [sq_eq_zero_iff.mp hcs2.symm]
        have heq_v := eq_of_sq_eq_of_mul_pos (hv1.trans hv2.symm) hmul_pos
        exact hne (hψ₁'.trans (by rw [heq_v]; exact hψ₂'.symm))
    have hlt_1 : qt < 1 := by
      by_contra hge; push Not at hge
      have hdiff := rhPoly_diff qt ((velUV ψ₁).2 ^ 2) ((velUV ψ₂).2 ^ 2)
      rw [hp₁, hp₂, sub_self] at hdiff
      have hneg : 16 * (1 - qt) * ((velUV ψ₁).2 ^ 2 + (velUV ψ₂).2 ^ 2) + 8 * (1 - 2 * qt) < 0 := by
        have : 16 * (1 - qt) * ((velUV ψ₁).2 ^ 2 + (velUV ψ₂).2 ^ 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        linarith
      have hsq_eq := sub_eq_zero.mp ((mul_eq_zero.mp hdiff.symm).resolve_right hneg.ne)
      exact hne (hψ₁'.trans (by rw [eq_of_sq_eq_of_mul_pos hsq_eq hmul_pos]; exact hψ₂'.symm))
    have hq_sq : 0 < q.1 ^ 2 := sq_pos_of_ne_zero hq0
    rw [show qt = q.2 ^ 2 / q.1 ^ 2 by simp [qt, qtilde_apply, div_pow]] at hgt_34 hlt_1
    refine ⟨hq1, (div_lt_one hq_sq).mp hlt_1, ?_⟩; rw [lt_div_iff₀ hq_sq] at hgt_34; linarith
  · intro hq
    obtain ⟨ψm, ψp, hm, hp, hne, hiff, -⟩ := lemma1_repaired_classification q hq
    exact ⟨ψm, ψp, hm, hp, hne, (hiff ψm hm).mpr (Or.inl rfl), (hiff ψp hp).mpr (Or.inr rfl)⟩

/-- **Literal Lemma 1 Disproof**: at `q = (√5 / 2, 1)`, `stressFlux2 ψ = q` has two distinct
solutions `psiMinus (4 / 5)` and `psiPlus (4 / 5)` in `TauCeti.futureCone ℝ`, yet the misprinted
upper bound `(q⁰)² < (2 / √3)(q¹)²` (forgetting to square `2 / √3` at L286) fails. -/
theorem lemma1_literal_disproof :
    let q : ℝ × ℝ := (Real.sqrt 5 / 2, 1)
    0 < q.2 ∧ psiMinus (4 / 5) ∈ TauCeti.futureCone ℝ ∧
      psiPlus (4 / 5) ∈ TauCeti.futureCone ℝ ∧ psiMinus (4 / 5) ≠ psiPlus (4 / 5) ∧
      stressFlux2 (psiMinus (4 / 5)) = q ∧ stressFlux2 (psiPlus (4 / 5)) = q ∧
      ¬ (q.2 ^ 2 < q.1 ^ 2 ∧ q.1 ^ 2 < (2 / Real.sqrt 3) * q.2 ^ 2) := by
  intro q; have hqt : (4 / 5 : ℝ) ∈ Ioo (3 / 4 : ℝ) 1 := by norm_num
  have hrt : (Real.sqrt (4 / 5 : ℝ))⁻¹ = Real.sqrt 5 / 2 := by
    refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp ?_
    rw [inv_pow, Real.sq_sqrt (by norm_num), div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨by norm_num, psiMinus_mem_futureCone _, psiPlus_mem_futureCone _,
    psiMinus_ne_psiPlus hqt, by rw [stressFlux2_psiMinus hqt, hrt],
    by rw [stressFlux2_psiPlus hqt, hrt], ?_⟩
  rintro ⟨_, hbad⟩
  have hq1_sq : q.1 ^ 2 = 5 / 4 := by dsimp [q]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hq2_sq : q.2 ^ 2 = 1 := by dsimp [q]; norm_num
  rw [hq1_sq, hq2_sq, mul_one, lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))] at hbad
  have hsq := pow_lt_pow_left₀ hbad (by positivity) two_ne_zero
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

end RankineHugoniotCurves

/-! ### 3. Limits, Amplitude Bound, Jacobian Eigenvalues, and Reflection (§2 L323–411) -/

section LimitsAndSymmetries

private lemma continuousAt_rhQuad (s : ℝ) : ContinuousAt (fun qt : ℝ ↦
    ((2 * qt - 1) + s * Real.sqrt (qt * (4 * qt - 3))) / (4 * (1 - qt))) (3 / 4) :=
  ContinuousAt.div
    ((continuousAt_const.mul continuousAt_id |>.sub continuousAt_const).add
      (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp
        (continuousAt_id.mul (continuousAt_const.mul continuousAt_id |>.sub continuousAt_const)))))
    (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) (by norm_num)

theorem tendsto_vMinus_three_fourths :
    Tendsto vMinus (𝓝[>] (3 / 4 : ℝ)) (𝓝 (1 / Real.sqrt 2)) := by
  have hsq : ContinuousAt vMinusSq (3 / 4 : ℝ) := (continuousAt_rhQuad 1).congr
    (Eventually.of_forall fun qt ↦ by dsimp only; rw [vMinusSq_def, one_mul])
  have hval : vMinus (3 / 4 : ℝ) = 1 / Real.sqrt 2 := by
    rw [vMinus_def, vMinusSq_def]; norm_num [one_div]
  exact ((by simpa only [Function.comp_def, ← vMinus_def, hval] using
    (Real.continuous_sqrt.continuousAt.comp hsq).tendsto :
    Tendsto vMinus (𝓝 (3 / 4 : ℝ)) (𝓝 (1 / Real.sqrt 2)))).mono_left nhdsWithin_le_nhds

theorem tendsto_vPlus_three_fourths :
    Tendsto vPlus (𝓝[>] (3 / 4 : ℝ)) (𝓝 (1 / Real.sqrt 2)) := by
  have hsq : ContinuousAt vPlusSq (3 / 4 : ℝ) := (continuousAt_rhQuad (-1)).congr
    (Eventually.of_forall fun qt ↦ by dsimp only; rw [vPlusSq_def, neg_one_mul, ← sub_eq_add_neg])
  have hval : vPlus (3 / 4 : ℝ) = 1 / Real.sqrt 2 := by
    rw [vPlus_def, vPlusSq_def]; norm_num [one_div]
  exact ((by simpa only [Function.comp_def, ← vPlus_def, hval] using
    (Real.continuous_sqrt.continuousAt.comp hsq).tendsto :
    Tendsto vPlus (𝓝 (3 / 4 : ℝ)) (𝓝 (1 / Real.sqrt 2)))).mono_left nhdsWithin_le_nhds

private lemma continuous_h1Curve_one : Continuous (fun v : ℝ ↦ h1Curve v 1) := by
  have hrpow : Continuous (fun v : ℝ ↦ ((4 / 3 : ℝ) * v ^ 2 + 1 / 3) ^ (1 / 4 : ℝ)) :=
    (by fun_prop : Continuous fun v : ℝ ↦ (4 / 3 : ℝ) * v ^ 2 + 1 / 3).rpow_const
      fun _ ↦ Or.inl (by positivity)
  have heq : (fun v : ℝ ↦ h1Curve v 1) = fun v ↦
      (((4 / 3 : ℝ) * v ^ 2 + 1 / 3) ^ (1 / 4 : ℝ) * Real.sqrt (1 + v ^ 2),
        ((4 / 3 : ℝ) * v ^ 2 + 1 / 3) ^ (1 / 4 : ℝ) * v) := by
    ext v <;> simp [h1Curve_def, stateFromUV_def, theta1_inv_eq v one_pos]
  rw [heq]
  exact (hrpow.mul (Real.continuous_sqrt.comp (by fun_prop))).prodMk (hrpow.mul continuous_id)

theorem tendsto_psiMinus_three_fourths :
    Tendsto psiMinus (𝓝[>] (3 / 4 : ℝ)) (𝓝 psiStar) := by
  rw [← h1Curve_inv_sqrt_two]
  exact (continuous_h1Curve_one.tendsto (1 / Real.sqrt 2)).comp tendsto_vMinus_three_fourths

theorem tendsto_psiPlus_three_fourths :
    Tendsto psiPlus (𝓝[>] (3 / 4 : ℝ)) (𝓝 psiStar) := by
  rw [← h1Curve_inv_sqrt_two]
  exact (continuous_h1Curve_one.tendsto (1 / Real.sqrt 2)).comp tendsto_vPlus_three_fourths

private lemma Ioo_three_fourths_one_mem_nhdsLT : Ioo (3 / 4 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
  Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))) self_mem_nhdsWithin

theorem tendsto_vPlus_one :
    Tendsto vPlus (𝓝[<] (1 : ℝ)) (𝓝 (1 / (2 * Real.sqrt 2))) := by
  let g : ℝ → ℝ := fun qt ↦ (4 * ((2 * qt - 1) + Real.sqrt (qt * (4 * qt - 3))))⁻¹
  have hg_cont : ContinuousAt g 1 := ContinuousAt.inv₀
    (continuousAt_const.mul ((continuousAt_const.mul continuousAt_id |>.sub continuousAt_const).add
      (Real.continuous_sqrt.continuousAt.comp
        (continuousAt_id.mul (continuousAt_const.mul continuousAt_id |>.sub continuousAt_const)))))
    (by norm_num)
  have hg_val : g 1 = 1 / 8 := by dsimp [g]; norm_num
  have hsq_lim : Tendsto vPlusSq (𝓝[<] (1 : ℝ)) (𝓝 (1 / 8)) :=
    ((hg_val ▸ hg_cont.tendsto).mono_left nhdsWithin_le_nhds).congr'
      (by filter_upwards [Ioo_three_fourths_one_mem_nhdsLT] with qt hqt
          exact (vPlusSq_eq_inv hqt).symm)
  have hrt : Real.sqrt (1 / 8 : ℝ) = 1 / (2 * Real.sqrt 2) := by
    refine (pow_left_inj₀ (Real.sqrt_nonneg _) (by positivity) (by norm_num : 2 ≠ 0)).mp ?_
    rw [Real.sq_sqrt (by norm_num), div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [← hrt]; exact (Real.continuous_sqrt.tendsto (1 / 8 : ℝ)).comp hsq_lim

theorem tendsto_vMinus_one_atTop : Tendsto vMinus (𝓝[<] (1 : ℝ)) atTop := by
  have hc : Continuous (fun qt : ℝ ↦ 1 - qt) := by fun_prop
  have hc1 : Tendsto (fun qt : ℝ ↦ 1 - qt) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) :=
    (by simpa using hc.tendsto 1 : Tendsto (fun qt : ℝ ↦ 1 - qt) (𝓝 1) (𝓝 0)).mono_left
      nhdsWithin_le_nhds
  have h1m : Tendsto (fun qt : ℝ ↦ 1 - qt) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc1,
      by filter_upwards [self_mem_nhdsWithin] with qt hqt; exact sub_pos.mpr hqt⟩
  have hsq : Tendsto vMinusSq (𝓝[<] (1 : ℝ)) atTop := by
    refine tendsto_atTop_mono' _ ?_
      ((tendsto_inv_nhdsGT_zero.comp h1m).const_mul_atTop (by norm_num : (0 : ℝ) < 8⁻¹))
    filter_upwards [Ioo_three_fourths_one_mem_nhdsLT] with qt hqt
    have hden : 0 < 4 * (1 - qt) := by linarith [hqt.2]
    have h1m_pos : 1 - qt ≠ 0 := (sub_pos.mpr hqt.2).ne'
    have hnum : (1 / 2 : ℝ) ≤ (2 * qt - 1) + Real.sqrt (qt * (4 * qt - 3)) := by
      linarith [hqt.1, Real.sqrt_nonneg (qt * (4 * qt - 3))]
    calc (8 : ℝ)⁻¹ * (1 - qt)⁻¹ = (1 / 2 : ℝ) / (4 * (1 - qt)) := by
          field_simp [hden.ne', h1m_pos]; ring
      _ ≤ vMinusSq qt := div_le_div_of_nonneg_right hnum hden.le
  exact Real.tendsto_sqrt_atTop.comp hsq

theorem shockVelocityJumpSq_psiMinus_psiPlus {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    shockVelocityJumpSq ![(psiMinus qt).1, (psiMinus qt).2, 0, 0]
        ![(psiPlus qt).1, (psiPlus qt).2, 0, 0] =
      (Real.sqrt (1 - qt))⁻¹ - 2 := by
  have hm := psiMinus_mem_futureCone qt; have hp := psiPlus_mem_futureCone qt
  have hvms := vMinusSq_pos hqt; have h1m : 1 - qt ≠ 0 := sub_ne_zero.mpr hqt.2.ne'
  have hu_mul :
      (velUV (psiMinus qt)).1 * (velUV (psiPlus qt)).1 = 3 / (4 * Real.sqrt (1 - qt)) := by
    rw [velUV_fst_eq_sqrt hm, velUV_fst_eq_sqrt hp, velUV_psiMinus_snd, velUV_psiPlus_snd,
      vMinus_sq hqt, vPlus_sq hqt, ← Real.sqrt_mul (by positivity)]
    have hprod : (1 + vMinusSq qt) * (1 + vPlusSq qt) = 9 / (16 * (1 - qt)) := by
      rw [show (1 + vMinusSq qt) * (1 + vPlusSq qt) = 1 + (vPlusSq qt + vMinusSq qt) +
        vPlusSq qt * vMinusSq qt by ring, vPlusSq_add_vMinusSq hqt, vPlusSq_mul_vMinusSq hqt]
      field_simp [h1m]; ring
    rw [hprod, Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num),
      show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hv_mul : vMinus qt * vPlus qt = 1 / (4 * Real.sqrt (1 - qt)) := by
    rw [vMinus_def, vPlus_def, ← Real.sqrt_mul hvms.le, mul_comm (vMinusSq qt),
      vPlusSq_mul_vMinusSq hqt, Real.sqrt_div (by norm_num), Real.sqrt_one,
      Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrt : Real.sqrt (1 - qt) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hqt.2)).ne'
  rw [shockVelocityJumpSq_embed hm hp, velUV_psiMinus_snd, velUV_psiPlus_snd,
    show (vMinus qt - vPlus qt) ^ 2 = vMinusSq qt + vPlusSq qt - 2 * (vMinus qt * vPlus qt) by
      rw [sub_sq, vMinus_sq hqt, vPlus_sq hqt]; ring,
    add_comm (vMinusSq qt), vPlusSq_add_vMinusSq hqt, hu_mul, hv_mul]
  have hsq : Real.sqrt (1 - qt) ^ 2 = 1 - qt := Real.sq_sqrt (sub_pos.mpr hqt.2).le
  have hden : 3 / (4 * Real.sqrt (1 - qt)) + 1 / (4 * Real.sqrt (1 - qt)) + 1 ≠ 0 := by positivity
  field_simp [hrt, hden, h1m]; ring_nf; rw [hsq]; ring

theorem exists_qtilde_sub_lt_of_shockVelocityJumpSq_lt (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ qt ∈ Ioo (3 / 4 : ℝ) 1,
      shockVelocityJumpSq ![(psiMinus qt).1, (psiMinus qt).2, 0, 0]
          ![(psiPlus qt).1, (psiPlus qt).2, 0, 0] < δ →
        qt - 3 / 4 < ε := by
  refine ⟨ε, hε, fun qt hqt hlt ↦ ?_⟩
  rw [shockVelocityJumpSq_psiMinus_psiPlus hqt] at hlt
  set S : ℝ := (Real.sqrt (1 - qt))⁻¹ - 2; have h1m : 0 < 1 - qt := sub_pos.mpr hqt.2
  have hrt_lt : Real.sqrt (1 - qt) < 1 / 2 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)) ▸ Real.sqrt_lt_sqrt h1m.le (by linarith [hqt.1])
  have hS : 0 < S := by
    have : 2 < (Real.sqrt (1 - qt))⁻¹ := by
      rw [← one_div, lt_div_iff₀ (Real.sqrt_pos.mpr h1m)]; linarith
    dsimp [S]; linarith
  have hqt_eq : 1 - qt = ((2 + S) ^ 2)⁻¹ := by
    have hinv : Real.sqrt (1 - qt) = (2 + S)⁻¹ := by
      dsimp [S]
      rw [show 2 + ((Real.sqrt (1 - qt))⁻¹ - 2) = (Real.sqrt (1 - qt))⁻¹ by ring, inv_inv]
    rw [← Real.sq_sqrt h1m.le, hinv, inv_pow]
  have hdiff : qt - 3 / 4 = S * (4 + S) / (4 * (2 + S) ^ 2) := by
    have h2S : (2 + S) ≠ 0 := by linarith
    have h1 := congrArg (fun x ↦ 1 / 4 - x) hqt_eq
    rw [show 1 / 4 - (1 - qt) = qt - 3 / 4 by ring] at h1; rw [h1]; field_simp [h2S]; ring
  have hle : qt - 3 / 4 ≤ S / 4 := by
    rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg S]
  linarith

theorem exists_qtilde_of_isRightMovingLaxShock2 {φm φp : ℝ × ℝ}
    (h : IsRightMovingLaxShock2 φm φp) :
    ∃ (qt a : ℝ), qt ∈ Ioo (3 / 4 : ℝ) 1 ∧ 0 < a ∧
      φm = a • psiMinus qt ∧ φp = a • psiPlus qt ∧
      shockVelocityJumpSq ![φm.1, φm.2, 0, 0] ![φp.1, φp.2, 0, 0] =
        (Real.sqrt (1 - qt))⁻¹ - 2 := by
  rw [isRightMovingLaxShock2_iff] at h; rcases h with ⟨hm, hp, hfl, hpos, hvm, hvp⟩
  have hne : φm ≠ φp := fun heq ↦ by rw [heq] at hvm; linarith
  have hq2 : 0 < (stressFlux2 φm).2 := ((stressFlux2_snd_eq_iff hm _).mp rfl).1
  have hq1_sq_lt := ((stressFlux2_exists_two_iff_repaired (stressFlux2 φm)).mp
    ⟨φm, φp, hm, hp, hne, rfl, hfl.symm⟩).2
  let qt := qtilde (stressFlux2 φm).1 (stressFlux2 φm).2
  have hqt : qt ∈ Ioo (3 / 4 : ℝ) 1 := by
    simp only [mem_Ioo, qt, qtilde_apply, div_pow]
    exact ⟨(lt_div_iff₀ (sq_pos_of_pos hpos)).mpr (by linarith [hq1_sq_lt.2]),
      (div_lt_one (sq_pos_of_pos hpos)).mpr hq1_sq_lt.1⟩
  let a := (stressFlux2 φm).2 ^ (-(1 / 4 : ℝ)); have ha : 0 < a := Real.rpow_pos_of_pos hq2 _
  have hm_eq : φm = a • psiMinus qt := by
    rcases (stressFlux2_eq_iff_of_qtilde hpos hq2 hqt (ψ := φm)).mp ⟨hm, rfl⟩ with hM | hP
    · exact hM
    · rw [hP, velUV_smul ha, velUV_psiPlus_snd, vPlus_sq hqt] at hvm; linarith [vPlusSq_lt_half hqt]
  have hp_eq : φp = a • psiPlus qt := by
    rcases (stressFlux2_eq_iff_of_qtilde hpos hq2 hqt (ψ := φp)).mp ⟨hp, hfl.symm⟩ with hM | hP
    · rw [hM, velUV_smul ha, velUV_psiMinus_snd, vMinus_sq hqt] at hvp
      linarith [half_lt_vMinusSq hqt]
    · exact hP
  refine ⟨qt, a, hqt, ha, hm_eq, hp_eq, ?_⟩; rw [hm_eq, hp_eq]
  have hsm (ψ : ℝ × ℝ) : ![(a • ψ).1, (a • ψ).2, 0, 0] = a • ![ψ.1, ψ.2, 0, 0] := by
    ext i; fin_cases i <;> simp
  rw [hsm, hsm, shockVelocityJumpSq_smul ha, shockVelocityJumpSq_psiMinus_psiPlus hqt]

theorem exists_qtilde_of_isLaxShock4 {ξ ψm ψp : Fin 4 → ℝ} (h : IsLaxShock4 ξ ψm ψp) :
    ∃ qt : ℝ, qt ∈ Ioo (3 / 4 : ℝ) 1 ∧
      shockVelocityJumpSq ψm ψp = (Real.sqrt (1 - qt))⁻¹ - 2 := by
  rw [isLaxShock4_def] at h; rcases h with ⟨Λ, c, φm, φp, hΛ, _, _, rfl, rfl, hrlax⟩
  obtain ⟨qt, _, hqt, _, _, _, hjump⟩ := exists_qtilde_of_isRightMovingLaxShock2 hrlax
  exact ⟨qt, hqt, by rw [shockVelocityJumpSq_lorentz hΛ, hjump]⟩

theorem A2_trace {ψ : ℝ × ℝ} (hψ : ψ ∈ TauCeti.futureCone ℝ) :
    (A2 ψ).trace = 4 * (velUV ψ).2 * (3 * (velUV ψ).2 ^ 2 + 2) := by
  have huv : (velUV ψ).1 ^ 2 = 1 + (velUV ψ).2 ^ 2 := by linarith [velUV_sq_sub hψ]
  rw [Matrix.trace_fin_two, A2_00, A2_11, huv]; ring

theorem A2_psiMinus_trace_pos {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    0 < (A2 (psiMinus qt)).trace := by
  rw [A2_trace (psiMinus_mem_futureCone qt), velUV_psiMinus_snd]; have := vMinus_pos hqt; positivity

theorem A2_psiMinus_det_pos {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    0 < (A2 (psiMinus qt)).det := by
  rw [A2_det (psiMinus_mem_futureCone qt), velUV_psiMinus_snd, vMinus_sq hqt]
  linarith [half_lt_vMinusSq hqt]

theorem A2_psiPlus_det_neg {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    (A2 (psiPlus qt)).det < 0 := by
  rw [A2_det (psiPlus_mem_futureCone qt), velUV_psiPlus_snd, vPlus_sq hqt]
  linarith [vPlusSq_lt_half hqt]

private lemma charpoly_finTwo_eq_roots (M : Matrix (Fin 2) (Fin 2) ℝ) {r₁ r₂ : ℝ}
    (hsum : r₁ + r₂ = M.trace) (hprod : r₁ * r₂ = M.det) (μ : ℂ) :
    (M.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = (r₁ : ℂ) ∨ μ = (r₂ : ℂ) := by
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff,
    ← Matrix.trace_fin_two, ← Matrix.det_fin_two]
  have h1 : (r₁ : ℂ) + (r₂ : ℂ) = (M.trace : ℂ) := by exact_mod_cast hsum
  have h2 : (r₁ : ℂ) * (r₂ : ℂ) = (M.det : ℂ) := by exact_mod_cast hprod
  rw [show μ ^ 2 - (M.trace : ℂ) * μ + (M.det : ℂ) = (μ - (r₁ : ℂ)) * (μ - (r₂ : ℂ)) by
      rw [← h1, ← h2]; ring, mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem exists_eigenvalues_A2_psiMinus {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    ∃ lam₁ lam₂ : ℝ, 0 < lam₂ ∧ lam₂ < lam₁ ∧
      ∀ μ : ℂ, ((A2 (psiMinus qt)).map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = (lam₁ : ℂ) ∨ μ = (lam₂ : ℂ) := by
  let M := A2 (psiMinus qt); have htr := A2_psiMinus_trace_pos hqt
  have hdet := A2_psiMinus_det_pos hqt
  have hb : M 0 1 ≠ 0 := by
    rw [show M = A2 (psiMinus qt) by rfl, A2_01, velUV_psiMinus_snd, neg_mul]
    have hu := velUV_fst_pos (psiMinus_mem_futureCone qt)
    exact neg_ne_zero.mpr (mul_ne_zero hu.ne' (by positivity))
  have hdisc : 4 * M.det < M.trace ^ 2 := by
    have hsym : M 1 0 = M 0 1 := by simp [M]
    rw [Matrix.trace_fin_two, Matrix.det_fin_two, hsym]
    nlinarith [sq_nonneg (M 0 0 - M 1 1),
      mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_ne_zero hb)]
  let s : ℝ := Real.sqrt (M.trace ^ 2 - 4 * M.det)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = M.trace ^ 2 - 4 * M.det := Real.sq_sqrt (by linarith)
  have hs_lt : s < M.trace := (Real.sqrt_sq htr.le) ▸ Real.sqrt_lt_sqrt (by linarith) (by linarith)
  refine ⟨(M.trace + s) / 2, (M.trace - s) / 2, by linarith, by linarith,
    charpoly_finTwo_eq_roots M (by ring) (by linear_combination -(1 / 4 : ℝ) * hs_sq)⟩

theorem exists_eigenvalues_A2_psiPlus {qt : ℝ} (hqt : qt ∈ Ioo (3 / 4 : ℝ) 1) :
    ∃ lam₁ lam₂ : ℝ, lam₂ < 0 ∧ 0 < lam₁ ∧
      ∀ μ : ℂ, ((A2 (psiPlus qt)).map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = (lam₁ : ℂ) ∨ μ = (lam₂ : ℂ) := by
  let M := A2 (psiPlus qt); have hdet := A2_psiPlus_det_neg hqt
  have hdisc : 0 < M.trace ^ 2 - 4 * M.det := by nlinarith [sq_nonneg M.trace]
  let s : ℝ := Real.sqrt (M.trace ^ 2 - 4 * M.det)
  have hs_sq : s ^ 2 = M.trace ^ 2 - 4 * M.det := Real.sq_sqrt hdisc.le
  have hs_gt : |M.trace| < s :=
    (Real.sqrt_sq_eq_abs M.trace) ▸ Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  refine ⟨(M.trace + s) / 2, (M.trace - s) / 2, by linarith [le_abs_self M.trace],
    by linarith [neg_le_abs M.trace],
    charpoly_finTwo_eq_roots M (by ring) (by linear_combination -(1 / 4 : ℝ) * hs_sq)⟩

theorem B2_reflect2 (η μ ν : ℝ) (p : ℝ × ℝ) :
    B2 η μ ν (reflect2 p) = g2Mat * B2 η μ ν p * g2Mat := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, g2Mat_apply, g2_zero,
      g2_one, ite_true, ite_false, zero_ne_one, one_ne_zero, B2_00, B2_01, B2_10, B2_11,
      velUV_reflect2] <;> ring

theorem F2_reflect2 (p : ℝ × ℝ) (q0 q1 : ℝ) :
    F2 (reflect2 p) (-q0) q1 = (-(F2 p q0 q1).1, (F2 p q0 q1).2) := by
  ext <;> [simp only [F2_fst, stressFlux2_reflect2]; simp only [F2_snd, stressFlux2_reflect2]]
  ring

theorem isLeftMovingLaxShock2_reflect2 {φm φp : ℝ × ℝ} (h : IsRightMovingLaxShock2 φm φp) :
    IsLeftMovingLaxShock2 (reflect2 φp) (reflect2 φm) := by
  simp only [isLeftMovingLaxShock2_iff, reflect2_fst, reflect2_snd, neg_neg, Prod.mk.eta]; exact h

theorem isDissipationProfile2_leftMoving_of_rightMoving {η μ ν : ℝ} {φm φp : ℝ × ℝ}
    {φhat : ℝ → ℝ × ℝ} (hprof : IsDissipationProfile2 η μ ν φm φp φhat)
    (hrh : stressFlux2 φm = stressFlux2 φp) :
    IsDissipationProfile2 η μ ν (reflect2 φp) (reflect2 φm) (fun s ↦ reflect2 (φhat (-s))) := by
  rw [isDissipationProfile2_def] at hprof ⊢; rcases hprof with ⟨hcd, hcone, hode, hbot, htop⟩
  let ψhat : ℝ → ℝ × ℝ := fun s ↦ reflect2 (φhat (-s))
  have hcd_neg : ContDiff ℝ 1 (fun s : ℝ ↦ φhat (-s)) := hcd.comp contDiff_neg
  have hcd_out : ContDiff ℝ 1 ψhat :=
    (contDiff_fst.comp hcd_neg).prodMk (contDiff_snd.comp hcd_neg).neg
  have hcont_ref : Continuous reflect2 := continuous_fst.prodMk continuous_snd.neg
  refine ⟨hcd_out, fun s ↦ reflect2_mem_futureCone_iff.mpr (hcone (-s)), fun s ↦ ?_,
    (hcont_ref.tendsto _).comp (htop.comp tendsto_neg_atBot_atTop),
    (hcont_ref.tendsto _).comp (hbot.comp tendsto_neg_atTop_atBot)⟩
  have hderiv1 : deriv (fun t ↦ (ψhat t).1) s = -deriv (fun t ↦ (φhat t).1) (-s) := by
    have h0 := (((contDiff_fst.comp hcd).differentiable one_ne_zero).differentiableAt).hasDerivAt
      (x := -s)
    simpa [ψhat, reflect2_fst, Function.comp_def] using (h0.comp s (hasDerivAt_id s).neg).deriv
  have hderiv2 : deriv (fun t ↦ (ψhat t).2) s = deriv (fun t ↦ (φhat t).2) (-s) := by
    have h0 := (((contDiff_snd.comp hcd).differentiable one_ne_zero).differentiableAt).hasDerivAt
      (x := -s)
    simpa [ψhat, reflect2_snd, Function.comp_def] using (h0.comp s (hasDerivAt_id s).neg).neg.deriv
  have hvec : ![deriv (fun t ↦ (ψhat t).1) s, deriv (fun t ↦ (ψhat t).2) s] =
      g2Mat *ᵥ ![deriv (fun t ↦ (φhat t).1) (-s), deriv (fun t ↦ (φhat t).2) (-s)] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, g2Mat_apply, hderiv1, hderiv2]
  change B2 η μ ν (ψhat s) *ᵥ ![deriv (fun t ↦ (ψhat t).1) s, deriv (fun t ↦ (ψhat t).2) s] = _
  rw [B2_reflect2 η μ ν _, hvec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc (g2Mat * B2 η μ ν (φhat (-s))), g2Mat_mul_g2Mat, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, hode (-s)]
  have hF : F2 (ψhat s) (stressFlux2 (reflect2 φp)).1 (stressFlux2 (reflect2 φp)).2 =
      (-(F2 (φhat (-s)) (stressFlux2 φm).1 (stressFlux2 φm).2).1,
        (F2 (φhat (-s)) (stressFlux2 φm).1 (stressFlux2 φm).2).2) := by
    rw [stressFlux2_reflect2, ← hrh]; dsimp only; exact F2_reflect2 (φhat (-s)) _ _
  ext i; fin_cases i <;> [rw [congrArg Prod.fst hF]; rw [congrArg Prod.snd hF]] <;>
    simp [Matrix.mulVec, dotProduct, g2Mat_apply]

end LimitsAndSymmetries

end Papers.arxiv_2103_16661
