module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose F. Carinena, Manuel F. Ranada, Mariano
   Santander, "Superintegrability of 3-dimensional Hamiltonian systems with conformally
   Euclidean metrics. Oscillator-related and Kepler-related systems", arXiv:2109.04937v1,
   https://arxiv.org/abs/2109.04937. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04937.Oscillator112ConformalSyzygy

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Topology.Instances.Matrix
import Papers.arxiv_2109_04937.Oscillator112EuclideanSuperint

/-!
# Maximal Superintegrability of the Conformal 1:1:2 Oscillator (Proposition 4)

Formalization under standard Lean axioms of Proposition 4 from Section 3.2 of J. F. Cariñena,
M. F. Rañada, and M. Santander, *Superintegrability of 3-dimensional Hamiltonian systems with
conformally Euclidean metrics. Oscillator-related and Kepler-related systems*
(`arXiv:2109.04937v1`): quartic maximal superintegrability of the conformally Euclidean 1:1:2
anisotropic oscillator $H_\mu$ on `anisoPhaseDomain lam` for all $\lambda, k_1, k_2, k_3, k_4 \in
\mathbb{R}$, using any one of the quartic integrals $K_{6a\lambda}, K_{6b\lambda}, K_{6c\lambda}$.

## Main declarations

- **Proposition 4 (`H_μ`)**: `prop4_isMaximallySuperintegrable_k6a`,
  `prop4_isMaximallySuperintegrable_k6b`, `prop4_isMaximallySuperintegrable_k6c`.
-/

public section

open Filter Function Module Set TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2109_04937

/-! ### Proposition 4: Maximal Superintegrability of `H_μ` -/

section Proposition4

private def confW : Fin 5 → Phase3 :=
  ![(0, e3 0), (0, e3 1), (0, e3 2), (e3 0, 0), (e3 1, 0)]

private def confWScale (b : Fin 3 → Bool) : Fin 5 → ℝ :=
  ![signCoord b 0, signCoord b 1, signCoord b 2, signCoord b 0, signCoord b 1]

private lemma confW_cov (b : Fin 3 → Bool) (col : Fin 5) :
    confW col = confWScale b col • signReflect b (confW col) := by
  fin_cases col
  · exact signReflect_snd_e3 b 0
  · exact signReflect_snd_e3 b 1
  · exact signReflect_snd_e3 b 2
  · exact signReflect_fst_e3 b 0
  · exact signReflect_fst_e3 b 1

private lemma confWScale_ne (b : Fin 3 → Bool) (col : Fin 5) : confWScale b col ≠ 0 := by
  fin_cases col <;> exact signCoord_ne_zero b _

private lemma coprod_innerSL_confW (a b : E3) (col : Fin 5) :
    ((innerSL ℝ a).coprod (innerSL ℝ b)) (confW col) =
      match col with
      | 0 => b 0
      | 1 => b 1
      | 2 => b 2
      | 3 => a 0
      | 4 => a 1 := by
  match col with | 0 | 1 | 2 | 3 | 4 => simp [confW]

private def confRay (s P : ℝ) : Phase3 := (!₂[s, s, s], P • !₂[1, 2, 3])

private lemma confRay_mem_pos {lam s : ℝ} (hs : 0 < s) (hD : 0 < 1 - 6 * lam * s ^ 2) (P : ℝ) :
    confRay s P ∈ anisoOctant lam (fun _ ↦ true) := by
  rw [mem_anisoOctant_iff]
  refine ⟨fun i ↦ by fin_cases i <;> simpa [confRay] using hs, ?_⟩
  simp only [anisoDenom_def, anisoF_def, confRay, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; linarith

private lemma confRay_anisoDenom (lam s P : ℝ) :
    anisoDenom lam (confRay s P).1 = 1 - 6 * lam * s ^ 2 := by
  simp only [anisoDenom_def, anisoF_def, confRay, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring

private def confPot (k₁ k₂ k₃ k₄ s : ℝ) : ℝ := 6 * k₁ * s ^ 2 + (k₂ + k₃ + k₄) / s ^ 2

private lemma hamK234_confRay (k₁ k₂ k₃ k₄ s P : ℝ) :
    hamK234 k₁ k₂ k₃ k₄ (confRay s P) = 7 * P ^ 2 + confPot k₁ k₂ k₃ k₄ s := by
  simp only [hamK234_def, confRay, confPot, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring

private lemma ham112Mu_confRay (lam k₁ k₂ k₃ k₄ s P : ℝ) :
    ham112Mu lam k₁ k₂ k₃ k₄ (confRay s P) =
      (1 - 6 * lam * s ^ 2)⁻¹ * (7 * P ^ 2 + confPot k₁ k₂ k₃ k₄ s) := by
  rw [ham112Mu_eq_mul_hamK234, anisoMu_def, confRay_anisoDenom, hamK234_confRay, one_div]

private lemma ham112MuGradQ_confRay_0 (lam k₁ k₂ k₃ k₄ s P : ℝ) :
    (ham112MuGradQ lam k₁ k₂ k₃ k₄ (confRay s P)) 0 =
      14 * lam * s * (1 - 6 * lam * s ^ 2)⁻¹ ^ 2 * P ^ 2 +
        ((1 - 6 * lam * s ^ 2)⁻¹ * (2 * k₁ * s - 2 * k₂ / s ^ 3) +
          2 * lam * s * (1 - 6 * lam * s ^ 2)⁻¹ ^ 2 * confPot k₁ k₂ k₃ k₄ s) := by
  rw [ham112MuGradQ_def, anisoMu_def, one_div, confRay_anisoDenom, hamK234_confRay]
  simp only [hamK234GradQ_def, anisoFGrad_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    e3_apply, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, mul_one, confRay,
    Matrix.cons_val_zero]; ring

private lemma ham112MuGradQ_confRay_1 (lam k₁ k₂ k₃ k₄ s P : ℝ) :
    (ham112MuGradQ lam k₁ k₂ k₃ k₄ (confRay s P)) 1 =
      14 * lam * s * (1 - 6 * lam * s ^ 2)⁻¹ ^ 2 * P ^ 2 +
        ((1 - 6 * lam * s ^ 2)⁻¹ * (2 * k₁ * s - 2 * k₃ / s ^ 3) +
          2 * lam * s * (1 - 6 * lam * s ^ 2)⁻¹ ^ 2 * confPot k₁ k₂ k₃ k₄ s) := by
  rw [ham112MuGradQ_def, anisoMu_def, one_div, confRay_anisoDenom, hamK234_confRay]
  simp only [hamK234GradQ_def, anisoFGrad_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    e3_apply, Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, add_zero, mul_one, confRay,
    Matrix.cons_val_one, Matrix.cons_val_zero]; ring

private lemma natDegree_C_le_c (a : ℝ) (n : ℕ) : (Polynomial.C a).natDegree ≤ n := by
  rw [Polynomial.natDegree_C]; exact Nat.zero_le n

private lemma natDegree_C_mul_X_le_c (a : ℝ) : (Polynomial.C a * Polynomial.X).natDegree ≤ 1 := by
  simpa using Polynomial.natDegree_C_mul_X_pow_le a 1

private lemma natDegree_quad_le_c (a b : ℝ) :
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b).natDegree ≤ 2 :=
  (Polynomial.natDegree_add_le _ _).trans
    (max_le (Polynomial.natDegree_C_mul_X_pow_le a 2) (natDegree_C_le_c b 2))

private lemma coeff_lt_zero_c {p : Polynomial ℝ} {d k : ℕ} (hd : p.natDegree ≤ d) (hk : d < k) :
    p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd hk)

private lemma coeff_three_quad_mul_lin (a b c : ℝ) :
    ((Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b) * (Polynomial.C c * Polynomial.X)).coeff
      3 = a * c := by
  have hexp :
      (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b) * (Polynomial.C c * Polynomial.X) =
      Polynomial.C (a * c) * Polynomial.X ^ 3 + Polynomial.C (b * c) * Polynomial.X := by
    simp only [map_mul]; ring
  rw [hexp, Polynomial.coeff_add, coeff_lt_zero_c (natDegree_C_mul_X_le_c _) (by omega), add_zero,
    Polynomial.coeff_C_mul_X_pow]; norm_num

private lemma coeff_four_quad_mul_quad (a b c d : ℝ) :
    ((Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b) *
      (Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C d)).coeff 4 = a * c := by
  have hexp : (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b) *
      (Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C d) =
      Polynomial.C (a * c) * Polynomial.X ^ 4 +
        (Polynomial.C (a * d + b * c) * Polynomial.X ^ 2 + Polynomial.C (b * d)) := by
    simp only [map_add, map_mul]; ring
  rw [hexp, Polynomial.coeff_add, coeff_lt_zero_c (natDegree_quad_le_c _ _) (by omega), add_zero,
    Polynomial.coeff_C_mul_X_pow]; norm_num

/-- Normalized leading-matrix top 4 rows as a function of `u = λ s²`, with `μ = (1 - 6 u)⁻¹`. -/
private def confStdTop (u : ℝ) : Fin 5 → Fin 5 → ℝ
  | 0, 0 => 2 * (1 - 5 * u) * (1 - 6 * u)⁻¹
  | 0, 1 => 4 * u * (1 - 6 * u)⁻¹
  | 0, 2 => 6 * u * (1 - 6 * u)⁻¹
  | 0, 3 => 28 * u * (1 - 5 * u) * (1 - 6 * u)⁻¹ ^ 2
  | 0, 4 => 28 * u ^ 2 * (1 - 6 * u)⁻¹ ^ 2
  | 1, 0 => 2 * u * (1 - 6 * u)⁻¹
  | 1, 1 => 4 * (1 - 5 * u) * (1 - 6 * u)⁻¹
  | 1, 2 => 6 * u * (1 - 6 * u)⁻¹
  | 1, 3 => 28 * u ^ 2 * (1 - 6 * u)⁻¹ ^ 2
  | 1, 4 => 28 * u * (1 - 5 * u) * (1 - 6 * u)⁻¹ ^ 2
  | 2, 0 => 8 * u * (1 - 6 * u)⁻¹
  | 2, 1 => 16 * u * (1 - 6 * u)⁻¹
  | 2, 2 => 6 * (1 - 2 * u) * (1 - 6 * u)⁻¹
  | 2, 3 => 112 * u ^ 2 * (1 - 6 * u)⁻¹ ^ 2
  | 2, 4 => 112 * u ^ 2 * (1 - 6 * u)⁻¹ ^ 2
  | 3, 0 => -2
  | 3, 1 => 2
  | 3, 2 => 0
  | 3, 3 => 4
  | 3, 4 => -2
  | 4, _ => 0

private def confStdRL1 (u : ℝ) : Fin 5 → ℝ
  | 0 => (1 - 4 * u) * (1 - 6 * u)⁻¹
  | 1 => 4 * u * (1 - 6 * u)⁻¹
  | 2 => (1 - 6 * u)⁻¹
  | 3 => (3 - 8 * u - 32 * u ^ 2) * (1 - 6 * u)⁻¹ ^ 2
  | 4 => 28 * u ^ 2 * (1 - 6 * u)⁻¹ ^ 2

private def confStdRL2 (u : ℝ) : Fin 5 → ℝ
  | 0 => 2 * u * (1 - 6 * u)⁻¹
  | 1 => (10 * u - 1) * (1 - 6 * u)⁻¹
  | 2 => 2 * (1 - 3 * u) * (1 - 6 * u)⁻¹
  | 3 => 28 * u ^ 2 * (1 - 6 * u)⁻¹ ^ 2
  | 4 => 2 * (3 - 22 * u + 38 * u ^ 2) * (1 - 6 * u)⁻¹ ^ 2

private def confK1Row (lam k₁ k₂ k₃ k₄ s : ℝ) : Fin 5 → Polynomial ℝ
  | 0 => Polynomial.C (2 * (1 - 5 * (lam * s ^ 2)) * (1 - 6 * lam * s ^ 2)⁻¹) * Polynomial.X
  | 1 => Polynomial.C (4 * (lam * s ^ 2) * (1 - 6 * lam * s ^ 2)⁻¹) * Polynomial.X
  | 2 => Polynomial.C (6 * (lam * s ^ 2) * (1 - 6 * lam * s ^ 2)⁻¹) * Polynomial.X
  | 3 => Polynomial.C (28 * (lam * s ^ 2) * (1 - 5 * (lam * s ^ 2)) *
      (1 - 6 * lam * s ^ 2)⁻¹ ^ 2 / s) * Polynomial.X ^ 2 +
      Polynomial.C (4 * k₁ * s - 4 * k₂ / s ^ 3 +
        4 * lam * s * (1 - 6 * lam * s ^ 2)⁻¹ * confPot k₁ k₂ k₃ k₄ s +
        2 * (lam * s ^ 2) * ((1 - 6 * lam * s ^ 2)⁻¹ * (2 * k₁ * s - 2 * k₂ / s ^ 3) +
          2 * lam * s * (1 - 6 * lam * s ^ 2)⁻¹ ^ 2 * confPot k₁ k₂ k₃ k₄ s))
  | 4 => Polynomial.C (28 * (lam * s ^ 2) ^ 2 * (1 - 6 * lam * s ^ 2)⁻¹ ^ 2 / s) *
      Polynomial.X ^ 2 + Polynomial.C (2 * (lam * s ^ 2) *
        ((1 - 6 * lam * s ^ 2)⁻¹ * (2 * k₁ * s - 2 * k₃ / s ^ 3) +
          2 * lam * s * (1 - 6 * lam * s ^ 2)⁻¹ ^ 2 * confPot k₁ k₂ k₃ k₄ s))

private def confK2Row (lam k₁ k₂ k₃ k₄ s : ℝ) : Fin 5 → Polynomial ℝ
  | 0 => Polynomial.C (2 * (lam * s ^ 2) * (1 - 6 * lam * s ^ 2)⁻¹) * Polynomial.X
  | 1 => Polynomial.C (4 * (1 - 5 * (lam * s ^ 2)) * (1 - 6 * lam * s ^ 2)⁻¹) * Polynomial.X
  | 2 => Polynomial.C (6 * (lam * s ^ 2) * (1 - 6 * lam * s ^ 2)⁻¹) * Polynomial.X
  | 3 => Polynomial.C (28 * (lam * s ^ 2) ^ 2 * (1 - 6 * lam * s ^ 2)⁻¹ ^ 2 / s) *
      Polynomial.X ^ 2 + Polynomial.C (2 * (lam * s ^ 2) *
        ((1 - 6 * lam * s ^ 2)⁻¹ * (2 * k₁ * s - 2 * k₂ / s ^ 3) +
          2 * lam * s * (1 - 6 * lam * s ^ 2)⁻¹ ^ 2 * confPot k₁ k₂ k₃ k₄ s))
  | 4 => Polynomial.C (28 * (lam * s ^ 2) * (1 - 5 * (lam * s ^ 2)) *
      (1 - 6 * lam * s ^ 2)⁻¹ ^ 2 / s) * Polynomial.X ^ 2 +
      Polynomial.C (4 * k₁ * s - 4 * k₃ / s ^ 3 +
        4 * lam * s * (1 - 6 * lam * s ^ 2)⁻¹ * confPot k₁ k₂ k₃ k₄ s +
        2 * (lam * s ^ 2) * ((1 - 6 * lam * s ^ 2)⁻¹ * (2 * k₁ * s - 2 * k₃ / s ^ 3) +
          2 * lam * s * (1 - 6 * lam * s ^ 2)⁻¹ ^ 2 * confPot k₁ k₂ k₃ k₄ s))

private def confK3Row (lam k₁ k₂ k₃ k₄ s : ℝ) : Fin 5 → Polynomial ℝ
  | 0 => Polynomial.C (8 * (lam * s ^ 2) * (1 - 6 * lam * s ^ 2)⁻¹) * Polynomial.X
  | 1 => Polynomial.C (16 * (lam * s ^ 2) * (1 - 6 * lam * s ^ 2)⁻¹) * Polynomial.X
  | 2 => Polynomial.C (6 * (1 - 2 * (lam * s ^ 2)) * (1 - 6 * lam * s ^ 2)⁻¹) * Polynomial.X
  | 3 => Polynomial.C (112 * (lam * s ^ 2) ^ 2 * (1 - 6 * lam * s ^ 2)⁻¹ ^ 2 / s) *
      Polynomial.X ^ 2 + Polynomial.C (8 * (lam * s ^ 2) *
        ((1 - 6 * lam * s ^ 2)⁻¹ * (2 * k₁ * s - 2 * k₂ / s ^ 3) +
          2 * lam * s * (1 - 6 * lam * s ^ 2)⁻¹ ^ 2 * confPot k₁ k₂ k₃ k₄ s))
  | 4 => Polynomial.C (112 * (lam * s ^ 2) ^ 2 * (1 - 6 * lam * s ^ 2)⁻¹ ^ 2 / s) *
      Polynomial.X ^ 2 + Polynomial.C (8 * (lam * s ^ 2) *
        ((1 - 6 * lam * s ^ 2)⁻¹ * (2 * k₁ * s - 2 * k₃ / s ^ 3) +
          2 * lam * s * (1 - 6 * lam * s ^ 2)⁻¹ ^ 2 * confPot k₁ k₂ k₃ k₄ s))

private def confK4Row (k₂ k₃ s : ℝ) : Fin 5 → Polynomial ℝ
  | 0 => Polynomial.C (-(2 * s ^ 2)) * Polynomial.X
  | 1 => Polynomial.C (2 * s ^ 2) * Polynomial.X
  | 2 => 0
  | 3 => Polynomial.C (4 * s) * Polynomial.X ^ 2 + Polynomial.C (4 * (k₃ - k₂) / s)
  | 4 => Polynomial.C (-(2 * s)) * Polynomial.X ^ 2 + Polynomial.C (4 * (k₂ - k₃) / s)

private def confRL1Row (lam k₁ k₂ k₃ k₄ s : ℝ) : Fin 5 → Polynomial ℝ
  | 0 => Polynomial.C (s * (1 - 4 * (lam * s ^ 2)) * (1 - 6 * lam * s ^ 2)⁻¹) * Polynomial.X
  | 1 => Polynomial.C (4 * s * (lam * s ^ 2) * (1 - 6 * lam * s ^ 2)⁻¹) * Polynomial.X
  | 2 => Polynomial.C (s * (1 - 6 * lam * s ^ 2)⁻¹) * Polynomial.X
  | 3 => Polynomial.C ((3 - 8 * (lam * s ^ 2) - 32 * (lam * s ^ 2) ^ 2) *
      (1 - 6 * lam * s ^ 2)⁻¹ ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (4 * k₁ * s ^ 2 + 4 * k₂ / s ^ 2 +
        4 * (lam * s ^ 2) * (1 - 6 * lam * s ^ 2)⁻¹ * confPot k₁ k₂ k₃ k₄ s +
        2 * (lam * s ^ 2) * s * ((1 - 6 * lam * s ^ 2)⁻¹ * (2 * k₁ * s - 2 * k₂ / s ^ 3) +
          2 * lam * s * (1 - 6 * lam * s ^ 2)⁻¹ ^ 2 * confPot k₁ k₂ k₃ k₄ s))
  | 4 => Polynomial.C (28 * (lam * s ^ 2) ^ 2 * (1 - 6 * lam * s ^ 2)⁻¹ ^ 2) *
      Polynomial.X ^ 2 + Polynomial.C (2 * (lam * s ^ 2) * s *
        ((1 - 6 * lam * s ^ 2)⁻¹ * (2 * k₁ * s - 2 * k₃ / s ^ 3) +
          2 * lam * s * (1 - 6 * lam * s ^ 2)⁻¹ ^ 2 * confPot k₁ k₂ k₃ k₄ s))

private def confRL2Row (lam k₁ k₂ k₃ k₄ s : ℝ) : Fin 5 → Polynomial ℝ
  | 0 => Polynomial.C (2 * s * (lam * s ^ 2) * (1 - 6 * lam * s ^ 2)⁻¹) * Polynomial.X
  | 1 => Polynomial.C (s * (10 * (lam * s ^ 2) - 1) * (1 - 6 * lam * s ^ 2)⁻¹) * Polynomial.X
  | 2 => Polynomial.C (2 * s * (1 - 3 * (lam * s ^ 2)) * (1 - 6 * lam * s ^ 2)⁻¹) * Polynomial.X
  | 3 => Polynomial.C (28 * (lam * s ^ 2) ^ 2 * (1 - 6 * lam * s ^ 2)⁻¹ ^ 2) *
      Polynomial.X ^ 2 + Polynomial.C (2 * (lam * s ^ 2) * s *
        ((1 - 6 * lam * s ^ 2)⁻¹ * (2 * k₁ * s - 2 * k₂ / s ^ 3) +
          2 * lam * s * (1 - 6 * lam * s ^ 2)⁻¹ ^ 2 * confPot k₁ k₂ k₃ k₄ s))
  | 4 => Polynomial.C (2 * (3 - 22 * (lam * s ^ 2) + 38 * (lam * s ^ 2) ^ 2) *
      (1 - 6 * lam * s ^ 2)⁻¹ ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (4 * k₁ * s ^ 2 + 4 * k₃ / s ^ 2 +
        4 * (lam * s ^ 2) * (1 - 6 * lam * s ^ 2)⁻¹ * confPot k₁ k₂ k₃ k₄ s +
        2 * (lam * s ^ 2) * s * ((1 - 6 * lam * s ^ 2)⁻¹ * (2 * k₁ * s - 2 * k₃ / s ^ 3) +
          2 * lam * s * (1 - 6 * lam * s ^ 2)⁻¹ ^ 2 * confPot k₁ k₂ k₃ k₄ s))

private def confRL1Poly (lam k₁ k₂ k₃ k₄ s : ℝ) : Polynomial ℝ :=
  Polynomial.C (s * (2 * (1 + lam * s ^ 2) * (1 - 6 * lam * s ^ 2)⁻¹)) * Polynomial.X ^ 2 +
    Polynomial.C (2 * k₁ * s ^ 3 - 2 * k₂ / s +
      2 * (lam * s ^ 2) * s * (1 - 6 * lam * s ^ 2)⁻¹ * confPot k₁ k₂ k₃ k₄ s)

private def confRL2Poly (lam k₁ k₂ k₃ k₄ s : ℝ) : Polynomial ℝ :=
  Polynomial.C (s * (2 * (1 + lam * s ^ 2) * (1 - 6 * lam * s ^ 2)⁻¹)) * Polynomial.X ^ 2 +
    Polynomial.C (2 * k₁ * s ^ 3 - 2 * k₃ / s +
      2 * (lam * s ^ 2) * s * (1 - 6 * lam * s ^ 2)⁻¹ * confPot k₁ k₂ k₃ k₄ s)

private def confXpxRow (s : ℝ) : Fin 5 → Polynomial ℝ
  | 0 => Polynomial.C 1
  | 3 => Polynomial.C s⁻¹ * Polynomial.X
  | _ => 0

private def confYpyRow (s : ℝ) : Fin 5 → Polynomial ℝ
  | 1 => Polynomial.C 1
  | 4 => Polynomial.C (2 * s⁻¹) * Polynomial.X
  | _ => 0

private lemma kRL1Mu_confRay {lam k₁ k₂ k₃ k₄ s : ℝ} (hs : s ≠ 0) (hD : 1 - 6 * lam * s ^ 2 ≠ 0)
    (P : ℝ) :
    kRL1Mu lam k₁ k₂ k₃ k₄ (confRay s P) = Polynomial.eval P (confRL1Poly lam k₁ k₂ k₃ k₄ s) := by
  rw [kRL1Mu_def, kRL1_def, ham112Mu_confRay]
  simp only [confRL1Poly, confRay, PiLp.smul_apply, smul_eq_mul, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
    Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hD' : 1 - 6 * lam * s ^ 2 ≠ 0 := hD
  set D : ℝ := 1 - 6 * lam * s ^ 2
  field_simp [hs, hD']
  ring

private lemma kRL2Mu_confRay {lam k₁ k₂ k₃ k₄ s : ℝ} (hs : s ≠ 0) (hD : 1 - 6 * lam * s ^ 2 ≠ 0)
    (P : ℝ) :
    kRL2Mu lam k₁ k₂ k₃ k₄ (confRay s P) = Polynomial.eval P (confRL2Poly lam k₁ k₂ k₃ k₄ s) := by
  rw [kRL2Mu_def, kRL2_def, ham112Mu_confRay]
  simp only [confRL2Poly, confRay, PiLp.smul_apply, smul_eq_mul, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  have hD' : 1 - 6 * lam * s ^ 2 ≠ 0 := hD
  set D : ℝ := 1 - 6 * lam * s ^ 2
  field_simp [hs, hD']
  ring

private lemma eval_confK1Row {lam k₁ k₂ k₃ k₄ s : ℝ} (hs : 0 < s) (hD : 0 < 1 - 6 * lam * s ^ 2)
    (P : ℝ) (col : Fin 5) :
    fderiv ℝ (k1Lam lam k₁ k₂ k₃ k₄) (confRay s P) (confW col) =
      Polynomial.eval P (confK1Row lam k₁ k₂ k₃ k₄ s col) := by
  have hu := anisoOctant_subset_anisoPhaseDomain lam _ (confRay_mem_pos hs hD P)
  have hD_ne : 1 - 6 * lam * s ^ 2 ≠ 0 := hD.ne'
  rw [(hasFDerivAt_k1Lam lam k₁ k₂ k₃ k₄ hu).fderiv, coprod_innerSL_confW, anisoMu_def, one_div,
    confRay_anisoDenom, ham112Mu_confRay]
  match col with
  | 0 =>
    simp only [confK1Row, confRay, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply,
      ↓reduceIte, mul_one, Matrix.cons_val_zero, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    set D : ℝ := 1 - 6 * lam * s ^ 2; field_simp [hD_ne]; ring
  | 1 | 2 =>
    simp only [confK1Row, confRay, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply,
      Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    ring
  | 3 =>
    have h0 := ham112MuGradQ_confRay_0 lam k₁ k₂ k₃ k₄ s P
    rw [confRay] at h0
    simp only [confK1Row, confRay, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply,
      ↓reduceIte, mul_one, Matrix.cons_val_zero, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, h0]
    set D : ℝ := 1 - 6 * lam * s ^ 2; field_simp [hs.ne', hD_ne]; ring
  | 4 =>
    have h1 := ham112MuGradQ_confRay_1 lam k₁ k₂ k₃ k₄ s P
    rw [confRay] at h1
    simp only [confK1Row, confRay, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply,
      Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, Matrix.cons_val_zero,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, h1]
    set D : ℝ := 1 - 6 * lam * s ^ 2; field_simp [hs.ne', hD_ne]; ring

private lemma eval_confK2Row {lam k₁ k₂ k₃ k₄ s : ℝ} (hs : 0 < s) (hD : 0 < 1 - 6 * lam * s ^ 2)
    (P : ℝ) (col : Fin 5) :
    fderiv ℝ (k2Lam lam k₁ k₂ k₃ k₄) (confRay s P) (confW col) =
      Polynomial.eval P (confK2Row lam k₁ k₂ k₃ k₄ s col) := by
  have hu := anisoOctant_subset_anisoPhaseDomain lam _ (confRay_mem_pos hs hD P)
  have hD_ne : 1 - 6 * lam * s ^ 2 ≠ 0 := hD.ne'
  rw [(hasFDerivAt_k2Lam lam k₁ k₂ k₃ k₄ hu).fderiv, coprod_innerSL_confW, anisoMu_def, one_div,
    confRay_anisoDenom, ham112Mu_confRay]
  match col with
  | 0 | 2 =>
    simp only [confK2Row, confRay, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply,
      Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    ring
  | 1 =>
    simp only [confK2Row, confRay, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply,
      ↓reduceIte, mul_one, Matrix.cons_val_one, Matrix.cons_val_zero, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    set D : ℝ := 1 - 6 * lam * s ^ 2; field_simp [hD_ne]; ring
  | 3 =>
    have h0 := ham112MuGradQ_confRay_0 lam k₁ k₂ k₃ k₄ s P
    rw [confRay] at h0
    simp only [confK2Row, confRay, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply,
      Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, Matrix.cons_val_one,
      Matrix.cons_val_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, h0]
    set D : ℝ := 1 - 6 * lam * s ^ 2; field_simp [hs.ne', hD_ne]; ring
  | 4 =>
    have h1 := ham112MuGradQ_confRay_1 lam k₁ k₂ k₃ k₄ s P
    rw [confRay] at h1
    simp only [confK2Row, confRay, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply,
      ↓reduceIte, mul_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, h1]
    set D : ℝ := 1 - 6 * lam * s ^ 2; field_simp [hs.ne', hD_ne]; ring

private lemma eval_confK3Row {lam k₁ k₂ k₃ k₄ s : ℝ} (hs : 0 < s) (hD : 0 < 1 - 6 * lam * s ^ 2)
    (P : ℝ) (col : Fin 5) :
    fderiv ℝ (k3Lam lam k₁ k₂ k₃ k₄) (confRay s P) (confW col) =
      Polynomial.eval P (confK3Row lam k₁ k₂ k₃ k₄ s col) := by
  have hu := anisoOctant_subset_anisoPhaseDomain lam _ (confRay_mem_pos hs hD P)
  have hD_ne : 1 - 6 * lam * s ^ 2 ≠ 0 := hD.ne'
  rw [(hasFDerivAt_k3Lam lam k₁ k₂ k₃ k₄ hu).fderiv, coprod_innerSL_confW, anisoMu_def, one_div,
    confRay_anisoDenom, ham112Mu_confRay]
  match col with
  | 0 | 1 =>
    simp only [confK3Row, confRay, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply,
      Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    ring
  | 2 =>
    simp only [confK3Row, confRay, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply,
      ↓reduceIte, mul_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    set D : ℝ := 1 - 6 * lam * s ^ 2; field_simp [hD_ne]; ring
  | 3 =>
    have h0 := ham112MuGradQ_confRay_0 lam k₁ k₂ k₃ k₄ s P
    rw [confRay] at h0
    simp only [confK3Row, confRay, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply,
      Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, h0]
    set D : ℝ := 1 - 6 * lam * s ^ 2; field_simp [hs.ne', hD_ne]; ring
  | 4 =>
    have h1 := ham112MuGradQ_confRay_1 lam k₁ k₂ k₃ k₄ s P
    rw [confRay] at h1
    simp only [confK3Row, confRay, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply,
      Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, h1]
    set D : ℝ := 1 - 6 * lam * s ^ 2; field_simp [hs.ne', hD_ne]; ring

private lemma eval_confK4Row {k₂ k₃ s : ℝ} (hs : 0 < s) (P : ℝ) (col : Fin 5) :
    fderiv ℝ (k4Aniso k₂ k₃) (confRay s P) (confW col) =
      Polynomial.eval P (confK4Row k₂ k₃ s col) := by
  have h4 : k4Aniso k₂ k₃ = centrifugalAng 0 1 k₂ k₃ :=
    funext fun y ↦ (k4Aniso_def k₂ k₃ y).trans (kj3_eq_centrifugalAng k₂ k₃ y)
  have hx : (confRay s P).1 0 ≠ 0 := by simpa [confRay] using hs.ne'
  have hy : (confRay s P).1 1 ≠ 0 := by simpa [confRay] using hs.ne'
  rw [h4, (hasFDerivAt_centrifugalAng 0 1 k₂ k₃ hx hy).fderiv, coprod_innerSL_confW]
  match col with
  | 0 | 1 =>
    simp only [confRay, confK4Row, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply,
      Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, Matrix.cons_val_zero,
      Matrix.cons_val_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  | 2 =>
    simp only [confRay, confK4Row, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply,
      Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, Polynomial.eval_zero]
  | 3 | 4 =>
    simp only [confRay, confK4Row, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply,
      Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, Matrix.cons_val_zero,
      Matrix.cons_val_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    field_simp [hs.ne']; ring

private lemma eval_confRL1Row {lam k₁ k₂ k₃ k₄ s : ℝ} (hs : 0 < s) (hD : 0 < 1 - 6 * lam * s ^ 2)
    (P : ℝ) (col : Fin 5) :
    fderiv ℝ (kRL1Mu lam k₁ k₂ k₃ k₄) (confRay s P) (confW col) =
      Polynomial.eval P (confRL1Row lam k₁ k₂ k₃ k₄ s col) := by
  have hu := anisoOctant_subset_anisoPhaseDomain lam _ (confRay_mem_pos hs hD P)
  have hD_ne : 1 - 6 * lam * s ^ 2 ≠ 0 := hD.ne'
  rw [(hasFDerivAt_kRL1Mu lam k₁ k₂ k₃ k₄ hu).fderiv, coprod_innerSL_confW, anisoMu_def, one_div,
    confRay_anisoDenom, ham112Mu_confRay]
  match col with
  | 0 =>
    simp only [confRL1Row, confRay, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply,
      Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    set D : ℝ := 1 - 6 * lam * s ^ 2; field_simp [hD_ne]; ring
  | 1 =>
    simp only [confRL1Row, confRay, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply,
      Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, add_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  | 2 =>
    simp only [confRL1Row, confRay, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply,
      Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, zero_add, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    set D : ℝ := 1 - 6 * lam * s ^ 2; field_simp [hD_ne]; ring
  | 3 =>
    have h0 := ham112MuGradQ_confRay_0 lam k₁ k₂ k₃ k₄ s P
    rw [confRay] at h0
    simp only [confRL1Row, confRay, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply,
      Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, h0]
    set D : ℝ := 1 - 6 * lam * s ^ 2; field_simp [hs.ne', hD_ne]; ring
  | 4 =>
    have h1 := ham112MuGradQ_confRay_1 lam k₁ k₂ k₃ k₄ s P
    rw [confRay] at h1
    simp only [confRL1Row, confRay, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply,
      Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, add_zero, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, h1]
    ring

private lemma eval_confRL2Row {lam k₁ k₂ k₃ k₄ s : ℝ} (hs : 0 < s) (hD : 0 < 1 - 6 * lam * s ^ 2)
    (P : ℝ) (col : Fin 5) :
    fderiv ℝ (kRL2Mu lam k₁ k₂ k₃ k₄) (confRay s P) (confW col) =
      Polynomial.eval P (confRL2Row lam k₁ k₂ k₃ k₄ s col) := by
  have hu := anisoOctant_subset_anisoPhaseDomain lam _ (confRay_mem_pos hs hD P)
  have hD_ne : 1 - 6 * lam * s ^ 2 ≠ 0 := hD.ne'
  rw [(hasFDerivAt_kRL2Mu lam k₁ k₂ k₃ k₄ hu).fderiv, coprod_innerSL_confW, anisoMu_def, one_div,
    confRay_anisoDenom, ham112Mu_confRay]
  match col with
  | 0 =>
    simp only [confRL2Row, confRay, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply,
      Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, add_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  | 1 =>
    simp only [confRL2Row, confRay, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply,
      Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    set D : ℝ := 1 - 6 * lam * s ^ 2; field_simp [hD_ne]; ring
  | 2 =>
    simp only [confRL2Row, confRay, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply,
      Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, zero_add, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    set D : ℝ := 1 - 6 * lam * s ^ 2; field_simp [hD_ne]; ring
  | 3 =>
    have h0 := ham112MuGradQ_confRay_0 lam k₁ k₂ k₃ k₄ s P
    rw [confRay] at h0
    simp only [confRL2Row, confRay, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply,
      Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, add_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, h0]
    ring
  | 4 =>
    have h1 := ham112MuGradQ_confRay_1 lam k₁ k₂ k₃ k₄ s P
    rw [confRay] at h1
    simp only [confRL2Row, confRay, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply,
      Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, h1]
    set D : ℝ := 1 - 6 * lam * s ^ 2; field_simp [hs.ne', hD_ne]; ring

private lemma eval_confXpxRow {s : ℝ} (hs : 0 < s) (P : ℝ) (col : Fin 5) :
    fderiv ℝ xpxDivZ (confRay s P) (confW col) = Polynomial.eval P (confXpxRow s col) := by
  have hz : (confRay s P).1 2 ≠ 0 := by simpa [confRay] using hs.ne'
  rw [(hasFDerivAt_xpxDivZ hz).fderiv, coprod_innerSL_confW]
  match col with
  | 0 => simp [confRay, confXpxRow, hs.ne']
  | 1 | 2 | 4 => simp [confRay, confXpxRow]
  | 3 =>
    simp only [confRay, confXpxRow, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply,
      Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    field_simp [hs.ne']

private lemma eval_confYpyRow {s : ℝ} (hs : 0 < s) (P : ℝ) (col : Fin 5) :
    fderiv ℝ ypyDivZ (confRay s P) (confW col) = Polynomial.eval P (confYpyRow s col) := by
  have hz : (confRay s P).1 2 ≠ 0 := by simpa [confRay] using hs.ne'
  rw [(hasFDerivAt_ypyDivZ hz).fderiv, coprod_innerSL_confW]
  match col with
  | 1 => simp [confRay, confYpyRow, hs.ne']
  | 0 | 2 | 3 => simp [confRay, confYpyRow]
  | 4 =>
    simp only [confRay, confYpyRow, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply,
      Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    field_simp [hs.ne']

private def colDeg : Fin 5 → ℕ
  | 0 | 1 | 2 => 0
  | 3 | 4 => 1

private def colScale (s : ℝ) : Fin 5 → ℝ
  | 0 | 1 | 2 => 1
  | 3 | 4 => s⁻¹

private lemma natDegree_confRL1Row (lam k₁ k₂ k₃ k₄ s : ℝ) (col : Fin 5) :
    (confRL1Row lam k₁ k₂ k₃ k₄ s col).natDegree ≤ 1 + colDeg col := by
  match col with
  | 0 | 1 | 2 => exact natDegree_C_mul_X_le_c _
  | 3 | 4 => exact natDegree_quad_le_c _ _

private lemma natDegree_confRL2Row (lam k₁ k₂ k₃ k₄ s : ℝ) (col : Fin 5) :
    (confRL2Row lam k₁ k₂ k₃ k₄ s col).natDegree ≤ 1 + colDeg col := by
  match col with
  | 0 | 1 | 2 => exact natDegree_C_mul_X_le_c _
  | 3 | 4 => exact natDegree_quad_le_c _ _

private lemma natDegree_confXpxRow (s : ℝ) (col : Fin 5) :
    (confXpxRow s col).natDegree ≤ colDeg col := by
  match col with
  | 0 | 1 | 2 | 4 => simp [confXpxRow]
  | 3 => exact natDegree_C_mul_X_le_c _

private lemma natDegree_confYpyRow (s : ℝ) (col : Fin 5) :
    (confYpyRow s col).natDegree ≤ colDeg col := by
  match col with
  | 0 | 1 | 2 | 3 => simp [confYpyRow]
  | 4 => exact natDegree_C_mul_X_le_c _

private def confStdMat (row4Std : ℝ → Fin 5 → ℝ) (u : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun r col ↦ match r with
    | 0 => confStdTop u 0 col
    | 1 => confStdTop u 1 col
    | 2 => confStdTop u 2 col
    | 3 => confStdTop u 3 col
    | 4 => row4Std u col

private lemma continuousAt_confStd_det (row4Std : ℝ → Fin 5 → ℝ)
    (hrow4 : ∀ col : Fin 5, ContinuousAt (fun u ↦ row4Std u col) 0) :
    ContinuousAt (fun u : ℝ ↦ (confStdMat row4Std u).det) 0 := by
  have hent : ∀ r col : Fin 5, ContinuousAt (fun u : ℝ ↦ confStdMat row4Std u r col) 0 := by
    intro r col
    match r with
    | 0 | 1 | 2 =>
      match col with
      | 0 | 1 | 2 | 3 | 4 =>
        simp only [confStdMat, Matrix.of_apply, confStdTop]
        fun_prop (disch := norm_num)
    | 3 =>
      match col with
      | 0 | 1 | 2 | 3 | 4 =>
        simp only [confStdMat, Matrix.of_apply, confStdTop]
        exact continuousAt_const
    | 4 => simpa [confStdMat] using hrow4 col
  have hmat : ContinuousAt (confStdMat row4Std) 0 :=
    continuousAt_pi.2 fun r ↦ continuousAt_pi.2 fun col ↦ hent r col
  have hdet : Continuous (fun A : Matrix (Fin 5) (Fin 5) ℝ ↦ A.det) := continuous_id.matrix_det
  exact hdet.continuousAt.comp hmat

private lemma exists_small_s_det_ne_zero (lam : ℝ) (row4Std : ℝ → Fin 5 → ℝ)
    (hrow4_cont : ∀ col : Fin 5, ContinuousAt (fun u ↦ row4Std u col) 0)
    (hdet0 : 4 * row4Std 0 4 + 2 * row4Std 0 3 ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ 0 < 1 - 6 * lam * s ^ 2 ∧ (confStdMat row4Std (lam * s ^ 2)).det ≠ 0 := by
  let f : ℝ → ℝ := fun u ↦ (confStdMat row4Std u).det
  have hf_cont : ContinuousAt f 0 := continuousAt_confStd_det row4Std hrow4_cont
  have hf0 : f 0 ≠ 0 := by
    have hM0 : confStdMat row4Std 0 =
        Matrix.of ![![2, 0, 0, 0, 0], ![0, 4, 0, 0, 0], ![0, 0, 6, 0, 0],
          ![-2, 2, 0, 4, -2], row4Std 0] := by
      ext r col
      match r with
      | 0 | 1 | 2 | 3 => match col with | 0 | 1 | 2 | 3 | 4 => simp [confStdMat, confStdTop]
      | 4 => rfl
    change (confStdMat row4Std 0).det ≠ 0
    rw [hM0, det_fin5_diag3]
    have heq : 48 * (4 * row4Std 0 4 - (-2) * row4Std 0 3) =
        48 * (4 * row4Std 0 4 + 2 * row4Std 0 3) := by ring
    change 48 * (4 * row4Std 0 4 - (-2) * row4Std 0 3) ≠ 0
    rw [heq]; exact mul_ne_zero (by norm_num) hdet0
  have h1 : ContinuousAt (fun s : ℝ ↦ 1 - 6 * lam * s ^ 2) 0 := by fun_prop
  have hopen1 : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < 1 - 6 * lam * s ^ 2 :=
    h1.eventually (Ioi_mem_nhds (by norm_num))
  have hopen2 : ∀ᶠ s in 𝓝 (0 : ℝ), f (lam * s ^ 2) ≠ 0 := by
    have hg : Tendsto (fun s : ℝ ↦ lam * s ^ 2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using (show ContinuousAt (fun s : ℝ ↦ lam * s ^ 2) 0 by fun_prop).tendsto
    exact hg.eventually (hf_cont.eventually (isOpen_ne.mem_nhds hf0))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 (hopen1.and hopen2)
  refine ⟨δ / 2, by linarith, ?_⟩
  have hmem : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  exact hδ hmem

private lemma isMaximallySuperintegrable_conf_of_fifth (lam k₁ k₂ k₃ k₄ : ℝ)
    {G5 : Phase3 → ℝ} (hG5_an : ContDiffOn ℝ ω G5 (anisoPhaseDomain lam))
    (hG5_int : (Dynamics.stdSymplecticFormOn E3 (anisoPhaseDomain lam)).IsFirstIntegral
      (ham112MuOn lam k₁ k₂ k₃ k₄) (Set.domRestrict (anisoPhaseDomain lam) G5))
    (hG5_even : ∀ b u, G5 (signReflect b u) = G5 u)
    (row5 : ℝ → Fin 5 → Polynomial ℝ) (row4Std : ℝ → Fin 5 → ℝ)
    (hrow4_cont : ∀ col : Fin 5, ContinuousAt (fun u ↦ row4Std u col) 0)
    (hdet0 : 4 * row4Std 0 4 + 2 * row4Std 0 3 ≠ 0)
    (hrow5_eval : ∀ {s : ℝ}, 0 < s → 0 < 1 - 6 * lam * s ^ 2 → ∀ P col,
      fderiv ℝ G5 (confRay s P) (confW col) = Polynomial.eval P (row5 s col))
    (hrow5_deg : ∀ s col, (row5 s col).natDegree ≤ 3 + colDeg col)
    (hrow5_lead : ∀ {s : ℝ}, 0 < s → 0 < 1 - 6 * lam * s ^ 2 → ∀ col,
      (row5 s col).coeff (3 + colDeg col) =
        s ^ 2 * colScale s col * row4Std (lam * s ^ 2) col) :
    Dynamics.IsMaximallySuperintegrable
      (Dynamics.stdSymplecticFormOn E3 (anisoPhaseDomain lam))
      (ham112MuOn lam k₁ k₂ k₃ k₄)
      (k123LamOn lam k₁ k₂ k₃ k₄)
      (fun u (j : Fin 2) ↦ ![k4Aniso k₂ k₃ u.1, G5 u.1] j) := by
  let G₀ : Phase3 → Fin 2 → ℝ := fun u j ↦ ![k4Aniso k₂ k₃ u, G5 u] j
  let G : anisoPhaseDomain lam → Fin 2 → ℝ := fun u j ↦ G₀ u.1 j
  let K₅₀ : Phase3 → Fin 5 → ℝ := fun u i ↦
    ![k1Lam lam k₁ k₂ k₃ k₄ u, k2Lam lam k₁ k₂ k₃ k₄ u, k3Lam lam k₁ k₂ k₃ k₄ u,
      k4Aniso k₂ k₃ u, G5 u] i
  let K₅ : anisoPhaseDomain lam → Fin 5 → ℝ := fun u i ↦ K₅₀ u.1 i
  have hK₅₀_an : ContDiffOn ℝ ω K₅₀ (anisoPhaseDomain lam) := contDiffOn_pi.2 fun i ↦ by
    match i with
    | 0 => exact contDiffOn_k1Lam lam k₁ k₂ k₃ k₄
    | 1 => exact contDiffOn_k2Lam lam k₁ k₂ k₃ k₄
    | 2 => exact contDiffOn_k3Lam lam k₁ k₂ k₃ k₄
    | 3 => exact (contDiffOn_k4Aniso k₂ k₃).mono (anisoPhaseDomain_subset_octantPhaseDomain lam)
    | 4 => exact hG5_an
  obtain ⟨s, hs_pos, hD_pos, hStd_det⟩ :=
    exists_small_s_det_ne_zero lam row4Std hrow4_cont hdet0
  let rDeg : Fin 5 → ℕ := fun r ↦ match r with | 0 | 1 | 2 | 3 => 1 | 4 => 3
  let M : Matrix (Fin 5) (Fin 5) (Polynomial ℝ) := Matrix.of fun r col ↦ match r with
    | 0 => confK1Row lam k₁ k₂ k₃ k₄ s col
    | 1 => confK2Row lam k₁ k₂ k₃ k₄ s col
    | 2 => confK3Row lam k₁ k₂ k₃ k₄ s col
    | 3 => confK4Row k₂ k₃ s col
    | 4 => row5 s col
  have hM_deg : ∀ r col k, rDeg r + colDeg col < k → (M r col).coeff k = 0 := fun r col k hk ↦ by
    have hnd : (M r col).natDegree ≤ rDeg r + colDeg col := by
      match r with
      | 0 | 1 | 2 =>
        match col with
        | 0 | 1 | 2 => exact natDegree_C_mul_X_le_c _
        | 3 | 4 => exact natDegree_quad_le_c _ _
      | 3 =>
        match col with
        | 0 | 1 => exact natDegree_C_mul_X_le_c _
        | 2 => simp [M, confK4Row]
        | 3 | 4 => exact natDegree_quad_le_c _ _
      | 4 => exact hrow5_deg s col
    exact coeff_lt_zero_c hnd hk
  let rS : Fin 5 → ℝ := fun r ↦ match r with | 0 | 1 | 2 => 1 | 3 | 4 => s ^ 2
  let Std : Matrix (Fin 5) (Fin 5) ℝ := confStdMat row4Std (lam * s ^ 2)
  have hlead_eq : (Matrix.of fun r col ↦ (M r col).coeff (rDeg r + colDeg col)) =
      Matrix.of fun r col ↦ rS r * colScale s col * Std r col := by
    ext r col
    match r with
    | 0 => match col with
      | 0 | 1 | 2 =>
        simp only [Matrix.of_apply, M, rDeg, colDeg, rS, colScale, Std, confStdMat, confK1Row,
          confStdTop, Nat.add_zero, Polynomial.coeff_C_mul_X, ↓reduceIte]; ring
      | 3 | 4 =>
        simp only [Matrix.of_apply, M, rDeg, colDeg, rS, colScale, Std, confStdMat, confK1Row,
          confStdTop, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C,
          Nat.reduceEqDiff, ↓reduceIte, add_zero, div_eq_mul_inv]; ring
    | 1 => match col with
      | 0 | 1 | 2 =>
        simp only [Matrix.of_apply, M, rDeg, colDeg, rS, colScale, Std, confStdMat, confK2Row,
          confStdTop, Nat.add_zero, Polynomial.coeff_C_mul_X, ↓reduceIte]; ring
      | 3 | 4 =>
        simp only [Matrix.of_apply, M, rDeg, colDeg, rS, colScale, Std, confStdMat, confK2Row,
          confStdTop, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C,
          Nat.reduceEqDiff, ↓reduceIte, add_zero, div_eq_mul_inv]; ring
    | 2 => match col with
      | 0 | 1 | 2 =>
        simp only [Matrix.of_apply, M, rDeg, colDeg, rS, colScale, Std, confStdMat, confK3Row,
          confStdTop, Nat.add_zero, Polynomial.coeff_C_mul_X, ↓reduceIte]; ring
      | 3 | 4 =>
        simp only [Matrix.of_apply, M, rDeg, colDeg, rS, colScale, Std, confStdMat, confK3Row,
          confStdTop, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C,
          Nat.reduceEqDiff, ↓reduceIte, add_zero, div_eq_mul_inv]; ring
    | 3 => match col with
      | 0 | 1 =>
        simp only [Matrix.of_apply, M, rDeg, colDeg, rS, colScale, Std, confStdMat, confK4Row,
          confStdTop, Nat.add_zero, Polynomial.coeff_C_mul_X, ↓reduceIte]; ring
      | 2 =>
        simp only [Matrix.of_apply, M, rDeg, colDeg, rS, colScale, Std, confStdMat, confK4Row,
          confStdTop, Polynomial.coeff_zero, mul_zero]
      | 3 | 4 =>
        simp only [Matrix.of_apply, M, rDeg, colDeg, rS, colScale, Std, confStdMat, confK4Row,
          confStdTop, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C,
          Nat.reduceEqDiff, ↓reduceIte, add_zero]
        field_simp [hs_pos.ne']
    | 4 => simpa [M, rDeg, rS, Std, confStdMat] using hrow5_lead hs_pos hD_pos col
  have hlead_det : (Matrix.of fun r col ↦ (M r col).coeff (rDeg r + colDeg col)).det ≠ 0 := by
    rw [hlead_eq, det_mul_row_col rS (colScale s) Std]
    have hrS : (∏ i : Fin 5, rS i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ by
      fin_cases i <;> simp [rS, hs_pos.ne']
    have hcS : (∏ j : Fin 5, colScale s j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ ↦ by
      fin_cases j <;> simp [colScale, hs_pos.ne']
    exact mul_ne_zero (mul_ne_zero hrS hcS) hStd_det
  obtain ⟨P, hP_det⟩ := Dynamics.exists_eval_det_ne_zero_of_weighted_lead_det_ne_zero
    5 rDeg colDeg M hM_deg hlead_det
  have hzt_oct : confRay s P ∈ anisoOctant lam (fun _ ↦ true) := confRay_mem_pos hs_pos hD_pos P
  have hzt_dom : confRay s P ∈ anisoPhaseDomain lam :=
    anisoOctant_subset_anisoPhaseDomain lam _ hzt_oct
  have hdiffK : ∀ r : Fin 5, DifferentiableAt ℝ (fun y ↦ K₅₀ y r) (confRay s P) := fun r ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) r).differentiableAt.comp
      (confRay s P) (((hK₅₀_an.of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)).contDiffAt
        ((anisoPhaseDomain lam).isOpen.mem_nhds hzt_dom)).differentiableAt (by simp))
  have hmat_eval : (fun r col : Fin 5 ↦ fderiv ℝ K₅₀ (confRay s P) (confW col) r) =
      M.map (Polynomial.evalRingHom P) := by
    ext r col; rw [fderiv_pi hdiffK, ContinuousLinearMap.pi_apply]
    match r with
    | 0 => simpa [K₅₀, M] using eval_confK1Row hs_pos hD_pos P col
    | 1 => simpa [K₅₀, M] using eval_confK2Row hs_pos hD_pos P col
    | 2 => simpa [K₅₀, M] using eval_confK3Row hs_pos hD_pos P col
    | 3 => simpa [K₅₀, M] using eval_confK4Row hs_pos P col
    | 4 => simpa [K₅₀, M] using hrow5_eval hs_pos hD_pos P col
  have hdet_pos :
      Matrix.det (fun r col : Fin 5 ↦ fderiv ℝ K₅₀ (confRay s P) (confW col) r) ≠ 0 := by
    rw [hmat_eval]; exact hP_det
  have hdet_all_set := signReflect_fderiv_det_ne_zero (P := fun q ↦ 0 < anisoDenom lam q)
    K₅₀ hK₅₀_an
    (fun b ↦ by rw [← anisoOctant_def]; exact anisoOctant_subset_anisoPhaseDomain lam b)
    (fun b z hz ↦ by simpa [anisoDenom_signReflect] using (mem_octantPhaseSet_iff.1 hz).2)
    (fun _ _ ↦ 1) (fun _ _ ↦ one_ne_zero)
    (fun b u r ↦ by
      match r with
      | 0 => simpa [K₅₀, k123Lam_def] using k123Lam_signReflect lam k₁ k₂ k₃ k₄ b u 0
      | 1 => simpa [K₅₀, k123Lam_def] using k123Lam_signReflect lam k₁ k₂ k₃ k₄ b u 1
      | 2 => simpa [K₅₀, k123Lam_def] using k123Lam_signReflect lam k₁ k₂ k₃ k₄ b u 2
      | 3 => simpa [K₅₀, k4Aniso_def, kj3_eq_centrifugalAng] using
          centrifugalAng_signReflect 0 1 k₂ k₃ b u
      | 4 => simpa [K₅₀] using hG5_even b u)
    confW confWScale confW_cov confWScale_ne
    (by rw [← anisoOctant_def]; exact hzt_oct) hdet_pos
  have hdet_all : ∀ b : Fin 3 → Bool, ∃ z ∈ anisoOctant lam b,
      Matrix.det (fun r col : Fin 5 ↦ fderiv ℝ K₅₀ z (confW col) r) ≠ 0 := fun b ↦ by
    rw [anisoOctant_def]; exact hdet_all_set b
  have hK₅_dense : Dense {u : anisoPhaseDomain lam |
      TauCeti.IsRegularPoint 𝓘(ℝ, Phase3) 𝓘(ℝ, Fin 5 → ℝ) K₅ u} :=
    Dynamics.dense_setOf_isRegularPoint_of_analytic (anisoPhaseDomain lam) K₅₀ hK₅₀_an K₅
      (fun _ ↦ rfl) confW (anisoOctant lam) (isOpen_anisoOctant lam)
      (isPreconnected_anisoOctant lam) (anisoOctant_subset_anisoPhaseDomain lam)
      (anisoPhaseDomain_subset_iUnion lam) hdet_all
  have hdense : Dense {u : anisoPhaseDomain lam |
      TauCeti.IsRegularPoint 𝓘(ℝ, Phase3) 𝓘(ℝ, Fin 3 ⊕ Fin 2 → ℝ)
        (Dynamics.joinIntegrals (k123LamOn lam k₁ k₂ k₃ k₄) G) u} := by
    refine hK₅_dense.mono fun u hu ↦ ?_
    rw [Set.mem_ofPred_eq, TauCeti.isRegularPoint_iff] at hu ⊢
    let e : (Fin 5 → ℝ) →L[ℝ] (Fin 3 ⊕ Fin 2 → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x s ↦ x (finSumFinEquiv (m := 3) (n := 2) s)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    have he_surj : Function.Surjective e := fun y ↦
      ⟨fun i ↦ y ((finSumFinEquiv (m := 3) (n := 2)).symm i), by ext s; simp [e]⟩
    have hjoin : Dynamics.joinIntegrals (k123LamOn lam k₁ k₂ k₃ k₄) G = e ∘ K₅ := by
      ext z (i | j)
      · fin_cases i <;> (simp [e, K₅, K₅₀, k123LamOn_apply, k123Lam_def]; rfl)
      · fin_cases j <;> rfl
    have hK₅_diff : MDifferentiableAt 𝓘(ℝ, Phase3) 𝓘(ℝ, Fin 5 → ℝ) K₅ u :=
      (contMDiff_on_open hK₅₀_an u).mdifferentiableAt (by simp)
    rw [hjoin, mfderiv_comp u e.hasMFDerivAt.mdifferentiableAt hK₅_diff, e.hasMFDerivAt.mfderiv]
    exact he_surj.comp hu
  exact {
    integrable := isIntegrableSystem_k123Lam lam k₁ k₂ k₃ k₄
    contMDiff_hamiltonian := by
      rw [show ham112MuOn lam k₁ k₂ k₃ k₄ =
          fun u : anisoPhaseDomain lam ↦ ham112Mu lam k₁ k₂ k₃ k₄ u.1 from
        funext (ham112MuOn_apply lam k₁ k₂ k₃ k₄)]
      exact contMDiff_on_open (contDiffOn_ham112Mu lam k₁ k₂ k₃ k₄)
    isFirstIntegral_involutive := isFirstIntegral_k123Lam lam k₁ k₂ k₃ k₄
    contMDiff_additional := contMDiff_pi_module_iff.2 fun j ↦ by
      match j with
      | 0 => exact contMDiff_on_open ((contDiffOn_k4Aniso k₂ k₃).mono
          (anisoPhaseDomain_subset_octantPhaseDomain lam))
      | 1 => exact contMDiff_on_open hG5_an
    isFirstIntegral_additional := fun j ↦ by
      match j with
      | 0 => exact isFirstIntegral_k4Aniso_ham112Mu lam k₁ k₂ k₃ k₄
      | 1 => exact hG5_int
    dense_setOf_isRegularPoint := hdense
    card_additional_pos := by simp
    card_sum_eq := by simp
  }

/-- **Proposition 4 (via `K_{6aλ}`).** For all `λ, k₁, k₂, k₃, k₄ : ℝ`, the conformally Euclidean
anisotropic oscillator `H_μ` is maximally superintegrable on `anisoPhaseDomain lam` with involutive
triple `(K_{1λ}, K_{2λ}, K_{3λ})` and additional integrals `(K₄, K_{6aλ})`. -/
theorem prop4_isMaximallySuperintegrable_k6a (lam k₁ k₂ k₃ k₄ : ℝ) :
    Dynamics.IsMaximallySuperintegrable
      (Dynamics.stdSymplecticFormOn E3 (anisoPhaseDomain lam))
      (ham112MuOn lam k₁ k₂ k₃ k₄)
      (k123LamOn lam k₁ k₂ k₃ k₄)
      (fun u (j : Fin 2) ↦ ![k4Aniso k₂ k₃ u.1, k6aLam lam k₁ k₂ k₃ k₄ u.1] j) := by
  let row5 : ℝ → Fin 5 → Polynomial ℝ := fun s col ↦
    confRL1Poly lam k₁ k₂ k₃ k₄ s * confRL2Row lam k₁ k₂ k₃ k₄ s col +
      confRL2Poly lam k₁ k₂ k₃ k₄ s * confRL1Row lam k₁ k₂ k₃ k₄ s col +
      Polynomial.C (2 * k₄) * (Polynomial.C 1 * Polynomial.X * confYpyRow s col +
        Polynomial.C 2 * Polynomial.X * confXpxRow s col)
  let row4Std : ℝ → Fin 5 → ℝ := fun u col ↦
    (2 * (1 + u) * (1 - 6 * u)⁻¹) * (confStdRL2 u col + confStdRL1 u col)
  refine isMaximallySuperintegrable_conf_of_fifth lam k₁ k₂ k₃ k₄
    (contDiffOn_k6aLam lam k₁ k₂ k₃ k₄) (isFirstIntegral_k6aLam lam k₁ k₂ k₃ k₄)
    (fun b u ↦ by
      simp only [k6aLam_def, kRL1Mu_signReflect, kRL2Mu_signReflect, xpxDivZ_signReflect,
        ypyDivZ_signReflect]
      linear_combination (kRL1Mu lam k₁ k₂ k₃ k₄ u * kRL2Mu lam k₁ k₂ k₃ k₄ u +
        2 * k₄ * xpxDivZ u * ypyDivZ u) * signCoord_sq b 2)
    row5 row4Std
    (fun col ↦ by
      match col with
      | 0 | 1 | 2 | 3 | 4 =>
        simp only [row4Std, confStdRL1, confStdRL2]; fun_prop (disch := norm_num))
    (by simp [row4Std, confStdRL1, confStdRL2]; norm_num)
    (fun {s} hs hD P col ↦ ?_) (fun s col ↦ ?_) (fun {s} hs hD col ↦ ?_)
  · have hu : confRay s P ∈ anisoPhaseDomain lam :=
      anisoOctant_subset_anisoPhaseDomain lam _ (confRay_mem_pos hs hD P)
    have h1 := (hasFDerivAt_kRL1Mu lam k₁ k₂ k₃ k₄ hu).differentiableAt
    have h2 := (hasFDerivAt_kRL2Mu lam k₁ k₂ k₃ k₄ hu).differentiableAt
    have hx := (hasFDerivAt_xpxDivZ (anisoPhaseDomain_coord_ne_zero hu 2)).differentiableAt
    have hy := (hasFDerivAt_ypyDivZ (anisoPhaseDomain_coord_ne_zero hu 2)).differentiableAt
    have hfun : k6aLam lam k₁ k₂ k₃ k₄ =
        kRL1Mu lam k₁ k₂ k₃ k₄ * kRL2Mu lam k₁ k₂ k₃ k₄ + (fun y ↦ 2 * k₄ * xpxDivZ y) * ypyDivZ :=
      funext (k6aLam_def lam k₁ k₂ k₃ k₄)
    rw [hfun, ((h1.hasFDerivAt.mul h2.hasFDerivAt).add
      ((hx.hasFDerivAt.const_mul (2 * k₄)).mul hy.hasFDerivAt)).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, eval_confRL1Row hs hD, eval_confRL2Row hs hD,
      eval_confXpxRow hs, eval_confYpyRow hs, kRL1Mu_confRay hs.ne' hD.ne',
      kRL2Mu_confRay hs.ne' hD.ne']
    have hxval : xpxDivZ (confRay s P) = P := by simp [xpxDivZ_def, confRay, hs.ne']
    have hyval : ypyDivZ (confRay s P) = 2 * P := by
      simp only [ypyDivZ_def, confRay, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero]
      field_simp [hs.ne']
    rw [hxval, hyval]
    simp only [row5, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]; ring
  · have ht1 : (confRL1Poly lam k₁ k₂ k₃ k₄ s * confRL2Row lam k₁ k₂ k₃ k₄ s col).natDegree ≤
        3 + colDeg col :=
      (Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add (natDegree_quad_le_c _ _)
          (natDegree_confRL2Row lam k₁ k₂ k₃ k₄ s col))).trans (by omega)
    have ht2 : (confRL2Poly lam k₁ k₂ k₃ k₄ s * confRL1Row lam k₁ k₂ k₃ k₄ s col).natDegree ≤
        3 + colDeg col :=
      (Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add (natDegree_quad_le_c _ _)
          (natDegree_confRL1Row lam k₁ k₂ k₃ k₄ s col))).trans (by omega)
    have ht3 : (Polynomial.C (2 * k₄) * (Polynomial.C 1 * Polynomial.X * confYpyRow s col +
        Polynomial.C 2 * Polynomial.X * confXpxRow s col)).natDegree ≤ 3 + colDeg col :=
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (natDegree_C_le_c _ 0)
        ((Polynomial.natDegree_add_le _ _).trans (max_le
          (Polynomial.natDegree_mul_le.trans
            (Nat.add_le_add (natDegree_C_mul_X_le_c 1) (natDegree_confYpyRow s col)))
          (Polynomial.natDegree_mul_le.trans
            (Nat.add_le_add (natDegree_C_mul_X_le_c 2) (natDegree_confXpxRow s col))))))).trans
        (by omega)
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le ht1 ht2)) ht3)
  · have hrem : (Polynomial.C (2 * k₄) * (Polynomial.C 1 * Polynomial.X * confYpyRow s col +
        Polynomial.C 2 * Polynomial.X * confXpxRow s col)).coeff (3 + colDeg col) = 0 :=
      coeff_lt_zero_c (d := 1 + colDeg col)
        ((Polynomial.natDegree_mul_le.trans (Nat.add_le_add (natDegree_C_le_c _ 0)
          ((Polynomial.natDegree_add_le _ _).trans (max_le
            (Polynomial.natDegree_mul_le.trans
              (Nat.add_le_add (natDegree_C_mul_X_le_c 1) (natDegree_confYpyRow s col)))
            (Polynomial.natDegree_mul_le.trans
              (Nat.add_le_add (natDegree_C_mul_X_le_c 2) (natDegree_confXpxRow s col))))))).trans
          (by omega)) (by omega)
    simp only [row5, Polynomial.coeff_add, hrem, add_zero]
    match col with
    | 0 | 1 | 2 =>
      simp only [confRL1Poly, confRL2Poly, confRL1Row, confRL2Row, row4Std, confStdRL1, confStdRL2,
        colDeg, colScale, Nat.add_zero, coeff_three_quad_mul_lin]; ring
    | 3 | 4 =>
      simp only [confRL1Poly, confRL2Poly, confRL1Row, confRL2Row, row4Std, confStdRL1, confStdRL2,
        colDeg, colScale, show 3 + 1 = 4 from rfl, coeff_four_quad_mul_quad]
      rw [show s ^ 2 * s⁻¹ = s by field_simp [hs.ne']]; ring

/-- **Proposition 4 (via `K_{6bλ}`).** For all `λ, k₁, k₂, k₃, k₄ : ℝ`, the conformally Euclidean
anisotropic oscillator `H_μ` is maximally superintegrable on `anisoPhaseDomain lam` with involutive
triple `(K_{1λ}, K_{2λ}, K_{3λ})` and additional integrals `(K₄, K_{6bλ})`. -/
theorem prop4_isMaximallySuperintegrable_k6b (lam k₁ k₂ k₃ k₄ : ℝ) :
    Dynamics.IsMaximallySuperintegrable
      (Dynamics.stdSymplecticFormOn E3 (anisoPhaseDomain lam))
      (ham112MuOn lam k₁ k₂ k₃ k₄)
      (k123LamOn lam k₁ k₂ k₃ k₄)
      (fun u (j : Fin 2) ↦ ![k4Aniso k₂ k₃ u.1, k6bLam lam k₁ k₂ k₃ k₄ u.1] j) := by
  let row5 : ℝ → Fin 5 → Polynomial ℝ := fun s col ↦
    Polynomial.C 2 * confRL1Poly lam k₁ k₂ k₃ k₄ s * confRL1Row lam k₁ k₂ k₃ k₄ s col +
      Polynomial.C (4 * k₄) * Polynomial.X * confXpxRow s col
  let row4Std : ℝ → Fin 5 → ℝ := fun u col ↦
    (4 * (1 + u) * (1 - 6 * u)⁻¹) * confStdRL1 u col
  refine isMaximallySuperintegrable_conf_of_fifth lam k₁ k₂ k₃ k₄
    (contDiffOn_k6bLam lam k₁ k₂ k₃ k₄) (isFirstIntegral_k6bLam lam k₁ k₂ k₃ k₄)
    (fun b u ↦ by
      simp only [k6bLam_def, kRL1Mu_signReflect, xpxDivZ_signReflect, mul_pow, signCoord_sq,
        one_mul])
    row5 row4Std
    (fun col ↦ by
      match col with
      | 0 | 1 | 2 | 3 | 4 =>
        simp only [row4Std, confStdRL1]; fun_prop (disch := norm_num))
    (by simp [row4Std, confStdRL1])
    (fun {s} hs hD P col ↦ ?_) (fun s col ↦ ?_) (fun {s} hs hD col ↦ ?_)
  · have hu : confRay s P ∈ anisoPhaseDomain lam :=
      anisoOctant_subset_anisoPhaseDomain lam _ (confRay_mem_pos hs hD P)
    have h1 := (hasFDerivAt_kRL1Mu lam k₁ k₂ k₃ k₄ hu).differentiableAt
    have hx := (hasFDerivAt_xpxDivZ (anisoPhaseDomain_coord_ne_zero hu 2)).differentiableAt
    have hfun : k6bLam lam k₁ k₂ k₃ k₄ =
        (fun y ↦ kRL1Mu lam k₁ k₂ k₃ k₄ y ^ 2) + (fun y ↦ 2 * k₄ * xpxDivZ y ^ 2) :=
      funext (k6bLam_def lam k₁ k₂ k₃ k₄)
    rw [hfun, ((h1.hasFDerivAt.pow 2).add ((hx.hasFDerivAt.pow 2).const_mul (2 * k₄))).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, eval_confRL1Row hs hD,
      eval_confXpxRow hs, kRL1Mu_confRay hs.ne' hD.ne']
    have hxval : xpxDivZ (confRay s P) = P := by simp [xpxDivZ_def, confRay, hs.ne']
    rw [hxval]
    simp only [row5, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]; ring
  · have hp1 : (Polynomial.C 2 * confRL1Poly lam k₁ k₂ k₃ k₄ s).natDegree ≤ 2 :=
      (Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add (natDegree_C_le_c 2 0) (natDegree_quad_le_c _ _))).trans (by omega)
    have ht1 : (Polynomial.C 2 * confRL1Poly lam k₁ k₂ k₃ k₄ s *
        confRL1Row lam k₁ k₂ k₃ k₄ s col).natDegree ≤ 3 + colDeg col :=
      (Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add hp1 (natDegree_confRL1Row lam k₁ k₂ k₃ k₄ s col))).trans (by omega)
    have ht2 : (Polynomial.C (4 * k₄) * Polynomial.X * confXpxRow s col).natDegree ≤
        3 + colDeg col :=
      (Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add (natDegree_C_mul_X_le_c (4 * k₄)) (natDegree_confXpxRow s col))).trans
        (by omega)
    exact (Polynomial.natDegree_add_le _ _).trans (max_le ht1 ht2)
  · have hrem : (Polynomial.C (4 * k₄) * Polynomial.X * confXpxRow s col).coeff
        (3 + colDeg col) = 0 :=
      coeff_lt_zero_c (d := 1 + colDeg col)
        (Polynomial.natDegree_mul_le.trans
          (Nat.add_le_add (natDegree_C_mul_X_le_c _) (natDegree_confXpxRow s col))) (by omega)
    simp only [row5, Polynomial.coeff_add]
    rw [hrem, add_zero, mul_assoc, Polynomial.coeff_C_mul]
    match col with
    | 0 | 1 | 2 =>
      simp only [confRL1Poly, confRL1Row, row4Std, confStdRL1, colDeg, colScale, Nat.add_zero,
        coeff_three_quad_mul_lin]; ring
    | 3 | 4 =>
      simp only [confRL1Poly, confRL1Row, row4Std, confStdRL1, colDeg, colScale,
        show 3 + 1 = 4 from rfl, coeff_four_quad_mul_quad]
      rw [show s ^ 2 * s⁻¹ = s by field_simp [hs.ne']]; ring

/-- **Proposition 4 (via `K_{6cλ}`).** For all `λ, k₁, k₂, k₃, k₄ : ℝ`, the conformally Euclidean
anisotropic oscillator `H_μ` is maximally superintegrable on `anisoPhaseDomain lam` with involutive
triple `(K_{1λ}, K_{2λ}, K_{3λ})` and additional integrals `(K₄, K_{6cλ})`. -/
theorem prop4_isMaximallySuperintegrable_k6c (lam k₁ k₂ k₃ k₄ : ℝ) :
    Dynamics.IsMaximallySuperintegrable
      (Dynamics.stdSymplecticFormOn E3 (anisoPhaseDomain lam))
      (ham112MuOn lam k₁ k₂ k₃ k₄)
      (k123LamOn lam k₁ k₂ k₃ k₄)
      (fun u (j : Fin 2) ↦ ![k4Aniso k₂ k₃ u.1, k6cLam lam k₁ k₂ k₃ k₄ u.1] j) := by
  let row5 : ℝ → Fin 5 → Polynomial ℝ := fun s col ↦
    Polynomial.C 2 * confRL2Poly lam k₁ k₂ k₃ k₄ s * confRL2Row lam k₁ k₂ k₃ k₄ s col +
      Polynomial.C (8 * k₄) * Polynomial.X * confYpyRow s col
  let row4Std : ℝ → Fin 5 → ℝ := fun u col ↦
    (4 * (1 + u) * (1 - 6 * u)⁻¹) * confStdRL2 u col
  refine isMaximallySuperintegrable_conf_of_fifth lam k₁ k₂ k₃ k₄
    (contDiffOn_k6cLam lam k₁ k₂ k₃ k₄) (isFirstIntegral_k6cLam lam k₁ k₂ k₃ k₄)
    (fun b u ↦ by
      simp only [k6cLam_def, kRL2Mu_signReflect, ypyDivZ_signReflect, mul_pow, signCoord_sq,
        one_mul])
    row5 row4Std
    (fun col ↦ by
      match col with
      | 0 | 1 | 2 | 3 | 4 =>
        simp only [row4Std, confStdRL2]; fun_prop (disch := norm_num))
    (by simp [row4Std, confStdRL2])
    (fun {s} hs hD P col ↦ ?_) (fun s col ↦ ?_) (fun {s} hs hD col ↦ ?_)
  · have hu : confRay s P ∈ anisoPhaseDomain lam :=
      anisoOctant_subset_anisoPhaseDomain lam _ (confRay_mem_pos hs hD P)
    have h2 := (hasFDerivAt_kRL2Mu lam k₁ k₂ k₃ k₄ hu).differentiableAt
    have hy := (hasFDerivAt_ypyDivZ (anisoPhaseDomain_coord_ne_zero hu 2)).differentiableAt
    have hfun : k6cLam lam k₁ k₂ k₃ k₄ =
        (fun y ↦ kRL2Mu lam k₁ k₂ k₃ k₄ y ^ 2) + (fun y ↦ 2 * k₄ * ypyDivZ y ^ 2) :=
      funext (k6cLam_def lam k₁ k₂ k₃ k₄)
    rw [hfun, ((h2.hasFDerivAt.pow 2).add ((hy.hasFDerivAt.pow 2).const_mul (2 * k₄))).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, eval_confRL2Row hs hD,
      eval_confYpyRow hs, kRL2Mu_confRay hs.ne' hD.ne']
    have hyval : ypyDivZ (confRay s P) = 2 * P := by
      simp only [ypyDivZ_def, confRay, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero]
      field_simp [hs.ne']
    rw [hyval]
    simp only [row5, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]; ring
  · have hp2 : (Polynomial.C 2 * confRL2Poly lam k₁ k₂ k₃ k₄ s).natDegree ≤ 2 :=
      (Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add (natDegree_C_le_c 2 0) (natDegree_quad_le_c _ _))).trans (by omega)
    have ht1 : (Polynomial.C 2 * confRL2Poly lam k₁ k₂ k₃ k₄ s *
        confRL2Row lam k₁ k₂ k₃ k₄ s col).natDegree ≤ 3 + colDeg col :=
      (Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add hp2 (natDegree_confRL2Row lam k₁ k₂ k₃ k₄ s col))).trans (by omega)
    have ht2 : (Polynomial.C (8 * k₄) * Polynomial.X * confYpyRow s col).natDegree ≤
        3 + colDeg col :=
      (Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add (natDegree_C_mul_X_le_c (8 * k₄)) (natDegree_confYpyRow s col))).trans
        (by omega)
    exact (Polynomial.natDegree_add_le _ _).trans (max_le ht1 ht2)
  · have hrem : (Polynomial.C (8 * k₄) * Polynomial.X * confYpyRow s col).coeff
        (3 + colDeg col) = 0 :=
      coeff_lt_zero_c (d := 1 + colDeg col)
        (Polynomial.natDegree_mul_le.trans
          (Nat.add_le_add (natDegree_C_mul_X_le_c _) (natDegree_confYpyRow s col))) (by omega)
    simp only [row5, Polynomial.coeff_add]
    rw [hrem, add_zero, mul_assoc, Polynomial.coeff_C_mul]
    match col with
    | 0 | 1 | 2 =>
      simp only [confRL2Poly, confRL2Row, row4Std, confStdRL2, colDeg, colScale, Nat.add_zero,
        coeff_three_quad_mul_lin]; ring
    | 3 | 4 =>
      simp only [confRL2Poly, confRL2Row, row4Std, confStdRL2, colDeg, colScale,
        show 3 + 1 = 4 from rfl, coeff_four_quad_mul_quad]
      rw [show s ^ 2 * s⁻¹ = s by field_simp [hs.ne']]; ring

end Proposition4

end Papers.arxiv_2109_04937

end
