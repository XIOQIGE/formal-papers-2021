module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Hofman, Jakub Różycki, "Linear
   equations for unordered data vectors in $[D]^k\to{}Z^d$", arXiv:2109.03025,
   https://arxiv.org/abs/2109.03025, DOI: https://doi.org/10.46298/lmcs-18(4:11)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Convex.Ellipsoid
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perturbation Geometry for the Finite-Precision Central-Cut Ellipsoid Method

Elementary quadratic-form and volume-monotonicity lemmas supporting the finite-precision dyadic
central-cut ellipsoid algorithm for rational linear programming (`EllipsoidLP.lean`).

All proofs avoid spectral decompositions, relying solely on Cauchy–Schwarz for positive-definite
quadratic forms and `CslibFrontier.Foundations.Analysis.Convex.Ellipsoid`.

## Main Results

- `posDef_cauchySchwarz`: Cauchy–Schwarz for `⟨u, v⟩_A = u ⬝ᵥ (A *ᵥ v)`.
- `centralCutShape_quadForm_bounds`: for `n ≥ 2`, `(4/9) A ⪯ centralCutShape A a ⪯ (4/3) A`.
- `posDef_inv_loewner`: if `α • A ⪯ B` (`α > 0`, `A, B` PosDef), then `B⁻¹ ⪯ α⁻¹ • A⁻¹`.
- `volume_ellipsoid_le_of_loewner`: if `B ⪯ β • A` (`β > 0`), then
  `vol(E(B, c')) ≤ β^(n/2) · vol(E(A, c))`.
- `perturbed_centralCut_step`: containment, condition-number bounds, and volume shrinkage by
  `exp (-1 / (4 * (n + 1)))` for an inflated and entrywise-rounded central-cut ellipsoid step.
-/

public section

namespace Papers.arxiv_2109_03025

open Matrix MeasureTheory

/-! ### 1. Positive-definite quadratic-form inequalities -/

/-- For a real symmetric positive-definite matrix `A`, `u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u)`. -/
theorem posDef_dotProduct_comm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (u v : Fin n → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  have hsymm : Aᵀ = A := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian
  calc u ⬝ᵥ (A *ᵥ v) = (u ᵥ* A) ⬝ᵥ v := Matrix.dotProduct_mulVec u A v
    _ = v ⬝ᵥ (u ᵥ* A) := dotProduct_comm _ _
    _ = v ⬝ᵥ (Aᵀ *ᵥ u) := by rw [Matrix.mulVec_transpose]
    _ = v ⬝ᵥ (A *ᵥ u) := by rw [hsymm]

/-- Nonnegativity of `u ⬝ᵥ (A *ᵥ u)` for `A.PosDef`. -/
theorem posDef_quadForm_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (u : Fin n → ℝ) :
    0 ≤ u ⬝ᵥ (A *ᵥ u) := by
  by_cases hu : u = 0
  · subst hu; simp
  · exact (hA.dotProduct_mulVec_pos hu).le

/-- Positivity of `u ⬝ᵥ (A *ᵥ u)` for `A.PosDef` and `u ≠ 0`. -/
theorem posDef_quadForm_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {u : Fin n → ℝ} (hu : u ≠ 0) :
    0 < u ⬝ᵥ (A *ᵥ u) :=
  hA.dotProduct_mulVec_pos hu

/-- **Cauchy–Schwarz** for the `A`-inner product `⟨u, v⟩_A = u ⬝ᵥ (A *ᵥ v)`. -/
theorem posDef_cauchySchwarz {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (u v : Fin n → ℝ) :
    (u ⬝ᵥ (A *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ (A *ᵥ u)) * (v ⬝ᵥ (A *ᵥ v)) := by
  by_cases hv : v = 0
  · subst hv; simp
  · set q := v ⬝ᵥ (A *ᵥ v)
    have hq : 0 < q := posDef_quadForm_pos hA hv
    set t := -(u ⬝ᵥ (A *ᵥ v)) / q
    have hnn := posDef_quadForm_nonneg hA (u + t • v)
    have hexp : (u + t • v) ⬝ᵥ (A *ᵥ (u + t • v)) =
        u ⬝ᵥ (A *ᵥ u) + 2 * t * (u ⬝ᵥ (A *ᵥ v)) + t ^ 2 * q := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        posDef_dotProduct_comm hA v u]
      simp only [smul_eq_mul, q]
      ring
    rw [hexp] at hnn
    have h1 : 0 ≤ (u ⬝ᵥ (A *ᵥ u) + 2 * t * (u ⬝ᵥ (A *ᵥ v)) + t ^ 2 * q) * q :=
      mul_nonneg hnn hq.le
    have h2 : (u ⬝ᵥ (A *ᵥ u) + 2 * t * (u ⬝ᵥ (A *ᵥ v)) + t ^ 2 * q) * q =
        (u ⬝ᵥ (A *ᵥ u)) * q - (u ⬝ᵥ (A *ᵥ v)) ^ 2 := by
      simp only [t]
      field_simp [hq.ne']
      ring
    linarith

/-- Symmetric real matrix criterion for `PosDef`. -/
theorem posDef_of_symm_quadForm_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hsymm : Aᵀ = A) (hpos : ∀ u : Fin n → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (A *ᵥ u)) :
    A.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun u hu => ?_⟩
  · simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hsymm
  · simpa [star_trivial] using hpos u hu

/-- Entrywise Frobenius-style quadratic-form bound: if `|E i j| ≤ η`, then
`|u ⬝ᵥ (E *ᵥ u)| ≤ n · η · (u ⬝ᵥ u)`. -/
theorem abs_quadForm_le_entry_bound {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {η : ℝ}
    (hη : 0 ≤ η) (hE : ∀ i j : Fin n, |E i j| ≤ η) (u : Fin n → ℝ) :
    |u ⬝ᵥ (E *ᵥ u)| ≤ (n : ℝ) * η * (u ⬝ᵥ u) := by
  have hcs : (∑ i : Fin n, |u i|) ^ 2 ≤ (n : ℝ) * (u ⬝ᵥ u) := by
    have h := posDef_cauchySchwarz (Matrix.PosDef.one (n := Fin n) (R := ℝ))
      (fun i => |u i|) (fun _ => (1 : ℝ))
    simpa [dotProduct, Matrix.one_mulVec, mul_comm] using h
  calc |u ⬝ᵥ (E *ᵥ u)|
      = |∑ i : Fin n, u i * ∑ j : Fin n, E i j * u j| := by simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ i : Fin n, |u i * ∑ j : Fin n, E i j * u j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, |u i| * |∑ j : Fin n, E i j * u j| := by
        refine Finset.sum_congr rfl fun i _ => abs_mul _ _
    _ ≤ ∑ i : Fin n, |u i| * (η * ∑ j : Fin n, |u j|) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |∑ j : Fin n, E i j * u j|
            ≤ ∑ j : Fin n, |E i j * u j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin n, |E i j| * |u j| := Finset.sum_congr rfl fun j _ => abs_mul _ _
          _ ≤ ∑ j : Fin n, η * |u j| :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hE i j) (abs_nonneg _)
          _ = η * ∑ j : Fin n, |u j| := (Finset.mul_sum _ _ _).symm
    _ = η * (∑ i : Fin n, |u i|) ^ 2 := by
        rw [← Finset.sum_mul, sq]; ring
    _ ≤ η * ((n : ℝ) * (u ⬝ᵥ u)) := mul_le_mul_of_nonneg_left hcs hη
    _ = (n : ℝ) * η * (u ⬝ᵥ u) := by ring

/-- Loewner-order reversal for inverses of positive-definite matrices (elementary Cauchy–Schwarz
proof): if `α • A ⪯ B` (`α > 0`), then `B⁻¹ ⪯ α⁻¹ • A⁻¹`. -/
theorem posDef_inv_loewner {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {α : ℝ} (hα : 0 < α)
    (hle : ∀ u : Fin n → ℝ, α * (u ⬝ᵥ (A *ᵥ u)) ≤ u ⬝ᵥ (B *ᵥ u)) :
    ∀ u : Fin n → ℝ, u ⬝ᵥ (B⁻¹ *ᵥ u) ≤ α⁻¹ * (u ⬝ᵥ (A⁻¹ *ᵥ u)) := by
  intro u
  set y := B⁻¹ *ᵥ u
  have hBunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB.det_pos.ne'
  have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hBy : B *ᵥ y = u := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hBunit, Matrix.one_mulVec]
  have hAinv_u : A *ᵥ (A⁻¹ *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAunit, Matrix.one_mulVec]
  have huB : u ⬝ᵥ (B⁻¹ *ᵥ u) = y ⬝ᵥ (B *ᵥ y) := by
    change u ⬝ᵥ y = y ⬝ᵥ (B *ᵥ y)
    rw [hBy, dotProduct_comm]
  have hcs := posDef_cauchySchwarz hA (A⁻¹ *ᵥ u) y
  have hlhs : (A⁻¹ *ᵥ u) ⬝ᵥ (A *ᵥ y) = u ⬝ᵥ y := by
    rw [posDef_dotProduct_comm hA (A⁻¹ *ᵥ u) y, hAinv_u, dotProduct_comm]
  have hAinv_quad : (A⁻¹ *ᵥ u) ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ u)) = u ⬝ᵥ (A⁻¹ *ᵥ u) := by
    rw [hAinv_u, dotProduct_comm]
  rw [hlhs, hAinv_quad, show u ⬝ᵥ y = y ⬝ᵥ (B *ᵥ y) from huB] at hcs
  have hyB_nn : 0 ≤ y ⬝ᵥ (B *ᵥ y) := posDef_quadForm_nonneg hB y
  have hAinv_nn : 0 ≤ u ⬝ᵥ (A⁻¹ *ᵥ u) := posDef_quadForm_nonneg hA.inv u
  rw [huB]
  by_cases hy0 : y ⬝ᵥ (B *ᵥ y) = 0
  · rw [hy0]; positivity
  · have hy_pos : 0 < y ⬝ᵥ (B *ᵥ y) := lt_of_le_of_ne hyB_nn (Ne.symm hy0)
    have hmul : α * (y ⬝ᵥ (B *ᵥ y)) ^ 2 ≤ (u ⬝ᵥ (A⁻¹ *ᵥ u)) * (y ⬝ᵥ (B *ᵥ y)) := by
      calc α * (y ⬝ᵥ (B *ᵥ y)) ^ 2
          ≤ α * ((u ⬝ᵥ (A⁻¹ *ᵥ u)) * (y ⬝ᵥ (A *ᵥ y))) := mul_le_mul_of_nonneg_left hcs hα.le
        _ = (u ⬝ᵥ (A⁻¹ *ᵥ u)) * (α * (y ⬝ᵥ (A *ᵥ y))) := by ring
        _ ≤ (u ⬝ᵥ (A⁻¹ *ᵥ u)) * (y ⬝ᵥ (B *ᵥ y)) := mul_le_mul_of_nonneg_left (hle y) hAinv_nn
    have hdiv : α * (y ⬝ᵥ (B *ᵥ y)) ≤ u ⬝ᵥ (A⁻¹ *ᵥ u) := by
      nlinarith
    rw [← div_eq_inv_mul, le_div_iff₀' hα]
    exact hdiv

/-- Volume monotonicity under Loewner order: if `B ⪯ β • A` (`β > 0`), then
`vol(E(B, c')) ≤ √(β ^ n) * vol(E(A, c))`! -/
theorem volume_ellipsoid_le_of_loewner {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {β : ℝ} (hβ : 0 < β)
    (hle : ∀ u : Fin n → ℝ, u ⬝ᵥ (B *ᵥ u) ≤ β * (u ⬝ᵥ (A *ᵥ u))) (c c' : Fin n → ℝ) :
    volume (ellipsoid B c') ≤
      ENNReal.ofReal (Real.sqrt (β ^ n)) * volume (ellipsoid A c) := by
  have hβA : (β • A).PosDef := hA.smul hβ
  have hloew : ∀ u : Fin n → ℝ, (1 : ℝ) * (u ⬝ᵥ (B *ᵥ u)) ≤ u ⬝ᵥ ((β • A) *ᵥ u) := fun u => by
    rw [one_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact hle u
  have hinv := posDef_inv_loewner hB hβA one_pos hloew
  have hsub : ellipsoid B 0 ⊆ ellipsoid (β • A) 0 := by
    intro x hx
    rw [mem_ellipsoid] at hx ⊢
    simp only [sub_zero] at hx ⊢
    exact (hinv x).trans (by simpa using hx)
  have hvol : volume (ellipsoid B 0) ≤ volume (ellipsoid (β • A) 0) := measure_mono hsub
  rw [volume_ellipsoid hB 0, volume_ellipsoid hβA 0] at hvol
  rw [volume_ellipsoid hB c', volume_ellipsoid hA c]
  have hdet_smul : (β • A).det = β ^ n * A.det := by
    rw [Matrix.det_smul, Fintype.card_fin]
  rw [hdet_smul, Real.sqrt_mul (pow_nonneg hβ.le n), ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    mul_assoc] at hvol
  exact hvol

/-! ### 2. Exact central-cut shape bounds (`n ≥ 2`) -/

/-- Exact central-cut shape formula without square roots: for `n ≥ 2`, `A.PosDef`, `a ≠ 0`,
`centralCutShape A a = (n²/(n²-1)) • (A - (2/(n+1)) • (1/(aᵀ A a)) • (A a)(A a)ᵀ)`. -/
theorem centralCutShape_eq_no_sqrt {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {a : Fin n → ℝ} (ha : a ≠ 0) :
    centralCutShape A a =
      ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) •
        (A - (2 / ((n : ℝ) + 1)) • ((1 / (a ⬝ᵥ (A *ᵥ a))) • vecMulVec (A *ᵥ a) (A *ᵥ a))) := by
  rw [centralCutShape_of_two_le_card A a (by simpa using hn)]
  simp only [Fintype.card_fin]
  congr 2
  ext i j
  have hq : 0 < a ⬝ᵥ (A *ᵥ a) := posDef_quadForm_pos hA ha
  simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, centralCutDir, Pi.smul_apply]
  have hsq : Real.sqrt (a ⬝ᵥ (A *ᵥ a)) * Real.sqrt (a ⬝ᵥ (A *ᵥ a)) = a ⬝ᵥ (A *ᵥ a) :=
    Real.mul_self_sqrt hq.le
  field_simp [hq.ne', (Real.sqrt_pos.mpr hq).ne']
  rw [show (Real.sqrt (a ⬝ᵥ (A *ᵥ a))) ^ 2 = a ⬝ᵥ (A *ᵥ a) from Real.sq_sqrt hq.le]
  ring

/-- Quadratic-form bounds on `centralCutShape A a` for `n ≥ 2`:
`(4 / 9) * (uᵀ A u) ≤ uᵀ (centralCutShape A a) u ≤ (4 / 3) * (uᵀ A u)`. -/
theorem centralCutShape_quadForm_bounds {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {a : Fin n → ℝ} (ha : a ≠ 0)
    (u : Fin n → ℝ) :
    (4 / 9 : ℝ) * (u ⬝ᵥ (A *ᵥ u)) ≤ u ⬝ᵥ (centralCutShape A a *ᵥ u) ∧
    u ⬝ᵥ (centralCutShape A a *ᵥ u) ≤ (4 / 3 : ℝ) * (u ⬝ᵥ (A *ᵥ u)) := by
  have hq : 0 < a ⬝ᵥ (A *ᵥ a) := posDef_quadForm_pos hA ha
  have hcs := posDef_cauchySchwarz hA u a
  have hquad_rank1 : u ⬝ᵥ (vecMulVec (A *ᵥ a) (A *ᵥ a) *ᵥ u) = (u ⬝ᵥ (A *ᵥ a)) ^ 2 := by
    simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, sq]
    calc ∑ i : Fin n, u i * ∑ j : Fin n, (A *ᵥ a) i * (A *ᵥ a) j * u j
        = ∑ i : Fin n, (u i * (A *ᵥ a) i) * ∑ j : Fin n, u j * (A *ᵥ a) j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ i : Fin n, u i * (A *ᵥ a) i) * (∑ j : Fin n, u j * (A *ᵥ a) j) :=
            (Finset.sum_mul _ _ _).symm
  have hcs_div : (u ⬝ᵥ (A *ᵥ a)) ^ 2 / (a ⬝ᵥ (A *ᵥ a)) ≤ u ⬝ᵥ (A *ᵥ u) :=
    (div_le_iff₀ hq).mpr hcs
  have hsq_nn : 0 ≤ (u ⬝ᵥ (A *ᵥ a)) ^ 2 / (a ⬝ᵥ (A *ᵥ a)) := div_nonneg (sq_nonneg _) hq.le
  rw [centralCutShape_eq_no_sqrt hn hA ha]
  have hexp : u ⬝ᵥ ((((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) •
      (A - (2 / ((n : ℝ) + 1)) • ((1 / (a ⬝ᵥ (A *ᵥ a))) • vecMulVec (A *ᵥ a) (A *ᵥ a)))) *ᵥ u) =
      ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) *
        (u ⬝ᵥ (A *ᵥ u) - (2 / ((n : ℝ) + 1)) * ((u ⬝ᵥ (A *ᵥ a)) ^ 2 / (a ⬝ᵥ (A *ᵥ a)))) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.sub_mulVec, dotProduct_sub,
      Matrix.smul_mulVec, dotProduct_smul, Matrix.smul_mulVec, dotProduct_smul, hquad_rank1]
    simp only [smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hexp]
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden1 : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by nlinarith
  have hden2 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hc1_pos : 0 < (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) := div_pos (by positivity) hden1
  have huA_nn : 0 ≤ u ⬝ᵥ (A *ᵥ u) := posDef_quadForm_nonneg hA u
  constructor
  · have hlow1 : (1 - 2 / ((n : ℝ) + 1)) * (u ⬝ᵥ (A *ᵥ u)) ≤
        u ⬝ᵥ (A *ᵥ u) - (2 / ((n : ℝ) + 1)) * ((u ⬝ᵥ (A *ᵥ a)) ^ 2 / (a ⬝ᵥ (A *ᵥ a))) := by
      have : (2 / ((n : ℝ) + 1)) * ((u ⬝ᵥ (A *ᵥ a)) ^ 2 / (a ⬝ᵥ (A *ᵥ a))) ≤
          (2 / ((n : ℝ) + 1)) * (u ⬝ᵥ (A *ᵥ u)) :=
        mul_le_mul_of_nonneg_left hcs_div (by positivity)
      linarith
    have hcoeff : (4 / 9 : ℝ) ≤ ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (1 - 2 / ((n : ℝ) + 1)) := by
      have hsimp : ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (1 - 2 / ((n : ℝ) + 1)) =
          (n : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2 := by
        field_simp [hden1.ne', hden2.ne']
        ring
      rw [hsimp, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    calc (4 / 9 : ℝ) * (u ⬝ᵥ (A *ᵥ u))
        ≤ (((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (1 - 2 / ((n : ℝ) + 1))) * (u ⬝ᵥ (A *ᵥ u)) :=
          mul_le_mul_of_nonneg_right hcoeff huA_nn
      _ = ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * ((1 - 2 / ((n : ℝ) + 1)) * (u ⬝ᵥ (A *ᵥ u))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow1 hc1_pos.le
  · have hup1 : u ⬝ᵥ (A *ᵥ u) -
        (2 / ((n : ℝ) + 1)) * ((u ⬝ᵥ (A *ᵥ a)) ^ 2 / (a ⬝ᵥ (A *ᵥ a))) ≤ u ⬝ᵥ (A *ᵥ u) := by
      have : 0 ≤ (2 / ((n : ℝ) + 1)) * ((u ⬝ᵥ (A *ᵥ a)) ^ 2 / (a ⬝ᵥ (A *ᵥ a))) :=
        mul_nonneg (by positivity) hsq_nn
      linarith
    have hcoeff : (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) ≤ 4 / 3 := by
      rw [div_le_div_iff₀ hden1 (by norm_num)]
      nlinarith
    calc ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) *
          (u ⬝ᵥ (A *ᵥ u) - (2 / ((n : ℝ) + 1)) * ((u ⬝ᵥ (A *ᵥ a)) ^ 2 / (a ⬝ᵥ (A *ᵥ a))))
        ≤ ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (u ⬝ᵥ (A *ᵥ u)) :=
          mul_le_mul_of_nonneg_left hup1 hc1_pos.le
      _ ≤ (4 / 3 : ℝ) * (u ⬝ᵥ (A *ᵥ u)) := mul_le_mul_of_nonneg_right hcoeff huA_nn

/-! ### 3. Perturbed central-cut step (containment, bounds, and volume shrinkage) -/

/-- **Main geometric step lemma for the finite-precision central-cut ellipsoid method**:
for `n ≥ 2`, `δ := 1 / (4 * n * (n + 1))`, if `A` satisfies `lmin • I ⪯ A ⪯ lmax • I`
(`0 < lmin ≤ lmax`) and `(A', c')` is an entrywise approximation of
`((1 + δ) • centralCutShape A a, centralCutCenter A c a)` with symmetric `A'` and errors
`η_A, η_c` small enough relative to `lmin, δ, n`, then:
1. `A'.PosDef`
2. `(1 / 4) * lmin • I ⪯ A' ⪯ 2 * lmax • I`
3. `ellipsoid A c ∩ {x | a ⬝ᵥ x ≤ a ⬝ᵥ c} ⊆ ellipsoid A' c'`
4. `vol(E(A', c')) ≤ exp (-1 / (4 * (n + 1))) * vol(E(A, c))`. -/
theorem perturbed_centralCut_step {n : ℕ} (hn : 2 ≤ n)
    {A A' : Matrix (Fin n) (Fin n) ℝ} {c c' a : Fin n → ℝ}
    (hA : A.PosDef) (ha : a ≠ 0) (hA'_symm : A'ᵀ = A')
    {lmin lmax ηA ηc : ℝ} (hlmin : 0 < lmin) (_hlmax : 0 < lmax)
    (hηA_nn : 0 ≤ ηA) (_hηc_nn : 0 ≤ ηc)
    (hA_lo : ∀ u : Fin n → ℝ, lmin * (u ⬝ᵥ u) ≤ u ⬝ᵥ (A *ᵥ u))
    (hA_hi : ∀ u : Fin n → ℝ, u ⬝ᵥ (A *ᵥ u) ≤ lmax * (u ⬝ᵥ u))
    (hA'_err : ∀ i j : Fin n,
      |A' i j - (1 + 1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) * centralCutShape A a i j| ≤ ηA)
    (hc'_err : ∀ i : Fin n, |c' i - centralCutCenter A c a i| ≤ ηc)
    (hηA_small : (n : ℝ) * ηA ≤
      (1 / (16 * (n : ℝ) * ((n : ℝ) + 1))) * ((4 / 9 : ℝ) * lmin))
    (hηc_small : (n : ℝ) * ηc ^ 2 ≤
      ((4 / 9 : ℝ) * lmin) * (1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) ^ 2 / 12) :
    A'.PosDef ∧
    (∀ u : Fin n → ℝ, (1 / 4 : ℝ) * lmin * (u ⬝ᵥ u) ≤ u ⬝ᵥ (A' *ᵥ u)) ∧
    (∀ u : Fin n → ℝ, u ⬝ᵥ (A' *ᵥ u) ≤ 2 * lmax * (u ⬝ᵥ u)) ∧
    (ellipsoid A c ∩ {x | a ⬝ᵥ x ≤ a ⬝ᵥ c} ⊆ ellipsoid A' c') ∧
    volume (ellipsoid A' c') ≤
      ENNReal.ofReal (Real.exp (-1 / (4 * ((n : ℝ) + 1)))) * volume (ellipsoid A c) := by
  set δ : ℝ := 1 / (4 * (n : ℝ) * ((n : ℝ) + 1))
  set Aex := centralCutShape A a
  set cex := centralCutCenter A c a
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 24 := by
    simp only [δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hAex_pd : Aex.PosDef := hA.centralCutShape ha
  -- Bound the error matrix `E = A' - (1 + δ) • Aex`
  set E : Matrix (Fin n) (Fin n) ℝ := A' - (1 + δ) • Aex
  have hE_quad : ∀ u : Fin n → ℝ, |u ⬝ᵥ (E *ᵥ u)| ≤ (δ / 4) * (u ⬝ᵥ (Aex *ᵥ u)) := by
    intro u
    have h1 := abs_quadForm_le_entry_bound hηA_nn hA'_err u
    have h2 : (4 / 9 : ℝ) * lmin * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Aex *ᵥ u) := by
      have hlo := (centralCutShape_quadForm_bounds hn hA ha u).1
      have hAu := hA_lo u
      nlinarith
    have huu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
    have hδ4 : δ / 4 = 1 / (16 * (n : ℝ) * ((n : ℝ) + 1)) := by
      simp only [δ]; field_simp; ring
    calc |u ⬝ᵥ (E *ᵥ u)|
        ≤ (n : ℝ) * ηA * (u ⬝ᵥ u) := h1
      _ ≤ ((δ / 4) * ((4 / 9 : ℝ) * lmin)) * (u ⬝ᵥ u) := by
          rw [hδ4]; exact mul_le_mul_of_nonneg_right hηA_small huu
      _ = (δ / 4) * ((4 / 9 : ℝ) * lmin * (u ⬝ᵥ u)) := by ring
      _ ≤ (δ / 4) * (u ⬝ᵥ (Aex *ᵥ u)) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hA'_split : ∀ u : Fin n → ℝ,
      u ⬝ᵥ (A' *ᵥ u) = (1 + δ) * (u ⬝ᵥ (Aex *ᵥ u)) + u ⬝ᵥ (E *ᵥ u) := fun u => by
    have hA'eq : A' = (1 + δ) • Aex + E := by simp [E]
    conv_lhs => rw [hA'eq]
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hA'_lo_ex : ∀ u : Fin n → ℝ,
      (1 + (3 / 4 : ℝ) * δ) * (u ⬝ᵥ (Aex *ᵥ u)) ≤ u ⬝ᵥ (A' *ᵥ u) := fun u => by
    have h := (abs_le.mp (hE_quad u)).1
    rw [hA'_split u]; linarith
  have hA'_hi_ex : ∀ u : Fin n → ℝ,
      u ⬝ᵥ (A' *ᵥ u) ≤ (1 + (5 / 4 : ℝ) * δ) * (u ⬝ᵥ (Aex *ᵥ u)) := fun u => by
    have h := (abs_le.mp (hE_quad u)).2
    rw [hA'_split u]; linarith
  have hA'_pd : A'.PosDef := posDef_of_symm_quadForm_pos hA'_symm fun u hu => by
    have h1 := hA'_lo_ex u
    have h2 := posDef_quadForm_pos hAex_pd hu
    nlinarith
  have hA'_lo : ∀ u : Fin n → ℝ, (1 / 4 : ℝ) * lmin * (u ⬝ᵥ u) ≤ u ⬝ᵥ (A' *ᵥ u) := fun u => by
    have h1 := hA'_lo_ex u
    have h2 : (4 / 9 : ℝ) * (u ⬝ᵥ (A *ᵥ u)) ≤ u ⬝ᵥ (Aex *ᵥ u) :=
      (centralCutShape_quadForm_bounds hn hA ha u).1
    have h3 := hA_lo u
    have h4 : 0 ≤ u ⬝ᵥ (Aex *ᵥ u) := posDef_quadForm_nonneg hAex_pd u
    have huu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
    nlinarith
  have hA'_hi : ∀ u : Fin n → ℝ, u ⬝ᵥ (A' *ᵥ u) ≤ 2 * lmax * (u ⬝ᵥ u) := fun u => by
    have h1 := hA'_hi_ex u
    have h2 : u ⬝ᵥ (Aex *ᵥ u) ≤ (4 / 3 : ℝ) * (u ⬝ᵥ (A *ᵥ u)) :=
      (centralCutShape_quadForm_bounds hn hA ha u).2
    have h3 := hA_hi u
    have huu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
    have hcoeff : (1 + (5 / 4 : ℝ) * δ) * (4 / 3 : ℝ) ≤ 2 := by nlinarith
    have hAu_nn : 0 ≤ u ⬝ᵥ (A *ᵥ u) := posDef_quadForm_nonneg hA u
    nlinarith
  -- Containment: `E(A, c) ∩ {aᵀ x ≤ aᵀ c} ⊆ E(Aex, cex) ⊆ E(A', c')`
  have hcontain : ellipsoid A c ∩ {x | a ⬝ᵥ x ≤ a ⬝ᵥ c} ⊆ ellipsoid A' c' := by
    intro x hx
    have hx_ex : x ∈ ellipsoid Aex cex := ellipsoid_inter_halfspace_subset hA ha c hx
    rw [mem_ellipsoid] at hx_ex ⊢
    set d := x - cex
    set Δ := cex - c'
    have hdecomp : x - c' = d + Δ := by ext i; simp [d, Δ]
    rw [hdecomp]
    have hinv_le := posDef_inv_loewner hAex_pd hA'_pd (by linarith : 0 < 1 + (3 / 4 : ℝ) * δ)
      hA'_lo_ex (d + Δ)
    -- Bound `(d + Δ)ᵀ Aex⁻¹ (d + Δ)` via weighted AM-GM / Cauchy–Schwarz
    have hAex_inv_lo : ∀ u : Fin n → ℝ,
        u ⬝ᵥ (Aex⁻¹ *ᵥ u) ≤ ((4 / 9 : ℝ) * lmin)⁻¹ * (u ⬝ᵥ u) := by
      intro u
      have hI_pd : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := Matrix.PosDef.one
      have hloI : ∀ v : Fin n → ℝ,
          ((4 / 9 : ℝ) * lmin) * (v ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v)) ≤
            v ⬝ᵥ (Aex *ᵥ v) := fun v => by
        rw [Matrix.one_mulVec]
        have h1 := (centralCutShape_quadForm_bounds hn hA ha v).1
        have h2 := hA_lo v
        nlinarith
      have hinvI := posDef_inv_loewner hI_pd hAex_pd (by positivity) hloI u
      simpa using hinvI
    have hΔ_sq : Δ ⬝ᵥ Δ ≤ (n : ℝ) * ηc ^ 2 := by
      calc Δ ⬝ᵥ Δ = ∑ i : Fin n, (c' i - cex i) ^ 2 := by
            simp only [dotProduct, Δ, Pi.sub_apply, sq]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ _i : Fin n, ηc ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h := hc'_err i
            rw [← sq_abs (c' i - cex i)]
            exact pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = (n : ℝ) * ηc ^ 2 := by simp
    have hΔ_quad : Δ ⬝ᵥ (Aex⁻¹ *ᵥ Δ) ≤ δ ^ 2 / 12 := by
      calc Δ ⬝ᵥ (Aex⁻¹ *ᵥ Δ)
          ≤ ((4 / 9 : ℝ) * lmin)⁻¹ * (Δ ⬝ᵥ Δ) := hAex_inv_lo Δ
        _ ≤ ((4 / 9 : ℝ) * lmin)⁻¹ * (((4 / 9 : ℝ) * lmin) * δ ^ 2 / 12) :=
            mul_le_mul_of_nonneg_left (hΔ_sq.trans hηc_small) (by positivity)
        _ = δ ^ 2 / 12 := by
            have hne : (4 / 9 : ℝ) * lmin ≠ 0 := by positivity
            field_simp [hne]
    -- Weighted Cauchy–Schwarz: `2 ⟨d, Δ⟩ ≤ (δ/2) ⟨d, d⟩ + (2/δ) ⟨Δ, Δ⟩`
    have hcross : (d + Δ) ⬝ᵥ (Aex⁻¹ *ᵥ (d + Δ)) ≤
        (1 + δ / 2) * (d ⬝ᵥ (Aex⁻¹ *ᵥ d)) + (1 + 2 / δ) * (Δ ⬝ᵥ (Aex⁻¹ *ᵥ Δ)) := by
      have hsq_nn := posDef_quadForm_nonneg hAex_pd.inv ((Real.sqrt (δ / 2)) • d -
        (1 / Real.sqrt (δ / 2)) • Δ)
      have hrt : 0 < Real.sqrt (δ / 2) := Real.sqrt_pos.mpr (by positivity)
      have hrt_sq : Real.sqrt (δ / 2) * Real.sqrt (δ / 2) = δ / 2 :=
        Real.mul_self_sqrt (by positivity)
      have hcomm := posDef_dotProduct_comm hAex_pd.inv d Δ
      have hexp1 : ((Real.sqrt (δ / 2)) • d - (1 / Real.sqrt (δ / 2)) • Δ) ⬝ᵥ
          (Aex⁻¹ *ᵥ ((Real.sqrt (δ / 2)) • d - (1 / Real.sqrt (δ / 2)) • Δ)) =
          (δ / 2) * (d ⬝ᵥ (Aex⁻¹ *ᵥ d)) - 2 * (d ⬝ᵥ (Aex⁻¹ *ᵥ Δ)) +
          (2 / δ) * (Δ ⬝ᵥ (Aex⁻¹ *ᵥ Δ)) := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, sub_dotProduct,
          dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
          dotProduct_smul, dotProduct_smul, smul_dotProduct, dotProduct_smul,
          smul_dotProduct, dotProduct_smul, ← hcomm]
        simp only [smul_eq_mul]
        have h1 : Real.sqrt (δ / 2) * (Real.sqrt (δ / 2) * (d ⬝ᵥ (Aex⁻¹ *ᵥ d))) =
            (δ / 2) * (d ⬝ᵥ (Aex⁻¹ *ᵥ d)) := by rw [← mul_assoc, hrt_sq]
        have h2 : (1 / Real.sqrt (δ / 2)) * ((1 / Real.sqrt (δ / 2)) * (Δ ⬝ᵥ (Aex⁻¹ *ᵥ Δ))) =
            (2 / δ) * (Δ ⬝ᵥ (Aex⁻¹ *ᵥ Δ)) := by
          field_simp [hrt.ne', hδ_pos.ne']
          rw [show Real.sqrt (δ / 2) ^ 2 = δ / 2 from Real.sq_sqrt (by positivity)]
          ring
        have h3 : Real.sqrt (δ / 2) * ((1 / Real.sqrt (δ / 2)) * (d ⬝ᵥ (Aex⁻¹ *ᵥ Δ))) =
            d ⬝ᵥ (Aex⁻¹ *ᵥ Δ) := by field_simp [hrt.ne']
        have h4 : (1 / Real.sqrt (δ / 2)) * (Real.sqrt (δ / 2) * (d ⬝ᵥ (Aex⁻¹ *ᵥ Δ))) =
            d ⬝ᵥ (Aex⁻¹ *ᵥ Δ) := by field_simp [hrt.ne']
        rw [h1, h2, h3, h4]; ring
      have hexp2 : (d + Δ) ⬝ᵥ (Aex⁻¹ *ᵥ (d + Δ)) =
          d ⬝ᵥ (Aex⁻¹ *ᵥ d) + 2 * (d ⬝ᵥ (Aex⁻¹ *ᵥ Δ)) + Δ ⬝ᵥ (Aex⁻¹ *ᵥ Δ) := by
        rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, ← hcomm]; ring
      rw [hexp1] at hsq_nn
      rw [hexp2]
      linarith
    have hΔ_term : (1 + 2 / δ) * (Δ ⬝ᵥ (Aex⁻¹ *ᵥ Δ)) ≤ δ / 4 := by
      have h1 : (1 + 2 / δ) * (δ ^ 2 / 12) = (δ ^ 2 + 2 * δ) / 12 := by
        field_simp [hδ_pos.ne']
      calc (1 + 2 / δ) * (Δ ⬝ᵥ (Aex⁻¹ *ᵥ Δ))
          ≤ (1 + 2 / δ) * (δ ^ 2 / 12) := mul_le_mul_of_nonneg_left hΔ_quad (by positivity)
        _ = (δ ^ 2 + 2 * δ) / 12 := h1
        _ ≤ δ / 4 := by nlinarith
    have hsum_le : (d + Δ) ⬝ᵥ (Aex⁻¹ *ᵥ (d + Δ)) ≤ 1 + (3 / 4 : ℝ) * δ := by
      have h1 : (1 + δ / 2) * (d ⬝ᵥ (Aex⁻¹ *ᵥ d)) ≤ 1 + δ / 2 :=
        mul_le_of_le_one_right (by positivity) hx_ex
      linarith
    calc (d + Δ) ⬝ᵥ (A'⁻¹ *ᵥ (d + Δ))
        ≤ (1 + (3 / 4 : ℝ) * δ)⁻¹ * ((d + Δ) ⬝ᵥ (Aex⁻¹ *ᵥ (d + Δ))) := hinv_le
      _ ≤ (1 + (3 / 4 : ℝ) * δ)⁻¹ * (1 + (3 / 4 : ℝ) * δ) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  -- Volume shrinkage: `vol(E(A', c')) ≤ (1 + 5/4 δ)^(n/2) * exp(-1/(2(n+1))) * vol(E(A, c))`
  have hvol : volume (ellipsoid A' c') ≤
      ENNReal.ofReal (Real.exp (-1 / (4 * ((n : ℝ) + 1)))) * volume (ellipsoid A c) := by
    have hvol1 := volume_ellipsoid_le_of_loewner hAex_pd hA'_pd (by positivity) hA'_hi_ex cex c'
    have hvol2 := (volume_ellipsoid_centralCut_lt hA ha c).le
    simp only [Fintype.card_fin] at hvol2
    have hcomb : volume (ellipsoid A' c') ≤
        ENNReal.ofReal (Real.sqrt ((1 + (5 / 4 : ℝ) * δ) ^ n)) *
          (ENNReal.ofReal (Real.exp (-1 / (2 * ((n : ℝ) + 1)))) * volume (ellipsoid A c)) :=
      hvol1.trans (by gcongr)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at hcomb
    refine hcomb.trans ?_
    gcongr
    have hexp_bound : Real.sqrt ((1 + (5 / 4 : ℝ) * δ) ^ n) ≤
        Real.exp (5 / (32 * ((n : ℝ) + 1))) := by
      have h1 : 1 + (5 / 4 : ℝ) * δ ≤ Real.exp ((5 / 4 : ℝ) * δ) := by
        linarith [Real.add_one_le_exp ((5 / 4 : ℝ) * δ)]
      have h2 : (1 + (5 / 4 : ℝ) * δ) ^ n ≤ Real.exp ((n : ℝ) * ((5 / 4 : ℝ) * δ)) := by
        calc (1 + (5 / 4 : ℝ) * δ) ^ n
            ≤ (Real.exp ((5 / 4 : ℝ) * δ)) ^ n := pow_le_pow_left₀ (by positivity) h1 n
          _ = Real.exp ((n : ℝ) * ((5 / 4 : ℝ) * δ)) := (Real.exp_nat_mul _ n).symm
      have h3 : (n : ℝ) * ((5 / 4 : ℝ) * δ) = 5 / (16 * ((n : ℝ) + 1)) := by
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        simp only [δ]; field_simp [hn0]; ring
      rw [h3] at h2
      calc Real.sqrt ((1 + (5 / 4 : ℝ) * δ) ^ n)
          ≤ Real.sqrt (Real.exp (5 / (16 * ((n : ℝ) + 1)))) := Real.sqrt_le_sqrt h2
        _ = Real.exp (5 / (32 * ((n : ℝ) + 1))) := by
            rw [← Real.exp_half]; congr 1; field_simp; ring
    calc Real.sqrt ((1 + (5 / 4 : ℝ) * δ) ^ n) * Real.exp (-1 / (2 * ((n : ℝ) + 1)))
        ≤ Real.exp (5 / (32 * ((n : ℝ) + 1))) * Real.exp (-1 / (2 * ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hexp_bound (Real.exp_pos _).le
      _ = Real.exp (5 / (32 * ((n : ℝ) + 1)) + -1 / (2 * ((n : ℝ) + 1))) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-1 / (4 * ((n : ℝ) + 1))) := by
          apply Real.exp_le_exp.mpr
          have hd : (0 : ℝ) < (n : ℝ) + 1 := by linarith
          rw [show (5 : ℝ) / (32 * ((n : ℝ) + 1)) + -1 / (2 * ((n : ℝ) + 1)) =
            (-11 : ℝ) / (32 * ((n : ℝ) + 1)) by field_simp [hd.ne']; ring]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
  exact ⟨hA'_pd, hA'_lo, hA'_hi, hcontain, hvol⟩

end Papers.arxiv_2109_03025

end
