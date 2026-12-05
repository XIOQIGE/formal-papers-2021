module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adolfas Dargys, Arturas Acus, "Exponentials
   of general multivector (MV) in 3D Clifford algebras", arXiv:2104.01905,
   https://arxiv.org/abs/2104.01905. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01905.TrigAndHyp

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis

/-!
# Appendix A: Numerical Comparison Between Exact Formulas and Finite Series

Appendix A of `arXiv:2104.01905` in `Cl(3, 0)`: `mvAPrime0`, `mvADoublePrime`, `Det(A') = 71129`,
`16 < 71129^(1/4) < 17`, `Det(A''^n) → 0`, norm bounds, degree-`≤ 6` Taylor remainder bounds,
invertibility of `cosh A''` and `cos A''`, and pairwise commutativity. Standard Lean axioms.
-/

public section

open CliffordAlgebra TauCeti

namespace Papers.arxiv_2104_01905

open scoped Matrix.Norms.Operator Nat NNReal

/-! ### 1. Numerical Multivectors `A'` and `A''` (`Eqs. (A.1)–(A.2)`) -/

/-- Unnormalized numerical multivector `A'` at `N = 1` in `Cl(3, 0)` (`Eq. (A.1)`). -/
noncomputable def mvAPrime0 : CliffordAlgebra (realCliffordForm 3 0) :=
  mkMV 3 0 rfl 4 1 3 (-5) 10 9 (-9) (-4)
theorem mvAPrime0_def : mvAPrime0 = mkMV 3 0 rfl 4 1 3 (-5) 10 9 (-9) (-4) := by
  unfold mvAPrime0; rfl
/-- Parameterized numerical multivector `A'(N) = (1 / N) • A'` (`Eq. (A.1)`). -/
noncomputable def mvAPrime (N : ℝ) : CliffordAlgebra (realCliffordForm 3 0) := (1 / N) • mvAPrime0
theorem mvAPrime_def (N : ℝ) : mvAPrime N = (1 / N) • mvAPrime0 := by unfold mvAPrime; rfl
@[simp] theorem mvAPrime_one : mvAPrime 1 = mvAPrime0 := by rw [mvAPrime_def, div_one, one_smul]
/-- Normalized numerical multivector `A'' = (1 / 17) • A'` in `Cl(3, 0)` (`Eq. (A.2)`). -/
noncomputable def mvADoublePrime : CliffordAlgebra (realCliffordForm 3 0) :=
  (1 / 17 : ℝ) • mvAPrime0
theorem mvADoublePrime_def : mvADoublePrime = (1 / 17 : ℝ) • mvAPrime0 := by
  unfold mvADoublePrime; rfl
theorem mvADoublePrime_eq_mvAPrime : mvADoublePrime = mvAPrime 17 := by
  rw [mvADoublePrime_def, mvAPrime_def]
theorem mvADoublePrime_eq_mkMV : mvADoublePrime = mkMV 3 0 rfl
    (4 / 17) (1 / 17) (3 / 17) (-5 / 17) (10 / 17) (9 / 17) (-9 / 17) (-4 / 17) := by
  rw [mvADoublePrime_def, mvAPrime0_def, mkMV_smul]; congr 1 <;> norm_num

/-! ### 2. Determinant, Determinant Norm Bounds, and Decreasing Powers (`L1102–1125`) -/

/-- Determinant norm `|A| = |Det(A)|^(1 / 4)` in 3D real Clifford algebras (`Appendix A`). -/
noncomputable def mvDetNorm3D {p q : ℕ} (x : CliffordAlgebra (realCliffordForm p q)) : ℝ :=
  |mvDetReal x| ^ (1 / 4 : ℝ)
theorem mvDetNorm3D_def {p q : ℕ} (x : CliffordAlgebra (realCliffordForm p q)) :
    mvDetNorm3D x = |mvDetReal x| ^ (1 / 4 : ℝ) := by unfold mvDetNorm3D; rfl
theorem mvDetReal_cl30_nonneg (x : CliffordAlgebra (realCliffordForm 3 0)) : 0 ≤ mvDetReal x := by
  rw [eq_mkMV 3 0 rfl x, mvDetReal_mkMV]; simp only [sigWeight_30]; positivity
theorem mvDetReal_smul (p q : ℕ) (hpq : p + q = 3) (r : ℝ)
    (x : CliffordAlgebra (realCliffordForm p q)) : mvDetReal (r • x) = r ^ 4 * mvDetReal x := by
  rw [eq_mkMV p q hpq x, mkMV_smul, mvDetReal_mkMV, mvDetReal_mkMV]
  generalize sigWeight₀ p q hpq = s₁; generalize sigWeight₁ p q hpq = s₂
  generalize sigWeight₂ p q hpq = s₃; ring
theorem mvDetReal_pow (p q : ℕ) (hpq : p + q = 3)
    (x : CliffordAlgebra (realCliffordForm p q)) (n : ℕ) :
    mvDetReal (x ^ n) = mvDetReal x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← mkMV_one p q hpq, mvDetReal_mkMV]; simp
  | succ n ih => rw [pow_succ, pow_succ, mvDetReal_mul p q hpq, ih]
/-- Exact determinant `Det(A') = 71129` (`Appendix A`). -/
theorem mvDetReal_mvAPrime0 : mvDetReal mvAPrime0 = 71129 := by
  rw [mvAPrime0_def, mvDetReal_mkMV, sigWeight_30.1, sigWeight_30.2.1, sigWeight_30.2.2]; norm_num
/-- Determinant norm bracket `16^4 < 71129 < 17^4` and `16 < 71129^(1/4) < 17`. -/
theorem detNorm_mvAPrime0_bounds :
    16 ^ 4 < (71129 : ℝ) ∧ (71129 : ℝ) < 17 ^ 4 ∧ 16 < (71129 : ℝ) ^ (1 / 4 : ℝ) ∧
      (71129 : ℝ) ^ (1 / 4 : ℝ) < 17 ∧
      16 < mvDetNorm3D mvAPrime0 ∧ mvDetNorm3D mvAPrime0 < 17 := by
  have hrt : ∀ x : ℝ, 0 ≤ x → (x ^ 4) ^ (1 / 4 : ℝ) = x := fun x hx => by
    rw [← Real.rpow_natCast x 4, ← Real.rpow_mul hx]; norm_num
  have hr1 : 16 < (71129 : ℝ) ^ (1 / 4 : ℝ) := (hrt 16 (by positivity)).symm ▸
    Real.rpow_lt_rpow (by positivity) (by norm_num : (16 : ℝ) ^ 4 < 71129) (by positivity)
  have hr2 : (71129 : ℝ) ^ (1 / 4 : ℝ) < 17 := (hrt 17 (by positivity)).symm ▸
    Real.rpow_lt_rpow (by positivity) (by norm_num : (71129 : ℝ) < 17 ^ 4) (by positivity)
  rw [mvDetNorm3D_def, mvDetReal_mvAPrime0, abs_of_pos (by positivity)]
  exact ⟨by norm_num, by norm_num, hr1, hr2, hr1, hr2⟩
theorem mvDetReal_mvADoublePrime : mvDetReal mvADoublePrime = 71129 / 83521 := by
  rw [mvADoublePrime_def, mvDetReal_smul 3 0 rfl, mvDetReal_mvAPrime0]; norm_num
theorem mvDetReal_mvADoublePrime_bounds :
    0 < mvDetReal mvADoublePrime ∧ mvDetReal mvADoublePrime < 1 := by
  rw [mvDetReal_mvADoublePrime]; constructor <;> norm_num
theorem mvDetReal_mvADoublePrime_pow (n : ℕ) :
    mvDetReal (mvADoublePrime ^ n) = (71129 / 83521 : ℝ) ^ n := by
  rw [mvDetReal_pow 3 0 rfl, mvDetReal_mvADoublePrime]
theorem mvDetReal_mvADoublePrime_pow_strictAnti :
    StrictAnti fun n : ℕ => mvDetReal (mvADoublePrime ^ n) := fun _ _ hmn => by
  simpa [mvDetReal_mvADoublePrime_pow] using
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hmn
theorem tendsto_mvDetReal_mvADoublePrime_pow :
    Filter.Tendsto (fun n : ℕ => mvDetReal (mvADoublePrime ^ n)) Filter.atTop (nhds 0) := by
  simp only [mvDetReal_mvADoublePrime_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-! ### 3. Clifford Norm Bounds in `Cl(3, 0)` and Powers of `A''` -/

private lemma mkMV_eq_basis_sum (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    let b := CliffordAlgebra.basis (realCliffordForm 3 0) (Pi.basisFun ℝ (Fin 3))
    mkMV 3 0 rfl a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ = a₀ • b ∅ + a₁ • b {0} + a₂ • b {1} +
      a₃ • b {2} + a₁₂ • b {0, 1} + a₁₃ • b {0, 2} + a₂₃ • b {1, 2} + a₁₂₃ • b {0, 1, 2} := by
  let b₀ := Pi.basisFun ℝ (Fin 3); have ho := isOrthoᵢ_associated_realCliffordForm 3 0
  have hv (i : Fin 3) : basisVec 3 0 rfl i = ι (realCliffordForm 3 0) (b₀ i) := by
    rw [basisVec_def]; simp [b₀, Pi.basisFun_apply]
  have hp {i j : Fin 3} (hij : i < j) : basisVec 3 0 rfl i * basisVec 3 0 rfl j =
      CliffordAlgebra.basis (realCliffordForm 3 0) b₀ {i, j} := by
    rw [hv, hv, ← CliffordAlgebra.basis_singleton b₀ j,
      ← CliffordAlgebra.basis_insert_of_forall_lt ho (by simpa)]
  rw [mkMV_def, Algebra.algebraMap_eq_smul_one,
    ← CliffordAlgebra.basis_empty (Q := realCliffordForm 3 0) b₀, e₁₂_def, e₁₃_def, e₂₃_def,
    pseudoscalarI_def, mul_assoc, e₁_def, e₂_def, e₃_def, hp (by decide), hp (by decide),
    hp (by decide), hv 0, ← CliffordAlgebra.basis_insert_of_forall_lt ho (by simp),
    ← CliffordAlgebra.basis_singleton b₀ 0, hv 1, hv 2, ← CliffordAlgebra.basis_singleton b₀ 1,
    ← CliffordAlgebra.basis_singleton b₀ 2]

private lemma norm_basis_30_le_one (s : Finset (Fin (3 + 0))) :
    ‖CliffordAlgebra.basis (realCliffordForm 3 0) (Pi.basisFun ℝ (Fin (3 + 0))) s‖ ≤ 1 := by
  rw [CliffordAlgebra.norm_def, Matrix.linfty_opNorm_def, NNReal.coe_le_one]
  refine Finset.sup_le fun i _ => ?_
  set b := CliffordAlgebra.basis (realCliffordForm 3 0) (Pi.basisFun ℝ (Fin (3 + 0)))
  have hQ : ∀ k : Fin (3 + 0), realCliffordForm 3 0 (Pi.basisFun ℝ (Fin (3 + 0)) k) = 1 ∨
      realCliffordForm 3 0 (Pi.basisFun ℝ (Fin (3 + 0)) k) = -1 := fun k => by simp
  refine (Finset.sum_le_sum fun t _ => ?_).trans (by simp : (∑ t : Finset (Fin (3 + 0)),
      if t = symmDiff s i then (1 : ℝ≥0) else 0) ≤ 1)
  have heq : (symmDiff s t = i) ↔ (t = symmDiff s i) :=
    ⟨fun h => by subst h; simp, fun h => by subst h; simp⟩
  rcases CliffordAlgebra.basis_mul_basis_eq_or (isOrthoᵢ_associated_realCliffordForm 3 0) hQ s t
    with hm | hm <;> rw [Algebra.leftMulMatrix_eq_repr_mul, hm]
  · rw [b.repr_self, Finsupp.single_apply]; simp only [heq]; split_ifs <;> simp
  · rw [map_neg, b.repr_self, Finsupp.coe_neg, Pi.neg_apply, nnNorm_neg,
      Finsupp.single_apply]; simp only [heq]; split_ifs <;> simp

/-- Triangle-inequality bound on the Clifford operator norm of `mkMV` in `Cl(3, 0)`. -/
theorem norm_mkMV_30_le (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    ‖mkMV 3 0 rfl a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃‖ ≤
      |a₀| + |a₁| + |a₂| + |a₃| + |a₁₂| + |a₁₃| + |a₂₃| + |a₁₂₃| := by
  have hb : ∀ (c : ℝ) (s : Finset (Fin 3)),
      ‖c • CliffordAlgebra.basis (realCliffordForm 3 0) (Pi.basisFun ℝ (Fin 3)) s‖ ≤ |c| :=
    fun c s => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (norm_basis_30_le_one s)
  have ha : ∀ u v : CliffordAlgebra (realCliffordForm 3 0), ∀ {a b : ℝ}, ‖u‖ ≤ a → ‖v‖ ≤ b →
      ‖u + v‖ ≤ a + b := fun _ _ _ _ hu hv => (norm_add_le _ _).trans (add_le_add hu hv)
  rw [mkMV_eq_basis_sum]
  refine ha _ _ (ha _ _ (ha _ _ (ha _ _ (ha _ _ (ha _ _ (ha _ _ (hb _ _) (hb _ _)) (hb _ _))
    (hb _ _)) (hb _ _)) (hb _ _)) (hb _ _)) (hb _ _)

private lemma mvAPrime0_sq :
    mvAPrime0 ^ 2 = mkMV 3 0 rfl (-227) (-64) (-48) 40 120 96 (-80) (-204) := by
  rw [sq, mvAPrime0_def, mkMV_mul, sigWeight_30.1, sigWeight_30.2.1, sigWeight_30.2.2]; norm_num
private lemma mvAPrime0_cube :
    mvAPrime0 ^ 3 = mkMV 3 0 rfl (-4916) (-2639) (-3093) 3815 (-930) (-1239) 1775 532 := by
  rw [pow_succ, mvAPrime0_sq, mvAPrime0_def, mkMV_mul, sigWeight_30.1, sigWeight_30.2.1,
    sigWeight_30.2.2]; norm_num
private lemma mvAPrime0_pow_four : mvAPrime0 ^ 4 =
    mkMV 3 0 rfl (-12103) (-3584) (-17376) 30800 (-70800) (-63168) 62432 121672 := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, mvAPrime0_sq, mkMV_mul, sigWeight_30.1,
    sigWeight_30.2.1, sigWeight_30.2.2]; norm_num
private lemma mvAPrime0_pow_six : mvAPrime0 ^ 6 = mkMV 3 0 rfl 49418581 24058048 29092080
    (-36519560) 13202920 15472800 (-20259696) (-29359428) := by
  rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add, mvAPrime0_pow_four, mvAPrime0_sq, mkMV_mul,
    sigWeight_30.1, sigWeight_30.2.1, sigWeight_30.2.2]; norm_num
private lemma norm_mvADoublePrime_pow_mkMV {k : ℕ} {B a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ}
    (hk : mvAPrime0 ^ k = mkMV 3 0 rfl a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃)
    (hb : |a₀| + |a₁| + |a₂| + |a₃| + |a₁₂| + |a₁₃| + |a₂₃| + |a₁₂₃| ≤ B) :
    ‖mvADoublePrime ^ k‖ ≤ B / 17 ^ k := by
  rw [mvADoublePrime_def, smul_pow, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    one_div, inv_pow, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (hk ▸ (norm_mkMV_30_le _ _ _ _ _ _ _ _).trans hb)
    (by positivity)
theorem norm_mvADoublePrime_le : ‖mvADoublePrime‖ ≤ 45 / 17 := by
  have h := norm_mvADoublePrime_pow_mkMV (k := 1) (B := 45) (by rw [pow_one, mvAPrime0_def])
    (by norm_num); norm_num at h; exact h
theorem norm_mvADoublePrime_sq_le : ‖mvADoublePrime ^ 2‖ ≤ 879 / 289 := by
  have h := norm_mvADoublePrime_pow_mkMV mvAPrime0_sq (B := 879) (by norm_num)
  norm_num at h; exact h
theorem norm_mvADoublePrime_cube_le : ‖mvADoublePrime ^ 3‖ ≤ 18939 / 4913 := by
  have h := norm_mvADoublePrime_pow_mkMV mvAPrime0_cube (B := 18939) (by norm_num)
  norm_num at h; exact h
theorem norm_mvADoublePrime_pow_four_le : ‖mvADoublePrime ^ 4‖ ≤ 381935 / 83521 := by
  have h := norm_mvADoublePrime_pow_mkMV mvAPrime0_pow_four (B := 381935) (by norm_num)
  norm_num at h; exact h

/-! ### 4. Finite Taylor Series Truncations and Remainder Norm Bounds (`L1125–1258`) -/

/-- Partial Taylor polynomial `∑_{k < n} c_k A^k` of degree `< n` (`Appendix A`). -/
def taylorSeriesMV {𝕜 E : Type*} [Semiring 𝕜] [Ring E] [Module 𝕜 E] (n : ℕ) (c : ℕ → 𝕜)
    (A : E) : E := ∑ k ∈ Finset.range n, c k • A ^ k
theorem taylorSeriesMV_def {𝕜 E : Type*} [Semiring 𝕜] [Ring E] [Module 𝕜 E] (n : ℕ) (c : ℕ → 𝕜)
    (A : E) : taylorSeriesMV n c A = ∑ k ∈ Finset.range n, c k • A ^ k := by
  unfold taylorSeriesMV; rfl
@[simp] theorem taylorSeriesMV_zero {𝕜 E : Type*} [Semiring 𝕜] [Ring E] [Module 𝕜 E]
    (c : ℕ → 𝕜) (A : E) : taylorSeriesMV 0 c A = 0 := by
  rw [taylorSeriesMV_def, Finset.range_zero, Finset.sum_empty]
theorem taylorSeriesMV_succ {𝕜 E : Type*} [Semiring 𝕜] [Ring E] [Module 𝕜 E] (n : ℕ) (c : ℕ → 𝕜)
    (A : E) : taylorSeriesMV (n + 1) c A = taylorSeriesMV n c A + c n • A ^ n := by
  rw [taylorSeriesMV_def, Finset.sum_range_succ, taylorSeriesMV_def]
private lemma taylor7_eq {p q : ℕ} (c : ℕ → ℝ) (A : CliffordAlgebra (realCliffordForm p q)) :
    taylorSeriesMV 7 c A = c 0 • 1 + c 1 • A + c 2 • A ^ 2 + c 3 • A ^ 3 +
      c 4 • A ^ 4 + c 5 • A ^ 5 + c 6 • A ^ 6 := by
  rw [taylorSeriesMV_def]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, pow_zero, pow_one]
/-- Degree-`≤ 6` Taylor truncation `sinh_6 A` (`Appendix A`). -/
noncomputable def gaSinh6 {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :=
  taylorSeriesMV 7 (gaSinhCoeff ℝ) A
theorem gaSinh6_def {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    gaSinh6 A = taylorSeriesMV 7 (gaSinhCoeff ℝ) A := by unfold gaSinh6; rfl
theorem gaSinh6_eq {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    gaSinh6 A = A + (1 / 6 : ℝ) • A ^ 3 + (1 / 120 : ℝ) • A ^ 5 := by
  rw [gaSinh6_def, taylor7_eq]; simp only [gaSinhCoeff_def]; norm_num
/-- Degree-`≤ 6` Taylor truncation `cosh_6 A` (`Appendix A`). -/
noncomputable def gaCosh6 {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :=
  taylorSeriesMV 7 (gaCoshCoeff ℝ) A
theorem gaCosh6_def {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    gaCosh6 A = taylorSeriesMV 7 (gaCoshCoeff ℝ) A := by unfold gaCosh6; rfl
theorem gaCosh6_eq {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    gaCosh6 A = 1 + (1 / 2 : ℝ) • A ^ 2 + (1 / 24 : ℝ) • A ^ 4 + (1 / 720 : ℝ) • A ^ 6 := by
  rw [gaCosh6_def, taylor7_eq]; simp only [gaCoshCoeff_def]; norm_num
/-- Degree-`≤ 6` Taylor truncation `sin_6 A` (`Appendix A`). -/
noncomputable def gaSin6 {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :=
  taylorSeriesMV 7 (gaSinCoeff ℝ) A
theorem gaSin6_def {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    gaSin6 A = taylorSeriesMV 7 (gaSinCoeff ℝ) A := by unfold gaSin6; rfl
theorem gaSin6_eq {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    gaSin6 A = A - (1 / 6 : ℝ) • A ^ 3 + (1 / 120 : ℝ) • A ^ 5 := by
  rw [gaSin6_def, taylor7_eq]; simp only [gaSinCoeff_def]; norm_num; module
/-- Degree-`≤ 6` Taylor truncation `cos_6 A` (`Appendix A`). -/
noncomputable def gaCos6 {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :=
  taylorSeriesMV 7 (gaCosCoeff ℝ) A
theorem gaCos6_def {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    gaCos6 A = taylorSeriesMV 7 (gaCosCoeff ℝ) A := by unfold gaCos6; rfl
theorem gaCos6_eq {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    gaCos6 A = 1 - (1 / 2 : ℝ) • A ^ 2 + (1 / 24 : ℝ) • A ^ 4 - (1 / 720 : ℝ) • A ^ 6 := by
  rw [gaCos6_def, taylor7_eq]; simp only [gaCosCoeff_def]; norm_num; module
/-- Degree-`≤ 6` Taylor truncation `tanh_6 A = A - (1/3) A^3 + (2/15) A^5` (`Appendix A`). -/
noncomputable def gaTanh6 {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :=
  A - (1 / 3 : ℝ) • A ^ 3 + (2 / 15 : ℝ) • A ^ 5
theorem gaTanh6_def {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    gaTanh6 A = A - (1 / 3 : ℝ) • A ^ 3 + (2 / 15 : ℝ) • A ^ 5 := by unfold gaTanh6; rfl
/-- Degree-`≤ 6` Taylor truncation `tan_6 A = A + (1/3) A^3 + (2/15) A^5` (`Appendix A`). -/
noncomputable def gaTan6 {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :=
  A + (1 / 3 : ℝ) • A ^ 3 + (2 / 15 : ℝ) • A ^ 5
theorem gaTan6_def {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    gaTan6 A = A + (1 / 3 : ℝ) • A ^ 3 + (2 / 15 : ℝ) • A ^ 5 := by unfold gaTan6; rfl

theorem norm_ofScalarsSum_sub_taylorSeriesMV_le {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    [CompleteSpace E] (N : ℕ) (c : ℕ → ℝ) (A : E) {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hc : ∀ m : ℕ, ‖c (N + m) • A ^ (N + m)‖ ≤ C * r ^ m) :
    ‖FormalMultilinearSeries.ofScalarsSum c A - taylorSeriesMV N c A‖ ≤ C * (1 - r)⁻¹ := by
  have htail : Summable fun m : ℕ => ‖c (m + N) • A ^ (m + N)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => by
      simpa [add_comm m N] using hc m) ((summable_geometric_of_lt_one hr0 hr1).mul_left C)
  have hsum_norm : Summable fun n : ℕ => ‖c n • A ^ n‖ := (summable_nat_add_iff N).mp htail
  have hsplit := hsum_norm.of_norm.sum_add_tsum_nat_add N
  rw [← FormalMultilinearSeries.ofScalars_sum_eq, ← taylorSeriesMV_def] at hsplit
  rw [← eq_sub_iff_add_eq'.mpr hsplit, ← tsum_geometric_of_lt_one hr0 hr1, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm htail).trans (htail.tsum_le_tsum
    (fun m => by simpa [add_comm m N] using hc m)
    ((summable_geometric_of_lt_one hr0 hr1).mul_left C))

private lemma factorial_add_ge (N m : ℕ) : (N ! : ℝ) * (N + 1 : ℝ) ^ m ≤ ((N + m)! : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, ← mul_assoc, ← add_assoc, Nat.factorial_succ, Nat.cast_mul,
        mul_comm _ ((N + m)! : ℝ)]
      exact mul_le_mul ih (by exact_mod_cast (by omega : N + 1 ≤ N + m + 1)) (by positivity)
        (by positivity)

private lemma norm_mvADoublePrime_tail (k : ℕ) {B : ℝ} (hk : ‖mvADoublePrime ^ k‖ ≤ B)
    (hB : 0 ≤ B) (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ (n ! : ℝ)⁻¹)
    (hr : (45 / 17 : ℝ) / (4 + k + 1 : ℝ) < 1) :
    ‖FormalMultilinearSeries.ofScalarsSum c mvADoublePrime -
      taylorSeriesMV (4 + k) c mvADoublePrime‖ ≤
      ((381935 / 83521) * B / ((4 + k)! : ℝ)) * (1 - (45 / 17 : ℝ) / (4 + k + 1 : ℝ))⁻¹ := by
  refine norm_ofScalarsSum_sub_taylorSeriesMV_le (4 + k) c mvADoublePrime (by positivity) hr
    fun m => ?_
  rw [norm_smul, Real.norm_eq_abs, pow_add, pow_add]
  have hpow : ‖mvADoublePrime ^ 4 * mvADoublePrime ^ k * mvADoublePrime ^ m‖ ≤
      (381935 / 83521) * B * (45 / 17) ^ m := (norm_mul_le _ _).trans (mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul norm_mvADoublePrime_pow_four_le hk (norm_nonneg _)
      (by positivity))) ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _)
      norm_mvADoublePrime_le m)) (norm_nonneg _) (by positivity))
  have hge := factorial_add_ge (4 + k) m; push_cast at hge
  have hcoeff : |c (4 + k + m)| ≤ ((4 + k)! : ℝ)⁻¹ * (4 + k + 1 : ℝ)⁻¹ ^ m :=
    (hc _).trans (by rw [inv_pow, ← mul_inv]; exact inv_anti₀ (by positivity) hge)
  calc |c (4 + k + m)| * ‖mvADoublePrime ^ 4 * mvADoublePrime ^ k * mvADoublePrime ^ m‖
      ≤ (((4 + k)! : ℝ)⁻¹ * (4 + k + 1 : ℝ)⁻¹ ^ m) * ((381935 / 83521) * B * (45 / 17) ^ m) :=
        mul_le_mul hcoeff hpow (norm_nonneg _) (by positivity)
    _ = ((381935 / 83521) * B / ((4 + k)! : ℝ)) * ((45 / 17 : ℝ) / (4 + k + 1 : ℝ)) ^ m := by
        simp only [div_eq_mul_inv, mul_pow]; ring

private lemma mvADoublePrime_tail7 (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ (n ! : ℝ)⁻¹) :
    ‖FormalMultilinearSeries.ofScalarsSum c mvADoublePrime -
      taylorSeriesMV 7 c mvADoublePrime‖ < 1 / 100 :=
  (norm_mvADoublePrime_tail 3 norm_mvADoublePrime_cube_le (by norm_num) c hc
    (by norm_num)).trans_lt (by norm_num)
private lemma mvADoublePrime_tail8 (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ (n ! : ℝ)⁻¹) (hc7 : c 7 = 0) :
    ‖FormalMultilinearSeries.ofScalarsSum c mvADoublePrime -
      taylorSeriesMV 7 c mvADoublePrime‖ < 1 / 1000 := by
  rw [show taylorSeriesMV 7 c mvADoublePrime = taylorSeriesMV 8 c mvADoublePrime by
    symm; rw [taylorSeriesMV_succ]; simp [hc7]]
  exact (norm_mvADoublePrime_tail 4 norm_mvADoublePrime_pow_four_le (by norm_num) c hc
    (by norm_num)).trans_lt (by norm_num)

private lemma exp_mvADoublePrime_eq :
    NormedSpace.exp mvADoublePrime =
      FormalMultilinearSeries.ofScalarsSum (fun n : ℕ => (n !⁻¹ : ℝ)) mvADoublePrime := by
  have : CompleteSpace (CliffordAlgebra (realCliffordForm 3 0)) := FiniteDimensional.completeSpace ℝ
    _
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  exact (NormedSpace.exp_series_hasSum_exp' mvADoublePrime).tsum_eq.symm
theorem norm_exp_sub_taylorSeries7_mvADoublePrime :
    ‖NormedSpace.exp mvADoublePrime -
      taylorSeriesMV 7 (fun n : ℕ => (n !⁻¹ : ℝ)) mvADoublePrime‖ < 1 / 100 :=
  exp_mvADoublePrime_eq ▸ mvADoublePrime_tail7 _ fun _ => by rw [abs_of_nonneg (by positivity)]
theorem norm_gaSinh_sub_gaSinh6_mvADoublePrime :
    ‖gaSinh mvADoublePrime - gaSinh6 mvADoublePrime‖ < 1 / 100 :=
  (gaSinh_eq_ofScalarsSum _).symm ▸ (gaSinh6_def _).symm ▸
    mvADoublePrime_tail7 _ fun _ => by rw [gaSinhCoeff_def]; split_ifs <;> simp [abs_of_nonneg]
theorem norm_gaSin_sub_gaSin6_mvADoublePrime :
    ‖gaSin 3 0 rfl mvADoublePrime - gaSin6 mvADoublePrime‖ < 1 / 100 :=
  (gaSin_eq_ofScalarsSum rfl (Or.inl ⟨rfl, rfl⟩) _).symm ▸ (gaSin6_def _).symm ▸
    mvADoublePrime_tail7 _ fun _ => by rw [gaSinCoeff_def]; split_ifs <;> simp [abs_of_nonneg]
theorem norm_gaCosh_sub_gaCosh6_mvADoublePrime :
    ‖gaCosh mvADoublePrime - gaCosh6 mvADoublePrime‖ < 1 / 1000 :=
  (gaCosh_eq_ofScalarsSum _).symm ▸ (gaCosh6_def _).symm ▸ mvADoublePrime_tail8 _
    (fun _ => by rw [gaCoshCoeff_def]; split_ifs <;> simp [abs_of_nonneg])
    (by simp [gaCoshCoeff_def])
theorem norm_gaCos_sub_gaCos6_mvADoublePrime :
    ‖gaCos 3 0 rfl mvADoublePrime - gaCos6 mvADoublePrime‖ < 1 / 1000 :=
  (gaCos_eq_ofScalarsSum rfl (Or.inl ⟨rfl, rfl⟩) _).symm ▸ (gaCos6_def _).symm ▸
    mvADoublePrime_tail8 _ (fun _ => by rw [gaCosCoeff_def]; split_ifs <;> simp [abs_of_nonneg])
    (by simp [gaCosCoeff_def])

/-! ### 5. Invertibility of `cosh A''`, `cos A''` and Pairwise Commutativity -/

private lemma abs_mkMV_coords_le_norm (d₀ d₁ d₂ d₃ d₁₂ d₁₃ d₂₃ d₁₂₃ : ℝ) :
    let z := mkMV 3 0 rfl d₀ d₁ d₂ d₃ d₁₂ d₁₃ d₂₃ d₁₂₃
    |d₀| ≤ ‖z‖ ∧ |d₁| ≤ ‖z‖ ∧ |d₂| ≤ ‖z‖ ∧ |d₃| ≤ ‖z‖ ∧
      |d₁₂| ≤ ‖z‖ ∧ |d₁₃| ≤ ‖z‖ ∧ |d₂₃| ≤ ‖z‖ ∧ |d₁₂₃| ≤ ‖z‖ := by
  intro z
  have pick : ∀ s : Finset (Fin 3), ∀ d,
      (CliffordAlgebra.basis (realCliffordForm 3 0) (Pi.basisFun ℝ (Fin 3))).repr z s = d →
      |d| ≤ ‖z‖ := fun s d hd => hd ▸ by
    let b := CliffordAlgebra.basis (realCliffordForm 3 0) (Pi.basisFun ℝ (Fin 3))
    rw [CliffordAlgebra.norm_def, Matrix.linfty_opNorm_def, ← Real.norm_eq_abs, ← coe_nnNorm]
    refine NNReal.coe_le_coe.mpr ?_
    rw [show ‖b.repr z s‖₊ = ‖Algebra.leftMulMatrix b z s ∅‖₊ by
      rw [Algebra.leftMulMatrix_eq_repr_mul, CliffordAlgebra.basis_empty, mul_one]]
    exact (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ ∅)).trans
      (Finset.le_sup (f := fun i => ∑ j, ‖Algebra.leftMulMatrix b z i j‖₊) (Finset.mem_univ s))
  refine ⟨pick ∅ _ ?_, pick {0} _ ?_, pick {1} _ ?_, pick {2} _ ?_, pick {0, 1} _ ?_,
    pick {0, 2} _ ?_, pick {1, 2} _ ?_, pick {0, 1, 2} _ ?_⟩ <;>
    · simp only [z, mkMV_eq_basis_sum, map_add, map_smul, Module.Basis.repr_self,
        Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply]
      simp [Finset.ext_iff, Fin.forall_fin_succ]

private lemma mkMV_neg_30 (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    -mkMV 3 0 rfl a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ =
      mkMV 3 0 rfl (-a₀) (-a₁) (-a₂) (-a₃) (-a₁₂) (-a₁₃) (-a₂₃) (-a₁₂₃) := by
  rw [← neg_one_smul ℝ, mkMV_smul]; simp
theorem gaCosh6_mvADoublePrime :
    gaCosh6 mvADoublePrime = mkMV 3 0 rfl (10498199131 / 17379049680) (-120708692 / 1086190605)
      (-6520003 / 72412707) (35830471 / 434476242) (75186853 / 434476242) (3269850 / 24137569)
      (-39257897 / 362063535) (-425687119 / 1448254140) := by
  rw [gaCosh6_eq, mvADoublePrime_def, smul_pow, smul_pow, smul_pow, mvAPrime0_sq,
    mvAPrime0_pow_four, mvAPrime0_pow_six, ← mkMV_one 3 0 rfl]
  simp only [mkMV_smul, mkMV_add]; congr 1 <;> norm_num
theorem gaCos6_mvADoublePrime :
    gaCos6 mvADoublePrime = mkMV 3 0 rfl (24050034209 / 17379049680) (116824532 / 1086190605)
      (5264587 / 72412707) (-22478671 / 434476242) (-105878653 / 434476242) (-4791146 / 24137569)
      (20603819 / 120687845) (200501053 / 482751380) := by
  rw [gaCos6_eq, mvADoublePrime_def, smul_pow, smul_pow, smul_pow, mvAPrime0_sq,
    mvAPrime0_pow_four, mvAPrime0_pow_six, ← mkMV_one 3 0 rfl]
  simp only [sub_eq_add_neg, mkMV_smul, mkMV_neg_30, mkMV_add]; congr 1 <;> norm_num

private lemma mvDetReal_cl30_ne_zero_of_near {x : CliffordAlgebra (realCliffordForm 3 0)}
    {b₀ b₁ b₂ b₃ b₁₂ b₁₃ b₂₃ b₁₂₃ : ℝ}
    (hnorm : ‖x - mkMV 3 0 rfl b₀ b₁ b₂ b₃ b₁₂ b₁₃ b₂₃ b₁₂₃‖ < 1 / 1000)
    (hb : |b₀| ≤ 2 ∧ |b₁| ≤ 2 ∧ |b₂| ≤ 2 ∧ |b₃| ≤ 2 ∧
      |b₁₂| ≤ 2 ∧ |b₁₃| ≤ 2 ∧ |b₂₃| ≤ 2 ∧ |b₁₂₃| ≤ 2)
    (hS : 1 / 25 < b₀ ^ 2 - b₁ ^ 2 - b₂ ^ 2 - b₃ ^ 2 + b₁₂ ^ 2 + b₁₃ ^ 2 + b₂₃ ^ 2 - b₁₂₃ ^ 2) :
    mvDetReal x ≠ 0 := by
  set a₀ := coeff₀ 3 0 x; set a₁ := coeff₁ 3 0 rfl x; set a₂ := coeff₂ 3 0 rfl x
  set a₃ := coeff₃ 3 0 rfl x; set a₁₂ := coeff₁₂ 3 0 rfl x; set a₁₃ := coeff₁₃ 3 0 rfl x
  set a₂₃ := coeff₂₃ 3 0 rfl x; set a₁₂₃ := coeff₁₂₃ 3 0 rfl x
  rw [show x - mkMV 3 0 rfl b₀ b₁ b₂ b₃ b₁₂ b₁₃ b₂₃ b₁₂₃ = mkMV 3 0 rfl (a₀ - b₀) (a₁ - b₁)
      (a₂ - b₂) (a₃ - b₃) (a₁₂ - b₁₂) (a₁₃ - b₁₃) (a₂₃ - b₂₃) (a₁₂₃ - b₁₂₃) by
    nth_rw 1 [eq_mkMV 3 0 rfl x]; rw [sub_eq_add_neg, mkMV_neg_30, mkMV_add]; rfl] at hnorm
  obtain ⟨d₀, d₁, d₂, d₃, d₁₂, d₁₃, d₂₃, d₁₂₃⟩ := abs_mkMV_coords_le_norm (a₀ - b₀) (a₁ - b₁)
    (a₂ - b₂) (a₃ - b₃) (a₁₂ - b₁₂) (a₁₃ - b₁₃) (a₂₃ - b₂₃) (a₁₂₃ - b₁₂₃)
  have hsq : ∀ {a b : ℝ}, |a - b| < 1 / 1000 → |b| ≤ 2 →
      -(1 / 200) < a ^ 2 - b ^ 2 ∧ a ^ 2 - b ^ 2 < 1 / 200 := fun hab hb2 => by
    rcases abs_lt.mp hab with ⟨_, _⟩; rcases abs_le.mp hb2 with ⟨_, _⟩
    exact ⟨by nlinarith, by nlinarith⟩
  have hpos : 0 < a₀ ^ 2 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2 + a₁₂ ^ 2 + a₁₃ ^ 2 + a₂₃ ^ 2 - a₁₂₃ ^ 2 := by
    linarith [(hsq (d₀.trans_lt hnorm) hb.1).1, (hsq (d₁.trans_lt hnorm) hb.2.1).2,
      (hsq (d₂.trans_lt hnorm) hb.2.2.1).2, (hsq (d₃.trans_lt hnorm) hb.2.2.2.1).2,
      (hsq (d₁₂.trans_lt hnorm) hb.2.2.2.2.1).1, (hsq (d₁₃.trans_lt hnorm) hb.2.2.2.2.2.1).1,
      (hsq (d₂₃.trans_lt hnorm) hb.2.2.2.2.2.2.1).1,
      (hsq (d₁₂₃.trans_lt hnorm) hb.2.2.2.2.2.2.2).2]
  rw [eq_mkMV 3 0 rfl x, mvDetReal_mkMV]; simp only [sigWeight_30, one_mul, mul_one]
  change (a₀ ^ 2 - a₁ ^ 2 - a₂ ^ 2 - a₃ ^ 2 + a₁₂ ^ 2 + a₁₃ ^ 2 + a₂₃ ^ 2 - a₁₂₃ ^ 2) ^ 2 +
    4 * (a₀ * a₁₂₃ - a₃ * a₁₂ + a₂ * a₁₃ - a₁ * a₂₃) ^ 2 ≠ 0; positivity

theorem mvDetReal_gaCosh_mvADoublePrime_ne_zero : mvDetReal (gaCosh mvADoublePrime) ≠ 0 := by
  have h := norm_gaCosh_sub_gaCosh6_mvADoublePrime; rw [gaCosh6_mvADoublePrime] at h
  exact mvDetReal_cl30_ne_zero_of_near h (by norm_num) (by norm_num)
theorem mvDetReal_gaCos_mvADoublePrime_ne_zero :
    mvDetReal (gaCos 3 0 rfl mvADoublePrime) ≠ 0 := by
  have h := norm_gaCos_sub_gaCos6_mvADoublePrime; rw [gaCos6_mvADoublePrime] at h
  exact mvDetReal_cl30_ne_zero_of_near h (by norm_num) (by norm_num)
theorem gaTanh_mul_gaCosh_mvADoublePrime :
    gaTanh mvADoublePrime * gaCosh mvADoublePrime = gaSinh mvADoublePrime :=
  gaTanh_mul_gaCosh rfl mvDetReal_gaCosh_mvADoublePrime_ne_zero
theorem gaTan_mul_gaCos_mvADoublePrime :
    gaTan 3 0 rfl mvADoublePrime * gaCos 3 0 rfl mvADoublePrime = gaSin 3 0 rfl mvADoublePrime :=
  gaTan_mul_gaCos rfl mvDetReal_gaCos_mvADoublePrime_ne_zero

/-- Pairwise commutativity of all exact GA hyperbolic/trigonometric functions, `exp`, and degree-6
Taylor truncations evaluated at `mvADoublePrime` (`Appendix A`). -/
theorem commute_ga_functions_appendix :
    let A := mvADoublePrime
    let fs : List (CliffordAlgebra (realCliffordForm 3 0)) :=
      [gaSinh A, gaCosh A, gaTanh A, gaSin 3 0 rfl A, gaCos 3 0 rfl A, gaTan 3 0 rfl A,
       NormedSpace.exp A, gaSinh6 A, gaCosh6 A, gaTanh6 A, gaSin6 A, gaCos6 A, gaTan6 A]
    ∀ x ∈ fs, ∀ y ∈ fs, Commute x y := by
  intro A fs x hx y hy; let u : ℕ → ℝ := fun n => if n = 0 then 1 else 0
  have hu : FormalMultilinearSeries.ofScalarsSum u A = 1 := by
    rw [FormalMultilinearSeries.ofScalars_sum_eq, tsum_eq_single 0] <;>
      [simp [u]; exact fun _ hn => by simp [u, hn]]
  have hud : mvDetReal (FormalMultilinearSeries.ofScalarsSum u A) ≠ 0 := by
    rw [hu, ← mkMV_one 3 0 rfl, mvDetReal_mkMV]; simp [sigWeight_30]
  have hi1 : mvInv (FormalMultilinearSeries.ofScalarsSum u A) = 1 := by
    simpa [hu] using mul_mvInv 3 0 rfl hud
  have ht : ∀ c : ℕ → ℝ, taylorSeriesMV 7 c A =
      FormalMultilinearSeries.ofScalarsSum (fun n => if n < 7 then c n else 0) A := fun c => by
    rw [taylorSeriesMV_def, FormalMultilinearSeries.ofScalars_sum_eq,
      tsum_eq_sum (s := Finset.range 7) fun n hn => by simp [Finset.mem_range.not.mp hn]]
    exact Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
  have hform : ∀ z ∈ fs, ∃ c d : ℕ → ℝ, mvDetReal (FormalMultilinearSeries.ofScalarsSum d A) ≠ 0 ∧
      z = FormalMultilinearSeries.ofScalarsSum c A *
        mvInv (FormalMultilinearSeries.ofScalarsSum d A) := by
    intro z hz; simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, u, hud, by rw [gaSinh_eq_ofScalarsSum, hi1, mul_one]⟩
    · exact ⟨_, u, hud, by rw [gaCosh_eq_ofScalarsSum, hi1, mul_one]⟩
    · exact ⟨_, _, gaCosh_eq_ofScalarsSum _ ▸ mvDetReal_gaCosh_mvADoublePrime_ne_zero,
        by rw [gaTanh_def, gaSinh_eq_ofScalarsSum, gaCosh_eq_ofScalarsSum]⟩
    · exact ⟨_, u, hud, by rw [gaSin_eq_ofScalarsSum rfl (Or.inl ⟨rfl, rfl⟩), hi1, mul_one]⟩
    · exact ⟨_, u, hud, by rw [gaCos_eq_ofScalarsSum rfl (Or.inl ⟨rfl, rfl⟩), hi1, mul_one]⟩
    · exact ⟨_, _, by rw [← gaCos_eq_ofScalarsSum rfl (Or.inl ⟨rfl, rfl⟩)]
                      exact mvDetReal_gaCos_mvADoublePrime_ne_zero,
        by rw [gaTan_def, gaSin_eq_ofScalarsSum rfl (Or.inl ⟨rfl, rfl⟩),
             gaCos_eq_ofScalarsSum rfl (Or.inl ⟨rfl, rfl⟩)]⟩
    · exact ⟨_, u, hud, by rw [exp_mvADoublePrime_eq, hi1, mul_one]⟩
    · exact ⟨_, u, hud, by rw [gaSinh6_def, ht, hi1, mul_one]⟩
    · exact ⟨_, u, hud, by rw [gaCosh6_def, ht, hi1, mul_one]⟩
    · refine ⟨fun n => if n < 7 then (if n = 1 then 1 else if n = 3 then -(1 / 3 : ℝ)
        else if n = 5 then 2 / 15 else 0) else 0, u, hud, ?_⟩
      rw [hi1, mul_one, ← ht _, taylor7_eq]; simp [gaTanh6_def, sub_eq_add_neg, neg_smul]
    · exact ⟨_, u, hud, by rw [gaSin6_def, ht, hi1, mul_one]⟩
    · exact ⟨_, u, hud, by rw [gaCos6_def, ht, hi1, mul_one]⟩
    · refine ⟨fun n => if n < 7 then (if n = 1 then 1 else if n = 3 then (1 / 3 : ℝ)
        else if n = 5 then 2 / 15 else 0) else 0, u, hud, ?_⟩
      rw [hi1, mul_one, ← ht _, taylor7_eq]; simp [gaTan6_def]
  rcases hform x hx with ⟨c₁, d₁, hd₁, rfl⟩; rcases hform y hy with ⟨c₂, d₂, hd₂, rfl⟩
  have hc : ∀ {a b bInv : CliffordAlgebra (realCliffordForm 3 0)},
      Commute a b → bInv * b = 1 → b * bInv = 1 → Commute a bInv := fun {a b bInv} hab hl hr => by
    rw [Commute, SemiconjBy]; calc a * bInv = (bInv * b) * (a * bInv) := by rw [hl, one_mul]
      _ = bInv * (a * b) * bInv := by simp only [mul_assoc, hab.eq]
      _ = bInv * a := by simp only [mul_assoc, hr, mul_one]
  have h₁ := fun c => hc (commute_ofScalarsSum c d₁ A)
    (mvInv_mul 3 0 rfl hd₁) (mul_mvInv 3 0 rfl hd₁)
  have h₂ := fun c => hc (commute_ofScalarsSum c d₂ A)
    (mvInv_mul 3 0 rfl hd₂) (mul_mvInv 3 0 rfl hd₂)
  exact ((commute_ofScalarsSum c₁ c₂ A).mul_right (h₂ c₁)).mul_left
    ((h₁ c₂).symm.mul_right (hc (h₁ d₂).symm (mvInv_mul 3 0 rfl hd₂) (mul_mvInv 3 0 rfl hd₂)))

end Papers.arxiv_2104_01905
