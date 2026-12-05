module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Viska Wei, Samson Zhou,
   "Symmetric Norm Estimation and Regression on Sliding Windows", arXiv:2109.01635,
   https://arxiv.org/abs/2109.01635. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Papers.arxiv_2109_01635.OrliczDefs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online `L₁` Sensitivity Sum and Section 2 Case-1 Witnesses (`arXiv:2109.01635`)

This module formalizes:
1. Public Case-1 counterexamples for the two literal-statement discrepancies in Section 2 of
   Braverman–Wei–Zhou (`arXiv:2109.01635`):
   - `counterexample_unweighted_alg_orlicz` (`main.tex:445, 470, 491`): unweighted `a_i / p_i` row
     rescaling distorts non-`L₁` Orlicz norms (`G(t) = t²`) by a factor `2` even at exact expected
     sample size, whereas weighted row sampling (`w_i = 1 / p_i`) preserves `‖A x‖_G` exactly.
   - `counterexample_inverted_delta` (`main.tex:468, 499`): the printed ratio
     `(G(Δ₁) * Δ₂) / (G(Δ₂) * Δ₁)` is `< 1` for `G(t) = t²`, `Δ₁ = 1, Δ₂ = 2`, whereas its
     reciprocal `(G(Δ₂) * Δ₁) / (G(Δ₁) * Δ₂)` yields the sharp Orlicz-to-`L₁` slope ratio bound
     (`orlicz_slope_ratio_le`).
2. Matrix and stream condition numbers (`matrixConditionNumber`, `HasStreamConditionNumberLE`,
   `main.tex:350-351`) using `Mathlib.Analysis.InnerProductSpace.SingularValues`.
3. **Lemma `lem:sum:sensitivities`** (`main.tex:536-541`): a self-contained rank-1 determinant
   volume-shrinkage proof (`sum_weightedOnlineL1Sensitivity_le`, `sum_onlineL1Sensitivity_le`,
   `sum_onlineL1Sensitivity_le_of_int`) showing `∑_i ℓ_i = O(d (log n + log κ))` under the standing
   bounded-integer-entry assumption (`main.tex:419`).
-/

public section

namespace Papers.arxiv_2109_01635

open Finset MeasureTheory
open scoped BigOperators Matrix Pointwise RealInnerProductSpace

/-! ### Section 2 Case-1 public counterexamples (`main.tex:445, 468, 470, 491, 499`) -/

/-- **Section 2 Case-1 counterexample (`main.tex:445, 470, 491`)**:
With `G(t) = t²`, `A ∈ ℝ^{16 × 1}` all-ones, `x = (1)`, sampling probability `p = 1 / 4`, and
an exact-expectation sample of `4` rows (`|S| = 4 = 16 * (1 / 4)`), appending rescaled rows
`a_i / p` (`4`) and evaluating the unweighted Orlicz norm gives `8 = 2 * ‖A x‖_G`, whereas
storing row weights `w_i = 1 / p = 4` and evaluating `weightedOrliczNorm G w (A *ᵥ x)` recovers
`‖A x‖_G = 4` exactly. -/
theorem counterexample_unweighted_alg_orlicz :
    let A : Matrix (Fin 16) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let M_unweighted : Matrix (Fin 16) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i.val < 4 then 1 / (1 / 4 : ℝ) else 0
    let w : Fin 16 → ℝ := fun i ↦ if i.val < 4 then 1 / (1 / 4 : ℝ) else 0
    let x : Fin 1 → ℝ := fun _ ↦ 1
    orliczNorm OrliczFunction.sq (A *ᵥ x) = 4 ∧
    orliczNorm OrliczFunction.sq (M_unweighted *ᵥ x) = 2 * orliczNorm OrliczFunction.sq (A *ᵥ x) ∧
    weightedOrliczNorm OrliczFunction.sq w (A *ᵥ x) = orliczNorm OrliczFunction.sq (A *ᵥ x) := by
  dsimp only
  have hAx : ∀ i : Fin 16, ((Matrix.of fun (_ : Fin 16) (_ : Fin 1) ↦ (1 : ℝ)) *ᵥ
      fun _ ↦ (1 : ℝ)) i = 1 := fun i ↦ by
    simp [Matrix.mulVec, dotProduct]
  have hMx : ∀ i : Fin 16, ((Matrix.of fun (i : Fin 16) (_ : Fin 1) ↦
      if i.val < 4 then 1 / (1 / 4 : ℝ) else 0) *ᵥ fun _ ↦ (1 : ℝ)) i =
      if i.val < 4 then 4 else 0 := fun i ↦ by
    simp [Matrix.mulVec, dotProduct]
  have hA : orliczNorm OrliczFunction.sq
      ((Matrix.of fun (_ : Fin 16) (_ : Fin 1) ↦ (1 : ℝ)) *ᵥ fun _ ↦ (1 : ℝ)) = 4 := by
    rw [orliczNorm_eq, weightedOrliczNorm_sq (fun _ ↦ zero_le_one)]
    simp_rw [hAx]
    have hsum : ∑ _i : Fin 16, (1 : ℝ) * (1 : ℝ) ^ 2 = 16 := by
      simp [Finset.sum_const, Finset.card_univ]
    rw [hsum, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcard4 : (Finset.univ.filter fun i : Fin 16 ↦ i.val < 4).card = 4 := by decide
  have hM : orliczNorm OrliczFunction.sq
      ((Matrix.of fun (i : Fin 16) (_ : Fin 1) ↦
        if i.val < 4 then 1 / (1 / 4 : ℝ) else 0) *ᵥ fun _ ↦ (1 : ℝ)) = 8 := by
    rw [orliczNorm_eq, weightedOrliczNorm_sq (fun _ ↦ zero_le_one)]
    simp_rw [hMx]
    have hsum : ∑ i : Fin 16, (1 : ℝ) * (if i.val < 4 then (4 : ℝ) else 0) ^ 2 = 64 := by
      have hterm : ∀ i : Fin 16, (1 : ℝ) * (if i.val < 4 then (4 : ℝ) else 0) ^ 2 =
          if i.val < 4 then (16 : ℝ) else 0 := fun i ↦ by split_ifs <;> norm_num
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, hcard4]
      norm_num
    rw [hsum, show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hw_nn : ∀ i : Fin 16, 0 ≤ if i.val < 4 then 1 / (1 / 4 : ℝ) else 0 := fun i ↦ by
    split_ifs <;> norm_num
  have hW : weightedOrliczNorm OrliczFunction.sq
      (fun i : Fin 16 ↦ if i.val < 4 then 1 / (1 / 4 : ℝ) else 0)
      ((Matrix.of fun (_ : Fin 16) (_ : Fin 1) ↦ (1 : ℝ)) *ᵥ fun _ ↦ (1 : ℝ)) = 4 := by
    rw [weightedOrliczNorm_sq hw_nn]
    simp_rw [hAx]
    have hsum : ∑ i : Fin 16, (if i.val < 4 then 1 / (1 / 4 : ℝ) else 0) * (1 : ℝ) ^ 2 = 16 := by
      have hterm : ∀ i : Fin 16, (if i.val < 4 then 1 / (1 / 4 : ℝ) else 0) * (1 : ℝ) ^ 2 =
          if i.val < 4 then (4 : ℝ) else 0 := fun i ↦ by split_ifs <;> norm_num
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, hcard4]
      norm_num
    rw [hsum, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨hA, by rw [hA, hM]; norm_num, by rw [hA, hW]⟩

/-- **Section 2 Case-1 counterexample (`main.tex:468, 499`)**:
For `G(t) = t²` and `Δ₁ = 1 < 2 = Δ₂`, the printed quantity `(G(Δ₁) * Δ₂) / (G(Δ₂) * Δ₁)` equals
`1 / 2 < 1` and violates the inequality `Δ * (u / (v + u)) ≥ G(u) / (G(v) + G(u))` at
`u = 2, v = 1`, whereas its reciprocal `(G(Δ₂) * Δ₁) / (G(Δ₁) * Δ₂) = 2` satisfies it. -/
theorem counterexample_inverted_delta :
    let G := OrliczFunction.sq
    let Δ₁ : ℝ := 1
    let Δ₂ : ℝ := 2
    let Δ_printed : ℝ := (G Δ₁ * Δ₂) / (G Δ₂ * Δ₁)
    let Δ_repaired : ℝ := (G Δ₂ * Δ₁) / (G Δ₁ * Δ₂)
    Δ_printed = 1 / 2 ∧
    Δ_printed < 1 ∧
    Δ_printed * (2 / (1 + 2)) < G 2 / (G 1 + G 2) ∧
    Δ_repaired = 2 ∧
    G 2 / (G 1 + G 2) ≤ Δ_repaired * (2 / (1 + 2)) := by
  dsimp only
  rw [OrliczFunction.sq_apply, OrliczFunction.sq_apply]
  norm_num

/-- Sharp Orlicz-to-`L₁` slope-ratio inequality (repair of `main.tex:468, 499-501`):
for any Orlicz function `G` and `0 < Δ₁ ≤ a, b ≤ Δ₂`,
`G(b) / b ≤ ((G(Δ₂) * Δ₁) / (G(Δ₁) * Δ₂)) * (G(a) / a)`. -/
theorem orlicz_slope_ratio_le (G : OrliczFunction) {Δ₁ Δ₂ a b : ℝ}
    (hΔ₁ : 0 < Δ₁) (ha₁ : Δ₁ ≤ a) (ha₂ : a ≤ Δ₂) (hb₁ : Δ₁ ≤ b) (hb₂ : b ≤ Δ₂) :
    G b / b ≤ ((G Δ₂ * Δ₁) / (G Δ₁ * Δ₂)) * (G a / a) := by
  have hΔ₂ : 0 < Δ₂ := lt_of_lt_of_le hΔ₁ (ha₁.trans ha₂)
  have ha : 0 < a := lt_of_lt_of_le hΔ₁ ha₁
  have hb : 0 < b := lt_of_lt_of_le hΔ₁ hb₁
  have hGΔ₁ : 0 < G Δ₁ := G.apply_pos hΔ₁
  have h1 : G b / b ≤ G Δ₂ / Δ₂ := G.div_le_div_of_le hb hb₂
  have h2 : G Δ₁ / Δ₁ ≤ G a / a := G.div_le_div_of_le hΔ₁ ha₁
  have hrew : G Δ₂ / Δ₂ = ((G Δ₂ * Δ₁) / (G Δ₁ * Δ₂)) * (G Δ₁ / Δ₁) := by
    field_simp [hΔ₁.ne', hΔ₂.ne', hGΔ₁.ne']
  have hratio_nn : 0 ≤ (G Δ₂ * Δ₁) / (G Δ₁ * Δ₂) :=
    div_nonneg (mul_nonneg (G.apply_nonneg Δ₂) hΔ₁.le) (mul_nonneg hGΔ₁.le hΔ₂.le)
  exact h1.trans (hrew ▸ mul_le_mul_of_nonneg_left h2 hratio_nn)

/-! ### Matrix and stream condition numbers (`main.tex:350-351`) -/

/-- **Condition number of a real matrix `B ∈ ℝ^{m × d}`** (`main.tex:350`):
the ratio of its largest singular value to its smallest nonzero singular value (and `1` when
`B = 0`), defined via `Mathlib.Analysis.InnerProductSpace.SingularValues`. -/
noncomputable def matrixConditionNumber {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℝ) : ℝ :=
  let T := B.toEuclideanLin
  let r := Module.finrank ℝ (LinearMap.range T)
  if r = 0 then 1 else T.singularValues 0 / T.singularValues (r - 1)

/-- Consecutive row slice `A[i .. j)` of a matrix `A ∈ ℝ^{n × d}`. -/
@[expose]
def rowSlice {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) {i j : ℕ} (_hij : i ≤ j) (hj : j ≤ n) :
    Matrix (Fin (j - i)) (Fin d) ℝ :=
  A.submatrix (fun k : Fin (j - i) ↦ ⟨i + k.val, by omega⟩) id

theorem rowSlice_apply {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ n) (k : Fin (j - i)) (c : Fin d) :
    rowSlice A hij hj k c = A ⟨i + k.val, by omega⟩ c := rfl

/-- **Stream condition number bound `≤ κ`** (`main.tex:350-351`):
every matrix formed by consecutive rows `a_i ∘ ... ∘ a_{j-1}` of `A` has condition number at most
`κ` (`κ ≥ 1`). -/
@[expose]
def HasStreamConditionNumberLE {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (κ : ℝ) : Prop :=
  1 ≤ κ ∧ ∀ (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n),
    matrixConditionNumber (rowSlice A hij hj) ≤ κ

theorem norm_toEuclideanLin_le_singularValues_zero {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖B.toEuclideanLin x‖ ≤ B.toEuclideanLin.singularValues 0 * ‖x‖ := by
  set T := B.toEuclideanLin
  set hS := T.isSymmetric_adjoint_comp_self
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  set b := hS.eigenvectorBasis hfin
  have hinner_eq : ‖T x‖ ^ 2 = ∑ k : Fin d, (T.singularValues k) ^ 2 * ⟪b k, x⟫ ^ 2 := by
    have h1 : ‖T x‖ ^ 2 = ⟪(LinearMap.adjoint T ∘ₗ T) x, x⟫ := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    rw [h1]
    have hx : x = ∑ k : Fin d, ⟪b k, x⟫ • b k := (b.sum_repr' x).symm
    have hT_exp : (LinearMap.adjoint T ∘ₗ T) x =
        ∑ k : Fin d, ⟪b k, x⟫ • (LinearMap.adjoint T ∘ₗ T) (b k) := by
      conv_lhs => rw [hx]
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _
    rw [hT_exp, sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hS.apply_eigenvectorBasis hfin k, smul_smul, real_inner_smul_left,
      ← T.sq_singularValues_fin hfin k]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    ring
  have hx_sq : ‖x‖ ^ 2 = ∑ k : Fin d, ⟪b k, x⟫ ^ 2 := by
    rw [← b.sum_sq_inner_right x]
  have hle_sq : ‖T x‖ ^ 2 ≤ (T.singularValues 0 * ‖x‖) ^ 2 := by
    rw [mul_pow, hinner_eq, hx_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hanti : T.singularValues k ≤ T.singularValues 0 :=
      T.singularValues_antitone (Nat.zero_le _)
    have hsq : (T.singularValues k) ^ 2 ≤ (T.singularValues 0) ^ 2 :=
      pow_le_pow_left₀ (T.singularValues_nonneg _) hanti 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hnn : 0 ≤ T.singularValues 0 * ‖x‖ := mul_nonneg (T.singularValues_nonneg 0) (norm_nonneg x)
  nlinarith [norm_nonneg (T x)]

theorem norm_toEuclideanLin_ge_singularValues_min {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℝ)
    (hr : 1 ≤ Module.finrank ℝ (LinearMap.range B.toEuclideanLin))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (LinearMap.ker B.toEuclideanLin)ᗮ) :
    B.toEuclideanLin.singularValues (Module.finrank ℝ (LinearMap.range B.toEuclideanLin) - 1) *
        ‖x‖ ≤ ‖B.toEuclideanLin x‖ := by
  set T := B.toEuclideanLin
  set r := Module.finrank ℝ (LinearMap.range T)
  set hS := T.isSymmetric_adjoint_comp_self
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  set b := hS.eigenvectorBasis hfin
  have hinner_eq : ‖T x‖ ^ 2 = ∑ k : Fin d, (T.singularValues k) ^ 2 * ⟪b k, x⟫ ^ 2 := by
    have h1 : ‖T x‖ ^ 2 = ⟪(LinearMap.adjoint T ∘ₗ T) x, x⟫ := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    rw [h1]
    have hx_exp : x = ∑ k : Fin d, ⟪b k, x⟫ • b k := (b.sum_repr' x).symm
    have hT_exp : (LinearMap.adjoint T ∘ₗ T) x =
        ∑ k : Fin d, ⟪b k, x⟫ • (LinearMap.adjoint T ∘ₗ T) (b k) := by
      conv_lhs => rw [hx_exp]
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _
    rw [hT_exp, sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hS.apply_eigenvectorBasis hfin k, smul_smul, real_inner_smul_left,
      ← T.sq_singularValues_fin hfin k]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    ring
  have hx_sq : ‖x‖ ^ 2 = ∑ k : Fin d, ⟪b k, x⟫ ^ 2 := by
    rw [← b.sum_sq_inner_right x]
  have hge_sq : (T.singularValues (r - 1) * ‖x‖) ^ 2 ≤ ‖T x‖ ^ 2 := by
    rw [mul_pow, hinner_eq, hx_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hkr : k.val < r
    · have hle : k.val ≤ r - 1 := by omega
      have hanti : T.singularValues (r - 1) ≤ T.singularValues k.val :=
        T.singularValues_antitone hle
      have hsq : (T.singularValues (r - 1)) ^ 2 ≤ (T.singularValues k.val) ^ 2 :=
        pow_le_pow_left₀ (T.singularValues_nonneg _) hanti 2
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    · have hzero_sv : T.singularValues k.val = 0 :=
        T.singularValues_eq_zero_iff_le_finrank_range.mpr (by omega)
      have hTb0 : T (b k) = 0 := by
        have hnorm2 : ‖T (b k)‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left,
            ← LinearMap.comp_apply, hS.apply_eigenvectorBasis hfin k, real_inner_smul_left,
            ← T.sq_singularValues_fin hfin k, hzero_sv]
          simp
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm2)
      have hker : b k ∈ LinearMap.ker T := LinearMap.mem_ker.mpr hTb0
      have horth : ⟪b k, x⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hker hx
      simp [horth]
  have hnn : 0 ≤ T.singularValues (r - 1) * ‖x‖ :=
    mul_nonneg (T.singularValues_nonneg _) (norm_nonneg x)
  nlinarith [norm_nonneg (T x)]

private theorem toEuclideanLin_coord {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    (B.toEuclideanLin x) i = ∑ c : Fin d, B i c * x c := by
  simp [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_apply, Matrix.mulVec, dotProduct,
    Pi.single_apply]

/-- If `matrixConditionNumber B ≤ κ` and `B` has at least one nonzero row of Euclidean norm
`≥ m_lo`, then every `x ∈ (ker B.toEuclideanLin)ᗮ` satisfies
`(m_lo / κ) * ‖x‖ ≤ ‖B.toEuclideanLin x‖`. -/
theorem norm_toEuclideanLin_ge_of_cond {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℝ)
    {κ m_lo : ℝ} (hκ : 1 ≤ κ) (hm_lo : 0 < m_lo)
    (hcond : matrixConditionNumber B ≤ κ)
    (hrow : ∃ i : Fin m, m_lo ≤ Real.sqrt (∑ c : Fin d, (B i c) ^ 2))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (LinearMap.ker B.toEuclideanLin)ᗮ) :
    (m_lo / κ) * ‖x‖ ≤ ‖B.toEuclideanLin x‖ := by
  set T := B.toEuclideanLin
  set r := Module.finrank ℝ (LinearMap.range T)
  obtain ⟨i₀, hi₀⟩ := hrow
  set v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun c ↦ B i₀ c)
  have hv_norm : ‖v‖ = Real.sqrt (∑ c : Fin d, (B i₀ c) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ by simp [v]
  have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le hm_lo (hv_norm ▸ hi₀)
  have hTv_ge : ‖v‖ ^ 2 ≤ ‖T v‖ := by
    have hcoord : (T v) i₀ = ∑ c : Fin d, (B i₀ c) ^ 2 := by
      rw [toEuclideanLin_coord]
      refine Finset.sum_congr rfl fun c _ ↦ by simp [v, sq]
    have hle := PiLp.norm_apply_le (T v) i₀
    rw [Real.norm_eq_abs, hcoord, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hle
    rwa [hv_norm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hsv0_ge : m_lo ≤ T.singularValues 0 := by
    have h1 := norm_toEuclideanLin_le_singularValues_zero B v
    have h2 : ‖v‖ ≤ T.singularValues 0 := by nlinarith [hv_pos, hTv_ge, h1]
    exact (hv_norm ▸ hi₀).trans h2
  have hr : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have hsv0 : T.singularValues 0 = 0 :=
      T.singularValues_eq_zero_iff_le_finrank_range.mpr (by omega)
    linarith
  have hcond' : T.singularValues 0 / T.singularValues (r - 1) ≤ κ := by
    simpa [matrixConditionNumber, T, r, show r ≠ 0 by omega] using hcond
  have hsv_min_pos : 0 < T.singularValues (r - 1) :=
    T.singularValues_pos_iff_lt_finrank_range.mpr (by omega)
  have hsv_min_ge : m_lo / κ ≤ T.singularValues (r - 1) := by
    have h1 : T.singularValues 0 ≤ κ * T.singularValues (r - 1) :=
      (div_le_iff₀ hsv_min_pos).mp hcond'
    rw [div_le_iff₀ (by linarith)]
    linarith
  exact (mul_le_mul_of_nonneg_right hsv_min_ge (norm_nonneg x)).trans
    (norm_toEuclideanLin_ge_singularValues_min B hr hx)

/-! ### Weighted online `L₁` sensitivities and rank-1 determinant volume shrinkage -/

/-- **Weighted online `L₁` sensitivity** of row `i` of `A ∈ ℝ^{n × d}` under nonnegative row
weights `w : Fin n → ℝ` (reduces to `onlineL1Sensitivity A i` at `w = 1`). -/
@[expose]
noncomputable def weightedOnlineL1Sensitivity {n d : ℕ} (w : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin d → ℝ,
    0 < (∑ j ∈ Finset.univ.filter (· ≤ i), w j * |∑ c : Fin d, A j c * x c|) ∧
    r = (w i * |∑ c : Fin d, A i c * x c|) /
      (∑ j ∈ Finset.univ.filter (· ≤ i), w j * |∑ c : Fin d, A j c * x c|)}

theorem weightedOnlineL1Sensitivity_one_eq {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    weightedOnlineL1Sensitivity (fun _ ↦ 1) A i = onlineL1Sensitivity A i := by
  simp [weightedOnlineL1Sensitivity, onlineL1Sensitivity_eq]

theorem weightedOnlineL1Sensitivity_nonneg {n d : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 ≤ w j)
    (A : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    0 ≤ weightedOnlineL1Sensitivity w A i := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨x, hpos, rfl⟩
  exact div_nonneg (mul_nonneg (hw i) (abs_nonneg _)) hpos.le

theorem weightedOnlineL1Sensitivity_le_one {n d : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 ≤ w j)
    (A : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    weightedOnlineL1Sensitivity w A i ≤ 1 := by
  refine Real.sSup_le ?_ zero_le_one
  rintro r ⟨x, hpos, rfl⟩
  rw [div_le_one hpos]
  exact Finset.single_le_sum (f := fun j : Fin n ↦ w j * |∑ c : Fin d, A j c * x c|)
    (fun j _ ↦ mul_nonneg (hw j) (abs_nonneg _))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩)

private def dotLin {d : ℕ} (a : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ c : Fin d, a c * x c
  map_add' x y := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- Rank-1 matrix determinant lemma on `Fin d → ℝ`:
the linear map `x ↦ x + (∑ c, a c * x c) • v` has determinant `1 + ∑ c, a c * v c`. -/
private theorem det_id_add_rankOne {d : ℕ} (a v : Fin d → ℝ) :
    LinearMap.det (LinearMap.id +
      (LinearMap.toSpanSingleton ℝ (Fin d → ℝ) v).comp (dotLin a)) =
        1 + ∑ c : Fin d, a c * v c := by
  set M : Matrix (Fin d) (Fin d) ℝ :=
    1 + Matrix.replicateCol Unit v * Matrix.replicateRow Unit a
  have heq : LinearMap.id +
      (LinearMap.toSpanSingleton ℝ (Fin d → ℝ) v).comp (dotLin a) = Matrix.toLin' M := by
    apply LinearMap.ext
    intro x
    funext r
    rw [Matrix.toLin'_apply]
    dsimp only [M]
    rw [Matrix.add_mulVec, Matrix.one_mulVec]
    simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_unique,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, dotLin, LinearMap.coe_mk,
      AddHom.coe_mk]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  rw [heq, LinearMap.det_toLin', Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct]

/-- Single-step volume shrinkage via the rank-1 linear map `T(x) = x + (a ⬝ᵥ x) • v`:
for any symmetric subadditive homogeneous `g : (Fin d → ℝ) → ℝ` and any `v` with `g v ≤ 1` and
`0 ≤ a ⬝ᵥ v`, the unit ball `K' = {x | g x + |a ⬝ᵥ x| ≤ 1}` satisfies
`(1 + a ⬝ᵥ v) * volume K' ≤ volume {x | g x ≤ 1}`. -/
private theorem volume_shrink_rankOne {d : ℕ} (g : (Fin d → ℝ) → ℝ)
    (hg_add : ∀ x y, g (x + y) ≤ g x + g y)
    (hg_smul : ∀ c x, g (c • x) = |c| * g x)
    (a v : Fin d → ℝ) (hv : g v ≤ 1) (hav : 0 ≤ ∑ c : Fin d, a c * v c) :
    ENNReal.ofReal (1 + ∑ c : Fin d, a c * v c) *
        volume {x : Fin d → ℝ | g x + |∑ c : Fin d, a c * x c| ≤ 1} ≤
      volume {x : Fin d → ℝ | g x ≤ 1} := by
  let T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    LinearMap.id + (LinearMap.toSpanSingleton ℝ (Fin d → ℝ) v).comp (dotLin a)
  have hsub : T '' {x : Fin d → ℝ | g x + |∑ c : Fin d, a c * x c| ≤ 1} ⊆
      {x : Fin d → ℝ | g x ≤ 1} := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have hTx : T x = x + (∑ c : Fin d, a c * x c) • v := by
      ext r; simp [T, dotLin, Finset.sum_mul]
    rw [hTx]
    have h1 := hg_add x ((∑ c : Fin d, a c * x c) • v)
    rw [hg_smul] at h1
    have h2 : |∑ c : Fin d, a c * x c| * g v ≤ |∑ c : Fin d, a c * x c| * 1 :=
      mul_le_mul_of_nonneg_left hv (abs_nonneg _)
    linarith
  have himg := Measure.addHaar_image_linearMap (μ := (volume : Measure (Fin d → ℝ))) T
    {x : Fin d → ℝ | g x + |∑ c : Fin d, a c * x c| ≤ 1}
  rw [det_id_add_rankOne a v, abs_of_nonneg (by linarith)] at himg
  exact himg ▸ measure_mono hsub

private theorem volume_ball_l2_pos_lt_top {d : ℕ} {r : ℝ} (hr : 0 < r) :
    0 < volume {x : Fin d → ℝ | Real.sqrt (∑ c : Fin d, (x c) ^ 2) ≤ r} ∧
    volume {x : Fin d → ℝ | Real.sqrt (∑ c : Fin d, (x c) ^ 2) ≤ r} < ⊤ := by
  have hsub_open : Metric.ball (0 : Fin d → ℝ) (r / Real.sqrt (max 1 d)) ⊆
      {x : Fin d → ℝ | Real.sqrt (∑ c : Fin d, (x c) ^ 2) ≤ r} := by
    intro x hx
    simp only [Set.mem_ofPred_eq]
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hd_pos : (0 : ℝ) < max 1 (d : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hsum : ∑ c : Fin d, (x c) ^ 2 ≤ (d : ℝ) * (r / Real.sqrt (max 1 d)) ^ 2 := by
      calc ∑ c : Fin d, (x c) ^ 2
          ≤ ∑ _c : Fin d, (r / Real.sqrt (max 1 d)) ^ 2 := by
            refine Finset.sum_le_sum fun c _ ↦ ?_
            have hxc : |x c| ≤ r / Real.sqrt (max 1 d) :=
              ((norm_le_pi_norm x c).trans hx.le)
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hxc 2
        _ = (d : ℝ) * (r / Real.sqrt (max 1 d)) ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ]
    have hle : ∑ c : Fin d, (x c) ^ 2 ≤ r ^ 2 := by
      refine hsum.trans ?_
      rw [div_pow, Real.sq_sqrt hd_pos.le]
      have hd_le : (d : ℝ) ≤ max 1 (d : ℝ) := le_max_right _ _
      rw [mul_div_assoc', div_le_iff₀ hd_pos]
      nlinarith [sq_nonneg r]
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq hr.le)
  have hsub_closed : {x : Fin d → ℝ | Real.sqrt (∑ c : Fin d, (x c) ^ 2) ≤ r} ⊆
      Metric.closedBall (0 : Fin d → ℝ) r := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr.le]
    intro c
    have h1 : (x c) ^ 2 ≤ ∑ j : Fin d, (x j) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ c)
    have h2 : |x c| ≤ Real.sqrt (∑ j : Fin d, (x j) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
    exact h2.trans hx
  have hpos : 0 < volume (Metric.ball (0 : Fin d → ℝ) (r / Real.sqrt (max 1 d))) :=
    IsOpen.measure_pos volume Metric.isOpen_ball ⟨0, Metric.mem_ball_self (by positivity)⟩
  have hlt : volume (Metric.closedBall (0 : Fin d → ℝ) r) < ⊤ :=
    (ProperSpace.isCompact_closedBall (0 : Fin d → ℝ) r).measure_lt_top
  exact ⟨lt_of_lt_of_le hpos (measure_mono hsub_open),
    lt_of_le_of_lt (measure_mono hsub_closed) hlt⟩

private theorem l2_norm_add_le {d : ℕ} (x y : Fin d → ℝ) :
    Real.sqrt (∑ c : Fin d, (x c + y c) ^ 2) ≤
      Real.sqrt (∑ c : Fin d, (x c) ^ 2) + Real.sqrt (∑ c : Fin d, (y c) ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y)
  simpa [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs] using h

private theorem l2_norm_smul {d : ℕ} (t : ℝ) (x : Fin d → ℝ) :
    Real.sqrt (∑ c : Fin d, (t * x c) ^ 2) = |t| * Real.sqrt (∑ c : Fin d, (x c) ^ 2) := by
  simp_rw [mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

/-- **Weighted `lem:sum:sensitivities`** (general core theorem used for both unweighted
`lem:sum:sensitivities` and merge-and-reduce coresets in `OrliczSlidingWindow`):
if every prefix `A_i` has a lower `L₁` bound `σ_min * ‖x_⊥‖₂ ≤ ∑_{j ≤ i} w_j |a_jᵀ x_⊥|` modulo
the prefix kernel, and the full weighted matrix satisfies `∑_j w_j |a_jᵀ x| ≤ R_max * ‖x‖₂`, then
`∑_{i : Fin n} weightedOnlineL1Sensitivity w A i ≤ 4 * d * log (1 + R_max / σ_min)`. -/
theorem sum_weightedOnlineL1Sensitivity_le {n d : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (A : Matrix (Fin n) (Fin d) ℝ) {σ_min R_max : ℝ} (hσ : 0 < σ_min) (hR : 0 ≤ R_max)
    (hlo : ∀ (i : Fin n) (x : Fin d → ℝ), ∃ x_perp : Fin d → ℝ,
      (∀ j : Fin n, j ≤ i → w j * |∑ c : Fin d, A j c * x_perp c| =
        w j * |∑ c : Fin d, A j c * x c|) ∧
      σ_min * Real.sqrt (∑ c : Fin d, (x_perp c) ^ 2) ≤
        ∑ j ∈ Finset.univ.filter (· ≤ i), w j * |∑ c : Fin d, A j c * x_perp c|)
    (hhi : ∀ x : Fin d → ℝ,
      ∑ j : Fin n, w j * |∑ c : Fin d, A j c * x c| ≤
        R_max * Real.sqrt (∑ c : Fin d, (x c) ^ 2)) :
    ∑ i : Fin n, weightedOnlineL1Sensitivity w A i ≤
      4 * (d : ℝ) * Real.log (1 + R_max / σ_min) := by
  -- Define regularized convex bodies `K k = {x | σ_min ‖x‖₂ + ∑_{j < k} w_j |a_jᵀ x| ≤ 1}`.
  let g (k : ℕ) (x : Fin d → ℝ) : ℝ :=
    σ_min * Real.sqrt (∑ c : Fin d, (x c) ^ 2) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), w j * |∑ c : Fin d, A j c * x c|
  let K (k : ℕ) : Set (Fin d → ℝ) := {x : Fin d → ℝ | g k x ≤ 1}
  have hg_add : ∀ k x y, g k (x + y) ≤ g k x + g k y := by
    intro k x y
    dsimp only [g]
    have h1 := mul_le_mul_of_nonneg_left (l2_norm_add_le x y) hσ.le
    have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k),
          w j * |∑ c : Fin d, A j c * (x c + y c)| ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k),
          (w j * |∑ c : Fin d, A j c * x c| + w j * |∑ c : Fin d, A j c * y c|) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hlin : ∑ c : Fin d, A j c * (x c + y c) =
          (∑ c : Fin d, A j c * x c) + (∑ c : Fin d, A j c * y c) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ ↦ by ring
      rw [hlin, ← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (hw j)
    rw [Finset.sum_add_distrib] at h2
    simp only [Pi.add_apply]
    linarith
  have hg_smul : ∀ k t x, g k (t • x) = |t| * g k x := by
    intro k t x
    dsimp only [g]
    have h1 : Real.sqrt (∑ c : Fin d, (t * x c) ^ 2) = |t| * Real.sqrt (∑ c : Fin d, (x c) ^ 2) :=
      l2_norm_smul t x
    have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k),
          w j * |∑ c : Fin d, A j c * (t * x c)| =
        |t| * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k),
          w j * |∑ c : Fin d, A j c * x c| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlin : ∑ c : Fin d, A j c * (t * x c) = t * ∑ c : Fin d, A j c * x c := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by ring
      rw [hlin, abs_mul]; ring
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h1, h2]; ring
  have hK_anti : ∀ k, K (k + 1) ⊆ K k := by
    intro k x hx
    simp only [K, Set.mem_ofPred_eq, g] at hx ⊢
    have hsub : Finset.univ.filter (fun j : Fin n ↦ j.val < k) ⊆
        Finset.univ.filter (fun j : Fin n ↦ j.val < k + 1) := by
      intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun j : Fin n ↦ w j * |∑ c : Fin d, A j c * x c|) hsub
      (fun j _ _ ↦ mul_nonneg (hw j) (abs_nonneg _))
    linarith
  have hK_ball_lo : {x : Fin d → ℝ | Real.sqrt (∑ c : Fin d, (x c) ^ 2) ≤ 1 / (σ_min + R_max)} ⊆
      K n := by
    intro x hx
    simp only [K, Set.mem_ofPred_eq, g] at hx ⊢
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.val < n) = Finset.univ := by
      ext j; simp
    rw [hfilt]
    have h1 := hhi x
    have h2 : (σ_min + R_max) * Real.sqrt (∑ c : Fin d, (x c) ^ 2) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ σ_min + R_max)
      rwa [mul_one_div_cancel (by positivity : σ_min + R_max ≠ 0)] at this
    linarith
  have hK_ball_hi : K 0 = {x : Fin d → ℝ | Real.sqrt (∑ c : Fin d, (x c) ^ 2) ≤ 1 / σ_min} := by
    ext x
    simp only [K, Set.mem_ofPred_eq, g, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty,
      add_zero]
    rw [le_div_iff₀' hσ]
  have hK_pos_lt : ∀ k ≤ n, 0 < (volume (K k)).toReal := by
    intro k hk
    have hlo_ball := volume_ball_l2_pos_lt_top (d := d) (r := 1 / (σ_min + R_max)) (by positivity)
    have hhi_ball := volume_ball_l2_pos_lt_top (d := d) (r := 1 / σ_min) (by positivity)
    have hmono : ∀ a b, a ≤ b → K b ⊆ K a := by
      intro a b hab
      induction hab with
      | refl => exact Set.Subset.rfl
      | @step m _ ih => exact (hK_anti m).trans ih
    have hpos : 0 < volume (K k) :=
      lt_of_lt_of_le hlo_ball.1 (measure_mono (hK_ball_lo.trans (hmono k n hk)))
    have hlt : volume (K k) < ⊤ :=
      lt_of_le_of_lt (measure_mono ((hmono 0 k (Nat.zero_le k)).trans hK_ball_hi.subset)) hhi_ball.2
    exact ENNReal.toReal_pos hpos.ne' hlt.ne
  -- Step bound: for every `i : Fin n`,
  -- `weightedOnlineL1Sensitivity w A i / 4 ≤ log (vol (K i.val)) - log (vol (K (i.val + 1)))`.
  have hstep : ∀ i : Fin n,
      weightedOnlineL1Sensitivity w A i / 4 ≤
        Real.log (volume (K i.val)).toReal - Real.log (volume (K (i.val + 1))).toReal := by
    intro i
    set ℓi := weightedOnlineL1Sensitivity w A i
    have hℓ_nn : 0 ≤ ℓi := weightedOnlineL1Sensitivity_nonneg hw A i
    have hℓ_le1 : ℓi ≤ 1 := weightedOnlineL1Sensitivity_le_one hw A i
    have hpos_i := hK_pos_lt i.val i.isLt.le
    have hpos_i1 := hK_pos_lt (i.val + 1) i.isLt
    have hK_step_eq : K (i.val + 1) =
        {x : Fin d → ℝ | g i.val x + |∑ c : Fin d, (w i * A i c) * x c| ≤ 1} := by
      ext x
      simp only [K, Set.mem_ofPred_eq, g]
      have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.val < i.val + 1) =
          insert i (Finset.univ.filter (fun j : Fin n ↦ j.val < i.val)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnotmem : i ∉ Finset.univ.filter (fun j : Fin n ↦ j.val < i.val) := by simp
      rw [hfilt, Finset.sum_insert hnotmem]
      have hpull : |∑ c : Fin d, (w i * A i c) * x c| = w i * |∑ c : Fin d, A i c * x c| := by
        have hlin : ∑ c : Fin d, (w i * A i c) * x c = w i * ∑ c : Fin d, A i c * x c := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by ring
        rw [hlin, abs_mul, abs_of_nonneg (hw i)]
      rw [hpull, add_assoc, add_comm (w i * |∑ c : Fin d, A i c * x c|), ← add_assoc]
    -- Show `(1 + ℓi / 2) * (vol (K (i + 1))).toReal ≤ (vol (K i)).toReal`.
    have hvol_ratio : (1 + ℓi / 2) * (volume (K (i.val + 1))).toReal ≤
        (volume (K i.val)).toReal := by
      rcases eq_or_lt_of_le hℓ_nn with h0 | hpos_ℓ
      · rw [← h0, zero_div, add_zero, one_mul]
        have hlt_i : volume (K i.val) ≠ ⊤ := by
          intro htop; rw [htop, ENNReal.toReal_top] at hpos_i; exact lt_irrefl 0 hpos_i
        exact ENNReal.toReal_mono hlt_i (measure_mono (hK_anti i.val))
      · -- For any `r < ℓi` in the defining set of `ℓi`, get `1 + r / 2 ≤ vol(K i) / vol(K (i+1))`.
        have hbound_all : ∀ r : ℝ,
            (∃ x : Fin d → ℝ,
              0 < (∑ j ∈ Finset.univ.filter (· ≤ i), w j * |∑ c : Fin d, A j c * x c|) ∧
              r = (w i * |∑ c : Fin d, A i c * x c|) /
                (∑ j ∈ Finset.univ.filter (· ≤ i), w j * |∑ c : Fin d, A j c * x c|)) →
            (1 + r / 2) * (volume (K (i.val + 1))).toReal ≤ (volume (K i.val)).toReal := by
          rintro r ⟨x, hx_pos, rfl⟩
          obtain ⟨xp, hxp_eq, hxp_lo⟩ := hlo i x
          have hsum_eq :
              ∑ j ∈ Finset.univ.filter (· ≤ i), w j * |∑ c : Fin d, A j c * xp c| =
              ∑ j ∈ Finset.univ.filter (· ≤ i), w j * |∑ c : Fin d, A j c * x c| :=
            Finset.sum_congr rfl fun j hj ↦ hxp_eq j (Finset.mem_filter.mp hj).2
          have hwi_eq := hxp_eq i le_rfl
          have hnum_nn : 0 ≤ w i * |∑ c : Fin d, A i c * xp c| :=
            mul_nonneg (hw i) (abs_nonneg _)
          have hgp_le : g i.val xp ≤
              2 * ∑ j ∈ Finset.univ.filter (· ≤ i), w j * |∑ c : Fin d, A j c * xp c| := by
            dsimp only [g]
            have hsub : Finset.univ.filter (fun j : Fin n ↦ j.val < i.val) ⊆
                Finset.univ.filter (· ≤ i) := by
              intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Fin.le_iff_val_le_val] at hj ⊢
              omega
            have hpart := Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun j : Fin n ↦ w j * |∑ c : Fin d, A j c * xp c|) hsub
              (fun j _ _ ↦ mul_nonneg (hw j) (abs_nonneg _))
            linarith
          have hgp_pos : 0 < g i.val xp := by
            have hnorm_pos : 0 < Real.sqrt (∑ c : Fin d, (xp c) ^ 2) := by
              by_contra h0
              have hsq0 : ∑ c : Fin d, (xp c) ^ 2 = 0 := by
                have hle0 : Real.sqrt (∑ c : Fin d, (xp c) ^ 2) ≤ 0 := not_lt.mp h0
                have hzero := le_antisymm hle0 (Real.sqrt_nonneg _)
                exact (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hzero
              have hxp0 : ∀ c, xp c = 0 := fun c ↦ by
                have hc0 : (xp c) ^ 2 = 0 := le_antisymm
                  ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (xp j)) (Finset.mem_univ c)).trans_eq
                    hsq0) (sq_nonneg _)
                exact sq_eq_zero_iff.mp hc0
              have hsum0 : ∑ j ∈ Finset.univ.filter (· ≤ i),
                  w j * |∑ c : Fin d, A j c * xp c| = 0 := by
                refine Finset.sum_eq_zero fun j _ ↦ by simp [hxp0]
              linarith [hsum_eq, hx_pos]
            have hpart_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < i.val),
                w j * |∑ c : Fin d, A j c * xp c| :=
              Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (abs_nonneg _)
            dsimp only [g]; linarith [mul_pos hσ hnorm_pos]
          let sgn : ℝ := if 0 ≤ ∑ c : Fin d, A i c * xp c then 1 else -1
          let v : Fin d → ℝ := (sgn / g i.val xp) • xp
          have hv_g : g i.val v ≤ 1 := by
            dsimp only [v]
            rw [hg_smul, abs_div, abs_of_pos hgp_pos]
            have hsgn_abs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
            rw [hsgn_abs, one_div_mul_cancel hgp_pos.ne']
          have hav_eq : ∑ c : Fin d, (w i * A i c) * v c =
              (w i * |∑ c : Fin d, A i c * xp c|) / g i.val xp := by
            have hlin : ∑ c : Fin d, (w i * A i c) * v c =
                (w i * (sgn * ∑ c : Fin d, A i c * xp c)) / g i.val xp := by
              dsimp only [v]
              simp only [Pi.smul_apply, smul_eq_mul]
              rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
              refine Finset.sum_congr rfl fun c _ ↦ by ring
            rw [hlin]
            have hsgn_mul : sgn * ∑ c : Fin d, A i c * xp c = |∑ c : Fin d, A i c * xp c| := by
              dsimp only [sgn]; split_ifs with h
              · rw [one_mul, abs_of_nonneg h]
              · rw [abs_of_neg (not_le.mp h)]; ring
            rw [hsgn_mul]
          have hav_nn : 0 ≤ ∑ c : Fin d, (w i * A i c) * v c := by
            rw [hav_eq]; exact div_nonneg hnum_nn hgp_pos.le
          have hav_ge : (w i * |∑ c : Fin d, A i c * x c|) /
              (∑ j ∈ Finset.univ.filter (· ≤ i), w j * |∑ c : Fin d, A j c * x c|) / 2 ≤
              ∑ c : Fin d, (w i * A i c) * v c := by
            rw [hav_eq, ← hsum_eq, ← hwi_eq, div_div, mul_comm _ (2 : ℝ)]
            exact div_le_div_of_nonneg_left hnum_nn hgp_pos hgp_le
          have hvol := volume_shrink_rankOne (g i.val) (hg_add i.val) (hg_smul i.val)
            (fun c ↦ w i * A i c) v hv_g hav_nn
          rw [← hK_step_eq] at hvol
          have hlt_i : volume (K i.val) ≠ ⊤ := by
            intro htop; rw [htop, ENNReal.toReal_top] at hpos_i; exact lt_irrefl 0 hpos_i
          have hvol_real := ENNReal.toReal_mono hlt_i hvol
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at hvol_real
          have h1 : (1 + (w i * |∑ c : Fin d, A i c * x c|) /
              (∑ j ∈ Finset.univ.filter (· ≤ i), w j * |∑ c : Fin d, A j c * x c|) / 2) *
              (volume (K (i.val + 1))).toReal ≤
              (1 + ∑ c : Fin d, (w i * A i c) * v c) * (volume (K (i.val + 1))).toReal :=
            mul_le_mul_of_nonneg_right (by linarith) hpos_i1.le
          exact h1.trans hvol_real
        have hS_ne : {r : ℝ | ∃ x : Fin d → ℝ,
            0 < (∑ j ∈ Finset.univ.filter (· ≤ i), w j * |∑ c : Fin d, A j c * x c|) ∧
            r = (w i * |∑ c : Fin d, A i c * x c|) /
              (∑ j ∈ Finset.univ.filter (· ≤ i), w j * |∑ c : Fin d, A j c * x c|)}.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          have : ℓi = 0 := by
            dsimp only [ℓi, weightedOnlineL1Sensitivity]; rw [hemp, Real.sSup_empty]
          linarith
        have hle_sup :
            ℓi ≤ 2 * ((volume (K i.val)).toReal / (volume (K (i.val + 1))).toReal - 1) := by
          refine csSup_le hS_ne fun r hr ↦ ?_
          have hb := hbound_all r hr
          have hdiv : 1 + r / 2 ≤ (volume (K i.val)).toReal / (volume (K (i.val + 1))).toReal :=
            (le_div_iff₀ hpos_i1).mpr hb
          linarith
        have hdiv : 1 + ℓi / 2 ≤ (volume (K i.val)).toReal / (volume (K (i.val + 1))).toReal := by
          linarith
        exact (le_div_iff₀ hpos_i1).mp hdiv
    -- Take logs: `ℓi / 4 ≤ log (1 + ℓi / 2) ≤ log (vol K i) - log (vol K (i + 1))`.
    have hlog_step : ℓi / 4 ≤ Real.log (1 + ℓi / 2) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + ℓi / 2)
      have h2 : ℓi / 4 ≤ 1 - (1 + ℓi / 2)⁻¹ := by
        have hpos : 0 < 1 + ℓi / 2 := by linarith
        have heq : 1 - (1 + ℓi / 2)⁻¹ = (ℓi / 2) / (1 + ℓi / 2) := by
          field_simp [hpos.ne']; ring
        rw [heq, div_le_div_iff₀ (by norm_num) hpos]
        nlinarith
      exact h2.trans h1
    have hlog_vol : Real.log (1 + ℓi / 2) ≤
        Real.log (volume (K i.val)).toReal - Real.log (volume (K (i.val + 1))).toReal := by
      rw [← Real.log_div hpos_i.ne' hpos_i1.ne']
      exact Real.log_le_log (by linarith) ((le_div_iff₀ hpos_i1).mpr hvol_ratio)
    exact hlog_step.trans hlog_vol
  -- Telescope across `i : Fin n` and compare `vol(K 0) / vol(K n)` via `addHaar_smul`!
  have htel : (∑ i : Fin n, weightedOnlineL1Sensitivity w A i) / 4 ≤
      Real.log (volume (K 0)).toReal - Real.log (volume (K n)).toReal := by
    rw [Finset.sum_div]
    calc ∑ i : Fin n, weightedOnlineL1Sensitivity w A i / 4
        ≤ ∑ i : Fin n, (Real.log (volume (K i.val)).toReal -
            Real.log (volume (K (i.val + 1))).toReal) :=
          Finset.sum_le_sum fun i _ ↦ hstep i
      _ = Real.log (volume (K 0)).toReal - Real.log (volume (K n)).toReal := by
          rw [Fin.sum_univ_eq_sum_range (fun k ↦ Real.log (volume (K k)).toReal -
            Real.log (volume (K (k + 1))).toReal) n]
          exact Finset.sum_range_sub' (fun k ↦ Real.log (volume (K k)).toReal) n
  have hpos0 := hK_pos_lt 0 (Nat.zero_le n)
  have hposn := hK_pos_lt n le_rfl
  set B1 : Set (Fin d → ℝ) := {x : Fin d → ℝ | Real.sqrt (∑ c : Fin d, (x c) ^ 2) ≤ 1}
  have hB1 := volume_ball_l2_pos_lt_top (d := d) (r := 1) zero_lt_one
  have hscale : ∀ {r : ℝ}, 0 < r →
      {x : Fin d → ℝ | Real.sqrt (∑ c : Fin d, (x c) ^ 2) ≤ r} = r • B1 := by
    intro r hr
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set, B1]
    constructor
    · intro hx
      refine ⟨r⁻¹ • x, ?_, by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [l2_norm_smul, abs_of_pos (inv_pos.mpr hr)]
      exact (inv_mul_le_iff₀ hr).mpr (by linarith)
    · rintro ⟨y, hy, rfl⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [l2_norm_smul, abs_of_pos hr]
      nlinarith
  have hvol0 : volume (K 0) = ENNReal.ofReal ((1 / σ_min) ^ d) * volume B1 := by
    rw [hK_ball_hi, hscale (by positivity : 0 < 1 / σ_min),
      Measure.addHaar_smul_of_nonneg (μ := (volume : Measure (Fin d → ℝ)))
        (by positivity : 0 ≤ 1 / σ_min),
      Module.finrank_fin_fun]
  have hvoln_ge : ENNReal.ofReal ((1 / (σ_min + R_max)) ^ d) * volume B1 ≤ volume (K n) := by
    have h1 := measure_mono (μ := (volume : Measure (Fin d → ℝ))) hK_ball_lo
    rwa [hscale (by positivity : 0 < 1 / (σ_min + R_max)),
      Measure.addHaar_smul_of_nonneg (μ := (volume : Measure (Fin d → ℝ)))
        (by positivity : 0 ≤ 1 / (σ_min + R_max)),
      Module.finrank_fin_fun] at h1
  have hratio : (volume (K 0)).toReal / (volume (K n)).toReal ≤ (1 + R_max / σ_min) ^ d := by
    have hB1_pos : 0 < (volume B1).toReal := ENNReal.toReal_pos hB1.1.ne' hB1.2.ne
    have hvol0_r : (volume (K 0)).toReal = (1 / σ_min) ^ d * (volume B1).toReal := by
      rw [hvol0, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hlt_n : volume (K n) ≠ ⊤ := by
      intro htop; rw [htop, ENNReal.toReal_top] at hposn; exact lt_irrefl 0 hposn
    have hvoln_r : (1 / (σ_min + R_max)) ^ d * (volume B1).toReal ≤ (volume (K n)).toReal := by
      have h := ENNReal.toReal_mono hlt_n hvoln_ge
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
    rw [hvol0_r, div_le_iff₀ hposn]
    have hpow_eq : (1 / σ_min) ^ d = (1 + R_max / σ_min) ^ d * (1 / (σ_min + R_max)) ^ d := by
      rw [← mul_pow]
      congr 1
      field_simp [hσ.ne', (show σ_min + R_max ≠ 0 by positivity)]
    calc (1 / σ_min) ^ d * (volume B1).toReal
        = (1 + R_max / σ_min) ^ d * ((1 / (σ_min + R_max)) ^ d * (volume B1).toReal) := by
            rw [hpow_eq]; ring
      _ ≤ (1 + R_max / σ_min) ^ d * (volume (K n)).toReal :=
            mul_le_mul_of_nonneg_left hvoln_r (by positivity)
  have hlog_bound : Real.log (volume (K 0)).toReal - Real.log (volume (K n)).toReal ≤
      (d : ℝ) * Real.log (1 + R_max / σ_min) := by
    rw [← Real.log_div hpos0.ne' hposn.ne']
    have h := Real.log_le_log (div_pos hpos0 hposn) hratio
    rwa [Real.log_pow] at h
  linarith

/-- **Lemma `lem:sum:sensitivities` (`main.tex:536-541`)**:
For any matrix `A ∈ ℝ^{n × d}` with stream condition number `≤ κ` whose nonzero rows have
Euclidean norms in `[m_lo, m_hi]`, the sum of online `L₁` sensitivities satisfies
`∑ i, onlineL1Sensitivity A i ≤ 4 * d * log (1 + κ * n * (m_hi / m_lo))`. -/
theorem sum_onlineL1Sensitivity_le {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    {κ m_lo m_hi : ℝ} (hκ : HasStreamConditionNumberLE A κ)
    (hm_lo : 0 < m_lo) (hm_hi : 0 ≤ m_hi)
    (hrow_lo : ∀ i : Fin n, (∃ c : Fin d, A i c ≠ 0) →
      m_lo ≤ Real.sqrt (∑ c : Fin d, (A i c) ^ 2))
    (hrow_hi : ∀ i : Fin n, Real.sqrt (∑ c : Fin d, (A i c) ^ 2) ≤ m_hi) :
    ∑ i : Fin n, onlineL1Sensitivity A i ≤
      4 * (d : ℝ) * Real.log (1 + κ * (n : ℝ) * (m_hi / m_lo)) := by
  simp_rw [← weightedOnlineL1Sensitivity_one_eq]
  have hκ1 : 1 ≤ κ := hκ.1
  have hσ_pos : 0 < m_lo / κ := div_pos hm_lo (by linarith)
  have hR_nn : 0 ≤ (n : ℝ) * m_hi := mul_nonneg (Nat.cast_nonneg n) hm_hi
  have hratio_eq : ((n : ℝ) * m_hi) / (m_lo / κ) = κ * (n : ℝ) * (m_hi / m_lo) := by
    field_simp [hm_lo.ne', (show κ ≠ 0 by linarith)]
  rw [← hratio_eq]
  refine sum_weightedOnlineL1Sensitivity_le (fun _ ↦ 1) (fun _ ↦ zero_le_one) A hσ_pos hR_nn ?_ ?_
  · intro i x
    let B : Matrix (Fin (i.val + 1)) (Fin d) ℝ := rowSlice A (Nat.zero_le (i.val + 1)) i.isLt
    let T := B.toEuclideanLin
    let xe : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    let xp_e : EuclideanSpace ℝ (Fin d) :=
      (LinearMap.ker T)ᗮ.starProjection xe
    refine ⟨fun c ↦ xp_e c, ?_, ?_⟩
    · intro j hj
      have hj_lt : j.val < i.val + 1 := Nat.lt_succ_of_le hj
      have hdiff : xe - xp_e ∈ LinearMap.ker T := by
        have := Submodule.sub_starProjection_mem_orthogonal (K := (LinearMap.ker T)ᗮ) xe
        rwa [Submodule.orthogonal_orthogonal] at this
      have hT_eq : T xp_e = T xe := by
        have h0 : T (xe - xp_e) = 0 := LinearMap.mem_ker.mp hdiff
        rw [map_sub, sub_eq_zero] at h0; exact h0.symm
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin (i.val + 1)) ↦ v ⟨j.val, hj_lt⟩) hT_eq
      rw [toEuclideanLin_coord, toEuclideanLin_coord] at hcoord
      have hrow_eq : ∀ c, B ⟨j.val, hj_lt⟩ c = A j c := fun c ↦ by
        simp [B, rowSlice]
      simp only [hrow_eq] at hcoord
      have hxe_eq : ∀ c, xe c = x c := fun _ ↦ rfl
      simp only [hxe_eq] at hcoord
      simp only [one_mul, hcoord]
    · by_cases hzero : ∀ j : Fin n, j ≤ i → ∀ c : Fin d, A j c = 0
      · have hT0 : T = 0 := by
          ext v k
          rw [LinearMap.zero_apply, PiLp.zero_apply, toEuclideanLin_coord]
          exact Finset.sum_eq_zero fun c _ ↦ by
            simp only [B, rowSlice, Matrix.submatrix_apply, id_eq, zero_add]
            have hkle : (⟨k.val, by omega⟩ : Fin n) ≤ i :=
              Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp k.isLt)
            rw [hzero ⟨k.val, by omega⟩ hkle c, zero_mul]
        have hker_top : LinearMap.ker T = ⊤ := LinearMap.ker_eq_top.mpr hT0
        have hxp0 : xp_e = 0 := by
          have hmem : xp_e ∈ (LinearMap.ker T)ᗮ := Submodule.starProjection_apply_mem _ _
          rw [hker_top, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hmem
          exact hmem
        simp [hxp0]
      · push Not at hzero
        obtain ⟨j₀, hj₀_le, c₀, hj₀_ne⟩ := hzero
        have hrow_ex : ∃ k : Fin (i.val + 1), m_lo ≤ Real.sqrt (∑ c : Fin d, (B k c) ^ 2) := by
          refine ⟨⟨j₀.val, Nat.lt_succ_of_le hj₀_le⟩, ?_⟩
          have hBeq : ∀ c, B ⟨j₀.val, Nat.lt_succ_of_le hj₀_le⟩ c = A j₀ c := fun c ↦ by
            simp [B, rowSlice]
          simp_rw [hBeq]
          exact hrow_lo j₀ ⟨c₀, hj₀_ne⟩
        have hcondB := hκ.2 0 (i.val + 1) (Nat.zero_le _) i.isLt
        have hnorm_ge := norm_toEuclideanLin_ge_of_cond B hκ1 hm_lo hcondB hrow_ex
          (Submodule.starProjection_apply_mem (LinearMap.ker T)ᗮ xe)
        have hl2_le_l1 : ‖T xp_e‖ ≤
            ∑ j ∈ Finset.univ.filter (· ≤ i), 1 * |∑ c : Fin d, A j c * xp_e c| := by
          have hsq_le : ‖T xp_e‖ ^ 2 ≤
              (∑ j ∈ Finset.univ.filter (· ≤ i), |∑ c : Fin d, A j c * xp_e c|) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            have hsum_eq : ∑ k : Fin (i.val + 1), ‖(T xp_e) k‖ ^ 2 =
                ∑ j ∈ Finset.univ.filter (· ≤ i), |∑ c : Fin d, A j c * xp_e c| ^ 2 := by
              refine Finset.sum_bij (fun k _ ↦ ⟨k.val, by omega⟩) ?_ ?_ ?_ ?_
              · intro k _; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Fin.le_iff_val_le_val]; omega
              · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
              · intro j hj
                have hjle : j.val ≤ i.val := (Finset.mem_filter.mp hj).2
                exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
              · intro k _
                rw [Real.norm_eq_abs, toEuclideanLin_coord]
                simp [B, rowSlice]
            rw [hsum_eq]
            exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
          have hnn : 0 ≤ ∑ j ∈ Finset.univ.filter (· ≤ i), |∑ c : Fin d, A j c * xp_e c| :=
            Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          simp only [one_mul]
          nlinarith [norm_nonneg (T xp_e)]
        have hnorm_xp : ‖xp_e‖ = Real.sqrt (∑ c : Fin d, (xp_e c) ^ 2) := by
          rw [EuclideanSpace.norm_eq]
          congr 1; refine Finset.sum_congr rfl fun c _ ↦ by simp
        rw [← hnorm_xp]
        exact hnorm_ge.trans hl2_le_l1
  · intro x
    calc ∑ j : Fin n, (1 : ℝ) * |∑ c : Fin d, A j c * x c|
        ≤ ∑ _j : Fin n, (m_hi * Real.sqrt (∑ c : Fin d, (x c) ^ 2)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [one_mul]
          have hcs := abs_real_inner_le_norm
            (WithLp.toLp 2 (fun c ↦ A j c) : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 x)
          have hinner : ⟪(WithLp.toLp 2 (fun c ↦ A j c) : EuclideanSpace ℝ (Fin d)),
              WithLp.toLp 2 x⟫ = ∑ c : Fin d, A j c * x c := by
            simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
          have hnA : ‖(WithLp.toLp 2 (fun c ↦ A j c) : EuclideanSpace ℝ (Fin d))‖ =
              Real.sqrt (∑ c : Fin d, (A j c) ^ 2) := by
            rw [EuclideanSpace.norm_eq]; congr 1
            exact Finset.sum_congr rfl fun c _ ↦ by simp
          have hnx : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ =
              Real.sqrt (∑ c : Fin d, (x c) ^ 2) := by
            rw [EuclideanSpace.norm_eq]; congr 1
            exact Finset.sum_congr rfl fun c _ ↦ by simp
          rw [hinner, hnA, hnx] at hcs
          exact hcs.trans (mul_le_mul_of_nonneg_right (hrow_hi j) (Real.sqrt_nonneg _))
      _ = (n : ℝ) * m_hi * Real.sqrt (∑ c : Fin d, (x c) ^ 2) := by
          simp [Finset.sum_const, Finset.card_univ]; ring

/-- **Lemma `lem:sum:sensitivities` under the standing integer-entry assumption (`main.tex:419,
536-541`)**: if every entry of `A ∈ ℝ^{n × d}` is an integer of magnitude at most `M ≥ 1` and `A`
has stream condition number `≤ κ`, then
`∑ i, onlineL1Sensitivity A i ≤ 4 * d * log (1 + κ * n * √d * M)`. -/
theorem sum_onlineL1Sensitivity_le_of_int {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    {κ M : ℝ} (hκ : HasStreamConditionNumberLE A κ) (hM : 0 ≤ M)
    (hint : ∀ i c, ∃ z : ℤ, A i c = (z : ℝ) ∧ |A i c| ≤ M) :
    ∑ i : Fin n, onlineL1Sensitivity A i ≤
      4 * (d : ℝ) * Real.log (1 + κ * (n : ℝ) * (Real.sqrt (d : ℝ) * M)) := by
  have h1 := sum_onlineL1Sensitivity_le A hκ zero_lt_one (by positivity : 0 ≤ Real.sqrt d * M)
    (fun i ⟨c₀, hc₀⟩ ↦ ?_) (fun i ↦ ?_)
  · simpa [div_one] using h1
  · obtain ⟨z, hz, _⟩ := hint i c₀
    have hz_ne : z ≠ 0 := fun h0 ↦ hc₀ (by rw [hz, h0, Int.cast_zero])
    have hge1 : (1 : ℝ) ≤ |A i c₀| := by
      rw [hz, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz_ne
    have hsq1 : (1 : ℝ) ≤ ∑ c : Fin d, (A i c) ^ 2 := by
      calc (1 : ℝ) ≤ (A i c₀) ^ 2 := by nlinarith [sq_abs (A i c₀)]
        _ ≤ ∑ c : Fin d, (A i c) ^ 2 :=
            Finset.single_le_sum (fun c _ ↦ sq_nonneg (A i c)) (Finset.mem_univ c₀)
    exact (Real.sqrt_one.symm ▸ Real.sqrt_le_sqrt hsq1)
  · have hsum : ∑ c : Fin d, (A i c) ^ 2 ≤ (d : ℝ) * M ^ 2 := by
      calc ∑ c : Fin d, (A i c) ^ 2
          ≤ ∑ _c : Fin d, M ^ 2 := Finset.sum_le_sum fun c _ ↦ by
            obtain ⟨_, _, hle⟩ := hint i c
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
        _ = (d : ℝ) * M ^ 2 := by simp [Finset.sum_const, Finset.card_univ]
    calc Real.sqrt (∑ c : Fin d, (A i c) ^ 2)
        ≤ Real.sqrt ((d : ℝ) * M ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (d : ℝ) * M := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hM]

end Papers.arxiv_2109_01635
