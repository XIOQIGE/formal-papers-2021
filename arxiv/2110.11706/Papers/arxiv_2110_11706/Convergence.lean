module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun-Yueh Chiang, "The convergence analysis
   of an accelerated iteration for solving algebraic Riccati equations", arXiv:2110.11706v1,
   https://arxiv.org/abs/2110.11706v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11706.ExtremalSolutions
public import Papers.arxiv_2110_11706.ThreeBlockJcf

import PaperLib.LinearAlgebra.JordanNormalForm.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.GelfandRadius
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# R-Linear Convergence of DARE Fixed-Point Iteration and Positive Definite Corollary

Formalizes Section 3.2 (`Theorem \ref{solution}`, the scalar `Remark`, and
`Corollary \ref{thm:pdd}`, lines 924–981) from `arXiv:2110.11706v1`:

1. **`stableSpecMaxSq`**: Defines `max {‖λ‖² : λ ∈ σ(T) ∩ D}` over eigenvalues inside the open
   unit disk `‖λ‖ < 1`, together with `stableSpecMaxSq_def` and `stableSpecMaxSq_nonneg`.
2. **R-linear convergence (`\label{solution}`)**: `dareIter_converges_minimalSol_rLinear` proves
   under `G, H ≥ 0`, `(dareSuperSet A G H).Nonempty`, and `H ≠ 0` that `dareIter A G H H`
   converges R-linearly to `minimalDareSol A G H` with root rate bounded by
   `stableSpecMaxSq (closedLoop A G (minimalDareSol A G H)) < 1`, while
   `dareIter_zero_of_H_eq_zero` handles `H = 0` (`X_k = X_⋆ = 0` and `ρ(T_{X_⋆}) = ρ(A)`).
3. **Scalar remark and repaired PD corollary (`\label{thm:pdd}`)**: `scalar_dare_two_solutions`
   verifies the `H = 0` scalar solutions `X₁ = 0` and `X₂ = (‖a‖² - 1)/g` (repaired for
   `1 ≤ ‖a‖` and `a ∈ ℂ`), and `posDef_dareSol_minimal_convergence` separates the Lyapunov
   stability of `T_{X_+}` from the `H ≠ 0` R-linear rate and `H > 0` stabilizing conclusions.

## Main declarations

* `Papers.arxiv_2110_11706.stableSpecMaxSq`
* `Papers.arxiv_2110_11706.stableSpecMaxSq_nonneg`
* `Papers.arxiv_2110_11706.dareIter_converges_minimalSol_rLinear`
* `Papers.arxiv_2110_11706.dareIter_zero_of_H_eq_zero`
* `Papers.arxiv_2110_11706.scalar_dare_two_solutions`
* `Papers.arxiv_2110_11706.posDef_dareSol_minimal_convergence`

## Source correspondence

Corresponds to `CDARE_by_Chiang_1009_revise.tex`
(`arXiv:2110.11706v1`, 2021-10-22):
* Section 3.2, Theorem `\ref{solution}` (lines 924–964):
  `dareIter_converges_minimalSol_rLinear`, `dareIter_zero_of_H_eq_zero`.
* Section 3.2, Remark (lines 966–969): `scalar_dare_two_solutions`.
* Section 3.2, Corollary `\ref{thm:pdd}` (lines 971–980):
  `posDef_dareSol_minimal_convergence`.

## Formalization notes

* Scalar Remark (line 967): for `a ∈ ℂ`, `g > 0`, `h = 0`, `X₂ = (‖a‖² - 1) / g ≥ 0` requires
  `1 ≤ ‖a‖`, and `closedLoop A G X₂ = [[(star a)⁻¹]]` (rather than `1 / ‖a‖` for non-positive
  or non-real `a`).
* Corollary `\ref{thm:pdd}` (lines 971–980): `T_{X_+}` (not `T_{X_⋆}`) is Lyapunov stable in
  general, and `H ≠ 0` is required for R-linear convergence at rate `< 1` (`T_{X_⋆}` is Lyapunov
  stable and stabilizing when `H > 0`, but fails for `H = 0` or rank-deficient `H ≠ 0`).
-/

public section

open Filter Matrix
open scoped Topology MatrixOrder ComplexOrder

namespace Papers.arxiv_2110_11706

/-! ### 1. Maximum Open-Unit-Disk Eigenvalue Modulus Squared -/

section RLinearConvergence

variable {n : ℕ}

/-- Maximum squared modulus `max {‖λ‖² : λ ∈ σ(T) ∩ D}` over eigenvalues of `T` inside the
open unit disk `‖λ‖ < 1`. -/
noncomputable def stableSpecMaxSq (T : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖z‖ ^ 2) '' {z ∈ spectrum ℂ T | ‖z‖ < 1})

/-- Definitional formula for `stableSpecMaxSq`. -/
theorem stableSpecMaxSq_def (T : Matrix (Fin n) (Fin n) ℂ) :
    stableSpecMaxSq T = sSup ((fun z : ℂ ↦ ‖z‖ ^ 2) '' {z ∈ spectrum ℂ T | ‖z‖ < 1}) := by rfl

/-- `stableSpecMaxSq T` is always nonnegative. -/
theorem stableSpecMaxSq_nonneg (T : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ stableSpecMaxSq T := by
  rw [stableSpecMaxSq_def]
  by_cases hne : ({z ∈ spectrum ℂ T | ‖z‖ < 1} : Set ℂ).Nonempty
  · obtain ⟨z, hz⟩ := hne
    have hbdd : BddAbove ((fun z : ℂ ↦ ‖z‖ ^ 2) '' {z ∈ spectrum ℂ T | ‖z‖ < 1}) :=
      ⟨1, by rintro _ ⟨w, hw, rfl⟩; nlinarith [norm_nonneg w, hw.2]⟩
    exact (sq_nonneg ‖z‖).trans (le_csSup hbdd ⟨z, hz, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty]

/-! ### 2. Spectral and Block-Congruence Helpers -/

private lemma mem_spectrum_iff_isRoot_charpoly {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (ν : ℂ) :
    ν ∈ spectrum ℂ M ↔ M.charpoly.IsRoot ν := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Polynomial.IsRoot, Matrix.eval_charpoly]
  rfl

private lemma spectrum_eq_range_jordanNormalMatrix {p m : ℕ}
    (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ i, r i = m) (hr : ∀ i, 0 < r i) :
    spectrum ℂ (Matrix.jordanNormalMatrix r μ hsum) = Set.range μ := by
  refine subset_antisymm (spectrum_jordanNormalMatrix_subset_range r μ hsum hr) ?_
  rintro _ ⟨i, rfl⟩
  have hm_pos : 0 < m := hsum ▸ Finset.sum_pos' (fun j _ ↦ (hr j).le) ⟨i, Finset.mem_univ i, hr i⟩
  have : NeZero m := ⟨hm_pos.ne'⟩
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  exact (Matrix.hasEigenvalue_jordanNormalMatrix_iff r μ hsum hr (μ i)).mpr ⟨i, rfl⟩

private lemma spectrum_threeBlockDiag_jcf {m₁ m₂ m₃ : ℕ} (hm : m₁ + m₂ + m₃ = n)
    {p₁ pu ps : ℕ} {r₁ : Fin p₁ → ℕ} {ru : Fin pu → ℕ} {rs : Fin ps → ℕ}
    {μ₁ : Fin p₁ → ℂ} {μu : Fin pu → ℂ} {μs : Fin ps → ℂ}
    {hsum₁ : ∑ i, r₁ i = m₁} {hsumu : ∑ i, ru i = m₂} {hsums : ∑ i, rs i = m₃}
    (hr₁ : ∀ i, 0 < r₁ i) (hru : ∀ i, 0 < ru i) (hrs : ∀ i, 0 < rs i) :
    spectrum ℂ (threeBlockDiag hm (Matrix.jordanNormalMatrix r₁ μ₁ hsum₁)
      (Matrix.jordanNormalMatrix ru μu hsumu) (Matrix.jordanNormalMatrix rs μs hsums)) =
      Set.range μ₁ ∪ Set.range μu ∪ Set.range μs := by
  let J₁ := Matrix.jordanNormalMatrix r₁ μ₁ hsum₁
  let Ju := Matrix.jordanNormalMatrix ru μu hsumu
  let Js := Matrix.jordanNormalMatrix rs μs hsums
  have hchar : (threeBlockDiag hm J₁ Ju Js).charpoly = J₁.charpoly * Ju.charpoly * Js.charpoly := by
    rw [← Matrix.charpoly_reindex (threeBlockEquiv hm).symm, reindex_threeBlockDiag,
      Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_fromBlocks_zero₂₁]
  ext ν
  rw [mem_spectrum_iff_isRoot_charpoly, hchar, Polynomial.IsRoot.def, Polynomial.eval_mul,
    Polynomial.eval_mul, mul_eq_zero, mul_eq_zero, ← Polynomial.IsRoot.def,
    ← Polynomial.IsRoot.def, ← Polynomial.IsRoot.def, ← mem_spectrum_iff_isRoot_charpoly,
    ← mem_spectrum_iff_isRoot_charpoly, ← mem_spectrum_iff_isRoot_charpoly,
    spectrum_eq_range_jordanNormalMatrix r₁ μ₁ hsum₁ hr₁,
    spectrum_eq_range_jordanNormalMatrix ru μu hsumu hru,
    spectrum_eq_range_jordanNormalMatrix rs μs hsums hrs]
  simp [or_assoc]

private lemma conjTranspose_threeBlock_dareOp_zero_left
    {m₁ m₂ m₃ : ℕ} {hm : m₁ + m₂ + m₃ = n} (P : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    {A G H X : Matrix (Fin n) (Fin n) ℂ} {Hs As Gs Z : Matrix (Fin m₃) (Fin m₃) ℂ}
    (hGs : Gs.PosSemidef) (hH_cong : (P.val)ᴴ * H * P.val = threeBlockDiag hm 0 0 Hs)
    (hX_cong : (P.val)ᴴ * X * P.val = threeBlockDiag hm 0 0 Z)
    (hGs_eq : ((P.inv * G * (P.inv)ᴴ).reindex (threeBlockEquiv hm).symm
      (threeBlockEquiv hm).symm).toBlocks₂₂ = Gs)
    (hAs_blk : ((P.inv * A * P.val).reindex (threeBlockEquiv hm).symm
      (threeBlockEquiv hm).symm).toBlocks₂₂ = As)
    (hA21_zero : ((P.inv * A * P.val).reindex (threeBlockEquiv hm).symm
      (threeBlockEquiv hm).symm).toBlocks₂₁ = 0)
    (hZ_psd : Z.PosSemidef) :
    (P.val)ᴴ * dareOp A G H X * P.val = threeBlockDiag hm 0 0 (dareOp As Gs Hs Z) := by
  let e := threeBlockEquiv hm
  let G_blk := (P.inv * G * (P.inv)ᴴ).reindex e.symm e.symm
  let A_blk := (P.inv * A * P.val).reindex e.symm e.symm
  let Z_blk : Matrix ((Fin m₁ ⊕ Fin m₂) ⊕ Fin m₃) ((Fin m₁ ⊕ Fin m₂) ⊕ Fin m₃) ℂ :=
    Matrix.fromBlocks 0 0 0 Z
  let B₁₂ := G_blk.toBlocks₁₂ * Z
  let U₃ := 1 + Gs * Z
  let W_blk := Matrix.fromBlocks (1 : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℂ)
    (-B₁₂ * U₃⁻¹) 0 U₃⁻¹
  have hW_mul : (1 + G_blk * Z_blk) * W_blk = 1 := by
    have h1GZ : 1 + G_blk * Z_blk = Matrix.fromBlocks 1 B₁₂ 0 U₃ := by
      rw [← Matrix.fromBlocks_toBlocks G_blk, ← Matrix.fromBlocks_one]
      dsimp only [Z_blk, B₁₂, U₃]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, hGs_eq]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.fromBlocks]
    rw [h1GZ]
    dsimp only [W_blk]
    rw [Matrix.fromBlocks_multiply]
    have hUU := Matrix.mul_nonsing_inv U₃
      ((Matrix.isUnit_iff_isUnit_det _).mp (one_add_mul_posSemidef_isUnit hGs hZ_psd))
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.neg_mul, neg_add_cancel, hUU, Matrix.fromBlocks_one]
  have hZ_re : Z_blk.reindex e e = (P.val)ᴴ * X * P.val := by
    rw [hX_cong]
    ext i j
    simp [Z_blk, threeBlockDiag_def, e, Matrix.reindex_apply]
  have hW_re : W_blk.reindex e e = (1 + (P.inv * G * (P.inv)ᴴ) * ((P.val)ᴴ * X * P.val))⁻¹ :=
    (Matrix.inv_eq_right_inv <| by
      have h := congrArg (fun M : Matrix ((Fin m₁ ⊕ Fin m₂) ⊕ Fin m₃) _ ℂ ↦ M.reindex e e) hW_mul
      rw [reindex_mul_eq] at h
      have h1 : (1 + G_blk * Z_blk).reindex e e =
          1 + (P.inv * G * (P.inv)ᴴ) * ((P.val)ᴴ * X * P.val) := by
        rw [← show G_blk.reindex e e = P.inv * G * (P.inv)ᴴ from by
            ext i j; simp [G_blk, Matrix.reindex_apply], ← hZ_re, ← reindex_mul_eq]
        ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
      rwa [h1, show (1 : Matrix ((Fin m₁ ⊕ Fin m₂) ⊕ Fin m₃) _ ℂ).reindex e e = 1 from by
        ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]] at h).symm
  have hmid_blk : A_blkᴴ * (Z_blk * W_blk) * A_blk =
      Matrix.fromBlocks 0 0 0 (Asᴴ * Z * U₃⁻¹ * As) := by
    rw [show Z_blk * W_blk = Matrix.fromBlocks 0 0 0 (Z * U₃⁻¹) from by
        dsimp only [Z_blk, W_blk]; rw [Matrix.fromBlocks_multiply]; simp,
      ← Matrix.fromBlocks_toBlocks A_blk, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, hAs_blk, hA21_zero]
    simp [Matrix.mul_assoc]
  rw [dareOp_conj_units P A G H X, dareOp_def, hH_cong]
  have hmul_re : (A_blkᴴ * (Z_blk * W_blk) * A_blk).reindex e e =
      (P.inv * A * P.val)ᴴ * ((P.val)ᴴ * X * P.val) *
        (1 + (P.inv * G * (P.inv)ᴴ) * ((P.val)ᴴ * X * P.val))⁻¹ * (P.inv * A * P.val) := by
    rw [reindex_mul_eq, reindex_mul_eq, reindex_mul_eq, hZ_re, hW_re,
      show A_blkᴴ.reindex e e = (A_blk.reindex e e)ᴴ from by ext i j; simp [Matrix.reindex_apply],
      show A_blk.reindex e e = P.inv * A * P.val from by
        ext i j; simp [A_blk, Matrix.reindex_apply]]
    simp only [Matrix.mul_assoc]
  rw [← hmul_re, hmid_blk]
  ext i j
  rcases hx : e.symm i with (a | a) | a <;> rcases hy : e.symm j with (b | b) | b <;>
    simp [threeBlockDiag_def, dareOp_def, U₃, e, Matrix.reindex_apply, hx, hy, Matrix.mul_assoc]

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_threeBlockDiag_zero_left {m₁ m₂ m₃ : ℕ} (hm : m₁ + m₂ + m₃ = n)
    (Z : Matrix (Fin m₃) (Fin m₃) ℂ) : ‖threeBlockDiag hm 0 0 Z‖ ≤ ‖Z‖ := by
  let e := threeBlockEquiv hm
  set T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (threeBlockDiag hm 0 0 Z)
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine T.opNorm_le_bound (norm_nonneg Z) fun x ↦ ?_
  let y : EuclideanSpace ℂ (Fin m₃) := WithLp.toLp 2 (fun j ↦ x.ofLp (e (Sum.inr j)))
  have hy_le_x : ‖y‖ ≤ ‖x‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp only [EuclideanSpace.norm_sq_eq, y]
    rw [← e.sum_comp, Fintype.sum_sum_type]
    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin m₁ ⊕ Fin m₂)))
      fun a _ ↦ sq_nonneg ‖x.ofLp (e (Sum.inl a))‖]
  have hTx_eq : ‖T x‖ ^ 2 = ‖(EuclideanSpace.equiv (Fin m₃) ℂ).symm (Z *ᵥ y.ofLp)‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, T, Matrix.ofLp_toEuclideanCLM]
    rw [← e.sum_comp, Fintype.sum_sum_type, Finset.sum_eq_zero fun a _ ↦ by
        rw [Matrix.mulVec, dotProduct, ← e.sum_comp, Fintype.sum_sum_type]
        simp [threeBlockDiag_def, e, Matrix.reindex_apply], zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (‖·‖ ^ 2) ?_
    change (threeBlockDiag hm 0 0 Z *ᵥ x.ofLp) (e (Sum.inr j)) = (Z *ᵥ y.ofLp) j
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, ← e.sum_comp, Fintype.sum_sum_type,
      Finset.sum_eq_zero fun a _ ↦ by simp [threeBlockDiag_def, e, Matrix.reindex_apply], zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [threeBlockDiag_def, e, Matrix.reindex_apply, y]
  exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
    rw [hTx_eq]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
      (Matrix.l2_opNorm_mulVec Z y)).trans (mul_le_mul_of_nonneg_left hy_le_x (norm_nonneg Z))

open scoped Matrix.Norms.L2Operator in
private lemma limsup_rpow_le_of_norm_bound {k_m : ℕ}
    {X : ℕ → Matrix (Fin n) (Fin n) ℂ} {Xstar : Matrix (Fin n) (Fin n) ℂ}
    {Z : ℕ → Matrix (Fin k_m) (Fin k_m) ℂ} {Ys : Matrix (Fin k_m) (Fin k_m) ℂ}
    {C ρ : ℝ} (hC : 0 < C) (hZ_lim : Tendsto Z atTop (𝓝 Ys))
    (hZ_rate : Filter.limsup (fun k : ℕ ↦ ‖Z k - Ys‖ ^ ((k : ℝ)⁻¹)) Filter.atTop ≤ ρ)
    (hbound : ∀ k, 1 ≤ k → ‖X k - Xstar‖ ≤ C * ‖Z k - Ys‖) :
    Filter.limsup (fun k : ℕ ↦ ‖X k - Xstar‖ ^ ((k : ℝ)⁻¹)) Filter.atTop ≤ ρ := by
  have hZ_ev : ∀ᶠ k in atTop, ‖Z k - Ys‖ ≤ 1 :=
    (by simpa [sub_self] using (hZ_lim.sub (tendsto_const_nhds (x := Ys))).norm :
      Tendsto (fun k ↦ ‖Z k - Ys‖) atTop (𝓝 0)).eventually_le_const (by norm_num : (0 : ℝ) < 1)
  have hbound_X : Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ ‖X k - Xstar‖ ^ ((k : ℝ)⁻¹)) := ⟨max C 1, Filter.eventually_map.2 <| by
    filter_upwards [hZ_ev, eventually_ge_atTop 1] with k hkZ hk1
    exact (Real.rpow_le_rpow (norm_nonneg _) (((hbound k hk1).trans (by nlinarith)).trans
      (le_max_left _ _)) (inv_nonneg.mpr (Nat.cast_nonneg k))).trans (Real.rpow_le_self_of_one_le
      (le_max_right _ _) (inv_le_one_of_one_le₀ (by exact_mod_cast hk1)))⟩
  have hZ_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ ‖Z k - Ys‖ ^ ((k : ℝ)⁻¹)) := ⟨1, Filter.eventually_map.2 <| by
    filter_upwards [hZ_ev, eventually_ge_atTop 1] with k hkZ hk1
    exact (Real.rpow_le_rpow (norm_nonneg _) hkZ (inv_nonneg.mpr (Nat.cast_nonneg k))).trans_eq
      (Real.one_rpow _)⟩
  refine (Filter.limsup_le_iff (Filter.isCoboundedUnder_le_of_eventually_le atTop <|
      Eventually.of_forall fun k : ℕ ↦ Real.rpow_nonneg (norm_nonneg (X k - Xstar)) ((k : ℝ)⁻¹))
      hbound_X).2 fun y hy ↦ ?_
  have hC_lim : Tendsto (fun k : ℕ ↦ C ^ ((k : ℝ)⁻¹) * ((ρ + y) / 2)) atTop (𝓝 ((ρ + y) / 2)) := by
    simpa using (((Real.continuous_const_rpow hC.ne').tendsto' 0 1 (Real.rpow_zero C)).comp
      tendsto_inv_atTop_nhds_zero_nat).mul_const ((ρ + y) / 2)
  filter_upwards [eventually_ge_atTop 1, Filter.eventually_lt_of_limsup_lt (hZ_rate.trans_lt
      (by linarith : ρ < (ρ + y) / 2)) hZ_bdd,
    hC_lim.eventually (Iio_mem_nhds (by linarith : (ρ + y) / 2 < y))] with k hk1 hkZ hCy
  exact ((Real.rpow_le_rpow (norm_nonneg _) (hbound k hk1)
    (inv_nonneg.mpr (Nat.cast_nonneg k))).trans_eq (Real.mul_rpow hC.le (norm_nonneg _))).trans_lt
    ((mul_le_mul_of_nonneg_left hkZ.le (Real.rpow_nonneg hC.le _)).trans_lt hCy)

/-! ### 3. Main R-Linear Convergence Theorem (`\ref{solution}`), Scalar Remark, `\ref{thm:pdd}` -/

open scoped Matrix.Norms.L2Operator ENNReal NNReal in
/-- **Theorem `\ref{solution}`**: Assume `G ≥ 0`, `H ≥ 0`, `(dareSuperSet A G H).Nonempty`, and
`H ≠ 0`. Then the fixed-point iteration `X₁ = H`, `X_{k+1} = dareOp A G H X_k` converges
R-linearly to `X_⋆ = minimalDareSol A G H`, with
`limsup_{k → ∞} (inducedMatrixNorm e (X k - X_⋆))^(1/k) ≤ stableSpecMaxSq (closedLoop A G X_⋆) < 1`.
-/
theorem dareIter_converges_minimalSol_rLinear {A G H : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hne : (dareSuperSet A G H).Nonempty)
    (hH_ne : H ≠ 0) :
    let Xstar := minimalDareSol A G H
    isMinimalPosSemidefSol A G H Xstar ∧
      Tendsto (dareIter A G H H) atTop (𝓝 Xstar) ∧
      {z ∈ spectrum ℂ (closedLoop A G Xstar) | ‖z‖ < 1}.Nonempty ∧
      stableSpecMaxSq (closedLoop A G Xstar) < 1 ∧
      ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (e : (Fin n → ℂ) ≃ₗ[ℂ] V),
        Filter.limsup (fun k : ℕ ↦
            (inducedMatrixNorm e (dareIter A G H H k - Xstar)) ^ ((k : ℝ)⁻¹)) Filter.atTop ≤
          stableSpecMaxSq (closedLoop A G Xstar) ∧
        IsRLinearConvergent e (dareIter A G H H) Xstar := by
  classical
  have hconv := dareIter_converges_minimalSol hG hH hne hH le_rfl
  let Xstar := minimalDareSol A G H
  have hmin := hconv.2.2.1
  have hmin' := isMinimalPosSemidefSol_iff.mp hmin
  obtain ⟨d, Y₁, Ys, A₁, Au, As, G₁, Gu, Gs, _, _, _, _, hGs_psd,
    hY_cong, _, _, _, hA21_zero, hAs_blk, _, _, hGs_blk, _, _, _, _, _, _, _, hcl_s⟩ :=
    exists_threeBlock_jcf_dareSol hG hH hmin'.1 hmin'.2.1
  let e := threeBlockEquiv d.hm
  let Js := Matrix.jordanNormalMatrix d.rs d.μs d.hsums
  have hHs_ne : d.Hs ≠ 0 := fun h0 ↦ hH_ne <| eq_zero_of_conjTranspose_mul_mul_eq_zero d.P.isUnit
    (by rw [d.hH_cong, h0]; ext i j; simp [threeBlockDiag_def])
  have hm₃_pos : 0 < d.m₃ := by
    by_contra! hm0
    exact hHs_ne (Matrix.ext fun i _ ↦ absurd i.isLt (by omega))
  have hps_pos : 0 < d.ps := by
    by_contra! hp0
    have hp : d.ps = 0 := by omega
    have hsum0 := d.hsums
    simp [hp] at hsum0
    omega
  let i₀ : Fin d.ps := ⟨0, hps_pos⟩
  have hspec_stab : {z ∈ spectrum ℂ (closedLoop A G Xstar) | ‖z‖ < 1} = Set.range d.μs := by
    have hsim := Matrix.isSimilar_iff.mpr ⟨d.P⁻¹, d.hP_T⟩
    have hspec_T : spectrum ℂ (closedLoop A G Xstar) =
        Set.range d.μ₁ ∪ Set.range d.μu ∪ Set.range d.μs := by
      rw [show spectrum ℂ (closedLoop A G Xstar) = spectrum ℂ (threeBlockDiag d.hm
          (Matrix.jordanNormalMatrix d.r₁ d.μ₁ d.hsum₁)
          (Matrix.jordanNormalMatrix d.ru d.μu d.hsumu) Js) from by
        ext ν
        rw [mem_spectrum_iff_isRoot_charpoly, mem_spectrum_iff_isRoot_charpoly, hsim.charpoly_eq],
        spectrum_threeBlockDiag_jcf d.hm d.hr₁_pos d.hru_pos d.hrs_pos]
    rw [hspec_T]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_range]
    refine ⟨?_, fun ⟨i, hi⟩ ↦ ⟨Or.inr ⟨i, hi⟩, hi ▸ d.hμs_norm i⟩⟩
    rintro ⟨(⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩, _⟩
    · linarith [d.hμ₁_norm i]
    · linarith [d.hμu_norm i]
    · exact ⟨i, rfl⟩
  let S_sq : Finset ℝ := Finset.univ.image fun i : Fin d.ps ↦ ‖d.μs i‖ ^ 2
  have hS_sq_ne : S_sq.Nonempty := ⟨‖d.μs i₀‖ ^ 2, Finset.mem_image_of_mem _ (Finset.mem_univ i₀)⟩
  have hsSup_eq : stableSpecMaxSq (closedLoop A G Xstar) = S_sq.max' hS_sq_ne := by
    rw [stableSpecMaxSq_def, show (fun z : ℂ ↦ ‖z‖ ^ 2) ''
        {z ∈ spectrum ℂ (closedLoop A G Xstar) | ‖z‖ < 1} = (S_sq : Set ℝ) from by
      rw [hspec_stab]; ext x; simp [S_sq]]
    exact le_antisymm (csSup_le hS_sq_ne fun x hx ↦ Finset.le_max' S_sq x hx)
      (le_csSup S_sq.bddAbove (Finset.max'_mem S_sq hS_sq_ne))
  have hmax_sq_lt : stableSpecMaxSq (closedLoop A G Xstar) < 1 := by
    rw [hsSup_eq, Finset.max'_lt_iff]
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    nlinarith [norm_nonneg (d.μs i), d.hμs_norm i]
  have hnonneg : 0 ≤ stableSpecMaxSq (closedLoop A G Xstar) :=
    stableSpecMaxSq_nonneg (closedLoop A G Xstar)
  have hrad_Js_sq : (ENNReal.toReal (spectralRadius ℂ (closedLoop As Gs Ys))) ^ 2 ≤
      stableSpecMaxSq (closedLoop A G Xstar) := by
    rw [hcl_s]
    have hspec_le : spectralRadius ℂ Js ≤ ENNReal.ofReal (Real.sqrt (S_sq.max' hS_sq_ne)) := by
      rw [spectralRadius_eq_of_unital]
      refine iSup₂_le fun ν hν ↦ ?_
      obtain ⟨i, rfl⟩ := spectrum_jordanNormalMatrix_subset_range d.rs d.μs d.hsums d.hrs_pos hν
      refine ENNReal.coe_le_coe.mpr ((Real.le_toNNReal_iff_coe_le (Real.sqrt_nonneg _)).mpr ?_)
      change ‖d.μs i‖ ≤ Real.sqrt (S_sq.max' hS_sq_ne)
      exact (Real.sqrt_sq (norm_nonneg (d.μs i))).symm.trans_le
        (Real.sqrt_le_sqrt (Finset.le_max' S_sq _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    have hrad_le : ENNReal.toReal (spectralRadius ℂ Js) ≤
        Real.sqrt (stableSpecMaxSq (closedLoop A G Xstar)) := by
      rw [hsSup_eq]
      exact ((ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hspec_le)
        ENNReal.ofReal_ne_top).mpr hspec_le).trans_eq (ENNReal.toReal_ofReal (Real.sqrt_nonneg _))
    exact (pow_le_pow_left₀ ENNReal.toReal_nonneg hrad_le 2).trans_eq (Real.sq_sqrt hnonneg)
  let Z := dareIter As Gs d.Hs d.Hs
  have hiter_cong (k : ℕ) (hk : 1 ≤ k) :
      (d.P.val)ᴴ * dareIter A G H H k * d.P.val = threeBlockDiag d.hm 0 0 (Z k) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction m with
    | zero => simpa only [Nat.add_zero, Z, dareIter_one] using d.hH_cong
    | succ m ih =>
      have h1 : 1 ≤ 1 + m := by omega
      rw [← add_assoc, dareIter_succ A G H H h1]
      dsimp only [Z]
      rw [dareIter_succ As Gs d.Hs d.Hs h1]
      exact conjTranspose_threeBlock_dareOp_zero_left d.P hGs_psd d.hH_cong (ih h1)
        hGs_blk hAs_blk hA21_zero (posSemidef_dareIter hGs_psd d.hHs_psd d.hHs_psd (1 + m))
  have hP_lim : Tendsto (fun k ↦ (d.P.val)ᴴ * dareIter A G H H k * d.P.val) atTop
      (𝓝 ((d.P.val)ᴴ * Xstar * d.P.val)) :=
    (tendsto_const_nhds.mul hconv.2.1).mul tendsto_const_nhds
  have hZ_lim : Tendsto Z atTop (𝓝 Ys) := tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
    have hcomp := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hP_lim (e (Sum.inr i)))) (e (Sum.inr j))
    rw [show ((d.P.val)ᴴ * Xstar * d.P.val) (e (Sum.inr i)) (e (Sum.inr j)) = Ys i j by
      rw [hY_cong]; simp [threeBlockDiag_def, e, Matrix.reindex_apply]] at hcomp
    exact hcomp.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ by
      rw [hiter_cong k hk]; simp [threeBlockDiag_def, e, Matrix.reindex_apply])
  have hY₁_zero : Y₁ = 0 := by
    ext i j
    have hcomp := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hP_lim
      (e (Sum.inl (Sum.inl i))))) (e (Sum.inl (Sum.inl j)))
    rw [show ((d.P.val)ᴴ * Xstar * d.P.val) (e (Sum.inl (Sum.inl i)))
        (e (Sum.inl (Sum.inl j))) = Y₁ i j by
      rw [hY_cong]; simp [threeBlockDiag_def, e, Matrix.reindex_apply]] at hcomp
    exact tendsto_nhds_unique hcomp (tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono
      fun k hk ↦ by
        change (0 : ℂ) = ((d.P.val)ᴴ * dareIter A G H H k * d.P.val)
          (e (Sum.inl (Sum.inl i))) (e (Sum.inl (Sum.inl j)))
        rw [hiter_cong k hk]; simp [threeBlockDiag_def, e, Matrix.reindex_apply]))
  have hZ_l2_rate : Filter.limsup (fun k : ℕ ↦ ‖Z k - Ys‖ ^ ((k : ℝ)⁻¹)) Filter.atTop ≤
      (ENNReal.toReal (spectralRadius ℂ (closedLoop As Gs Ys))) ^ 2 := by
    have hZ_rate := dareIter_limsup_le_spectralRadius_sq hGs_psd
      (fun k _ ↦ posSemidef_dareIter hGs_psd d.hHs_psd d.hHs_psd k)
      (fun k hk ↦ dareIter_succ As Gs d.Hs d.Hs hk) hZ_lim (LinearEquiv.refl ℂ (Fin d.m₃ → ℂ))
    rwa [show (fun k : ℕ ↦ (inducedMatrixNorm (LinearEquiv.refl ℂ (Fin d.m₃ → ℂ))
          (Ys - Z k)) ^ ((k : ℝ)⁻¹)) =
        (fun k : ℕ ↦ (inducedMatrixNorm (LinearEquiv.refl ℂ (Fin d.m₃ → ℂ))
          (Z k - Ys)) ^ ((k : ℝ)⁻¹)) from
        funext fun k ↦ by rw [← neg_sub (Z k) Ys, inducedMatrixNorm_neg],
      limsup_inducedMatrixNorm_rpow_inv_eq_l2] at hZ_rate
  have hP_conj_inv : (d.P.inv)ᴴ * (d.P.val)ᴴ = 1 := by
    rw [← conjTranspose_mul, d.P.val_inv, conjTranspose_one]
  let C_P : ℝ := ‖(d.P.inv)ᴴ‖ * ‖d.P.inv‖ + 1
  have hdiff_bound (k : ℕ) (hk : 1 ≤ k) : ‖dareIter A G H H k - Xstar‖ ≤ C_P * ‖Z k - Ys‖ := by
    have hconj_diff : (d.P.val)ᴴ * (dareIter A G H H k - Xstar) * d.P.val =
        threeBlockDiag d.hm 0 0 (Z k - Ys) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hiter_cong k hk, hY_cong, hY₁_zero]
      ext a b
      rcases ha : e.symm a with (a₁ | a₂) | a₃ <;> rcases hb : e.symm b with (b₁ | b₂) | b₃ <;>
        simp [threeBlockDiag_def, e, Matrix.reindex_apply, ha, hb]
    rw [show dareIter A G H H k - Xstar =
        (d.P.inv)ᴴ * threeBlockDiag d.hm 0 0 (Z k - Ys) * d.P.inv by
      rw [← hconj_diff]
      simp only [Matrix.mul_assoc, d.P.val_inv, Matrix.mul_one]
      rw [← Matrix.mul_assoc (d.P.inv)ᴴ (d.P.val)ᴴ, hP_conj_inv, Matrix.one_mul]]
    exact (((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
        (norm_nonneg _))).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (l2_opNorm_threeBlockDiag_zero_left d.hm (Z k - Ys)) (norm_nonneg _))
        (norm_nonneg _))).trans (by dsimp [C_P]; nlinarith [norm_nonneg (Z k - Ys)])
  have hX_l2_rate := limsup_rpow_le_of_norm_bound (by positivity : 0 < C_P) hZ_lim
    (hZ_l2_rate.trans hrad_Js_sq) hdiff_bound
  have hX_l2_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun k : ℕ ↦ ‖dareIter A G H H k - Xstar‖ ^ ((k : ℝ)⁻¹)) :=
    isBoundedUnder_rpow_of_tendsto_zero (fun k ↦ norm_nonneg _)
      (by simpa [Xstar, sub_self] using (hconv.2.1.sub (tendsto_const_nhds (x := Xstar))).norm)
      tendsto_natCast_atTop_atTop
  refine ⟨hmin, hconv.2.1, hspec_stab ▸ ⟨d.μs i₀, i₀, rfl⟩, hmax_sq_lt, fun e ↦ ?_⟩
  rw [limsup_inducedMatrixNorm_rpow_inv_eq_l2, isRLinearConvergent_iff_l2]
  exact ⟨hX_l2_rate, hX_l2_bdd, (stableSpecMaxSq (closedLoop A G Xstar) + 1) / 2,
    ⟨by linarith, by linarith⟩, hX_l2_rate.trans (by linarith)⟩

/-- **Theorem `\ref{solution}` (`H = 0` remark)**: When `H = 0`, the minimal positive
semidefinite solution is `minimalDareSol A G 0 = 0`, `dareIter A G 0 0 k = 0` for all `k`,
`closedLoop A G (minimalDareSol A G 0) = A`, and
`spectralRadius ℂ (closedLoop A G (minimalDareSol A G 0)) = spectralRadius ℂ A`. -/
theorem dareIter_zero_of_H_eq_zero (A G : Matrix (Fin n) (Fin n) ℂ) :
    minimalDareSol A G 0 = 0 ∧ isMinimalPosSemidefSol A G 0 0 ∧
      (∀ k : ℕ, dareIter A G 0 0 k = 0) ∧
      closedLoop A G (minimalDareSol A G 0) = A ∧
      spectralRadius ℂ (closedLoop A G (minimalDareSol A G 0)) = spectralRadius ℂ A := by
  have hiter0 (m : ℕ) : (dareOp A G 0)^[m] 0 = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, dareOp_zero]
  have hmin0 : minimalDareSol A G 0 = 0 := by
    rw [minimalDareSol_def]
    simp_rw [hiter0]
    exact loewnerLim_eq_of_tendsto tendsto_const_nhds
  have hcl : closedLoop A G (minimalDareSol A G 0) = A := by
    rw [hmin0, closedLoop_def, Matrix.mul_zero, add_zero,
      Matrix.inv_eq_right_inv (Matrix.mul_one 1), Matrix.one_mul]
  exact ⟨hmin0, isMinimalPosSemidefSol_iff.mpr ⟨PosSemidef.zero, dareOp_zero A G 0,
      fun S hS _ ↦ Matrix.nonneg_iff_posSemidef.mpr hS⟩,
    fun k ↦ by rw [dareIter_def, hiter0], hcl, congrArg (spectralRadius ℂ) hcl⟩

/-- **Scalar Remark (L966–969, repaired)**: For `n = 1`, `g > 0`, `a ∈ ℂ` with `1 ≤ ‖a‖`, and
`H = 0`, the scalar DARE has the two positive semidefinite solutions `X₁ = 0` (with
`closedLoop A G X₁ = A`) and `X₂ = ((‖a‖² - 1) / g : ℝ)` (with
`closedLoop A G X₂ = [[(star a)⁻¹]]`, having norm `1 / ‖a‖`). -/
theorem scalar_dare_two_solutions {g : ℝ} (hg : 0 < g) {a : ℂ} (ha : 1 ≤ ‖a‖) :
    let A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ a
    let G : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (g : ℂ)
    let H : Matrix (Fin 1) (Fin 1) ℂ := 0
    let X₁ : Matrix (Fin 1) (Fin 1) ℂ := 0
    let X₂ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (((‖a‖ ^ 2 - 1) / g : ℝ) : ℂ)
    X₁.PosSemidef ∧ dareOp A G H X₁ = X₁ ∧ closedLoop A G X₁ = A ∧
      X₂.PosSemidef ∧ dareOp A G H X₂ = X₂ ∧
      closedLoop A G X₂ = Matrix.of fun _ _ ↦ (star a)⁻¹ := by
  intro A G H X₁ X₂
  have ha_ne : a ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at ha; linarith
  have ha_sq : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hX₂_psd : X₂.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.IsHermitian.ext fun i j ↦ by fin_cases i; fin_cases j; simp [X₂], fun x ↦ by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, X₂, Matrix.of_apply, Pi.star_apply]
      rw [show star (x 0) * ((((‖a‖ ^ 2 - 1) / g : ℝ) : ℂ) * x 0) =
          (((‖a‖ ^ 2 - 1) / g * ‖x 0‖ ^ 2 : ℝ) : ℂ) by
        rw [mul_left_comm, mul_comm (star (x 0)) (x 0), RCLike.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_mul]]
      exact Complex.zero_le_real.mpr (mul_nonneg (div_nonneg (by nlinarith) hg.le) (sq_nonneg _))⟩
  have hinv_1GX₂ : (1 + G * X₂)⁻¹ = Matrix.of fun _ _ ↦ (((‖a‖ ^ 2 : ℝ) : ℂ))⁻¹ :=
    Matrix.inv_eq_right_inv <| by
      have hg_c : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
      ext i j; fin_cases i; fin_cases j
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.add_apply, Matrix.one_apply,
        ite_true, G, X₂, Matrix.of_apply]
      push_cast; field_simp; ring
  have hcl₂ : closedLoop A G X₂ = Matrix.of fun _ _ ↦ (star a)⁻¹ := by
    rw [closedLoop_def, hinv_1GX₂]; ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, A]
    rw [← ha_sq, mul_inv, mul_comm a⁻¹ (star a)⁻¹, mul_assoc, inv_mul_cancel₀ ha_ne, mul_one]
  refine ⟨PosSemidef.zero, dareOp_zero A G 0, by
      rw [closedLoop_def, Matrix.mul_zero, add_zero,
        Matrix.inv_eq_right_inv (Matrix.mul_one 1), Matrix.one_mul], hX₂_psd, ?_, hcl₂⟩
  rw [dareOp_def, Matrix.mul_assoc (Aᴴ * X₂) _ A, ← closedLoop_def, hcl₂]
  ext i j; fin_cases i; fin_cases j
  simp only [Matrix.add_apply, Matrix.zero_apply, zero_add, Matrix.mul_apply, Fin.sum_univ_one,
    A, X₂, H, Matrix.of_apply, conjTranspose_apply]
  rw [mul_assoc, mul_comm _ (star a)⁻¹, ← mul_assoc, mul_inv_cancel₀ (star_ne_zero.mpr ha_ne),
    one_mul]

/-- **Corollary `\ref{thm:pdd}` (repaired)**: Under `G ≥ 0` and `H ≥ 0`, if there exists a positive
definite solution `Xplus.PosDef` of `dareOp A G H Xplus = Xplus`, then:
1. `isDiscreteLyapStable (closedLoop A G Xplus)`;
2. `(dareSuperSet A G H).Nonempty`, `dareIter A G H H` converges to `X_⋆ = minimalDareSol A G H`,
   and `isMinimalPosSemidefSol A G H X_⋆`;
3. if `H ≠ 0`, `dareIter A G H H` converges R-linearly to `X_⋆` with rate bounded by
   `stableSpecMaxSq (closedLoop A G X_⋆) < 1`;
4. if `H.PosDef`, then `X_⋆.PosDef`, `isStabilizing A G H X_⋆`, and
   `isDiscreteLyapStable (closedLoop A G X_⋆)`. -/
theorem posDef_dareSol_minimal_convergence {A G H Xplus : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hXplus : Xplus.PosDef)
    (hsol : dareOp A G H Xplus = Xplus) :
    let Xstar := minimalDareSol A G H
    isDiscreteLyapStable (closedLoop A G Xplus) ∧
      (dareSuperSet A G H).Nonempty ∧
      Tendsto (dareIter A G H H) atTop (𝓝 Xstar) ∧
      isMinimalPosSemidefSol A G H Xstar ∧
      (H ≠ 0 → ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (e : (Fin n → ℂ) ≃ₗ[ℂ] V),
        Filter.limsup (fun k : ℕ ↦
            (inducedMatrixNorm e (dareIter A G H H k - Xstar)) ^ ((k : ℝ)⁻¹)) Filter.atTop ≤
          stableSpecMaxSq (closedLoop A G Xstar) ∧
        IsRLinearConvergent e (dareIter A G H H) Xstar) ∧
      (H.PosDef → Xstar.PosDef ∧ isStabilizing A G H Xstar ∧
        isDiscreteLyapStable (closedLoop A G Xstar)) := by
  have hne : (dareSuperSet A G H).Nonempty :=
    ⟨Xplus, mem_dareSuperSet_iff.mpr ⟨hXplus.posSemidef, hsol.le⟩⟩
  have hconv := dareIter_converges_minimalSol hG hH hne hH le_rfl
  refine ⟨posDef_dareSol_isDiscreteLyapStable hG hH hXplus hsol, hne, hconv.2.1, hconv.2.2.1,
    fun hH_ne _ _ _ e ↦ (dareIter_converges_minimalSol_rLinear hG hH hne hH_ne).2.2.2.2 e,
    fun hH_pos ↦ ?_⟩
  have hmin' := isMinimalPosSemidefSol_iff.mp hconv.2.2.1
  have hXstar_pos : (minimalDareSol A G H).PosDef := by
    rw [← hmin'.2.1, dareOp_def, Matrix.mul_assoc Aᴴ (minimalDareSol A G H) _]
    exact hH_pos.add_posSemidef
      ((posSemidef_mul_one_add_mul_inv hG hmin'.1).conjTranspose_mul_mul_same A)
  obtain ⟨hasymp, hstab⟩ :=
    posDef_dareSol_isDiscreteAsympStable_of_posDef hG hH_pos hXstar_pos hmin'.2.1
  exact ⟨hXstar_pos, hstab, isDiscreteLyapStable_of_isDiscreteAsympStable hasymp⟩

end RLinearConvergence

end Papers.arxiv_2110_11706
