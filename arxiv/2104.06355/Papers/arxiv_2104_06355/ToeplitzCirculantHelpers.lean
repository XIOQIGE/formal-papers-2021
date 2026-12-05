module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Burnashev, "On Minimax Detection of
   Gaussian Stochastic Sequences and Gaussian Stationary Signals", arXiv:2104.06355 (v1),
   https://arxiv.org/abs/2104.06355. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.Analysis.Toeplitz.Distribution
public import Papers.arxiv_2104_06355.ToeplitzSzegoBridge
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Circulant, Schatten-1, and Reindexing Helpers for `arXiv:2104.06355v1`

This module extracts the Schatten-1 truncation, operator-norm, clamping, reindexing, and
`L¹`-to-measure convergence lemmas used in `Papers/arxiv_2104_06355/ToeplitzInvApprox.lean` to
prove `hasSymbolEigenvalueDist_inv_add_two_add_realToeplitzSymbol` via circulant a.c.s.
approximation.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2104_06355

open scoped Matrix.Norms.L2Operator in
/-- Split a matrix with Schatten-1 norm at most `ε * n` into a low-rank part `R`
(`rank R ≤ √ε * n`) and an operator-norm small part `N` (`‖N‖₂ ≤ √ε`). -/
theorem exists_rank_opNorm_split_of_schattenNorm_one_le {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hbound : Matrix.schattenNorm 1 M ≤ ε * (n : ℝ)) :
    ∃ R N : Matrix (Fin n) (Fin n) ℂ,
      M = R + N ∧ (R.rank : ℝ) ≤ √ε * (n : ℝ) ∧
        ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) N‖ ≤ √ε := by
  let δ : ℝ := √ε
  have hδ_nonneg : 0 ≤ δ := Real.sqrt_nonneg ε
  rcases eq_or_lt_of_le hδ_nonneg with hδ0 | hδ_pos
  · have hε0 : ε = 0 := by nlinarith [Real.mul_self_sqrt hε]
    have hle0 : Matrix.schattenNorm 1 M ≤ 0 := by simpa [hε0] using hbound
    have hM0 : M = 0 := (Matrix.schattenNorm_eq_zero_iff one_pos (A := M)).mp
      (le_antisymm hle0 (Matrix.schattenNorm_nonneg 1 M))
    exact ⟨0, 0, by simp [hM0], by simp only [Matrix.rank_zero, CharP.cast_eq_zero]; positivity,
      by simp⟩
  obtain ⟨U, V, hM_svd⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary M
  let σ : Fin n → ℝ := fun j ↦ M.toEuclideanLin.singularValues j
  let dR : Fin n → ℂ := fun j ↦ if δ < σ j then (σ j : ℂ) else 0
  let dN : Fin n → ℂ := fun j ↦ if δ < σ j then 0 else (σ j : ℂ)
  let R : Matrix (Fin n) (Fin n) ℂ :=
    (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal dR * (V : Matrix (Fin n) (Fin n) ℂ)
  let N : Matrix (Fin n) (Fin n) ℂ :=
    (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal dN * (V : Matrix (Fin n) (Fin n) ℂ)
  refine ⟨R, N, ?_, ?_, ?_⟩
  · have hdiag : Matrix.diagonal dR + Matrix.diagonal dN =
        Matrix.diagonal fun j ↦ (σ j : ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; by_cases hlt : δ < σ i <;> simp [dR, dN, hlt]
      · simp [hij]
    calc M = (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun j ↦ (σ j : ℂ)) *
          (V : Matrix (Fin n) (Fin n) ℂ) := hM_svd
      _ = (U : Matrix (Fin n) (Fin n) ℂ) * (Matrix.diagonal dR + Matrix.diagonal dN) *
            (V : Matrix (Fin n) (Fin n) ℂ) := by rw [hdiag]
      _ = R + N := by simp only [R, N, Matrix.mul_add, Matrix.add_mul]
  · classical
    have hrank_R : R.rank = Fintype.card {j : Fin n // dR j ≠ 0} := by
      have hU_det : IsUnit (U : Matrix (Fin n) (Fin n) ℂ).det := Matrix.UnitaryGroup.det_isUnit U
      have hV_det : IsUnit (V : Matrix (Fin n) (Fin n) ℂ).det := Matrix.UnitaryGroup.det_isUnit V
      dsimp only [R]
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hV_det,
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ hU_det, Matrix.rank_diagonal]
    have hcount_mul : δ * (R.rank : ℝ) ≤ Matrix.schattenNorm 1 M := by
      rw [hrank_R, Matrix.schattenNorm_one, Fintype.card_fin]
      have hsub : δ * (Fintype.card {j : Fin n // dR j ≠ 0} : ℝ) =
          ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ dR j ≠ 0), δ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm, Fintype.card_subtype]
      rw [hsub]
      calc ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ dR j ≠ 0), δ
          ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ dR j ≠ 0), σ j := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [Finset.mem_filter] at hj
            by_cases hgt : δ < σ j
            · exact hgt.le
            · simp [dR, hgt] at hj
        _ ≤ ∑ j : Fin n, σ j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦
              M.toEuclideanLin.singularValues_nonneg j
    have hbound' : Matrix.schattenNorm 1 M ≤ (δ * δ) * (n : ℝ) := by
      rw [Real.mul_self_sqrt hε]; exact hbound
    exact le_of_mul_le_mul_left (hcount_mul.trans (by simpa [mul_assoc] using hbound')) hδ_pos
  · have hnorm : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) N‖ = ‖Matrix.diagonal dN‖ := by
      rw [Matrix.l2_opNorm_toEuclideanCLM]
      dsimp only [N]
      rw [Matrix.mul_assoc, CStarRing.norm_coe_unitary_mul (U : Matrix.unitaryGroup (Fin n) ℂ),
        CStarRing.norm_mul_coe_unitary _ V]
    rw [hnorm, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg hδ_nonneg).mpr fun j ↦ ?_
    by_cases hj : δ < σ j
    · simp [dN, hj, hδ_nonneg]
    · push Not at hj
      simp only [dN, hj.not_gt, ↓reduceIte, Complex.norm_real]
      rw [Real.norm_of_nonneg (M.toEuclideanLin.singularValues_nonneg j)]
      exact hj

/-- Schatten-1 norm of a complex diagonal matrix equals the sum of entry norms. -/
theorem schattenNorm_one_diagonal_eq_sum {n : ℕ} (d : Fin n → ℂ) :
    Matrix.schattenNorm 1 (Matrix.diagonal d) = ∑ i : Fin n, ‖d i‖ := by
  let perm : Equiv.Perm (Fin n) := Tuple.sortDesc fun i ↦ ‖d i‖
  have hanti : Antitone fun j : Fin n ↦ ‖d (perm j)‖ := Tuple.antitone_sortDesc fun i ↦ ‖d i‖
  have hsv (j : Fin n) :
      (Matrix.diagonal d).toEuclideanLin.singularValues j = ‖d (perm j)‖ := by
    simpa only [Matrix.toEuclideanLin_eq_toLin_orthonormal] using
      Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin n) ℂ) d perm hanti j
  rw [Matrix.schattenNorm_one, Fintype.card_fin]
  calc ∑ j : Fin n, (Matrix.diagonal d).toEuclideanLin.singularValues j
      = ∑ j : Fin n, ‖d (perm j)‖ := Finset.sum_congr rfl fun j _ ↦ hsv j
    _ = ∑ i : Fin n, ‖d i‖ := Equiv.sum_comp perm fun i ↦ ‖d i‖

open scoped Matrix.Norms.L2Operator in
/-- Euclidean operator bound on `(A⁻¹).map Complex.ofReal` when `m ≤ λ_i(A)` with `0 < m`. -/
theorem op_bound_real_inv_map {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {m : ℝ} (hm : 0 < m) (heig : ∀ i : Fin n, m ≤ hA.1.eigenvalues i)
    (y : EuclideanSpace ℂ (Fin n)) :
    ‖((A⁻¹.map Complex.ofReal).toEuclideanLin y)‖ ≤ m⁻¹ * ‖y‖ := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_mul : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.mul_star_self_of_mem hA.1.eigenvectorUnitary.prop
  have hU_mul' : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem hA.1.eigenvectorUnitary.prop
  have hA_eq : A = U * Matrix.diagonal hA.1.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using
      hA.1.spectral_theorem
  have hD_inv : Matrix.diagonal hA.1.eigenvalues *
      Matrix.diagonal (fun i ↦ (hA.1.eigenvalues i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j <;> simp [hij, (hA.eigenvalues_pos _).ne', Matrix.one_apply]
  have hAinv_eq : A⁻¹ = U * Matrix.diagonal (fun i ↦ (hA.1.eigenvalues i)⁻¹) * Uᴴ := by
    refine Matrix.inv_eq_right_inv ?_
    calc A * (U * Matrix.diagonal (fun i ↦ (hA.1.eigenvalues i)⁻¹) * Uᴴ)
        = U * (Matrix.diagonal hA.1.eigenvalues * (Uᴴ * U) *
            Matrix.diagonal (fun i ↦ (hA.1.eigenvalues i)⁻¹)) * Uᴴ := by
          nth_rw 1 [hA_eq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU_mul', Matrix.mul_one, hD_inv, Matrix.mul_one, hU_mul]
  let Uℂ : Matrix (Fin n) (Fin n) ℂ := U.map Complex.ofReal
  have hUℂ_unit : Uℂ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have hct : Uℂᴴ = Uᴴ.map Complex.ofReal := by
      ext i j; simp [Uℂ, Matrix.conjTranspose_apply]
    rw [Matrix.star_eq_conjTranspose, hct]
    have h1 : (Uᴴ * U).map Complex.ofRealHom =
        (1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofRealHom :=
      congrArg (Matrix.map · Complex.ofRealHom) hU_mul'
    rw [Matrix.map_mul, Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)] at h1
    exact h1
  let dℂ : Fin n → ℂ := fun i ↦ ((hA.1.eigenvalues i)⁻¹ : ℝ)
  have hmap_diag : (Matrix.diagonal fun i ↦ (hA.1.eigenvalues i)⁻¹).map Complex.ofRealHom =
      Matrix.diagonal dℂ := by
    ext i j; by_cases hij : i = j <;> simp [dℂ, hij]
  have hinv_map : A⁻¹.map Complex.ofReal = Uℂ * Matrix.diagonal dℂ * Uℂᴴ := by
    have hct : Uℂᴴ = Uᴴ.map Complex.ofReal := by
      ext i j; simp [Uℂ, Matrix.conjTranspose_apply]
    have h1 : A⁻¹.map Complex.ofRealHom =
        ((U * Matrix.diagonal (fun i ↦ (hA.1.eigenvalues i)⁻¹)) * Uᴴ).map Complex.ofRealHom :=
      congrArg (Matrix.map · Complex.ofRealHom) hAinv_eq
    rw [Matrix.map_mul, Matrix.map_mul, hmap_diag] at h1
    rw [hct]; exact h1
  let uℂ : Matrix.unitaryGroup (Fin n) ℂ := ⟨Uℂ, hUℂ_unit⟩
  have hUℂ_star : Uℂᴴ = ↑(star uℂ) := by
    simp [uℂ, Matrix.star_eq_conjTranspose]
  have hnorm_mat : ‖A⁻¹.map Complex.ofReal‖ = ‖Matrix.diagonal dℂ‖ := by
    rw [hinv_map, Matrix.mul_assoc, hUℂ_star,
      CStarRing.norm_coe_unitary_mul uℂ,
      CStarRing.norm_mul_coe_unitary (Matrix.diagonal dℂ) (star uℂ)]
  have hdiag_le : ‖Matrix.diagonal dℂ‖ ≤ m⁻¹ := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hm.le)).mpr fun i ↦ ?_
    simp only [dℂ, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (hA.eigenvalues_pos i).le)]
    exact inv_anti₀ hm (heig i)
  calc ‖(A⁻¹.map Complex.ofReal).toEuclideanLin y‖
      = ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (A⁻¹.map Complex.ofReal) y‖ := rfl
    _ ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (A⁻¹.map Complex.ofReal)‖ * ‖y‖ :=
        ContinuousLinearMap.le_opNorm _ y
    _ = ‖A⁻¹.map Complex.ofReal‖ * ‖y‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
    _ ≤ m⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_right (hnorm_mat ▸ hdiag_le) (norm_nonneg y)

open scoped Matrix.Norms.L2Operator in
/-- Euclidean operator bound on `U * diag(d) * Uᴴ` when `|d j| ≤ c`. -/
theorem op_bound_unitary_conj_diagonal {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (d : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) (hd : ∀ j, |d j| ≤ c)
    (y : EuclideanSpace ℂ (Fin n)) :
    ‖((U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun j ↦ (d j : ℂ)) *
        (U : Matrix (Fin n) (Fin n) ℂ)ᴴ).toEuclideanLin y‖ ≤ c * ‖y‖ := by
  have hU_star : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ = ↑(star U) := by
    simp [Matrix.star_eq_conjTranspose]
  have hnorm_mat :
      ‖(U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun j ↦ (d j : ℂ)) *
          (U : Matrix (Fin n) (Fin n) ℂ)ᴴ‖ ≤ c := by
    rw [Matrix.mul_assoc, hU_star, CStarRing.norm_coe_unitary_mul U,
      CStarRing.norm_mul_coe_unitary _ (star U), Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg hc).mpr fun j ↦ ?_
    simpa [Complex.norm_real, Real.norm_eq_abs] using hd j
  calc ‖((U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun j ↦ (d j : ℂ)) *
          (U : Matrix (Fin n) (Fin n) ℂ)ᴴ).toEuclideanLin y‖
      = ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
          ((U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun j ↦ (d j : ℂ)) *
            (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) y‖ := rfl
    _ ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
          ((U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun j ↦ (d j : ℂ)) *
            (U : Matrix (Fin n) (Fin n) ℂ)ᴴ)‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ y
    _ = ‖(U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun j ↦ (d j : ℂ)) *
          (U : Matrix (Fin n) (Fin n) ℂ)ᴴ‖ * ‖y‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
    _ ≤ c * ‖y‖ := mul_le_mul_of_nonneg_right hnorm_mat (norm_nonneg y)

/-- Clamping `x` to `[a, b]` moves `x` by at most `|y - x|` whenever `y ∈ [a, b]`. -/
theorem abs_clamp_sub_le {a b x y : ℝ} (hy : y ∈ Set.Icc a b) :
    |max a (min b x) - x| ≤ |y - x| := by
  by_cases h1 : x < a
  · have ha : min b x = x := min_eq_right (h1.le.trans (hy.1.trans hy.2))
    rw [ha, max_eq_left h1.le, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [hy.1])]
    linarith [hy.1]
  · push Not at h1
    by_cases h2 : b < x
    · have hb : min b x = b := min_eq_left h2.le
      rw [hb, max_eq_right (hy.1.trans hy.2), abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith [hy.2])]
      linarith [hy.2]
    · push Not at h2
      have hx : max a (min b x) = x := by rw [min_eq_right h2, max_eq_right h1]
      simp [hx, abs_nonneg]

/-- Clamping `x` to `[a, b]` is `1`-Lipschitz toward any `y ∈ [a, b]`. -/
theorem abs_clamp_mem_sub_le {a b x y : ℝ} (hy : y ∈ Set.Icc a b) :
    |y - max a (min b x)| ≤ |y - x| := by
  by_cases h1 : x < a
  · have ha : min b x = x := min_eq_right (h1.le.trans (hy.1.trans hy.2))
    rw [ha, max_eq_left h1.le, abs_of_nonneg (by linarith [hy.1]),
      abs_of_nonneg (by linarith [hy.1])]
    linarith
  · push Not at h1
    by_cases h2 : b < x
    · have hb : min b x = b := min_eq_left h2.le
      rw [hb, max_eq_right (hy.1.trans hy.2), abs_of_nonpos (by linarith [hy.2]),
        abs_of_nonpos (by linarith [hy.2])]
      linarith
    · push Not at h2
      rw [min_eq_right h2, max_eq_right h1]

/-- Schatten-1 ideal inequality `‖L M R‖₁ ≤ c * d * ‖M‖₁`. -/
theorem schattenNorm_one_mul_mul_le {n : ℕ} (L M R : Matrix (Fin n) (Fin n) ℂ)
    {c d : ℝ} (hd : 0 ≤ d)
    (hL : ∀ y : EuclideanSpace ℂ (Fin n), ‖L.toEuclideanLin y‖ ≤ c * ‖y‖)
    (hR : ∀ x : EuclideanSpace ℂ (Fin n), ‖R.toEuclideanLin x‖ ≤ d * ‖x‖) :
    Matrix.schattenNorm 1 (L * M * R) ≤ c * d * Matrix.schattenNorm 1 M := by
  have h1 : (1 : ℝ≥0∞).toReal = 1 := by simp
  have hcomp : (L * M * R).toEuclideanLin =
      L.toEuclideanLin ∘ₗ (M.toEuclideanLin ∘ₗ R.toEuclideanLin) := by
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]; rfl
  have hL_eq : Matrix.schattenNorm 1 (L * M * R) =
      TauCeti.UnitarilyInvariantSeminorm.schatten ℂ (EuclideanSpace ℂ (Fin n))
        (EuclideanSpace ℂ (Fin n)) 1 (L * M * R).toEuclideanLin :=
    h1 ▸ Matrix.schattenNorm_eq_tauCeti_schatten (p := 1) (by simp) _
  have hM_eq : Matrix.schattenNorm 1 M =
      TauCeti.UnitarilyInvariantSeminorm.schatten ℂ (EuclideanSpace ℂ (Fin n))
        (EuclideanSpace ℂ (Fin n)) 1 M.toEuclideanLin :=
    h1 ▸ Matrix.schattenNorm_eq_tauCeti_schatten (p := 1) (by simp) _
  rw [hL_eq, hM_eq, hcomp]
  exact (TauCeti.UnitarilyInvariantSeminorm.schatten_comp_comp_le 1
    L.toEuclideanLin M.toEuclideanLin R.toEuclideanLin hL hd hR).trans_eq (by ring)

/-- Schatten-1 invariance bound under simultaneous index equivalence `e : Fin m ≃ Fin n`. -/
theorem schattenNorm_one_reindex_le {m n : ℕ} (e : Fin m ≃ Fin n)
    (M : Matrix (Fin m) (Fin m) ℂ) :
    Matrix.schattenNorm 1 (M.reindex e e) ≤ Matrix.schattenNorm 1 M := by
  let P₁ : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ x (e.symm i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let P₂ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin m) :=
    { toFun := fun y ↦ WithLp.toLp 2 fun j ↦ y (e j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcomp : (M.reindex e e).toEuclideanLin = P₁ ∘ₗ (M.toEuclideanLin ∘ₗ P₂) := by
    ext1 x; apply PiLp.ext; intro i
    simp only [LinearMap.comp_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.reindex_apply, Matrix.submatrix_apply, P₁, P₂]
    refine Eq.trans ?_ (e.symm.sum_comp fun j ↦ M (e.symm i) j * x.ofLp (e j))
    exact Finset.sum_congr rfl fun k _ ↦ by simp
  have hP₁ : ∀ y, ‖P₁ y‖ ≤ 1 * ‖y‖ := fun y ↦ by
    rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg y)
    simp only [PiLp.norm_sq_eq_of_L2, P₁]
    exact le_of_eq (e.symm.sum_comp fun j ↦ ‖y j‖ ^ 2)
  have hP₂ : ∀ x, ‖P₂ x‖ ≤ 1 * ‖x‖ := fun x ↦ by
    rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg x)
    simp only [PiLp.norm_sq_eq_of_L2, P₂]
    exact le_of_eq (e.sum_comp fun i ↦ ‖x i‖ ^ 2)
  have h1 : (1 : ℝ≥0∞).toReal = 1 := by simp
  have hL_eq : Matrix.schattenNorm 1 (M.reindex e e) =
      TauCeti.UnitarilyInvariantSeminorm.schatten ℂ (EuclideanSpace ℂ (Fin n))
        (EuclideanSpace ℂ (Fin n)) 1 (M.reindex e e).toEuclideanLin :=
    h1 ▸ Matrix.schattenNorm_eq_tauCeti_schatten (p := 1) (by simp) _
  have hM_eq : Matrix.schattenNorm 1 M =
      TauCeti.UnitarilyInvariantSeminorm.schatten ℂ (EuclideanSpace ℂ (Fin m))
        (EuclideanSpace ℂ (Fin m)) 1 M.toEuclideanLin :=
    h1 ▸ Matrix.schattenNorm_eq_tauCeti_schatten (p := 1) (by simp) _
  rw [hL_eq, hM_eq, hcomp]
  exact (TauCeti.UnitarilyInvariantSeminorm.schatten_comp_comp_le 1
    P₁ M.toEuclideanLin P₂ hP₁ zero_le_one hP₂).trans_eq (by ring)

/-- Submultiplicativity of matrix rank for triple products `L * M * R`. -/
theorem rank_mul_mul_le {n : ℕ} (L M R : Matrix (Fin n) (Fin n) ℂ) :
    (L * M * R).rank ≤ M.rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Simultaneous reindexing preserves matrix multiplication. -/
theorem reindex_mul_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    {R : Type*} [NonUnitalNonAssocSemiring R] (e : ι ≃ κ) (M N : Matrix ι ι R) :
    (M * N).reindex e e = M.reindex e e * N.reindex e e := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (e.symm.sum_comp fun k ↦ M (e.symm i) k * N k (e.symm j)).symm

/-- Simultaneous reindexing commutes with conjugate transpose. -/
theorem reindex_conjTranspose_self {ι κ : Type*}
    {R : Type*} [Star R] (e : ι ≃ κ) (M : Matrix ι ι R) :
    (M.reindex e e)ᴴ = (Mᴴ).reindex e e := by
  ext i j; rfl

/-- Simultaneous reindexing preserves the identity matrix. -/
theorem reindex_one_self {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {R : Type*} [Zero R] [One R] (e : ι ≃ κ) :
    (1 : Matrix ι ι R).reindex e e = 1 := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
    e.symm.injective.eq_iff]

/-- `L¹` convergence on `MeasureTheory.symmPiBox 1` implies convergence in measure. -/
theorem tendstoInMeasure_of_L1_symmPiBox {f : (Fin 1 → ℝ) → ℂ} {fm : ℕ → (Fin 1 → ℝ) → ℂ}
    (hf : IntegrableOn f (MeasureTheory.symmPiBox 1) volume)
    (hfm : ∀ m, IntegrableOn (fm m) (MeasureTheory.symmPiBox 1) volume)
    (htend : Tendsto (fun m ↦ ∫ θ in MeasureTheory.symmPiBox 1, ‖fm m θ - f θ‖) atTop (𝓝 0)) :
    TendstoInMeasure (volume.restrict (MeasureTheory.symmPiBox 1)) fm atTop f := by
  have : IsFiniteMeasure (volume.restrict (MeasureTheory.symmPiBox 1)) :=
    ⟨by simpa using (MeasureTheory.symmPiBox_pos_ne_top 1).2.lt_top⟩
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using htend.div_const ε) (fun _ ↦ measureReal_nonneg) fun m ↦ ?_
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (μ := volume.restrict (MeasureTheory.symmPiBox 1))
    (f := fun θ ↦ ‖fm m θ - f θ‖) (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((hfm m).sub hf).norm ε
  exact (le_div_iff₀' hε).mpr hmarkov

end Papers.arxiv_2104_06355

end
