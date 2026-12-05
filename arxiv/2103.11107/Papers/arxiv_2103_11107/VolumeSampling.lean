module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Deshpande, Rameshwar Pratap, "On
   Subspace Approximation and Subset Selection in Fewer Passes by MCMC Sampling",
   arXiv:2103.11107 (v1), https://arxiv.org/abs/2103.11107. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11107.Defs
public import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.PosDef

/-!
# $\ell_p$ and $\ell_2$ Volume Sampling Approximation Guarantees

This module formalizes the Gram determinant recurrence, parallelotope and simplex volume
identities, cofactor projection bounds, principal minor Cauchy-Binet reduction, and expected
$\ell_p$ and $\ell_2$ subset approximation guarantees under $\alpha$-approximate and exact volume
sampling from *On Subspace Approximation and Subset Selection in Fewer Passes by MCMC Sampling* by
Amit Deshpande and Rameshwar Pratap (`arXiv:2103.11107v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_11107.det_gram_insert`,
  `Papers.arxiv_2103_11107.parallelotopeVol_insert`,
  `Papers.arxiv_2103_11107.simplexVol_pos_iff_linearIndependent`, and
  `Papers.arxiv_2103_11107.parallelotopeVol_le_sum_pointSubspaceDist_mul_erase`: Gram
  determinant recurrence, base-times-height parallelotope formula, linear independence
  characterization of positive simplex volume via `Matrix.det_gram_ne_zero_iff_linearIndependent`,
  and cofactor projection inequality.
* `Papers.arxiv_2103_11107.thm_lp_volume_sampling`,
  `Papers.arxiv_2103_11107.thm_lp_volume_sampling_opt`,
  `Papers.arxiv_2103_11107.thm_lp_volume_sampling_exact`,
  `Papers.arxiv_2103_11107.thm_lp_volume_sampling_subset`, and
  `Papers.arxiv_2103_11107.thm_lp_volume_sampling_subset_exact`: expected $\ell_p$ subset
  approximation bounds under $\alpha$-approximate and exact volume sampling.
* `Papers.arxiv_2103_11107.sum_parallelotopeVol_sq_powersetCard_succ_le`,
  `Papers.arxiv_2103_11107.prop_l2_vol`, `Papers.arxiv_2103_11107.prop_l2_vol_opt`, and
  `Papers.arxiv_2103_11107.prop_l2_vol_exact`: sharp $p = 2$ principal minor inequality and
  expected $\ell_2$ subset approximation bounds under $\alpha$-approximate and exact volume
  sampling.

## Source correspondence

* Section 3.2 (`l_p_subspace.tex`, Proposition 4 `prop:l2-vol`, lines 276–283): `prop_l2_vol`,
  `prop_l2_vol_opt`, `prop_l2_vol_exact`, `prop_l2_vol_opt_exact`.
* Section 3.3 (`l_p_subspace.tex`, Theorem 7, lines 338–343): `thm_lp_volume_sampling`,
  `thm_lp_volume_sampling_opt`, `thm_lp_volume_sampling_exact`, `thm_lp_volume_sampling_subset`,
  `thm_lp_volume_sampling_subset_exact`.
-/

public section

namespace Papers.arxiv_2103_11107

open scoped BigOperators RealInnerProductSpace Matrix

/-! ### Gram Determinant Recurrence, Parallelotope Volume, and Cofactor Projection Inequality -/

private lemma exists_sum_smul_of_mem_subsetSpan {n d : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin n))
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ subsetSpan X S) :
    ∃ c : Fin n → ℝ, y = ∑ j ∈ S, c j • X j := by
  rw [subsetSpan_def] at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨j, hj, rfl⟩
    exact ⟨fun r ↦ if r = j then 1 else 0, by simp [Finset.mem_coe.mp hj]⟩
  | zero => exact ⟨0, by simp⟩
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨c₁, rfl⟩; rcases ih₂ with ⟨c₂, rfl⟩
    exact ⟨fun r ↦ c₁ r + c₂ r, by simp [add_smul, Finset.sum_add_distrib]⟩
  | smul a x _ ih =>
    rcases ih with ⟨c, rfl⟩
    exact ⟨fun r ↦ a * c r, by simp [mul_smul, Finset.smul_sum]⟩

private lemma norm_starProjection_le_norm {d : ℕ}
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    ‖(U.starProjection x : EuclideanSpace ℝ (Fin d))‖ ≤ ‖x‖ := by
  have hpyth := pointSubspaceDist_sq_add_norm_starProjection_sq x U
  have hnonneg : 0 ≤ pointSubspaceDist x U ^ 2 := sq_nonneg _
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg x) (by linarith)

private def insertSumUnitEquiv {α : Type*} [DecidableEq α] (S : Finset α) {i : α} (hi : i ∉ S) :
    S ⊕ Unit ≃ ↥(insert i S) where
  toFun | Sum.inl x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩
        | Sum.inr () => ⟨i, Finset.mem_insert_self i S⟩
  invFun x := if hx : x.1 = i then Sum.inr ()
              else Sum.inl ⟨x.1, Finset.mem_of_mem_insert_of_ne x.2 hx⟩
  left_inv | Sum.inl x => by simp [show (x : α) ≠ i from fun h ↦ hi (h ▸ x.2)]
           | Sum.inr () => by simp
  right_inv x := by
    by_cases hx : x.1 = i
    · simp only [hx, ↓reduceDIte]; exact Subtype.ext hx.symm
    · simp [hx]

/-- Gram determinant recurrence: for any subset $S \subseteq [n]$ and any index $i \notin S$,
$\det G(S \cup \{i\}) = \det G(S) \cdot d(x_i, \mathrm{span}(S))^2$. -/
theorem det_gram_insert {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) {i : Fin n} (hi : i ∉ S) :
    (Matrix.gram ℝ (fun s : ↥(insert i S) ↦ X s.1)).det =
      (Matrix.gram ℝ (fun s : S ↦ X s.1)).det * pointSubspaceDist (X i) (subsetSpan X S) ^ 2 := by
  let U := subsetSpan X S
  let u : EuclideanSpace ℝ (Fin d) := Uᗮ.starProjection (X i)
  obtain ⟨c, hc⟩ := exists_sum_smul_of_mem_subsetSpan X S (U.starProjection_apply_mem (X i))
  have hXi : X i = (∑ s : S, c s.1 • X s.1) + u := by
    have hdecomp := (U.starProjection_add_starProjection_orthogonal (X i)).symm
    rwa [hc, ← Finset.sum_coe_sort S (fun s ↦ c s • X s)] at hdecomp
  have hu_orth : ∀ r : S, ⟪X r.1, u⟫ = 0 := fun r ↦
    U.inner_right_of_mem_orthogonal (mem_subsetSpan_of_mem X r.2)
      (Uᗮ.starProjection_apply_mem (X i))
  have hinner_r : ∀ r : S, ⟪X r.1, X i⟫ = ∑ s : S, ⟪X r.1, X s.1⟫ * c s.1 := fun r ↦ by
    have h1 : ⟪X r.1, X i⟫ = ⟪X r.1, (∑ s : S, c s.1 • X s.1) + u⟫ := by rw [← hXi]
    rw [h1, inner_add_right, hu_orth r, add_zero, inner_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [real_inner_smul_right, mul_comm]
  have hinner_i : ⟪X i, X i⟫ = (∑ s : S, ⟪X i, X s.1⟫ * c s.1) + ‖u‖ ^ 2 := by
    have h0 : ⟪X i, X i⟫ = ⟪X i, (∑ s : S, c s.1 • X s.1) + u⟫ := by rw [← hXi]
    rw [h0, inner_add_right, inner_sum]
    have h1 : ∑ s : S, ⟪X i, c s.1 • X s.1⟫ = ∑ s : S, ⟪X i, X s.1⟫ * c s.1 :=
      Finset.sum_congr rfl fun s _ ↦ by rw [real_inner_smul_right, mul_comm]
    have h2 : ⟪X i, u⟫ = ‖u‖ ^ 2 := by
      have h0' : ⟪X i, u⟫ = ⟪(∑ s : S, c s.1 • X s.1) + u, u⟫ := by rw [← hXi]
      rw [h0', inner_add_left, sum_inner]
      have hzero : ∑ s : S, ⟪c s.1 • X s.1, u⟫ = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by rw [real_inner_smul_left, hu_orth s, mul_zero]
      rw [hzero, zero_add, real_inner_self_eq_norm_sq]
    rw [h1, h2]
  let e := insertSumUnitEquiv S hi
  let M : Matrix (S ⊕ Unit) (S ⊕ Unit) ℝ :=
    (Matrix.gram ℝ (fun s : ↥(insert i S) ↦ X s.1)).submatrix e e
  let R : Matrix (S ⊕ Unit) (S ⊕ Unit) ℝ :=
    Matrix.fromBlocks 1 (Matrix.of fun (s : S) (_ : Unit) ↦ -c s.1) 0 1
  have hR_det : R.det = 1 := by simp [R]
  have hM_det : (Matrix.gram ℝ (fun s : ↥(insert i S) ↦ X s.1)).det = M.det :=
    (Matrix.det_submatrix_equiv_self e (Matrix.gram ℝ (fun s : ↥(insert i S) ↦ X s.1))).symm
  have hMR : M * R = Matrix.fromBlocks (Matrix.gram ℝ (fun s : S ↦ X s.1)) 0
      (Matrix.of fun (_ : Unit) (s : S) ↦ ⟪X i, X s.1⟫)
      (Matrix.of fun (_ _ : Unit) ↦ ‖u‖ ^ 2) := by
    ext r (s | ⟨⟩)
    · rcases r with r | ⟨⟩ <;>
      · simp only [M, R, Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
          PUnit.default_eq_unit, Finset.sum_singleton, Matrix.submatrix_apply,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.of_apply,
          Matrix.zero_apply, mul_zero, add_zero, Matrix.gram_apply, e, insertSumUnitEquiv,
          Equiv.coe_fn_mk]
        rw [Finset.sum_eq_single s]
        exacts [by simp, fun b _ hbs ↦ by rw [Matrix.one_apply_ne hbs, mul_zero],
          fun hs ↦ False.elim (hs (Finset.mem_univ s))]
    · rcases r with r | ⟨⟩
      · simp only [M, R, Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
          PUnit.default_eq_unit, Finset.sum_singleton, Matrix.submatrix_apply,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
          Matrix.one_apply_eq, mul_one, Matrix.zero_apply, Matrix.gram_apply, e,
          insertSumUnitEquiv, Equiv.coe_fn_mk]
        rw [hinner_r r]; simp [mul_neg, Finset.sum_neg_distrib]
      · simp only [M, R, Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
          PUnit.default_eq_unit, Finset.sum_singleton, Matrix.submatrix_apply,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
          Matrix.one_apply_eq, mul_one, Matrix.gram_apply, e, insertSumUnitEquiv,
          Equiv.coe_fn_mk]
        rw [hinner_i]; simp [mul_neg, Finset.sum_neg_distrib]
  have hdet_MR := congrArg Matrix.det hMR
  rw [Matrix.det_mul, hR_det, mul_one, Matrix.det_fromBlocks_zero₁₂] at hdet_MR
  simp only [Matrix.det_unique, PUnit.default_eq_unit, Matrix.of_apply] at hdet_MR
  rw [hM_det, hdet_MR, pointSubspaceDist_eq_norm_starProjection_orthogonal]

/-- The squared parallelotope volume equals the Gram matrix determinant. -/
@[simp, grind =]
theorem sq_parallelotopeVol {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) :
    parallelotopeVol X S ^ 2 = (Matrix.gram ℝ (fun s : S ↦ X s.1)).det := by
  rw [parallelotopeVol_def,
    Real.sq_sqrt (Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ _))]

/-- The parallelotope volume raised to the real power $(2 : \mathbb{R})$ equals the Gram matrix
determinant. -/
theorem parallelotopeVol_rpow_two {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) :
    parallelotopeVol X S ^ (2 : ℝ) = (Matrix.gram ℝ (fun s : S ↦ X s.1)).det := by
  rw [Real.rpow_two, sq_parallelotopeVol]

/-- Parallelotope base-times-height recurrence: for $i \notin S$,
$\mathrm{parallelotopeVol}(\mathcal{X}, S \cup \{i\}) =
\mathrm{parallelotopeVol}(\mathcal{X}, S) \cdot d(x_i, \mathrm{span}(S))$. -/
theorem parallelotopeVol_insert {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) {i : Fin n} (hi : i ∉ S) :
    parallelotopeVol X (insert i S) =
      parallelotopeVol X S * pointSubspaceDist (X i) (subsetSpan X S) := by
  rw [parallelotopeVol_def, parallelotopeVol_def, det_gram_insert X S hi,
    Real.sqrt_mul (Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ _)),
    Real.sqrt_sq (pointSubspaceDist_nonneg (X i) (subsetSpan X S))]

/-- Parallelotope volume decomposition upon erasing a member $i \in R$:
$\mathrm{parallelotopeVol}(\mathcal{X}, R \setminus \{i\}) \cdot
d(x_i, \mathrm{span}(R \setminus \{i\})) = \mathrm{parallelotopeVol}(\mathcal{X}, R)$. -/
theorem parallelotopeVol_erase_mul_pointSubspaceDist {n d : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {R : Finset (Fin n)} {i : Fin n} (hi : i ∈ R) :
    parallelotopeVol X (R.erase i) *
        pointSubspaceDist (X i) (subsetSpan X (R.erase i)) =
      parallelotopeVol X R := by
  rw [← parallelotopeVol_insert X (R.erase i) (Finset.notMem_erase i R), Finset.insert_erase hi]

/-- The Euclidean distance from $x$ to a linear subspace $V$ vanishes if and only if $x \in V$. -/
theorem pointSubspaceDist_eq_zero_iff_mem {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    pointSubspaceDist x V = 0 ↔ x ∈ V := by
  refine ⟨fun h ↦ ?_, pointSubspaceDist_of_mem⟩
  rw [pointSubspaceDist_eq_norm_sub_starProjection, norm_eq_zero, sub_eq_zero] at h
  exact h ▸ V.starProjection_apply_mem x

/-- The Euclidean distance from $x$ to a linear subspace $V$ is strictly positive if and only if
$x \notin V$. -/
theorem pointSubspaceDist_pos_iff_notMem {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    0 < pointSubspaceDist x V ↔ x ∉ V := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, pointSubspaceDist_eq_zero_iff_mem]
  simp [pointSubspaceDist_nonneg]

/-- Positivity of parallelotope volume is equivalent to positivity of the Gram determinant. -/
theorem parallelotopeVol_pos_iff {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) :
    0 < parallelotopeVol X S ↔ 0 < (Matrix.gram ℝ (fun s : S ↦ X s.1)).det := by
  rw [parallelotopeVol_def, Real.sqrt_pos]

/-- Positivity of simplex volume $\mathrm{vol}(\Delta_S)$ is equivalent to positivity of
parallelotope volume. -/
theorem simplexVol_pos_iff {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) : 0 < simplexVol X S ↔ 0 < parallelotopeVol X S := by
  rw [simplexVol_def, div_pos_iff_of_pos_right (Nat.cast_pos.mpr (Nat.factorial_pos S.card))]

/-- For $i \notin S$, the parallelotope volume of $S \cup \{i\}$ is positive if and only if the
parallelotope volume of $S$ is positive and $d(x_i, \mathrm{span}(S)) > 0$. -/
theorem parallelotopeVol_insert_pos_iff {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) {i : Fin n} (hi : i ∉ S) :
    0 < parallelotopeVol X (insert i S) ↔
      0 < parallelotopeVol X S ∧ 0 < pointSubspaceDist (X i) (subsetSpan X S) := by
  rw [parallelotopeVol_insert X S hi]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ mul_pos h₁ h₂⟩
  · exact lt_of_le_of_ne (parallelotopeVol_nonneg X S) fun h0 ↦ by simp [← h0] at h
  · exact lt_of_le_of_ne (pointSubspaceDist_nonneg _ _) fun h0 ↦ by simp [← h0] at h

/-- The parallelotope volume of $S$ is strictly positive if and only if the indexed family of
points $(x_s)_{s \in S}$ is linearly independent over $\mathbb{R}$. -/
theorem parallelotopeVol_pos_iff_linearIndependent {n d : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin n)) :
    0 < parallelotopeVol X S ↔ LinearIndependent ℝ (fun s : S ↦ X s.1) := by
  rw [parallelotopeVol_pos_iff, ← Matrix.det_gram_ne_zero_iff_linearIndependent]
  exact ⟨ne_of_gt,
    fun h ↦ lt_of_le_of_ne (Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ _)) h.symm⟩

/-- The simplex volume $\mathrm{vol}(\Delta_S)$ is strictly positive if and only if the indexed
family of points $(x_s)_{s \in S}$ is linearly independent over $\mathbb{R}$. -/
theorem simplexVol_pos_iff_linearIndependent {n d : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin n)) :
    0 < simplexVol X S ↔ LinearIndependent ℝ (fun s : S ↦ X s.1) := by
  rw [simplexVol_pos_iff, parallelotopeVol_pos_iff_linearIndependent]

/-- When the parallelotope volume of $S$ is strictly positive, $\dim \mathrm{span}(S) = |S|$. -/
theorem finrank_subsetSpan_eq_card_of_parallelotopeVol_pos {n d : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {S : Finset (Fin n)} (h : 0 < parallelotopeVol X S) :
    Module.finrank ℝ (subsetSpan X S) = S.card := by
  have hli := (parallelotopeVol_pos_iff_linearIndependent X S).mp h
  have hrng : X '' (S : Set (Fin n)) = Set.range (fun s : S ↦ X s.1) := by ext y; simp
  rw [subsetSpan_def, hrng, finrank_span_eq_card hli, Fintype.card_coe]

/-- When the simplex volume $\mathrm{vol}(\Delta_S)$ is strictly positive,
$\dim \mathrm{span}(S) = |S|$. -/
theorem finrank_subsetSpan_eq_card_of_simplexVol_pos {n d : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {S : Finset (Fin n)} (h : 0 < simplexVol X S) :
    Module.finrank ℝ (subsetSpan X S) = S.card :=
  finrank_subsetSpan_eq_card_of_parallelotopeVol_pos X ((simplexVol_pos_iff X S).mp h)

/-- Cofactor projection inequality: for any subset $R \subseteq [n]$ and any linear subspace
$V \subseteq \mathbb{R}^d$ with $\dim V < |R|$,
$\mathrm{parallelotopeVol}(\mathcal{X}, R) \le \sum_{i \in R} d(x_i, V) \cdot
\mathrm{parallelotopeVol}(\mathcal{X}, R \setminus \{i\})$. -/
theorem parallelotopeVol_le_sum_pointSubspaceDist_mul_erase {n d : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (R : Finset (Fin n))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV : Module.finrank ℝ V < R.card) :
    parallelotopeVol X R ≤
      ∑ i ∈ R, pointSubspaceDist (X i) V * parallelotopeVol X (R.erase i) := by
  let pV : R → V := fun i ↦ ⟨V.starProjection (X i.1), V.starProjection_apply_mem (X i.1)⟩
  let f : (R → ℝ) →ₗ[ℝ] V := ∑ i : R, (LinearMap.proj i).smulRight (pV i)
  have hf_apply : ∀ c : R → ℝ, f c = ∑ i : R, c i • pV i := fun c ↦ by simp [f, LinearMap.sum_apply]
  have hfinrank : Module.finrank ℝ V < Module.finrank ℝ (R → ℝ) := by
    simpa [Module.finrank_pi, Fintype.card_coe] using hV
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker f) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    have hle := Submodule.finrank_le (LinearMap.range f)
    omega
  have hker_ne : LinearMap.ker f ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos; exact lt_irrefl 0 hker_pos
  obtain ⟨c, hker, hc_ne⟩ := (Submodule.ne_bot_iff (LinearMap.ker f)).mp hker_ne
  rw [LinearMap.mem_ker, hf_apply] at hker
  let w : EuclideanSpace ℝ (Fin d) := ∑ i : R, c i • X i.1
  have hw_orth : w = ∑ i : R, c i • (Vᗮ.starProjection (X i.1) : EuclideanSpace ℝ (Fin d)) := by
    have hV_zero : (V.starProjection w : EuclideanSpace ℝ (Fin d)) = 0 := by
      have hval := congrArg (Subtype.val : V → EuclideanSpace ℝ (Fin d)) hker
      rw [Submodule.coe_sum, Submodule.coe_zero] at hval
      dsimp [w]; rw [map_sum]; simpa [pV] using hval
    have hdecomp := (V.starProjection_add_starProjection_orthogonal w).symm
    rw [hV_zero, zero_add] at hdecomp; rw [hdecomp]; dsimp [w]; rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]
  have hw_norm_le : ‖w‖ ≤ ∑ i : R, |c i| * pointSubspaceDist (X i.1) V := by
    rw [hw_orth]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, pointSubspaceDist_eq_norm_starProjection_orthogonal]
  have hci_vol_le : ∀ i : R,
      |c i| * parallelotopeVol X R ≤ ‖w‖ * parallelotopeVol X (R.erase i.1) := fun i ↦ by
    let Si := R.erase i.1
    let Ui := subsetSpan X Si
    have hproj_w : (Uiᗮ.starProjection w : EuclideanSpace ℝ (Fin d)) =
        c i • (Uiᗮ.starProjection (X i.1) : EuclideanSpace ℝ (Fin d)) := by
      dsimp [w]; rw [map_sum, Finset.sum_eq_single i]
      · rw [map_smul]
      · intro j _ hji
        have hj_mem : j.1 ∈ Si := Finset.mem_erase.mpr ⟨fun h ↦ hji (Subtype.ext h), j.2⟩
        have hzero : (Uiᗮ.starProjection (X j.1) : EuclideanSpace ℝ (Fin d)) = 0 := by
          rw [← norm_eq_zero, ← pointSubspaceDist_eq_norm_starProjection_orthogonal]
          exact pointSubspaceDist_of_mem (mem_subsetSpan_of_mem X hj_mem)
        rw [map_smul, hzero, smul_zero]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have hci_dist : |c i| * pointSubspaceDist (X i.1) Ui ≤ ‖w‖ := by
      have heq : |c i| * pointSubspaceDist (X i.1) Ui =
          ‖(Uiᗮ.starProjection w : EuclideanSpace ℝ (Fin d))‖ := by
        rw [hproj_w, norm_smul, Real.norm_eq_abs,
          pointSubspaceDist_eq_norm_starProjection_orthogonal]
      rw [heq]; exact norm_starProjection_le_norm Uiᗮ w
    have hmul := mul_le_mul_of_nonneg_right hci_dist (parallelotopeVol_nonneg X Si)
    have hvol := parallelotopeVol_erase_mul_pointSubspaceDist X i.2
    have hrew : |c i| * parallelotopeVol X R =
        |c i| * pointSubspaceDist (X i.1) Ui * parallelotopeVol X Si := by
      dsimp [Ui, Si]; rw [← hvol]; ring
    exact hrew.trans_le hmul
  by_cases hw0 : ‖w‖ = 0
  · obtain ⟨i, hci⟩ := Function.ne_iff.mp hc_ne
    have hle := hci_vol_le i; rw [hw0, zero_mul] at hle
    have hvol0 : parallelotopeVol X R = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle (abs_pos.mpr hci)) (parallelotopeVol_nonneg X R)
    rw [hvol0]
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (pointSubspaceDist_nonneg (X j) V) (parallelotopeVol_nonneg X (R.erase j))
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
    refine le_of_mul_le_mul_left ?_ hw_pos
    calc
      ‖w‖ * parallelotopeVol X R
        ≤ (∑ i : R, |c i| * pointSubspaceDist (X i.1) V) * parallelotopeVol X R :=
          mul_le_mul_of_nonneg_right hw_norm_le (parallelotopeVol_nonneg X R)
      _ = ∑ i : R, (|c i| * parallelotopeVol X R) * pointSubspaceDist (X i.1) V := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i : R, (‖w‖ * parallelotopeVol X (R.erase i.1)) * pointSubspaceDist (X i.1) V :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hci_vol_le i) (pointSubspaceDist_nonneg (X i.1) V)
      _ = ‖w‖ * ∑ i ∈ R, pointSubspaceDist (X i) V * parallelotopeVol X (R.erase i) := by
          rw [← Finset.sum_coe_sort R
            (fun i ↦ pointSubspaceDist (X i) V * parallelotopeVol X (R.erase i)), Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring

/-! ### $\ell_p$ Volume Sampling Approximation Guarantees -/

private lemma rpow_sum_le_card_rpow_sub_one_mul_sum_rpow {α : Type*}
    (s : Finset α) {p : ℝ} (hp : 1 ≤ p) (a : α → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i) ^ p ≤ (s.card : ℝ) ^ (p - 1) * ∑ i ∈ s, a i ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  by_cases hs : s.Nonempty
  · have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
    have hconv := (convexOn_rpow hp).map_sum_le
      (t := s) (w := fun _ ↦ (s.card : ℝ)⁻¹) (p := a) (fun _ _ ↦ by positivity)
      (by simp [hcard_pos.ne']) (fun i hi ↦ Set.mem_Ici.mpr (ha i hi))
    simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
    rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg ha), Real.inv_rpow hcard_pos.le] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv (Real.rpow_pos_of_pos hcard_pos p).le
    rw [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hcard_pos p).ne', one_mul,
      ← mul_assoc] at hmul
    have hpow : (s.card : ℝ) ^ p * (s.card : ℝ)⁻¹ = (s.card : ℝ) ^ (p - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hcard_pos, sub_eq_add_neg]
    rwa [hpow] at hmul
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp [Real.zero_rpow hp0.ne']

/-- Power-mean cofactor projection inequality for $p \ge 1$: for any $(k + 1)$-element subset $R$
and any subspace $V$ of dimension at most $k$,
$\mathrm{parallelotopeVol}(\mathcal{X}, R)^p \le (k + 1)^{p - 1} \sum_{i \in R}
d(x_i, V)^p \cdot \mathrm{parallelotopeVol}(\mathcal{X}, R \setminus \{i\})^p$. -/
theorem parallelotopeVol_rpow_le_card_rpow_mul_sum_erase {n d k : ℕ} {p : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hp : 1 ≤ p)
    {R : Finset (Fin n)} (hR : R.card = k + 1)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV : Module.finrank ℝ V ≤ k) :
    parallelotopeVol X R ^ p ≤
      ((k + 1 : ℝ) ^ (p - 1)) *
        ∑ i ∈ R, pointSubspaceDist (X i) V ^ p * parallelotopeVol X (R.erase i) ^ p := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hle1 := Real.rpow_le_rpow (parallelotopeVol_nonneg X R)
    (parallelotopeVol_le_sum_pointSubspaceDist_mul_erase X R V (by omega)) hp0
  have hle2 := rpow_sum_le_card_rpow_sub_one_mul_sum_rpow R hp
    (fun i ↦ pointSubspaceDist (X i) V * parallelotopeVol X (R.erase i))
    (fun i _ ↦ mul_nonneg (pointSubspaceDist_nonneg _ _) (parallelotopeVol_nonneg _ _))
  rw [hR, Nat.cast_add, Nat.cast_one] at hle2
  refine hle1.trans (hle2.trans_eq ?_)
  congr 1; exact Finset.sum_congr rfl fun i _ ↦
    Real.mul_rpow (pointSubspaceDist_nonneg _ _) (parallelotopeVol_nonneg _ _)

private lemma sum_powersetCard_insert_eq_sum_powersetCard_erase {n k : ℕ}
    (F : Finset (Fin n) → Fin n → ℝ) :
    ∑ S ∈ Finset.univ.powersetCard k, ∑ i ∈ Finset.univ \ S, F (insert i S) i =
      ∑ R ∈ Finset.univ.powersetCard (k + 1), ∑ i ∈ R, F R i := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ ↦ ⟨insert x.2 x.1, x.2⟩) (fun x hx ↦ ?_)
    (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
  · rcases Finset.mem_sigma.mp hx with ⟨hS, hi⟩
    have hiS : x.2 ∉ x.1 := (Finset.mem_sdiff.mp hi).2
    rw [Finset.mem_sigma, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, by
      rw [Finset.card_insert_of_notMem hiS, (Finset.mem_powersetCard.mp hS).2]⟩,
      Finset.mem_insert_self x.2 x.1⟩
  · rcases Sigma.mk.inj_iff.mp h with ⟨hset, helem⟩
    have helem' : x₁.2 = x₂.2 := eq_of_heq helem
    have hi₁ : x₁.2 ∉ x₁.1 := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hx₁).2).2
    have hi₂ : x₂.2 ∉ x₂.1 := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hx₂).2).2
    refine Sigma.ext ?_ helem
    rw [← Finset.erase_insert hi₁, ← Finset.erase_insert hi₂, hset, helem']
  · rcases Finset.mem_sigma.mp hy with ⟨hR, hi⟩
    refine ⟨⟨y.1.erase y.2, y.2⟩, ?_, Sigma.ext (Finset.insert_erase hi) HEq.rfl⟩
    rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff]
    exact ⟨⟨Finset.subset_univ _, by
      rw [Finset.card_erase_of_mem hi, (Finset.mem_powersetCard.mp hR).2]; omega⟩,
      ⟨Finset.mem_univ _, Finset.notMem_erase y.2 y.1⟩⟩

/-- Exact double-counting identity relating the sum of
$\mathrm{parallelotopeVol}(\mathcal{X}, S)^p \cdot \mathrm{err}_p(\mathcal{X}, S)$ over $k$-subsets
$S$ to $(k + 1)$ times the sum of $\mathrm{parallelotopeVol}(\mathcal{X}, R)^p$ over
$(k + 1)$-subsets $R$. -/
theorem sum_parallelotopeVol_rpow_mul_subsetErrP_eq {n d k : ℕ} {p : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hp : 0 < p) :
    ∑ S ∈ Finset.univ.powersetCard k, parallelotopeVol X S ^ p * subsetErrP p X S =
      (k + 1 : ℝ) * ∑ R ∈ Finset.univ.powersetCard (k + 1), parallelotopeVol X R ^ p := by
  have hS : ∀ S ∈ Finset.univ.powersetCard k,
      parallelotopeVol X S ^ p * subsetErrP p X S =
        ∑ i ∈ Finset.univ \ S, parallelotopeVol X (insert i S) ^ p := fun S _ ↦ by
    rw [subsetErrP_def, errP_def, Finset.mul_sum, ← Finset.sum_sdiff (Finset.subset_univ S)]
    have hzero : ∑ i ∈ S, parallelotopeVol X S ^ p *
        pointSubspaceDist (X i) (subsetSpan X S) ^ p = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [pointSubspaceDist_eq_zero_of_mem_subset X hi, Real.zero_rpow hp.ne', mul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [parallelotopeVol_insert X S (Finset.mem_sdiff.mp hi).2,
      Real.mul_rpow (parallelotopeVol_nonneg X S) (pointSubspaceDist_nonneg (X i) _)]
  rw [Finset.sum_congr rfl hS,
    sum_powersetCard_insert_eq_sum_powersetCard_erase (fun R _ ↦ parallelotopeVol X R ^ p),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun R hR ↦ ?_
  rw [Finset.sum_const, (Finset.mem_powersetCard.mp hR).2, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]

/-- Unconditional sum inequality for $k$-subset $\ell_p$ parallelotope volume sampling ($p \ge 1$):
$\sum_{|S|=k} \mathrm{parallelotopeVol}(\mathcal{X}, S)^p \mathrm{err}_p(\mathcal{X}, S) \le
(k + 1)^p (\sum_{|S|=k} \mathrm{parallelotopeVol}(\mathcal{X}, S)^p)
\mathrm{err}_p(\mathcal{X}, V)$ for any subspace $V$ of dimension at most $k$. -/
theorem sum_parallelotopeVol_rpow_mul_subsetErrP_le {n d k : ℕ} {p : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hp : 1 ≤ p)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV : Module.finrank ℝ V ≤ k) :
    ∑ S ∈ Finset.univ.powersetCard k, parallelotopeVol X S ^ p * subsetErrP p X S ≤
      ((k + 1 : ℝ) ^ p) *
        (∑ S ∈ Finset.univ.powersetCard k, parallelotopeVol X S ^ p) * errP p X V := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rw [sum_parallelotopeVol_rpow_mul_subsetErrP_eq X hp0]
  have hsum_R : ∑ R ∈ Finset.univ.powersetCard (k + 1), parallelotopeVol X R ^ p ≤
      ((k + 1 : ℝ) ^ (p - 1)) *
        ((∑ S ∈ Finset.univ.powersetCard k, parallelotopeVol X S ^ p) * errP p X V) := by
    calc
      ∑ R ∈ Finset.univ.powersetCard (k + 1), parallelotopeVol X R ^ p
        ≤ ∑ R ∈ Finset.univ.powersetCard (k + 1), ((k + 1 : ℝ) ^ (p - 1)) *
            ∑ i ∈ R, pointSubspaceDist (X i) V ^ p * parallelotopeVol X (R.erase i) ^ p :=
          Finset.sum_le_sum fun R hR ↦
            parallelotopeVol_rpow_le_card_rpow_mul_sum_erase X hp
              (Finset.mem_powersetCard.mp hR).2 V hV
      _ = ((k + 1 : ℝ) ^ (p - 1)) *
            ∑ S ∈ Finset.univ.powersetCard k, ∑ i ∈ Finset.univ \ S,
              pointSubspaceDist (X i) V ^ p * parallelotopeVol X S ^ p := by
          rw [← Finset.mul_sum, ← sum_powersetCard_insert_eq_sum_powersetCard_erase
            (fun R i ↦ pointSubspaceDist (X i) V ^ p * parallelotopeVol X (R.erase i) ^ p)]
          congr 1; refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.erase_insert (Finset.mem_sdiff.mp hi).2]
      _ ≤ ((k + 1 : ℝ) ^ (p - 1)) *
            ((∑ S ∈ Finset.univ.powersetCard k, parallelotopeVol X S ^ p) * errP p X V) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Finset.sum_mul]; refine Finset.sum_le_sum fun S _ ↦ ?_
          have hsub := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ (Finset.univ \ S))
            (f := fun i ↦ pointSubspaceDist (X i) V ^ p * parallelotopeVol X S ^ p)
            (fun i _ _ ↦ mul_nonneg (Real.rpow_nonneg (pointSubspaceDist_nonneg _ _) p)
              (Real.rpow_nonneg (parallelotopeVol_nonneg _ _) p))
          refine hsub.trans_eq ?_
          rw [errP_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hmul := mul_le_mul_of_nonneg_left hsum_R (by positivity : (0 : ℝ) ≤ k + 1)
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hpow : (k + 1 : ℝ) * (k + 1 : ℝ) ^ (p - 1) = (k + 1 : ℝ) ^ p := by
    conv_lhs => arg 1; rw [← Real.rpow_one (k + 1 : ℝ)]
    rw [← Real.rpow_add hk1, add_sub_cancel]
  exact hmul.trans_eq (by rw [← mul_assoc, hpow, mul_assoc])

/-- Unconditional sum inequality for $k$-subset $\ell_p$ simplex volume sampling ($p \ge 1$):
$\sum_{|S|=k} \mathrm{vol}(\Delta_S)^p \mathrm{err}_p(\mathcal{X}, S) \le
(k + 1)^p \mathrm{volumeSamplingDenom}(p, \mathcal{X}, k) \mathrm{err}_p(\mathcal{X}, V)$ for any
subspace $V$ of dimension at most $k$. -/
theorem sum_simplexVol_rpow_mul_subsetErrP_le {n d k : ℕ} {p : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hp : 1 ≤ p)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV : Module.finrank ℝ V ≤ k) :
    ∑ S ∈ Finset.univ.powersetCard k, simplexVol X S ^ p * subsetErrP p X S ≤
      ((k + 1 : ℝ) ^ p) * volumeSamplingDenom p X k * errP p X V := by
  have hfac : (0 : ℝ) < (k.factorial : ℝ) ^ p :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) p
  have hS_eq : ∀ S ∈ Finset.univ.powersetCard k,
      parallelotopeVol X S ^ p = (k.factorial : ℝ) ^ p * simplexVol X S ^ p := fun S hS ↦ by
    rw [parallelotopeVol_eq_factorial_mul_simplexVol, (Finset.mem_powersetCard.mp hS).2,
      Real.mul_rpow (Nat.cast_nonneg _) (simplexVol_nonneg X S)]
  have hlhs : ∑ S ∈ Finset.univ.powersetCard k, parallelotopeVol X S ^ p * subsetErrP p X S =
      (k.factorial : ℝ) ^ p *
        ∑ S ∈ Finset.univ.powersetCard k, simplexVol X S ^ p * subsetErrP p X S := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S hS ↦ by rw [hS_eq S hS, mul_assoc]
  have hrhs : (∑ S ∈ Finset.univ.powersetCard k, parallelotopeVol X S ^ p) =
      (k.factorial : ℝ) ^ p * volumeSamplingDenom p X k := by
    rw [volumeSamplingDenom_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun S hS ↦ hS_eq S hS
  have hmain := sum_parallelotopeVol_rpow_mul_subsetErrP_le X hp V hV
  rw [hlhs, hrhs] at hmain
  exact le_of_mul_le_mul_left (by linarith) hfac

/-- Expected $\ell_p$ subset approximation guarantee under $\alpha$-approximate volume sampling
($p \ge 1$): any $\alpha$-approximate $k$-subset $\ell_p$ volume sampling distribution $\mu$
achieves expected subset error at most $\alpha (k + 1)^p \mathrm{err}_p(\mathcal{X}, V)$ against
any linear subspace $V$ of dimension at most $k$. -/
theorem thm_lp_volume_sampling {n d k : ℕ} {p α : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hp : 1 ≤ p)
    {μ : Finset (Fin n) → ℝ} (hμ : IsAlphaApproxVolumeSampling p X k α μ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV : Module.finrank ℝ V ≤ k) :
    ∑ S ∈ Finset.univ.powersetCard k, μ S * subsetErrP p X S ≤
      α * ((k + 1 : ℝ) ^ p) * errP p X V := by
  have hd : 0 < volumeSamplingDenom p X k := hμ.volumeSamplingDenom_pos
  have hα : 0 ≤ α := zero_le_one.trans hμ.one_le_alpha
  refine le_of_mul_le_mul_right ?_ hd
  have h1 : (∑ S ∈ Finset.univ.powersetCard k, μ S * subsetErrP p X S) *
        volumeSamplingDenom p X k ≤
      α * ∑ S ∈ Finset.univ.powersetCard k, simplexVol X S ^ p * subsetErrP p X S := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS ↦ ?_
    rw [mul_right_comm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hμ.mul_volumeSamplingDenom_le S hS) (subsetErrP_nonneg p X S)
  have h2 := mul_le_mul_of_nonneg_left (sum_simplexVol_rpow_mul_subsetErrP_le X hp V hV) hα
  linarith

/-- Expected $\ell_p$ subset approximation guarantee under $\alpha$-approximate volume sampling
($p \ge 1$) against the optimal $k$-dimensional subspace error `optSubspaceErrP p X k`. -/
theorem thm_lp_volume_sampling_opt {n d k : ℕ} {p α : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hp : 1 ≤ p)
    {μ : Finset (Fin n) → ℝ} (hμ : IsAlphaApproxVolumeSampling p X k α μ) :
    ∑ S ∈ Finset.univ.powersetCard k, μ S * subsetErrP p X S ≤
      α * ((k + 1 : ℝ) ^ p) * optSubspaceErrP p X k := by
  have hC : 0 < α * ((k + 1 : ℝ) ^ p) := mul_pos (lt_of_lt_of_le zero_lt_one hμ.one_le_alpha)
    (by positivity)
  rw [← div_le_iff₀' hC, optSubspaceErrP_def]
  refine le_csInf ⟨errP p X ⊥, ⊥, by simp, rfl⟩ fun _ ⟨V, hV, h⟩ ↦ ?_
  exact h ▸ (div_le_iff₀' hC).mpr (thm_lp_volume_sampling X hp hμ V hV)

/-- Unconditional expected $\ell_p$ subset approximation guarantee for exact volume sampling
(`exactVolumeSamplingProb`, $p \ge 1$) against any subspace $V$ of dimension at most $k$. -/
theorem thm_lp_volume_sampling_exact {n d k : ℕ} {p : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hp : 1 ≤ p)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV : Module.finrank ℝ V ≤ k) :
    ∑ S ∈ Finset.univ.powersetCard k,
        exactVolumeSamplingProb p X k S * subsetErrP p X S ≤
      ((k + 1 : ℝ) ^ p) * errP p X V := by
  by_cases hdenom : volumeSamplingDenom p X k = 0
  · have hzero : ∑ S ∈ Finset.univ.powersetCard k,
        exactVolumeSamplingProb p X k S * subsetErrP p X S = 0 :=
      Finset.sum_eq_zero fun S _ ↦ by simp [exactVolumeSamplingProb_def, hdenom]
    rw [hzero]; exact mul_nonneg (by positivity) (errP_nonneg p X V)
  · have hpos : 0 < volumeSamplingDenom p X k :=
      lt_of_le_of_ne (volumeSamplingDenom_nonneg p X k) (Ne.symm hdenom)
    simpa only [one_mul] using thm_lp_volume_sampling X hp
      (isAlphaApproxVolumeSampling_exactVolumeSamplingProb p X k hpos) V hV

/-- Unconditional expected $\ell_p$ subset approximation guarantee for exact volume sampling
(`exactVolumeSamplingProb`, $p \ge 1$) against `optSubspaceErrP p X k`. -/
theorem thm_lp_volume_sampling_opt_exact {n d k : ℕ} {p : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hp : 1 ≤ p) :
    ∑ S ∈ Finset.univ.powersetCard k,
        exactVolumeSamplingProb p X k S * subsetErrP p X S ≤
      ((k + 1 : ℝ) ^ p) * optSubspaceErrP p X k := by
  have hC : (0 : ℝ) < (k + 1 : ℝ) ^ p := by positivity
  rw [← div_le_iff₀' hC, optSubspaceErrP_def]
  refine le_csInf ⟨errP p X ⊥, ⊥, by simp, rfl⟩ fun _ ⟨V, hV, h⟩ ↦ ?_
  exact h ▸ (div_le_iff₀' hC).mpr (thm_lp_volume_sampling_exact X hp V hV)

/-- Expected $\ell_p$ subset selection guarantee ($p \ge 1$) for any $\alpha$-approximate volume
sampling distribution with $\alpha \le k!$ against any $k$-element reference subset
$S^* \subseteq [n]$: the expected subset error is at most
$k! (k + 1)^p \mathrm{err}_p(\mathcal{X}, S^*)$. -/
theorem thm_lp_volume_sampling_subset {n d k : ℕ} {p α : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hp : 1 ≤ p)
    {μ : Finset (Fin n) → ℝ} (hμ : IsAlphaApproxVolumeSampling p X k α μ)
    (hα : α ≤ (k.factorial : ℝ))
    {S_star : Finset (Fin n)} (hS_star : S_star ∈ Finset.univ.powersetCard k) :
    ∑ S ∈ Finset.univ.powersetCard k, μ S * subsetErrP p X S ≤
      (k.factorial : ℝ) * ((k + 1 : ℝ) ^ p) * subsetErrP p X S_star := by
  have hV : Module.finrank ℝ (subsetSpan X S_star) ≤ k :=
    (finrank_subsetSpan_le_card X S_star).trans (Finset.mem_powersetCard.mp hS_star).2.le
  simpa only [subsetErrP_def] using
    thm_lp_volume_sampling X hp (hμ.mono_alpha hα) (subsetSpan X S_star) hV

/-- Unconditional expected $\ell_p$ subset selection guarantee ($p \ge 1$) for
`exactVolumeSamplingProb` against any $k$-element reference subset $S^* \subseteq [n]$. -/
theorem thm_lp_volume_sampling_subset_exact {n d k : ℕ} {p : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (hp : 1 ≤ p)
    {S_star : Finset (Fin n)} (hS_star : S_star ∈ Finset.univ.powersetCard k) :
    ∑ S ∈ Finset.univ.powersetCard k,
        exactVolumeSamplingProb p X k S * subsetErrP p X S ≤
      (k.factorial : ℝ) * ((k + 1 : ℝ) ^ p) * subsetErrP p X S_star := by
  have hV : Module.finrank ℝ (subsetSpan X S_star) ≤ k :=
    (finrank_subsetSpan_le_card X S_star).trans (Finset.mem_powersetCard.mp hS_star).2.le
  have h1 := thm_lp_volume_sampling_exact X hp (subsetSpan X S_star) hV
  rw [← subsetErrP_def] at h1
  have hfac : (1 : ℝ) ≤ (k.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos k)
  have hnonneg : 0 ≤ ((k + 1 : ℝ) ^ p) * subsetErrP p X S_star :=
    mul_nonneg (by positivity) (subsetErrP_nonneg p X S_star)
  linarith [mul_le_mul_of_nonneg_right hfac hnonneg]

/-! ### Sharp $p = 2$ Principal Minor Bound and $\ell_2$ Volume Sampling Guarantees -/

/-- Rectangular product symmetry for order-$q$ principal minor sums: for $A \in \mathbb{R}^{m
\times n}$ and $B \in \mathbb{R}^{n \times m}$, $(A B)$ and $(B A)$ have identical order-$q$
principal minor sums. -/
theorem principalMinorSum_mul_comm_rect {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (q : ℕ) :
    (A * B).principalMinorSum q = (B * A).principalMinorSum q := by
  rw [Matrix.principalMinorSum_eq_neg_one_pow_mul_coeff_charpolyRev,
    Matrix.principalMinorSum_eq_neg_one_pow_mul_coeff_charpolyRev]
  congr 2; rw [Matrix.charpolyRev, Matrix.charpolyRev]
  have h1 : (1 : Matrix (Fin m) (Fin m) (Polynomial ℝ)) -
      (Polynomial.X : Polynomial ℝ) • (A * B).map Polynomial.C =
      1 + (-(Polynomial.X : Polynomial ℝ) • A.map Polynomial.C) * B.map Polynomial.C := by
    rw [sub_eq_add_neg, Matrix.map_mul, ← neg_smul, Matrix.smul_mul]
  have h2 : (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ)) -
      (Polynomial.X : Polynomial ℝ) • (B * A).map Polynomial.C =
      1 + B.map Polynomial.C * (-(Polynomial.X : Polynomial ℝ) • A.map Polynomial.C) := by
    rw [sub_eq_add_neg, Matrix.map_mul, ← neg_smul, Matrix.mul_smul]
  rw [h1, h2, Matrix.det_one_add_mul_comm]

/-- Sharp $p = 2$ minor sum inequality: for any dataset $\mathcal{X}$ and any subspace $V$ of
dimension at most $k$, $\sum_{|R| = k + 1} \mathrm{parallelotopeVol}(\mathcal{X}, R)^2 \le
(\sum_{|S| = k} \mathrm{parallelotopeVol}(\mathcal{X}, S)^2) \cdot
\mathrm{err}_2(\mathcal{X}, V)$. -/
theorem sum_parallelotopeVol_sq_powersetCard_succ_le {n d k : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV : Module.finrank ℝ V ≤ k) :
    ∑ R ∈ Finset.univ.powersetCard (k + 1), parallelotopeVol X R ^ 2 ≤
      (∑ S ∈ Finset.univ.powersetCard k, parallelotopeVol X S ^ 2) * errP 2 X V := by
  simp_rw [sq_parallelotopeVol]
  let Vo : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Vᗮ
  let r₁ := Module.finrank ℝ V; let r₂ := Module.finrank ℝ Vo
  let b₁ : OrthonormalBasis (Fin r₁) ℝ V := stdOrthonormalBasis ℝ V
  let b₂ : OrthonormalBasis (Fin r₂) ℝ Vo := stdOrthonormalBasis ℝ Vo
  let pV : Fin n → V := fun i ↦ ⟨V.starProjection (X i), V.starProjection_apply_mem (X i)⟩
  let pVo : Fin n → Vo := fun i ↦ ⟨Vo.starProjection (X i), Vo.starProjection_apply_mem (X i)⟩
  let A : Matrix (Fin n) (Fin (r₁ + r₂)) ℝ := Matrix.of fun i u ↦
    Fin.addCases (fun l : Fin r₁ ↦ ⟪pV i, b₁ l⟫) (fun m : Fin r₂ ↦ ⟪pVo i, b₂ m⟫) u
  let Y : Fin (r₁ + r₂) → EuclideanSpace ℝ (Fin n) := fun u ↦ WithLp.toLp 2 (fun i : Fin n ↦ A i u)
  have hAAT : ∀ i j : Fin n, (A * Aᵀ) i j = ⟪X i, X j⟫ := fun i j ↦ by
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, A, Matrix.of_apply, Fin.sum_univ_add,
      Fin.addCases_left, Fin.addCases_right]
    have hcomm1 : ∑ l : Fin r₁, ⟪pV i, b₁ l⟫ * ⟪pV j, b₁ l⟫ =
        ⟪(pV i : EuclideanSpace ℝ (Fin d)), (pV j : EuclideanSpace ℝ (Fin d))⟫ := by
      change _ = ⟪pV i, pV j⟫; rw [← b₁.sum_inner_mul_inner (pV i) (pV j)]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [real_inner_comm (pV j) (b₁ l)]
    have hcomm2 : ∑ m : Fin r₂, ⟪pVo i, b₂ m⟫ * ⟪pVo j, b₂ m⟫ =
        ⟪(pVo i : EuclideanSpace ℝ (Fin d)), (pVo j : EuclideanSpace ℝ (Fin d))⟫ := by
      change _ = ⟪pVo i, pVo j⟫; rw [← b₂.sum_inner_mul_inner (pVo i) (pVo j)]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [real_inner_comm (pVo j) (b₂ m)]
    have hdi := (V.starProjection_add_starProjection_orthogonal (X i)).symm
    have hdj := (V.starProjection_add_starProjection_orthogonal (X j)).symm
    have ho₁ : ⟪(pV i : EuclideanSpace ℝ (Fin d)), (pVo j : EuclideanSpace ℝ (Fin d))⟫ = 0 :=
      V.inner_right_of_mem_orthogonal (pV i).2 (pVo j).2
    have ho₂ : ⟪(pVo i : EuclideanSpace ℝ (Fin d)), (pV j : EuclideanSpace ℝ (Fin d))⟫ = 0 := by
      rw [real_inner_comm]; exact V.inner_right_of_mem_orthogonal (pV j).2 (pVo i).2
    have hXi_j : ⟪X i, X j⟫ =
        ⟪(pV i : EuclideanSpace ℝ (Fin d)) + (pVo i : EuclideanSpace ℝ (Fin d)),
          (pV j : EuclideanSpace ℝ (Fin d)) + (pVo j : EuclideanSpace ℝ (Fin d))⟫ := by
      dsimp [pV, pVo, Vo]; rw [← hdi, ← hdj]
    rw [hcomm1, hcomm2, hXi_j, inner_add_left, inner_add_right, inner_add_right, ho₁, ho₂,
      add_zero, zero_add]
  have hATA : ∀ u v : Fin (r₁ + r₂), (Aᵀ * A) u v = ⟪Y u, Y v⟫ := fun u v ↦ by
    rw [Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hY_err : ∑ m : Fin r₂, ‖Y (Fin.natAdd r₁ m)‖ ^ 2 = errP 2 X V := by
    have hnorm : ∀ m : Fin r₂, ‖Y (Fin.natAdd r₁ m)‖ ^ 2 = ∑ i : Fin n, ⟪pVo i, b₂ m⟫ ^ 2 :=
      fun m ↦ by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change A i (Fin.natAdd r₁ m) * A i (Fin.natAdd r₁ m) = ⟪pVo i, b₂ m⟫ ^ 2; simp [A, sq]
    simp_rw [hnorm]; rw [Finset.sum_comm, errP_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum : ∑ m : Fin r₂, ⟪pVo i, b₂ m⟫ ^ 2 = ‖(pVo i : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]; change _ = ⟪pVo i, pVo i⟫
      rw [← b₂.sum_inner_mul_inner (pVo i) (pVo i)]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [real_inner_comm (b₂ m), sq]
    rw [hsum, Real.rpow_two, pointSubspaceDist_eq_norm_starProjection_orthogonal]
  have hpm_eq : ∀ q : ℕ,
      ∑ S ∈ Finset.univ.powersetCard q, (Matrix.gram ℝ (fun s : S ↦ X s.1)).det =
        ∑ U ∈ Finset.univ.powersetCard q, (Matrix.gram ℝ (fun u : U ↦ Y u.1)).det := fun q ↦ by
    have hX : ∑ S ∈ Finset.univ.powersetCard q, (Matrix.gram ℝ (fun s : S ↦ X s.1)).det =
        (A * Aᵀ).principalMinorSum q := by
      rw [Matrix.principalMinorSum_def]; refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Matrix.principalMinor_def]; congr 1; ext i j; simp [hAAT i.1 j.1]
    have hY : ∑ U ∈ Finset.univ.powersetCard q, (Matrix.gram ℝ (fun u : U ↦ Y u.1)).det =
        (Aᵀ * A).principalMinorSum q := by
      rw [Matrix.principalMinorSum_def]; refine Finset.sum_congr rfl fun U _ ↦ ?_
      rw [Matrix.principalMinor_def]; congr 1; ext u v; simp [hATA u.1 v.1]
    rw [hX, hY, principalMinorSum_mul_comm_rect A Aᵀ q]
  rw [hpm_eq (k + 1), hpm_eq k, ← hY_err]
  have hW_le : ∀ W ∈ (Finset.univ : Finset (Fin (r₁ + r₂))).powersetCard (k + 1),
      (Matrix.gram ℝ (fun u : W ↦ Y u.1)).det ≤ ∑ m : Fin r₂, if Fin.natAdd r₁ m ∈ W then
        (Matrix.gram ℝ (fun u : ↥(W.erase (Fin.natAdd r₁ m)) ↦ Y u.1)).det *
          ‖Y (Fin.natAdd r₁ m)‖ ^ 2 else 0 :=
    fun W hW ↦ by
      have hW_card : W.card = k + 1 := (Finset.mem_powersetCard.mp hW).2
      have hexists_m : ∃ m : Fin r₂, Fin.natAdd r₁ m ∈ W := by
        by_contra hnone
        have hsub : W ⊆ Finset.univ.image (Fin.castAdd r₂) := fun u ↦
          Fin.addCases (fun l _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ l))
            (fun m hm ↦ False.elim ((not_exists.mp hnone) m hm)) u
        have hle : W.card ≤ r₁ := (Finset.card_le_card hsub).trans
          (Finset.card_image_le.trans_eq (by simp))
        omega
      rcases hexists_m with ⟨m₀, hm₀⟩; let u₀ := Fin.natAdd r₁ m₀
      have hdet_u₀ : (Matrix.gram ℝ (fun u : W ↦ Y u.1)).det ≤
          (Matrix.gram ℝ (fun u : ↥(W.erase u₀) ↦ Y u.1)).det * ‖Y u₀‖ ^ 2 := by
        conv_lhs => rw [← Finset.insert_erase hm₀]
        rw [det_gram_insert Y (W.erase u₀) (Finset.notMem_erase u₀ W)]
        refine mul_le_mul_of_nonneg_left ?_
          (Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ _))
        have hdist : pointSubspaceDist (Y u₀) (subsetSpan Y (W.erase u₀)) ≤ ‖Y u₀‖ := by
          rw [← pointSubspaceDist_bot (Y u₀)]; exact pointSubspaceDist_anti (Y u₀) bot_le
        exact sq_le_sq.mpr (by rwa [abs_of_nonneg (pointSubspaceDist_nonneg _ _),
          abs_of_nonneg (norm_nonneg _)])
      let f : Fin r₂ → ℝ := fun m ↦ if Fin.natAdd r₁ m ∈ W then
        (Matrix.gram ℝ (fun u : ↥(W.erase (Fin.natAdd r₁ m)) ↦ Y u.1)).det *
          ‖Y (Fin.natAdd r₁ m)‖ ^ 2 else 0
      have hterm : (Matrix.gram ℝ (fun u : ↥(W.erase u₀) ↦ Y u.1)).det * ‖Y u₀‖ ^ 2 = f m₀ := by
        simp [f, u₀, hm₀]
      refine (hdet_u₀.trans_eq hterm).trans
        (Finset.single_le_sum (f := f) (fun m _ ↦ ?_) (Finset.mem_univ m₀))
      dsimp [f]; split_ifs
      exacts [mul_nonneg (Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ _)) (sq_nonneg _),
        le_rfl]
  calc
    ∑ W ∈ Finset.univ.powersetCard (k + 1), (Matrix.gram ℝ (fun u : W ↦ Y u.1)).det
      ≤ ∑ m : Fin r₂, ∑ W ∈ Finset.univ.powersetCard (k + 1), (if Fin.natAdd r₁ m ∈ W then
          (Matrix.gram ℝ (fun u : ↥(W.erase (Fin.natAdd r₁ m)) ↦ Y u.1)).det *
            ‖Y (Fin.natAdd r₁ m)‖ ^ 2 else 0) :=
        (Finset.sum_le_sum hW_le).trans_eq Finset.sum_comm
    _ ≤ ∑ m : Fin r₂, (∑ U ∈ Finset.univ.powersetCard k,
            (Matrix.gram ℝ (fun u : U ↦ Y u.1)).det) *
          ‖Y (Fin.natAdd r₁ m)‖ ^ 2 := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        let u := Fin.natAdd r₁ m; rw [← Finset.sum_filter, Finset.sum_mul]
        have hbij : ∑ W ∈ (Finset.univ.powersetCard (k + 1)).filter (u ∈ ·),
              (Matrix.gram ℝ (fun v : ↥(W.erase u) ↦ Y v.1)).det * ‖Y u‖ ^ 2 =
            ∑ U ∈ (Finset.univ.powersetCard k).filter (u ∉ ·),
              (Matrix.gram ℝ (fun v : U ↦ Y v.1)).det * ‖Y u‖ ^ 2 := by
          refine Finset.sum_bij (fun W _ ↦ W.erase u) (fun W hW ↦ ?_)
            (fun W₁ hW₁ W₂ hW₂ h ↦ ?_) (fun U hU ↦ ?_) (fun _ _ ↦ rfl)
          · rcases Finset.mem_filter.mp hW with ⟨hWc, huW⟩
            rw [Finset.mem_filter, Finset.mem_powersetCard]
            exact ⟨⟨Finset.subset_univ _, by
              rw [Finset.card_erase_of_mem huW, (Finset.mem_powersetCard.mp hWc).2]; omega⟩,
              Finset.notMem_erase u W⟩
          · rw [← Finset.insert_erase (Finset.mem_filter.mp hW₁).2,
              ← Finset.insert_erase (Finset.mem_filter.mp hW₂).2, h]
          · rcases Finset.mem_filter.mp hU with ⟨hUc, huU⟩
            refine ⟨insert u U, ?_, Finset.erase_insert huU⟩
            rw [Finset.mem_filter, Finset.mem_powersetCard]
            exact ⟨⟨Finset.subset_univ _, by
              rw [Finset.card_insert_of_notMem huU, (Finset.mem_powersetCard.mp hUc).2]⟩,
              Finset.mem_insert_self u U⟩
        rw [hbij]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun U _ _ ↦
          mul_nonneg (Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ _)) (sq_nonneg _)
    _ = (∑ U ∈ Finset.univ.powersetCard k, (Matrix.gram ℝ (fun u : U ↦ Y u.1)).det) *
          ∑ m : Fin r₂, ‖Y (Fin.natAdd r₁ m)‖ ^ 2 := by rw [← Finset.mul_sum]

/-- Sharp $p = 2$ sum inequality for $k$-subset simplex volume sampling:
$\sum_{|S| = k} \mathrm{vol}(\Delta_S)^2 \mathrm{err}_2(\mathcal{X}, S) \le
(k + 1) \mathrm{volumeSamplingDenom}(2, \mathcal{X}, k) \mathrm{err}_2(\mathcal{X}, V)$ for any
subspace $V$ of dimension at most $k$. -/
theorem sum_simplexVol_sq_mul_subsetErrP_two_le {n d k : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV : Module.finrank ℝ V ≤ k) :
    ∑ S ∈ Finset.univ.powersetCard k, simplexVol X S ^ (2 : ℝ) * subsetErrP 2 X S ≤
      (k + 1 : ℝ) * volumeSamplingDenom 2 X k * errP 2 X V := by
  have hfac : (0 : ℝ) < (k.factorial : ℝ) ^ (2 : ℝ) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) 2
  have hS_eq : ∀ S ∈ Finset.univ.powersetCard k,
      parallelotopeVol X S ^ (2 : ℝ) =
        (k.factorial : ℝ) ^ (2 : ℝ) * simplexVol X S ^ (2 : ℝ) := fun S hS ↦ by
    rw [parallelotopeVol_eq_factorial_mul_simplexVol, (Finset.mem_powersetCard.mp hS).2,
      Real.mul_rpow (Nat.cast_nonneg _) (simplexVol_nonneg X S)]
  have hlhs : ∑ S ∈ Finset.univ.powersetCard k,
      parallelotopeVol X S ^ (2 : ℝ) * subsetErrP 2 X S =
      (k.factorial : ℝ) ^ (2 : ℝ) *
        ∑ S ∈ Finset.univ.powersetCard k, simplexVol X S ^ (2 : ℝ) * subsetErrP 2 X S := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S hS ↦ by rw [hS_eq S hS, mul_assoc]
  have hrhs : (∑ S ∈ Finset.univ.powersetCard k, parallelotopeVol X S ^ 2) =
      (k.factorial : ℝ) ^ (2 : ℝ) * volumeSamplingDenom 2 X k := by
    rw [volumeSamplingDenom_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S hS ↦ by rw [← Real.rpow_two, hS_eq S hS]
  have hmain := mul_le_mul_of_nonneg_left
    (sum_parallelotopeVol_sq_powersetCard_succ_le X V hV) (by positivity : (0 : ℝ) ≤ k + 1)
  have hlhs' : ∑ S ∈ Finset.univ.powersetCard k,
      parallelotopeVol X S ^ (2 : ℝ) * subsetErrP 2 X S =
      (k + 1 : ℝ) * ∑ R ∈ Finset.univ.powersetCard (k + 1), parallelotopeVol X R ^ 2 := by
    simpa [Real.rpow_two] using
      sum_parallelotopeVol_rpow_mul_subsetErrP_eq X (by norm_num : (0 : ℝ) < 2)
  rw [← hlhs', hlhs, hrhs] at hmain
  exact le_of_mul_le_mul_left (by linarith) hfac

/-- Expected $\ell_2$ subset approximation guarantee under $\alpha$-approximate volume sampling:
any $\alpha$-approximate $k$-subset $\ell_2$ volume sampling distribution $\mu$ achieves expected
subset error at most $\alpha (k + 1) \mathrm{err}_2(\mathcal{X}, V)$ against any linear subspace
$V$ of dimension at most $k$. -/
theorem prop_l2_vol {n d k : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {α : ℝ} {μ : Finset (Fin n) → ℝ}
    (hμ : IsAlphaApproxVolumeSampling 2 X k α μ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV : Module.finrank ℝ V ≤ k) :
    ∑ S ∈ Finset.univ.powersetCard k, μ S * subsetErrP 2 X S ≤
      α * (k + 1 : ℝ) * errP 2 X V := by
  have hd : 0 < volumeSamplingDenom 2 X k := hμ.volumeSamplingDenom_pos
  have hα : 0 ≤ α := zero_le_one.trans hμ.one_le_alpha
  refine le_of_mul_le_mul_right ?_ hd
  have h1 : (∑ S ∈ Finset.univ.powersetCard k, μ S * subsetErrP 2 X S) *
        volumeSamplingDenom 2 X k ≤
      α * ∑ S ∈ Finset.univ.powersetCard k, simplexVol X S ^ (2 : ℝ) * subsetErrP 2 X S := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS ↦ ?_
    rw [mul_right_comm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hμ.mul_volumeSamplingDenom_le S hS) (subsetErrP_nonneg 2 X S)
  have h2 := mul_le_mul_of_nonneg_left (sum_simplexVol_sq_mul_subsetErrP_two_le X V hV) hα
  linarith

/-- Expected $\ell_2$ subset approximation guarantee under $\alpha$-approximate volume sampling
against the optimal $k$-dimensional subspace error `optSubspaceErrP 2 X k`. -/
theorem prop_l2_vol_opt {n d k : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    {α : ℝ} {μ : Finset (Fin n) → ℝ}
    (hμ : IsAlphaApproxVolumeSampling 2 X k α μ) :
    ∑ S ∈ Finset.univ.powersetCard k, μ S * subsetErrP 2 X S ≤
      α * (k + 1 : ℝ) * optSubspaceErrP 2 X k := by
  have hC : 0 < α * (k + 1 : ℝ) := mul_pos (lt_of_lt_of_le zero_lt_one hμ.one_le_alpha)
    (by positivity)
  rw [← div_le_iff₀' hC, optSubspaceErrP_def]
  refine le_csInf ⟨errP 2 X ⊥, ⊥, by simp, rfl⟩ fun _ ⟨V, hV, h⟩ ↦ ?_
  exact h ▸ (div_le_iff₀' hC).mpr (prop_l2_vol X hμ V hV)

/-- Unconditional expected $\ell_2$ subset approximation guarantee for exact volume sampling
(`exactVolumeSamplingProb`) against any subspace $V$ of dimension at most $k$. -/
theorem prop_l2_vol_exact {n d k : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV : Module.finrank ℝ V ≤ k) :
    ∑ S ∈ Finset.univ.powersetCard k,
        exactVolumeSamplingProb 2 X k S * subsetErrP 2 X S ≤
      (k + 1 : ℝ) * errP 2 X V := by
  by_cases hdenom : volumeSamplingDenom 2 X k = 0
  · have hzero : ∑ S ∈ Finset.univ.powersetCard k,
        exactVolumeSamplingProb 2 X k S * subsetErrP 2 X S = 0 :=
      Finset.sum_eq_zero fun S _ ↦ by simp [exactVolumeSamplingProb_def, hdenom]
    rw [hzero]; exact mul_nonneg (by positivity) (errP_nonneg 2 X V)
  · have hpos : 0 < volumeSamplingDenom 2 X k :=
      lt_of_le_of_ne (volumeSamplingDenom_nonneg 2 X k) (Ne.symm hdenom)
    simpa only [one_mul] using prop_l2_vol X
      (isAlphaApproxVolumeSampling_exactVolumeSamplingProb 2 X k hpos) V hV

/-- Unconditional expected $\ell_2$ subset approximation guarantee for exact volume sampling
(`exactVolumeSamplingProb`) against `optSubspaceErrP 2 X k`. -/
theorem prop_l2_vol_opt_exact {n d k : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∑ S ∈ Finset.univ.powersetCard k,
        exactVolumeSamplingProb 2 X k S * subsetErrP 2 X S ≤
      (k + 1 : ℝ) * optSubspaceErrP 2 X k := by
  have hC : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  rw [← div_le_iff₀' hC, optSubspaceErrP_def]
  refine le_csInf ⟨errP 2 X ⊥, ⊥, by simp, rfl⟩ fun _ ⟨V, hV, h⟩ ↦ ?_
  exact h ▸ (div_le_iff₀' hC).mpr (prop_l2_vol_exact X V hV)

end Papers.arxiv_2103_11107
