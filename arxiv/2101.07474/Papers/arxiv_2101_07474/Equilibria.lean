module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Song Yang, Weisheng Huang, "Indices of
   equilibrium points of linear control systems with saturated state feedback", arXiv:2101.07474
   (v1), https://arxiv.org/abs/2101.07474. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07474.Defs
public import Papers.arxiv_2101_07474.IndexTheory

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Equilibrium Points and Topological Indices of Saturated State-Feedback Systems

This module formalizes Section 3 of Yang--Huang (`arXiv:2101.07474v1`) under standard Lean axioms,
proving spectral and determinant sign identities for anti-stable and Hurwitz matrices, general
position and finiteness of equilibria for single-input saturated feedback systems, local index
evaluations, the global index sum, and Theorem 3.1 (uniqueness of the equilibrium in even dimension
and existence of exactly three pairwise distinct equilibria in odd dimension).

## Main declarations

- `Papers.«arxiv-2101.07474».negRealEigenvalueCount_of_isAntiStable`,
  `Papers.«arxiv-2101.07474».det_ne_zero_of_isAntiStable`,
  `Papers.«arxiv-2101.07474».det_pos_of_isAntiStable`,
  `Papers.«arxiv-2101.07474».negRealEigenvalueCount_of_isHurwitzStable`,
  `Papers.«arxiv-2101.07474».det_ne_zero_of_isHurwitzStable`,
  `Papers.«arxiv-2101.07474».sign_det_of_isHurwitzStable`: spectral counts and determinant signs
  of anti-stable and Hurwitz matrices.
- `Papers.«arxiv-2101.07474».equilibrium_eq_zero_of_abs_inner_le`,
  `Papers.«arxiv-2101.07474».equilibrium_inGeneralPositionSingle`,
  `Papers.«arxiv-2101.07474».equilibrium_mem_three_candidates`,
  `Papers.«arxiv-2101.07474».finite_equilibria_singleInputField`,
  `Papers.«arxiv-2101.07474».exists_closedBall_contains_equilibria`: general position, explicit
  three-candidate classification, finiteness, and boundedness of equilibria.
- `Papers.«arxiv-2101.07474».pointIndex_singleInputField_zero`,
  `Papers.«arxiv-2101.07474».pointIndex_singleInputField_of_ne_zero`,
  `Papers.«arxiv-2101.07474».exists_ballIndex_singleInputField_eq_one`,
  `Papers.«arxiv-2101.07474».sum_pointIndex_singleInputField_eq_one`: local indices and index sum.
- `Papers.«arxiv-2101.07474».equilibria_singleInputField_eq_singleton_of_even`,
  `Papers.«arxiv-2101.07474».ncard_equilibria_singleInputField_of_even`,
  `Papers.«arxiv-2101.07474».ncard_equilibria_singleInputField_of_odd`,
  `Papers.«arxiv-2101.07474».equilibria_singleInputField_eq_three_of_odd`,
  `Papers.«arxiv-2101.07474».equilibria_singleInputField_three_pairwise_ne_of_odd`: Theorem 3.1.
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped Polynomial RealInnerProductSpace

namespace Papers.arxiv_2101_07474

/-! ### Spectral and determinant properties of anti-stable and Hurwitz matrices -/

section Spectral

/-- If `A` is anti-stable, then `A` has no eigenvalues with negative real part. -/
theorem negRealEigenvalueCount_of_isAntiStable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsAntiStable A) : negRealEigenvalueCount A = 0 := by
  rw [negRealEigenvalueCount_def]
  have hfilt : (A.charpoly.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ z.re < 0) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro z hz
    have hne : A.charpoly.map (algebraMap ℝ ℂ) ≠ 0 :=
      ((Matrix.charpoly_monic A).map (algebraMap ℝ ℂ)).ne_zero
    have hroot : Polynomial.aeval z A.charpoly = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact (Polynomial.mem_roots hne).mp hz
    exact (isAntiStable_iff.mp hA z hroot).not_gt
  rw [hfilt, Multiset.card_zero]

/-- An anti-stable real matrix has nonzero determinant. -/
theorem det_ne_zero_of_isAntiStable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsAntiStable A) : A.det ≠ 0 := by
  intro hdet
  have hcoeff : A.charpoly.coeff 0 = 0 := by
    have h := Matrix.det_eq_sign_charpoly_coeff A
    rw [hdet, Fintype.card_fin] at h
    rcases mul_eq_zero.mp h.symm with hsign | hc
    · exact absurd hsign (pow_ne_zero n (by norm_num))
    · exact hc
  have h0 : Polynomial.aeval (0 : ℂ) A.charpoly = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, hcoeff, map_zero]
  have hpos := isAntiStable_iff.mp hA 0 h0
  simp at hpos

/-- An anti-stable real matrix has strictly positive determinant. -/
theorem det_pos_of_isAntiStable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsAntiStable A) : 0 < A.det := by
  have hne := det_ne_zero_of_isAntiStable hA
  have hsign := sign_det_eq_neg_one_pow_negRealEigenvalueCount A hne
  rw [negRealEigenvalueCount_of_isAntiStable hA, pow_zero] at hsign
  rcases hne.lt_or_gt with hlt | hgt
  · rw [sign_neg hlt] at hsign
    norm_num at hsign
  · exact hgt

/-- Every complex eigenvalue of a Hurwitz-stable real `n × n` matrix has negative real part, so
`negRealEigenvalueCount A = n`. -/
theorem negRealEigenvalueCount_of_isHurwitzStable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) : negRealEigenvalueCount A = n := by
  rw [negRealEigenvalueCount_def]
  let pc : ℂ[X] := A.charpoly.map (algebraMap ℝ ℂ)
  have hpc_monic : pc.Monic := (Matrix.charpoly_monic A).map (algebraMap ℝ ℂ)
  have hpc_deg : pc.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hfilt : pc.roots.filter (fun z : ℂ ↦ z.re < 0) = pc.roots := by
    rw [Multiset.filter_eq_self]
    intro z hz
    have hroot : Polynomial.aeval z A.charpoly = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact (Polynomial.mem_roots hpc_monic.ne_zero).mp hz
    exact (Matrix.isHurwitzStable_iff.mp hA) z hroot
  change (pc.roots.filter (fun z : ℂ ↦ z.re < 0)).card = n
  rw [hfilt, ← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits pc), hpc_deg]

/-- A Hurwitz-stable real matrix has nonzero determinant. -/
theorem det_ne_zero_of_isHurwitzStable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) : A.det ≠ 0 := by
  have hneg : IsAntiStable (-A) := by
    rw [isAntiStable_iff_neg_isHurwitzStable, neg_neg]
    exact hA
  have hdet := det_ne_zero_of_isAntiStable hneg
  rw [Matrix.det_neg, Fintype.card_fin] at hdet
  exact right_ne_zero_of_mul hdet

/-- A Hurwitz-stable real `n × n` matrix has determinant sign `(-1)^n`. -/
theorem sign_det_of_isHurwitzStable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) : (SignType.sign A.det : ℤ) = (-1 : ℤ) ^ n := by
  rw [sign_det_eq_neg_one_pow_negRealEigenvalueCount A (det_ne_zero_of_isHurwitzStable hA),
    negRealEigenvalueCount_of_isHurwitzStable hA]

end Spectral

/-! ### General position and classification of equilibria for the single-input system -/

section EquilibriaStructure

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {b k : EuclideanSpace ℝ (Fin n)} {M : ℝ}

/-- Any equilibrium of `singleInputField A b k M` in the unsaturated strip `|⟪k, x⟫| ≤ M` must be
the origin when `A + b k^T` is Hurwitz stable. -/
theorem equilibrium_eq_zero_of_abs_inner_le
    (hK : (closedLoopMatrix A b k).IsHurwitzStable) {x : EuclideanSpace ℝ (Fin n)}
    (hx : singleInputField A b k M x = 0) (hle : |⟪k, x⟫| ≤ M) : x = 0 := by
  rw [singleInputField_eq_closedLoop_of_abs_le A b k hle] at hx
  have hdet := det_ne_zero_of_isHurwitzStable hK
  let e := (closedLoopMatrix A b k).toEuclideanCLE hdet
  rw [← Matrix.coe_toEuclideanCLE (closedLoopMatrix A b k) hdet] at hx
  exact e.map_eq_zero_iff.mp hx

/-- Every equilibrium of the stabilized single-input saturated system automatically lies in general
position (`⟪k, x⟫ ≠ ±M`, Definition 3.1). -/
theorem equilibrium_inGeneralPositionSingle
    (hK : (closedLoopMatrix A b k).IsHurwitzStable) (hM : 0 < M)
    {x : EuclideanSpace ℝ (Fin n)} (hx : singleInputField A b k M x = 0) :
    InGeneralPositionSingle k M x := by
  rw [inGeneralPositionSingle_iff]
  constructor
  · intro hEq
    have hx0 := equilibrium_eq_zero_of_abs_inner_le hK hx (by rw [hEq, abs_of_pos hM])
    rw [hx0, inner_zero_right] at hEq
    linarith
  · intro hEq
    have hx0 := equilibrium_eq_zero_of_abs_inner_le hK hx
      (by rw [hEq, abs_neg, abs_of_pos hM])
    rw [hx0, inner_zero_right] at hEq
    linarith

/-- Every equilibrium of `singleInputField A b k M` belongs to the three-element candidate set
`{0, -M A⁻¹ b, M A⁻¹ b}` when `A` is anti-stable and `A + b k^T` is Hurwitz stable. -/
theorem equilibrium_mem_three_candidates
    (hA : IsAntiStable A) (hK : (closedLoopMatrix A b k).IsHurwitzStable) (hM : 0 < M)
    {x : EuclideanSpace ℝ (Fin n)} (hx : singleInputField A b k M x = 0) :
    x = 0 ∨
      x = (-M) • Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ b ∨
      x = M • Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ b := by
  have hdetA : A.det ≠ 0 := det_ne_zero_of_isAntiStable hA
  by_cases hle : |⟪k, x⟫| ≤ M
  · exact Or.inl (equilibrium_eq_zero_of_abs_inner_le hK hx hle)
  · rw [not_le, lt_abs] at hle
    have hsolve : ∀ c : ℝ, Matrix.toEuclideanCLM (𝕜 := ℝ) A x + c • b = 0 →
        x = (-c) • Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ b := by
      intro c hc
      have hAx : Matrix.toEuclideanCLM (𝕜 := ℝ) A x = (-c) • b := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_left hc
      let e := A.toEuclideanCLE hdetA
      have hx_eq : x = e.symm (Matrix.toEuclideanCLM (𝕜 := ℝ) A x) := by
        rw [← Matrix.coe_toEuclideanCLE A hdetA]
        exact (e.symm_apply_apply x).symm
      rw [hx_eq, hAx, map_smul, Matrix.toEuclideanCLE_symm_apply, Matrix.toEuclideanCLM_apply]
    rcases hle with hgt | hlt
    · refine Or.inr (Or.inl ?_)
      rw [singleInputField_def, sat_of_ge hM.le hgt.le] at hx
      exact hsolve M hx
    · refine Or.inr (Or.inr ?_)
      have hlt' : ⟪k, x⟫ ≤ -M := by linarith
      rw [singleInputField_def, sat_of_le_neg hM.le hlt'] at hx
      simpa using hsolve (-M) hx

/-- The equilibrium set of `singleInputField A b k M` is finite. -/
theorem finite_equilibria_singleInputField
    (hA : IsAntiStable A) (hK : (closedLoopMatrix A b k).IsHurwitzStable) (hM : 0 < M) :
    {x | singleInputField A b k M x = 0}.Finite := by
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    {0, (-M) • Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ b, M • Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ b}
  have hS : S.Finite := (finite_singleton _).insert _ |>.insert _
  refine hS.subset fun x hx ↦ ?_
  rcases equilibrium_mem_three_candidates hA hK hM hx with h | h | h <;> simp [S, h]

/-- All equilibria of `singleInputField A b k M` lie strictly inside some ball `ball 0 R`. -/
theorem exists_closedBall_contains_equilibria
    (hA : IsAntiStable A) (hK : (closedLoopMatrix A b k).IsHurwitzStable) (hM : 0 < M) :
    ∃ R > 0, ∀ x, singleInputField A b k M x = 0 → ‖x‖ < R := by
  refine ⟨M * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ b‖ + 1, by positivity, fun x hx ↦ ?_⟩
  rcases equilibrium_mem_three_candidates hA hK hM hx with rfl | rfl | rfl
  · simp only [norm_zero]
    positivity
  · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hM]
    linarith
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hM]
    linarith

end EquilibriaStructure

/-! ### Local indices and global index sum for the single-input system -/

section SingleInputIndices

variable {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
  {b k : EuclideanSpace ℝ (Fin n)} {M : ℝ}

/-- The local index of `singleInputField A b k M` at the origin equals `(-1)^n`. -/
theorem pointIndex_singleInputField_zero
    (hK : (closedLoopMatrix A b k).IsHurwitzStable) (hM : 0 < M) :
    pointIndex (singleInputField A b k M) 0 = (-1 : ℤ) ^ n := by
  have hev : singleInputField A b k M =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))]
      Matrix.toEuclideanCLM (𝕜 := ℝ) (closedLoopMatrix A b k) := by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ |⟪k, y⟫|) :=
      (continuous_const.inner continuous_id).abs
    have hlt : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), |⟪k, y⟫| < M :=
      (isOpen_lt hcont continuous_const).mem_nhds (by simpa using hM)
    filter_upwards [hlt] with y hy
    exact singleInputField_eq_closedLoop_of_abs_le A b k hy.le
  rw [pointIndex_congr hev]
  have hdet := det_ne_zero_of_isHurwitzStable hK
  rw [pointIndex_eq_sign_det_of_hasFDerivAt
    (Eventually.of_forall fun _ ↦
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (closedLoopMatrix A b k)).continuous.continuousAt)
    (map_zero _) (Matrix.toEuclideanCLM (𝕜 := ℝ) (closedLoopMatrix A b k)).hasFDerivAt
    (by rw [Matrix.det_toEuclideanCLM]; exact hdet),
    Matrix.det_toEuclideanCLM, sign_det_of_isHurwitzStable hK]

/-- Every nonzero equilibrium of `singleInputField A b k M` has local index `1`. -/
theorem pointIndex_singleInputField_of_ne_zero
    (hA : IsAntiStable A) (hK : (closedLoopMatrix A b k).IsHurwitzStable) (hM : 0 < M)
    {x : EuclideanSpace ℝ (Fin n)} (hx : singleInputField A b k M x = 0) (hne : x ≠ 0) :
    pointIndex (singleInputField A b k M) x = 1 := by
  have hgt_abs : M < |⟪k, x⟫| := by
    by_contra hle
    exact hne (equilibrium_eq_zero_of_abs_inner_le hK hx (not_lt.mp hle))
  have hdetA : A.det ≠ 0 := det_ne_zero_of_isAntiStable hA
  have hposA : 0 < A.det := det_pos_of_isAntiStable hA
  have hconst_case : ∀ c : ℝ,
      (singleInputField A b k M =ᶠ[𝓝 x]
        fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A y + c • b) →
      pointIndex (singleInputField A b k M) x = 1 := by
    intro c hev
    have hx_val : Matrix.toEuclideanCLM (𝕜 := ℝ) A x + c • b = 0 :=
      (hev.eq_of_nhds).symm.trans hx
    rw [pointIndex_congr hev]
    have hcont : Continuous (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A y + c • b) :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.add continuous_const
    have hderiv : HasFDerivAt (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A y + c • b)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A) x :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A).hasFDerivAt.add_const (c • b)
    rw [pointIndex_eq_sign_det_of_hasFDerivAt (Eventually.of_forall fun _ ↦ hcont.continuousAt)
      hx_val hderiv (by rw [Matrix.det_toEuclideanCLM]; exact hdetA),
      Matrix.det_toEuclideanCLM, sign_pos hposA]
    rfl
  rcases lt_abs.mp hgt_abs with hgt | hlt
  · refine hconst_case M ?_
    have hopen : ∀ᶠ y in 𝓝 x, M < ⟪k, y⟫ :=
      (isOpen_lt continuous_const (continuous_const.inner continuous_id)).mem_nhds hgt
    filter_upwards [hopen] with y hy
    rw [singleInputField_def, sat_of_ge hM.le hy.le]
  · refine hconst_case (-M) ?_
    have hlt' : ⟪k, x⟫ < -M := by linarith
    have hopen : ∀ᶠ y in 𝓝 x, ⟪k, y⟫ < -M :=
      (isOpen_lt (continuous_const.inner continuous_id) continuous_const).mem_nhds hlt'
    filter_upwards [hopen] with y hy
    rw [singleInputField_def, sat_of_le_neg hM.le hy.le]

/-- For a sufficiently large radius `r > 0`, all equilibria of `singleInputField A b k M` lie
strictly inside `ball 0 r` and the ball index `ballIndex (singleInputField A b k M) r` equals `1`.
-/
theorem exists_ballIndex_singleInputField_eq_one
    (hA : IsAntiStable A) (hK : (closedLoopMatrix A b k).IsHurwitzStable) (hM : 0 < M) :
    ∃ r > 0, (∀ x, singleInputField A b k M x = 0 → ‖x‖ < r) ∧
      ballIndex (singleInputField A b k M) r = 1 := by
  obtain ⟨R, hR_pos, hR⟩ := exists_closedBall_contains_equilibria hA hK hM
  have hdetA : A.det ≠ 0 := det_ne_zero_of_isAntiStable hA
  let e := A.toEuclideanCLE hdetA
  set K := ‖e.symm.toContinuousLinearMap‖ + 1
  have hK_pos : 0 < K := by positivity
  have hlower : ∀ x : EuclideanSpace ℝ (Fin n),
      K⁻¹ * ‖x‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ := by
    intro x
    have h1 : ‖x‖ ≤ ‖e.symm.toContinuousLinearMap‖ *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ := by
      have hx : x = e.symm.toContinuousLinearMap (Matrix.toEuclideanCLM (𝕜 := ℝ) A x) := by
        rw [← Matrix.coe_toEuclideanCLE A hdetA]
        exact (e.symm_apply_apply x).symm
      conv_lhs => rw [hx]
      exact ContinuousLinearMap.le_opNorm _ _
    have h2 : ‖x‖ ≤ K * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ :=
      h1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
    rw [inv_mul_le_iff₀ hK_pos]
    exact h2
  set r := max R (K * (M * ‖b‖ + 1))
  have hr_pos : 0 < r := lt_of_lt_of_le hR_pos (le_max_left _ _)
  refine ⟨r, hr_pos, fun x hx ↦ (hR x hx).trans_le (le_max_left _ _), ?_⟩
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ sat M ⟪k, x⟫ • b
  have hg_cont : Continuous g :=
    ((lipschitzWith_sat hM.le).continuous.comp (continuous_const.inner continuous_id)).smul
      continuous_const
  have hg_bound : ∀ x, ‖g x‖ ≤ M * ‖b‖ := fun x ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_sat_le hM.le _) (norm_nonneg b)
  have hlt : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r,
      ‖g x‖ < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ := by
    intro x hx
    have hxr : ‖x‖ = r := mem_sphere_zero_iff_norm.mp hx
    have hge := hlower x
    have hr_ge : K * (M * ‖b‖ + 1) ≤ r := le_max_right _ _
    have hstep : M * ‖b‖ + 1 ≤ K⁻¹ * r := by
      rw [le_inv_mul_iff₀ hK_pos]
      exact hr_ge
    rw [hxr] at hge
    linarith [hg_bound x]
  have hfun_eq : singleInputField A b k M = fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A x + g x := by
    funext x
    exact singleInputField_def A b k M x
  rw [hfun_eq, ballIndex_add_eq hr_pos (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.continuousOn
    hg_cont.continuousOn hlt]
  have hneA : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r,
      Matrix.toEuclideanCLM (𝕜 := ℝ) A x ≠ 0 := fun x hx h0 ↦ by
    have h := hlt x hx
    rw [h0, norm_zero] at h
    exact (norm_nonneg (g x)).not_gt h
  rw [ballIndex_eq_brouwerDegree hr_pos (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.continuousOn
    hneA]
  have huniq : ∀ x ∈ closure (ball (0 : EuclideanSpace ℝ (Fin n)) r),
      Matrix.toEuclideanCLM (𝕜 := ℝ) A x = 0 → x = 0 := fun x _ hx ↦ by
    rw [← Matrix.coe_toEuclideanCLE A hdetA] at hx
    exact e.map_eq_zero_iff.mp hx
  rw [TauCeti.brouwerDegree_eq_sign_det_of_unique isOpen_ball isBounded_ball
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.continuousOn (mem_ball_self hr_pos) (map_zero _)
    huniq (Matrix.toEuclideanCLM (𝕜 := ℝ) A).hasFDerivAt
    (by rw [Matrix.det_toEuclideanCLM]; exact hdetA),
    Matrix.det_toEuclideanCLM, sign_pos (det_pos_of_isAntiStable hA)]
  rfl

/-- The sum of the local indices over all equilibria of `singleInputField A b k M` equals `1`
(`ms.tex:225-228`). -/
theorem sum_pointIndex_singleInputField_eq_one
    (hA : IsAntiStable A) (hK : (closedLoopMatrix A b k).IsHurwitzStable) (hM : 0 < M)
    (hfin : {x | singleInputField A b k M x = 0}.Finite) :
    ∑ x ∈ hfin.toFinset, pointIndex (singleInputField A b k M) x = 1 := by
  obtain ⟨r, hr, hbound, hball⟩ := exists_ballIndex_singleInputField_eq_one hA hK hM
  have hset_eq : {x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r |
      singleInputField A b k M x = 0} = {x | singleInputField A b k M x = 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_closedBall_zero_iff]
    exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨(hbound x hx).le, hx⟩⟩
  have hfin_ball : {x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r |
      singleInputField A b k M x = 0}.Finite := hset_eq ▸ hfin
  have hne_sph : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r,
      singleInputField A b k M x ≠ 0 := fun x hx h0 ↦ by
    have hlt := hbound x h0
    rw [mem_sphere_zero_iff_norm.mp hx] at hlt
    exact lt_irrefl r hlt
  have hiso : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
      singleInputField A b k M x = 0 →
      ∀ᶠ y in 𝓝[≠] x, singleInputField A b k M y ≠ 0 := by
    intro x _ _
    have hclosed : IsClosed ({y | singleInputField A b k M y = 0} \ {x}) :=
      (hfin.subset sdiff_subset).isClosed
    have hmem : x ∈ ({y | singleInputField A b k M y = 0} \ {x})ᶜ := by
      simp
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hclosed.isOpen_compl.mem_nhds hmem] with y hy hne hzero
    exact hy ⟨hzero, hne⟩
  have hsum := sum_pointIndex_eq_ballIndex hr
    (continuous_singleInputField A b k hM.le).continuousOn hne_sph hiso hfin_ball
  rw [hball] at hsum
  have hfinset_eq : hfin_ball.toFinset = hfin.toFinset := by
    ext x
    simp only [Finite.mem_toFinset, mem_ofPred_eq, mem_closedBall_zero_iff]
    exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨(hbound x hx).le, hx⟩⟩
  rw [← hfinset_eq]
  exact hsum

end SingleInputIndices

/-! ### Theorem 3.1: Equilibrium count in even and odd dimensions -/

section Theorem31

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {b k : EuclideanSpace ℝ (Fin n)} {M : ℝ}

/-- Helper computing the exact cardinality of the equilibrium set from the index sum when `n ≥ 1`.
-/
private lemma card_equilibria_singleInputField_eq_of_neZero [NeZero n]
    (hA : IsAntiStable A) (hK : (closedLoopMatrix A b k).IsHurwitzStable) (hM : 0 < M)
    (hfin : {x | singleInputField A b k M x = 0}.Finite) :
    ((-1 : ℤ) ^ n) + ((hfin.toFinset.card : ℤ) - 1) = 1 := by
  have hsum := sum_pointIndex_singleInputField_eq_one hA hK hM hfin
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ hfin.toFinset := by
    rw [Finite.mem_toFinset]
    exact singleInputField_zero A b k M
  rw [← Finset.add_sum_erase _ _ h0_mem, pointIndex_singleInputField_zero hK hM] at hsum
  have herase : ∑ x ∈ hfin.toFinset.erase 0, pointIndex (singleInputField A b k M) x =
      ((hfin.toFinset.erase 0).card : ℤ) := by
    have hcongr : ∑ x ∈ hfin.toFinset.erase 0, pointIndex (singleInputField A b k M) x =
        ∑ _x ∈ hfin.toFinset.erase 0, (1 : ℤ) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hne : x ≠ 0 := (Finset.mem_erase.mp hx).1
      have hzero : singleInputField A b k M x = 0 :=
        hfin.mem_toFinset.mp (Finset.mem_erase.mp hx).2
      exact pointIndex_singleInputField_of_ne_zero hA hK hM hzero hne
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [herase, Finset.card_erase_of_mem h0_mem] at hsum
  have hpos : 1 ≤ hfin.toFinset.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
  omega

/-- **Theorem 3.1 (even dimension, exact set)** (`ms.tex:206-216`, `\label{th:}`): when `n` is even,
`A` is anti-stable, `A + b k^T` is Hurwitz stable, and `M > 0`, the origin is the unique
equilibrium point of `singleInputField A b k M`. -/
theorem equilibria_singleInputField_eq_singleton_of_even
    (heven : Even n) (hA : IsAntiStable A)
    (hK : (closedLoopMatrix A b k).IsHurwitzStable) (hM : 0 < M) :
    {x | singleInputField A b k M x = 0} = {0} := by
  by_cases hn : n = 0
  · subst hn
    ext x
    simp [Subsingleton.elim x 0]
  · have : NeZero n := ⟨hn⟩
    have hfin := finite_equilibria_singleInputField hA hK hM
    have hcard := card_equilibria_singleInputField_eq_of_neZero hA hK hM hfin
    rw [heven.neg_one_pow] at hcard
    have hcard1 : hfin.toFinset.card = 1 := by omega
    have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ hfin.toFinset := by
      rw [Finite.mem_toFinset]
      exact singleInputField_zero A b k M
    have hfinset_eq : hfin.toFinset = {0} :=
      Finset.card_eq_one.mp hcard1 |>.elim fun y hy ↦ by
        have hy0 : (0 : EuclideanSpace ℝ (Fin n)) = y := by
          simpa [hy] using h0_mem
        rw [hy, hy0]
    ext x
    rw [← hfin.mem_toFinset, hfinset_eq, Finset.mem_singleton, mem_singleton_iff]

/-- **Theorem 3.1 (even dimension, cardinality)** (`ms.tex:206-216`, `\label{th:}`): when `n` is
even, `singleInputField A b k M` has exactly `1` equilibrium point. -/
theorem ncard_equilibria_singleInputField_of_even
    (heven : Even n) (hA : IsAntiStable A)
    (hK : (closedLoopMatrix A b k).IsHurwitzStable) (hM : 0 < M) :
    {x | singleInputField A b k M x = 0}.ncard = 1 := by
  rw [equilibria_singleInputField_eq_singleton_of_even heven hA hK hM, Set.ncard_singleton]

/-- **Theorem 3.1 (odd dimension, cardinality)** (`ms.tex:206-216`, `\label{th:}`): when `n` is odd,
`A` is anti-stable, `A + b k^T` is Hurwitz stable, and `M > 0`, `singleInputField A b k M` has
exactly `3` equilibrium points. -/
theorem ncard_equilibria_singleInputField_of_odd
    (hodd : Odd n) (hA : IsAntiStable A)
    (hK : (closedLoopMatrix A b k).IsHurwitzStable) (hM : 0 < M) :
    {x | singleInputField A b k M x = 0}.ncard = 3 := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact Nat.not_odd_zero hodd
  have : NeZero n := ⟨hn⟩
  have hfin := finite_equilibria_singleInputField hA hK hM
  have hcard := card_equilibria_singleInputField_eq_of_neZero hA hK hM hfin
  rw [hodd.neg_one_pow] at hcard
  have hcard3 : hfin.toFinset.card = 3 := by omega
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact hcard3

/-- **Theorem 3.1 (odd dimension, exact equilibrium set)** (`ms.tex:206-216`, `\label{th:}`): when
`n` is odd, the equilibrium set of `singleInputField A b k M` is exactly
`{0, -M A⁻¹ b, M A⁻¹ b}`. -/
theorem equilibria_singleInputField_eq_three_of_odd
    (hodd : Odd n) (hA : IsAntiStable A)
    (hK : (closedLoopMatrix A b k).IsHurwitzStable) (hM : 0 < M) :
    {x | singleInputField A b k M x = 0} =
      {0, (-M) • Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ b,
        M • Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ b} := by
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    {0, (-M) • Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ b,
      M • Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ b}
  have hsub : {x | singleInputField A b k M x = 0} ⊆ S := fun x hx ↦ by
    rcases equilibrium_mem_three_candidates hA hK hM hx with h | h | h <;> simp [S, h]
  have hS_fin : S.Finite := (finite_singleton _).insert _ |>.insert _
  have hS_le : S.ncard ≤ 3 := by
    dsimp only [S]
    have h1 := Set.ncard_insert_le (0 : EuclideanSpace ℝ (Fin n))
      {(-M) • Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ b, M • Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ b}
    have h2 := Set.ncard_insert_le ((-M) • Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ b)
      {M • Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ b}
    rw [Set.ncard_singleton] at h2
    omega
  have hE_ncard := ncard_equilibria_singleInputField_of_odd hodd hA hK hM
  exact Set.eq_of_subset_of_ncard_le hsub (hS_le.trans hE_ncard.symm.le) hS_fin

/-- **Theorem 3.1 (odd dimension, pairwise distinctness)** (`ms.tex:206-216`, `\label{th:}`): when
`n` is odd, the three equilibrium points `0`, `-M A⁻¹ b`, and `M A⁻¹ b` are pairwise distinct. -/
theorem equilibria_singleInputField_three_pairwise_ne_of_odd
    (hodd : Odd n) (hA : IsAntiStable A)
    (hK : (closedLoopMatrix A b k).IsHurwitzStable) (hM : 0 < M) :
    (0 : EuclideanSpace ℝ (Fin n)) ≠ (-M) • Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ b ∧
      (0 : EuclideanSpace ℝ (Fin n)) ≠ M • Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ b ∧
      (-M) • Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ b ≠
        M • Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ b := by
  set v := Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ b
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hE := equilibria_singleInputField_eq_three_of_odd hodd hA hK hM
    have hncard := ncard_equilibria_singleInputField_of_odd hodd hA hK hM
    rw [hE] at hncard
    change ({0, (-M) • v, M • v} : Set (EuclideanSpace ℝ (Fin n))).ncard = 3 at hncard
    rw [hv0, smul_zero, smul_zero] at hncard
    have hsing : ({0, 0, 0} : Set (EuclideanSpace ℝ (Fin n))) = {0} := by ext; simp
    rw [hsing, Set.ncard_singleton] at hncard
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rcases smul_eq_zero.mp h.symm with hc | hv
    · linarith
    · exact hv_ne hv
  · intro h
    rcases smul_eq_zero.mp h.symm with hc | hv
    · linarith
    · exact hv_ne hv
  · intro h
    have hsub : (2 * M) • v = 0 := by
      have h0 : M • v - (-M) • v = 0 := sub_eq_zero.mpr h.symm
      rw [neg_smul, sub_neg_eq_add, ← add_smul, ← two_mul] at h0
      exact h0
    rcases smul_eq_zero.mp hsub with hc | hv
    · linarith
    · exact hv_ne hv

end Theorem31

end Papers.arxiv_2101_07474
