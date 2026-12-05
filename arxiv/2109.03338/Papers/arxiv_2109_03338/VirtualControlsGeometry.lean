module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Pfeiffer, Ludovic Righetti,
   "$\mathcal{N}$IPM-MPC: An Efficient Null-Space Method Based Interior-Point Method for Model
   Predictive Control", arXiv:2109.03338, https://arxiv.org/abs/2109.03338. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03338.VirtualControls

/-!
# Projected SPD, Dimension Bounds, and Interior-Point Geometry for Virtual Controls

This module formalizes the projected positive-definiteness analysis, variable dimension
comparison, primal vs. primal-dual interior-point feasibility geometry, and concrete
underactuated double-integrator witness from Section 5 (``,
lines 481–505) of Kai Pfeiffer and Ludovic Righetti (`arXiv:2109.03338`):

1. **Projected positive definiteness, dimensions, and interior-point geometry**:
   `posDef_projectedVCHessian` (holding for any positive-semidefinite `rStar`, including
   `rStar = 0`), `posDef_projectedVCPhi`, `not_posDef_vcHessian_zero`,
   `card_vcAugmentedVarIdx`, `vc_projected_dim_le`, `vc_projected_dim_lt`,
   `vc_projected_dim_eq_iff`, `not_exists_strict_primal_interior_vcMPCProblem`, and
   `exists_strict_primalDual_interior_vcMPCProblem`.
2. **Underactuated double-integrator witness**: `vcSampleQ`, `vcSampleRTrap`, `vcSampleBV`,
   `vcSampleMPCProblemZero`, and `vcSampleMPCProblemOne` built on `sampleMPCProblem`
   (`T = 2`, `nx = 2`, `nu = 1 < 2`, `mi = 2`), together with full QR, rank, feasibility,
   objective, projected SPD, unprojected singularity, and interior-point witness theorems.

## Main declarations

In namespace `Papers.arxiv_2109_03338`:
- `posDef_projectedVCHessian`, `posDef_projectedVCPhi`, `not_posDef_vcHessian_zero`.
- `card_vcAugmentedVarIdx`, `vc_projected_dim_le`, `vc_projected_dim_lt`,
  `vc_projected_dim_eq_iff`.
- `not_exists_strict_primal_interior_vcMPCProblem`,
  `exists_strict_primalDual_interior_vcMPCProblem`.
- `vcSampleQ`, `vcSampleRTrap`, `vcSampleBV`, `vcSampleMPCProblemZero`, `vcSampleMPCProblemOne`,
  `vcSample_no_rightInverse`, `vcSample_transfer_eq`, `vcSample_transfer_isUnit`,
  `rank_sampleBUe`, `vcSample_feasible_zero`, `vcSample_feasible_one`, `vcSample_obj_zero`,
  `vcSample_obj_one`, `vcSample_posDef_projectedHessian_zero`,
  `vcSample_posDef_projectedPhi_zero`, `vcSample_posDef_projectedHessian_one`,
  `vcSample_not_posDef_hessian_zero`, `vcSample_not_exists_strict_primal_zero`,
  `vcSample_strict_primalDual_interior_zero`.

## Source correspondence

Corresponds to `mpcIntPt.tex` (`arXiv:2109.03338`), Section 5
(``, lines 481–505):
- Augmented QP variable count $n = 2 T n_x$ and projected dimension comparison
  $T n_x \le T (n_x + n_u)$ with equality iff $T = 0$ or $n_u = 0$ (lines 481–484):
  `card_vcAugmentedVarIdx`, `vc_projected_dim_le`, `vc_projected_dim_lt`,
  `vc_projected_dim_eq_iff`.
- Full-rank projected Hessian $N^\top H N$ and $N^\top \Phi N$ even under zero virtual-control
  cost weight (`rStar = 0`), vs. non-positive-definiteness of unprojected $H$ (lines 486–492):
  `posDef_projectedVCHessian`, `posDef_projectedVCPhi`, `not_posDef_vcHessian_zero`.
- Empty strict primal inequality interior under $u^* \le 0$ and $u^* \ge 0$ (primal-barrier
  obstruction) vs. nonempty equality-feasible strict slack-multiplier primal-dual interior
  (lines 499–505): `not_exists_strict_primal_interior_vcMPCProblem`,
  `exists_strict_primalDual_interior_vcMPCProblem`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2109_03338

/-! ### 1. Projected Positive Definiteness, Dimensions, and Interior-Point Geometry -/

section ProjectedPosDefAndGeometry

private lemma isSymm_vcU {T nx nu mi : ℕ} {P : MPCProblem T nx nu mi} (h : nu ≤ nx)
    (bV : Matrix (Fin nx) (Fin (nx - nu)) ℝ)
    {rStar : Matrix (Fin (nx - nu)) (Fin (nx - nu)) ℝ}
    (hU : P.U.IsSymm) (hrStar : rStar.IsSymm) :
    (vcMPCProblem P h bV rStar).U.IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, vcMPCProblem_U_def, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  rcases (vcControlEquiv nu nx h).surjective i with ⟨ai | bi, rfl⟩ <;>
    rcases (vcControlEquiv nu nx h).surjective j with ⟨aj | bj, rfl⟩
  · simp [hU.apply aj ai]
  · simp
  · simp
  · simp [hrStar.apply bj bi]

private lemma isUnit_mulVec_ne_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M)
    {v : Fin n → ℝ} (hv : v ≠ 0) : M *ᵥ v ≠ 0 := by
  obtain ⟨u, rfl⟩ := hM
  intro hmv
  apply hv
  calc
    v = ((↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) * (↑u : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v := by
        rw [Units.inv_mul, Matrix.one_mulVec]
    _ = (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ ((↑u : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) :=
        (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hmv, Matrix.mulVec_zero]

/-- Positive definiteness of the projected Hessian `Nᵀ * mpcHessian (vcMPCProblem P h bV rStar) * N`
whenever `augTransferMat P.bUe bV h` is invertible, `P.stageWeightBlock` and `P.qTerm` are
positive definite, and `rStar` is positive semidefinite (holding in particular for `rStar = 0`). -/
theorem posDef_projectedVCHessian {T nx nu mi : ℕ} {P : MPCProblem T nx nu mi}
    {h : nu ≤ nx} {bV : Matrix (Fin nx) (Fin (nx - nu)) ℝ}
    {rStar : Matrix (Fin (nx - nu)) (Fin (nx - nu)) ℝ}
    (C : Matrix (Fin nx) (Fin nx) ℝ)
    (hb : IsUnit (augTransferMat P.bUe bV h))
    (hW : P.stageWeightBlock.PosDef) (hQf : P.qTerm.PosDef) (hrStar : rStar.PosSemidef) :
    let Paug := vcMPCProblem P h bV rStar
    let N := sparseNullBasis (T := T) Paug.bUe C
    (Nᵀ * mpcHessian Paug * N).PosDef := by
  intro Paug N
  have hQ_symm : P.Q.IsSymm := by
    simpa [Matrix.IsSymm] using (posDef_Q_of_posDef_stageWeightBlock hW).isHermitian.eq
  have hU_pd : P.U.PosDef := posDef_U_of_posDef_stageWeightBlock hW
  have hU_symm : P.U.IsSymm := by simpa [Matrix.IsSymm] using hU_pd.isHermitian.eq
  have hQf_symm : P.qTerm.IsSymm := by simpa [Matrix.IsSymm] using hQf.isHermitian.eq
  have hrStar_symm : rStar.IsSymm := by
    simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hrStar.isHermitian.eq
  have hH_symm : (mpcHessian Paug).IsSymm :=
    isSymm_mpcHessian (by simpa [Paug] using hQ_symm) (isSymm_vcU h bV hU_symm hrStar_symm)
      (by simpa [Paug] using hQf_symm)
  have hNHN_herm : (Nᵀ * mpcHessian Paug * N).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hH_symm.eq, Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hNHN_herm fun z hz ↦ ?_
  rcases T with _ | m
  · exfalso
    apply hz
    ext ⟨k, _⟩
    exact Fin.elim0 k
  · set y := N *ᵥ z
    have hquad : star z ⬝ᵥ ((Nᵀ * mpcHessian Paug * N) *ᵥ z) = y ⬝ᵥ (mpcHessian Paug *ᵥ y) := by
      rw [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hquad, dotProduct_mpcHessian_mulVec_succ Paug 0 y]
    have hstage_eq : ∀ (v uVec : Fin nx → ℝ),
        Sum.elim v uVec ⬝ᵥ (Paug.stageWeightBlock *ᵥ Sum.elim v uVec) =
          Sum.elim v (fun a ↦ uVec (vcControlEquiv nu nx h (Sum.inl a))) ⬝ᵥ
              (P.stageWeightBlock *ᵥ
                Sum.elim v (fun a ↦ uVec (vcControlEquiv nu nx h (Sum.inl a)))) +
            (fun b ↦ uVec (vcControlEquiv nu nx h (Sum.inr b))) ⬝ᵥ
              (rStar *ᵥ fun b ↦ uVec (vcControlEquiv nu nx h (Sum.inr b))) := by
      intro v uVec
      have hsc := vc_stageCost_eq_aux P h bV rStar v uVec
      rw [stageCost_def, stageCost_def, vcMPCProblem_q, vcMPCProblem_r_def] at hsc
      have hr : (Sum.elim P.r 0 ∘ (vcControlEquiv nu nx h).symm) ⬝ᵥ uVec =
          P.r ⬝ᵥ fun a ↦ uVec (vcControlEquiv nu nx h (Sum.inl a)) := by
        simp only [dotProduct, Function.comp_apply]
        rw [← (vcControlEquiv nu nx h).sum_comp]
        simp [Fintype.sum_sum_type]
      rw [hr] at hsc
      change Sum.elim v uVec ⬝ᵥ ((vcMPCProblem P h bV rStar).stageWeightBlock *ᵥ
        Sum.elim v uVec) = _
      linarith
    have h0_nn : 0 ≤ unstackControl y 0 ⬝ᵥ (Paug.U *ᵥ unstackControl y 0) := by
      have h0eq : unstackControl y 0 ⬝ᵥ (Paug.U *ᵥ unstackControl y 0) =
          (fun a ↦ unstackControl y 0 (vcControlEquiv nu nx h (Sum.inl a))) ⬝ᵥ
            (P.U *ᵥ fun a ↦ unstackControl y 0 (vcControlEquiv nu nx h (Sum.inl a))) +
          (fun b ↦ unstackControl y 0 (vcControlEquiv nu nx h (Sum.inr b))) ⬝ᵥ
            (rStar *ᵥ fun b ↦ unstackControl y 0 (vcControlEquiv nu nx h (Sum.inr b))) := by
        have hsum := hstage_eq 0 (unstackControl y 0)
        rw [MPCProblem.stageWeightBlock_mulVec_sumElim,
          MPCProblem.stageWeightBlock_mulVec_sumElim] at hsum
        simpa [dotProduct, Fintype.sum_sum_type] using hsum
      rw [h0eq]
      refine add_nonneg ?_ ?_
      · simpa only [star_trivial] using hU_pd.posSemidef.dotProduct_mulVec_nonneg _
      · simpa only [star_trivial] using hrStar.dotProduct_mulVec_nonneg _
    have hmid_nn : ∀ j : Fin m,
        0 ≤ Sum.elim (unstackState 0 y j.castSucc.succ) (unstackControl y j.succ) ⬝ᵥ
          (Paug.stageWeightBlock *ᵥ
            Sum.elim (unstackState 0 y j.castSucc.succ) (unstackControl y j.succ)) := by
      intro j
      rw [hstage_eq]
      refine add_nonneg ?_ ?_
      · simpa only [star_trivial] using hW.posSemidef.dotProduct_mulVec_nonneg _
      · simpa only [star_trivial] using hrStar.dotProduct_mulVec_nonneg _
    have hsum_nn : 0 ≤ ∑ j : Fin m,
        Sum.elim (unstackState 0 y j.castSucc.succ) (unstackControl y j.succ) ⬝ᵥ
          (Paug.stageWeightBlock *ᵥ
            Sum.elim (unstackState 0 y j.castSucc.succ) (unstackControl y j.succ)) :=
      Finset.sum_nonneg fun j _ ↦ hmid_nn j
    have hlast_nn : 0 ≤ unstackState 0 y (Fin.last (m + 1)) ⬝ᵥ
        (Paug.qTerm *ᵥ unstackState 0 y (Fin.last (m + 1))) := by
      rw [show Paug.qTerm = P.qTerm from vcMPCProblem_qTerm P h bV rStar]
      simpa only [star_trivial] using hQf.posSemidef.dotProduct_mulVec_nonneg _
    have hex : ∃ p : Fin (m + 1) × Fin nx, z p ≠ 0 := by
      by_contra hnone
      apply hz
      ext p
      by_contra hp
      exact hnone ⟨p, hp⟩
    obtain ⟨⟨k, a⟩, hk⟩ := hex
    have hzk : (fun b ↦ z (k, b)) ≠ 0 := fun h0 ↦ hk (congrFun h0 a)
    have hxk : unstackState 0 y k.succ ≠ 0 := by
      rw [unstackState_succ]
      have hmv : (fun c ↦ y (k, Sum.inr c)) = Paug.bUe *ᵥ fun b ↦ z (k, b) := by
        ext c
        exact sparseNullBasis_mulVec_inr Paug.bUe C z k c
      rw [hmv, show Paug.bUe = augTransferMat P.bUe bV h from vcMPCProblem_bUe P h bV rStar]
      exact isUnit_mulVec_ne_zero hb hzk
    induction k using Fin.lastCases with
    | last =>
      have hlast_eq : (Fin.last m).succ = Fin.last (m + 1) := rfl
      rw [hlast_eq] at hxk
      have hpos : 0 < unstackState 0 y (Fin.last (m + 1)) ⬝ᵥ
          (Paug.qTerm *ᵥ unstackState 0 y (Fin.last (m + 1))) := by
        rw [show Paug.qTerm = P.qTerm from vcMPCProblem_qTerm P h bV rStar]
        simpa only [star_trivial] using hQf.dotProduct_mulVec_pos hxk
      linarith
    | cast j =>
      have hne : Sum.elim (unstackState 0 y j.castSucc.succ)
          (fun a ↦ unstackControl y j.succ (vcControlEquiv nu nx h (Sum.inl a))) ≠ 0 := by
        intro h0
        apply hxk
        ext c
        exact congrFun h0 (Sum.inl c)
      have hpos_stage :
          0 < Sum.elim (unstackState 0 y j.castSucc.succ) (unstackControl y j.succ) ⬝ᵥ
            (Paug.stageWeightBlock *ᵥ
              Sum.elim (unstackState 0 y j.castSucc.succ) (unstackControl y j.succ)) := by
        rw [hstage_eq]
        have hpos1 :
            0 < Sum.elim (unstackState 0 y j.castSucc.succ)
                (fun a ↦ unstackControl y j.succ (vcControlEquiv nu nx h (Sum.inl a))) ⬝ᵥ
              (P.stageWeightBlock *ᵥ Sum.elim (unstackState 0 y j.castSucc.succ)
                (fun a ↦ unstackControl y j.succ (vcControlEquiv nu nx h (Sum.inl a)))) := by
          simpa only [star_trivial] using hW.dotProduct_mulVec_pos hne
        have hnn2 :
            0 ≤ (fun b ↦ unstackControl y j.succ (vcControlEquiv nu nx h (Sum.inr b))) ⬝ᵥ
              (rStar *ᵥ
                fun b ↦ unstackControl y j.succ (vcControlEquiv nu nx h (Sum.inr b))) := by
          simpa only [star_trivial] using hrStar.dotProduct_mulVec_nonneg _
        linarith
      have hle := Finset.single_le_sum (fun j' _ ↦ hmid_nn j') (Finset.mem_univ j)
      linarith

/-- Positive definiteness of the projected barrier-regularized Hessian
`Nᵀ * phiMatrix (mpcHessian Paug) (mpcIneqMat Paug) wI lamI * N` whenever `0 < wI j` and
`0 ≤ lamI j`, even when `rStar = 0`. -/
theorem posDef_projectedVCPhi {T nx nu mi : ℕ} {P : MPCProblem T nx nu mi}
    {h : nu ≤ nx} {bV : Matrix (Fin nx) (Fin (nx - nu)) ℝ}
    {rStar : Matrix (Fin (nx - nu)) (Fin (nx - nu)) ℝ}
    (C : Matrix (Fin nx) (Fin nx) ℝ)
    {wI lamI : MPCIneqIdx T (mi + 2 * (nx - nu)) → ℝ}
    (hb : IsUnit (augTransferMat P.bUe bV h))
    (hW : P.stageWeightBlock.PosDef) (hQf : P.qTerm.PosDef) (hrStar : rStar.PosSemidef)
    (hwlam : ∀ j, 0 < wI j ∧ 0 ≤ lamI j) :
    let Paug := vcMPCProblem P h bV rStar
    let N := sparseNullBasis (T := T) Paug.bUe C
    (Nᵀ * phiMatrix (mpcHessian Paug) (mpcIneqMat Paug) wI lamI * N).PosDef :=
  posDef_projectedPhi (posDef_projectedVCHessian C hb hW hQf hrStar) hwlam

/-- For `0 < T`, `nu < nx`, and `rStar = 0`, the unprojected Hessian
`mpcHessian (vcMPCProblem P hlt.le bV 0)` is NOT positive definite. -/
theorem not_posDef_vcHessian_zero {T nx nu mi : ℕ} (P : MPCProblem T nx nu mi)
    (hT : 0 < T) (hlt : nu < nx) (bV : Matrix (Fin nx) (Fin (nx - nu)) ℝ) :
    ¬ (mpcHessian (vcMPCProblem P hlt.le bV 0)).PosDef := by
  intro hpd
  let k0 : Fin T := ⟨0, hT⟩
  let b0 : Fin (nx - nu) := ⟨0, Nat.sub_pos_of_lt hlt⟩
  let c0 : Fin nx := vcControlEquiv nu nx hlt.le (Sum.inr b0)
  let y : MPCVarIdx T nx nx → ℝ := fun p ↦ if p = (k0, Sum.inl c0) then 1 else 0
  have hy : y ≠ 0 := by
    intro hy0
    have h1 := congrFun hy0 (k0, Sum.inl c0)
    simp [y] at h1
  have hc0 : (vcControlEquiv nu nx hlt.le).symm c0 = Sum.inr b0 :=
    Equiv.symm_apply_apply _ _
  have hzero : mpcHessian (vcMPCProblem P hlt.le bV 0) *ᵥ y = 0 := by
    ext ⟨j, sj⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single (k0, Sum.inl c0)]
    · rcases sj with a | a
      · simp only [y, ↓reduceIte, mul_one, mpcHessian_inl_inl, Pi.zero_apply]
        split_ifs with hjk
        · rw [vcMPCProblem_U_def, Matrix.reindex_apply, Matrix.submatrix_apply, hc0]
          rcases (vcControlEquiv nu nx hlt.le).surjective a with ⟨a' | b', rfl⟩ <;> simp
        · rfl
      · simp only [y, ↓reduceIte, mul_one, mpcHessian_inr_inl, Pi.zero_apply]
        have hne : j.1 + 1 ≠ k0.1 := by simp [k0]
        simp [hne]
    · intro p hp
      simp [y, hp]
  have hpos := hpd.dotProduct_mulVec_pos hy
  rw [hzero, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Total stacked variable dimension `2 * T * nx` of the virtual-control augmented QP on
`MPCVarIdx T nx nx`. -/
theorem card_vcAugmentedVarIdx (T nx : ℕ) :
    Fintype.card (MPCVarIdx T nx nx) = 2 * T * nx := by
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  ring

/-- Projected system dimension `Fintype.card (Fin T × Fin nx) = T * nx` never exceeds the
unprojected variable dimension `Fintype.card (MPCVarIdx T nu nx) = T * (nu + nx)`. -/
theorem vc_projected_dim_le (T nx nu : ℕ) :
    Fintype.card (Fin T × Fin nx) ≤ Fintype.card (MPCVarIdx T nu nx) := by
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  exact Nat.mul_le_mul_left T (Nat.le_add_left nx nu)

/-- For `0 < T` and `0 < nu`, the projected system dimension `Fintype.card (Fin T × Fin nx)` is
strictly smaller than the unprojected variable dimension `Fintype.card (MPCVarIdx T nu nx)`. -/
theorem vc_projected_dim_lt {T nx nu : ℕ} (hT : 0 < T) (hnu : 0 < nu) :
    Fintype.card (Fin T × Fin nx) < Fintype.card (MPCVarIdx T nu nx) := by
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_left hnu) hT

/-- The projected dimension `Fintype.card (Fin T × Fin nx)` equals the unprojected variable
dimension `Fintype.card (MPCVarIdx T nu nx)` if and only if `T = 0` or `nu = 0`. -/
theorem vc_projected_dim_eq_iff (T nx nu : ℕ) :
    Fintype.card (Fin T × Fin nx) = Fintype.card (MPCVarIdx T nu nx) ↔ T = 0 ∨ nu = 0 := by
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  constructor
  · intro heq
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · exact Or.inl rfl
    · have hnx : nx = nu + nx := Nat.eq_of_mul_eq_mul_left hT heq
      exact Or.inr (by omega)
  · rintro (rfl | rfl) <;> simp

/-- When `0 < T` and `nu < nx`, no vector `y` satisfies the strict primal inequalities
`mpcIneqVec ... < (mpcIneqMat ... *ᵥ y) r` everywhere, because `u* ≥ 0` and `-u* ≥ 0` force
`u* = 0`. -/
theorem not_exists_strict_primal_interior_vcMPCProblem {T nx nu mi : ℕ}
    (P : MPCProblem T nx nu mi) (hT : 0 < T) (hlt : nu < nx)
    (bV : Matrix (Fin nx) (Fin (nx - nu)) ℝ)
    (rStar : Matrix (Fin (nx - nu)) (Fin (nx - nu)) ℝ)
    (x0 : Fin nx → ℝ) :
    ¬ ∃ y : MPCVarIdx T nx nx → ℝ,
      ∀ r : MPCIneqIdx T (mi + 2 * (nx - nu)),
        mpcIneqVec (vcMPCProblem P hlt.le bV rStar) x0 r <
          (mpcIneqMat (vcMPCProblem P hlt.le bV rStar) *ᵥ y) r := by
  rintro ⟨y, hy⟩
  let Paug := vcMPCProblem P hlt.le bV rStar
  let k0 : Fin T := ⟨0, hT⟩
  let b0 : Fin (nx - nu) := ⟨0, Nat.sub_pos_of_lt hlt⟩
  let a1 : Fin (mi + 2 * (nx - nu)) := vcIneqEquiv mi (nx - nu) (Sum.inr (Sum.inl b0))
  let a2 : Fin (mi + 2 * (nx - nu)) := vcIneqEquiv mi (nx - nu) (Sum.inr (Sum.inr b0))
  have hvec : ∀ s : Fin (nx - nu) ⊕ Fin (nx - nu),
      mpcIneqVec Paug x0 (k0.castSucc, vcIneqEquiv mi (nx - nu) (Sum.inr s)) = 0 := fun s ↦ by
    rw [mpcIneqVec_castSucc]
    simp only [Paug, k0, ↓reduceIte, Pi.sub_apply, vcMPCProblem_bXui_def,
      Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, Pi.zero_apply,
      vc_aXi_mulVec_apply_inr, sub_self]
  have hmat : ∀ a : Fin (mi + 2 * (nx - nu)),
      (mpcIneqMat Paug *ᵥ y) (k0.castSucc, a) = (Paug.bUi *ᵥ unstackControl y k0) a := fun a ↦ by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_sum_type, mpcIneqMat_inl, mpcIneqMat_inr]
    rw [Finset.sum_add_distrib]
    have hx0 :
        (∑ j : Fin T, ∑ b : Fin nx,
            (if j.1 + 1 = k0.castSucc.1 then Paug.aXi a b else 0) * y (j, Sum.inr b)) =
          0 := by
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      simp [k0]
    have hu :
        (∑ j : Fin T, ∑ b : Fin nx,
            (if j.1 = k0.castSucc.1 then Paug.bUi a b else 0) * y (j, Sum.inl b)) =
          (Paug.bUi *ᵥ unstackControl y k0) a := by
      rw [Fintype.sum_eq_single k0]
      · simp [k0, Matrix.mulVec, dotProduct, unstackControl_apply]
      · intro j hj
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hjne : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [k0, hjne]
    rw [hu, hx0, add_zero]
  have hlt1 := hy (k0.castSucc, a1)
  have hlt2 := hy (k0.castSucc, a2)
  rw [hvec (Sum.inl b0), hmat a1] at hlt1
  rw [hvec (Sum.inr b0), hmat a2] at hlt2
  change 0 < ((vcMPCProblem P hlt.le bV rStar).bUi *ᵥ unstackControl y k0)
    (vcIneqEquiv mi (nx - nu) (Sum.inr (Sum.inl b0))) at hlt1
  change 0 < ((vcMPCProblem P hlt.le bV rStar).bUi *ᵥ unstackControl y k0)
    (vcIneqEquiv mi (nx - nu) (Sum.inr (Sum.inr b0))) at hlt2
  rw [vc_bUi_mulVec_apply_inr_inl] at hlt1
  rw [vc_bUi_mulVec_apply_inr_inr] at hlt2
  linarith

/-- Whenever `P.bUe.rank = nu` and `nu ≤ nx`, there exist a QR-constructed virtual transfer block
`bV` making `augTransferMat P.bUe bV h` invertible, an equality-feasible primal point `y`, and
strictly positive slacks and inequality multipliers `(wI, lamI)` for `vcMPCProblem`. -/
theorem exists_strict_primalDual_interior_vcMPCProblem {T nx nu mi : ℕ}
    (P : MPCProblem T nx nu mi) (h : nu ≤ nx) (hrank : P.bUe.rank = nu)
    (rStar : Matrix (Fin (nx - nu)) (Fin (nx - nu)) ℝ) (x0 : Fin nx → ℝ) :
    ∃ (bV : Matrix (Fin nx) (Fin (nx - nu)) ℝ)
      (y : MPCVarIdx T nx nx → ℝ)
      (wI lamI : MPCIneqIdx T (mi + 2 * (nx - nu)) → ℝ),
      IsUnit (augTransferMat P.bUe bV h) ∧
      mpcEqMat (vcMPCProblem P h bV rStar) *ᵥ y =
        mpcEqVec (vcMPCProblem P h bV rStar) x0 ∧
      (∀ j, 0 < wI j ∧ 0 < lamI j) := by
  obtain ⟨_, _, bV, _, _, _, _, _, _, _, hbUnit, _⟩ := exists_vcQR_transfer h P.aXe P.bUe hrank
  obtain ⟨y, hy⟩ :=
    (hasFullRowRank_mpcEqMat (vcMPCProblem P h bV rStar)).surjective_mulVec
      (mpcEqVec (vcMPCProblem P h bV rStar) x0)
  exact ⟨bV, y, fun _ ↦ 1, fun _ ↦ 1, hbUnit, hy, fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩⟩

end ProjectedPosDefAndGeometry

/-! ### 2. Concrete Underactuated Witness (`T = 2, nx = 2, nu = 1 < 2, mi = 2`) -/

section Witness

/-- Orthogonal swap factor `Q = [[0, 1], [1, 0]]` in the QR decomposition of
`sampleMPCProblem.bUe = [[0], [1]]`. -/
noncomputable def vcSampleQ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![1, 0]]

/-- Definitional unfolding of `vcSampleQ`. -/
theorem vcSampleQ_def : vcSampleQ = Matrix.of ![![0, 1], ![1, 0]] := by rfl

/-- Upper-trapezoidal QR factor `R_trap = [[1], [0]]` of `sampleMPCProblem.bUe`. -/
noncomputable def vcSampleRTrap : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![1], ![0]]

/-- Definitional unfolding of `vcSampleRTrap`. -/
theorem vcSampleRTrap_def : vcSampleRTrap = Matrix.of ![![1], ![0]] := by rfl

/-- Virtual control transfer block `B_{u*,e} = Q₂ * (rMin • 1) = [[1], [0]]` for
`sampleMPCProblem`. -/
noncomputable def vcSampleBV : Matrix (Fin 2) (Fin 1) ℝ :=
  virtualTransferBlock (qrRightCols (nu := 1) vcSampleQ (by decide))
    (rMinFromR (qrUpperSquare vcSampleRTrap (by decide)))

/-- Definitional unfolding of `vcSampleBV`. -/
theorem vcSampleBV_def :
    vcSampleBV =
      virtualTransferBlock (qrRightCols (nu := 1) vcSampleQ (by decide))
        (rMinFromR (qrUpperSquare vcSampleRTrap (by decide))) := by rfl

/-- Virtual-control augmented problem on `sampleMPCProblem` with zero virtual control penalty
`rStar = 0`. -/
noncomputable def vcSampleMPCProblemZero : MPCProblem 2 2 2 4 :=
  vcMPCProblem sampleMPCProblem (by decide) vcSampleBV 0

/-- Definitional unfolding of `vcSampleMPCProblemZero`. -/
theorem vcSampleMPCProblemZero_def :
    vcSampleMPCProblemZero = vcMPCProblem sampleMPCProblem (by decide) vcSampleBV 0 := by rfl

/-- Virtual-control augmented problem on `sampleMPCProblem` with identity virtual control
penalty `rStar = 1`. -/
noncomputable def vcSampleMPCProblemOne : MPCProblem 2 2 2 4 :=
  vcMPCProblem sampleMPCProblem (by decide) vcSampleBV 1

/-- Definitional unfolding of `vcSampleMPCProblemOne`. -/
theorem vcSampleMPCProblemOne_def :
    vcSampleMPCProblemOne = vcMPCProblem sampleMPCProblem (by decide) vcSampleBV 1 := by rfl

/-- `sampleMPCProblem.bUe` (`2 × 1`) admits no right inverse. -/
theorem vcSample_no_rightInverse :
    ¬ ∃ bPinv : Matrix (Fin 1) (Fin 2) ℝ, sampleMPCProblem.bUe * bPinv = 1 :=
  no_rightInverse_of_lt (by decide) sampleMPCProblem.bUe

/-- `vcSampleQ` belongs to the orthogonal group `Matrix.unitaryGroup (Fin 2) ℝ`. -/
theorem vcSampleQ_mem_unitaryGroup : vcSampleQ ∈ Matrix.unitaryGroup (Fin 2) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vcSampleQ_def, Matrix.mul_apply, Matrix.star_apply]

/-- `vcSampleRTrap` is upper trapezoidal. -/
theorem vcSampleRTrap_isUpperTrapezoidal : vcSampleRTrap.IsUpperTrapezoidal := by
  rw [Matrix.isUpperTrapezoidal_iff]
  intro i j hji
  fin_cases i <;> fin_cases j
  · simp at hji
  · simp [vcSampleRTrap_def]

/-- Exact QR factorization `sampleMPCProblem.bUe = vcSampleQ * vcSampleRTrap`. -/
theorem vcSample_qr_eq : sampleMPCProblem.bUe = vcSampleQ * vcSampleRTrap := by
  have hb : sampleMPCProblem.bUe = Matrix.of ![![0], ![1]] := rfl
  rw [hb]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vcSampleQ_def, vcSampleRTrap_def, Matrix.mul_apply]

private lemma vcSampleR1_eq_one : qrUpperSquare vcSampleRTrap (by decide) = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [vcSampleRTrap_def]

private lemma vcSample_rMin_eq_one :
    rMinFromR (qrUpperSquare vcSampleRTrap (by decide)) = 1 := by
  rw [vcSampleR1_eq_one, rMinFromR_def]
  have h1 : (0 : ℕ) < 1 := zero_lt_one
  simp [h1]

/-- Block QR factorization of the augmented transfer matrix on `sampleMPCProblem`. -/
theorem vcSample_transfer_eq :
    augTransferMat sampleMPCProblem.bUe vcSampleBV (by decide) =
      vcSampleQ *
        augQRUpperFactor (qrUpperSquare vcSampleRTrap (by decide))
          (rMinFromR (qrUpperSquare vcSampleRTrap (by decide))) (by decide) :=
  augTransferMat_eq_mul_augQRUpperFactor (by decide)
    (rMinFromR (qrUpperSquare vcSampleRTrap (by decide))) vcSampleRTrap_isUpperTrapezoidal
    vcSample_qr_eq

/-- Invertibility of the augmented `2 × 2` transfer matrix on `sampleMPCProblem`. -/
theorem vcSample_transfer_isUnit :
    IsUnit (augTransferMat sampleMPCProblem.bUe vcSampleBV (by decide)) := by
  rw [vcSample_transfer_eq]
  have hQ : IsUnit vcSampleQ := by
    refine ⟨⟨vcSampleQ, vcSampleQᵀ, ?_, ?_⟩, rfl⟩
    · simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff.mp vcSampleQ_mem_unitaryGroup
    · simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff'.mp vcSampleQ_mem_unitaryGroup
  refine hQ.mul ?_
  refine augQRUpperFactor_isUnit (by decide)
    (qrUpperSquare_isUpperTriangular (by decide) vcSampleRTrap_isUpperTrapezoidal)
    (fun i ↦ by rw [vcSampleR1_eq_one]; simp) ?_
  rw [vcSample_rMin_eq_one]
  exact one_ne_zero

/-- `sampleMPCProblem.bUe` has full column rank `1`. -/
theorem rank_sampleBUe : sampleMPCProblem.bUe.rank = 1 := by
  have hb : sampleMPCProblem.bUe = Matrix.of ![![0], ![1]] := rfl
  have hle1 : 1 ≤ sampleMPCProblem.bUe.rank := by
    have hmul : (Matrix.of ![![(0 : ℝ), 1]] : Matrix (Fin 1) (Fin 2) ℝ) *
        sampleMPCProblem.bUe = 1 := by
      rw [hb]
      ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply]
    calc
      1 = (1 : Matrix (Fin 1) (Fin 1) ℝ).rank := by simp [Matrix.rank_one]
      _ = ((Matrix.of ![![(0 : ℝ), 1]] : Matrix (Fin 1) (Fin 2) ℝ) *
            sampleMPCProblem.bUe).rank := by rw [hmul]
      _ ≤ sampleMPCProblem.bUe.rank := Matrix.rank_mul_le_right _ _
  have hle2 : sampleMPCProblem.bUe.rank ≤ 1 := by
    simpa using sampleMPCProblem.bUe.rank_le_card_width
  omega

/-- Trajectory feasibility of the embedded `sampleControl` on `vcSampleMPCProblemZero`. -/
theorem vcSample_feasible_zero :
    IsMPCTrajectoryFeasible vcSampleMPCProblemZero sampleInitialState
      (vcEmbedControl (by decide) sampleControl) sampleState := by
  rw [vcSampleMPCProblemZero_def, isMPCTrajectoryFeasible_vcMPCProblem_embed_iff]
  exact isMPCTrajectoryFeasible_sample

/-- Trajectory feasibility of the embedded `sampleControl` on `vcSampleMPCProblemOne`. -/
theorem vcSample_feasible_one :
    IsMPCTrajectoryFeasible vcSampleMPCProblemOne sampleInitialState
      (vcEmbedControl (by decide) sampleControl) sampleState := by
  rw [vcSampleMPCProblemOne_def, isMPCTrajectoryFeasible_vcMPCProblem_embed_iff]
  exact isMPCTrajectoryFeasible_sample

/-- Objective preservation on `vcSampleMPCProblemZero`. -/
theorem vcSample_obj_zero :
    mpcObj vcSampleMPCProblemZero (vcEmbedControl (by decide) sampleControl) sampleState =
      mpcObj sampleMPCProblem sampleControl sampleState := by
  rw [vcSampleMPCProblemZero_def, mpcObj_vcMPCProblem_eq]

/-- Objective preservation on `vcSampleMPCProblemOne`. -/
theorem vcSample_obj_one :
    mpcObj vcSampleMPCProblemOne (vcEmbedControl (by decide) sampleControl) sampleState =
      mpcObj sampleMPCProblem sampleControl sampleState := by
  rw [vcSampleMPCProblemOne_def, mpcObj_vcMPCProblem_eq]

/-- Positive definiteness of the projected Hessian on `vcSampleMPCProblemZero` (`rStar = 0`). -/
theorem vcSample_posDef_projectedHessian_zero :
    let B := augTransferMat sampleMPCProblem.bUe vcSampleBV (by decide)
    let C := nullSpaceCoupling sampleMPCProblem.aXe B B⁻¹
    let N := sparseNullBasis (T := 2) vcSampleMPCProblemZero.bUe C
    (Nᵀ * mpcHessian vcSampleMPCProblemZero * N).PosDef := by
  intro B C N
  simpa only [vcSampleMPCProblemZero_def, N] using
    posDef_projectedVCHessian (P := sampleMPCProblem) (h := by decide) (bV := vcSampleBV)
      (rStar := 0) C vcSample_transfer_isUnit posDef_sampleStageWeightBlock
      posDef_sampleTerminalWeight Matrix.PosSemidef.zero

/-- Positive definiteness of the projected barrier-regularized Hessian `Nᵀ Φ N` on
`vcSampleMPCProblemZero` (`rStar = 0`). -/
theorem vcSample_posDef_projectedPhi_zero :
    let B := augTransferMat sampleMPCProblem.bUe vcSampleBV (by decide)
    let C := nullSpaceCoupling sampleMPCProblem.aXe B B⁻¹
    let N := sparseNullBasis (T := 2) vcSampleMPCProblemZero.bUe C
    (Nᵀ * phiMatrix (mpcHessian vcSampleMPCProblemZero) (mpcIneqMat vcSampleMPCProblemZero)
      (fun _ ↦ 1) (fun _ ↦ 1) * N).PosDef := by
  intro B C N
  simpa only [vcSampleMPCProblemZero_def, N] using
    posDef_projectedVCPhi (P := sampleMPCProblem) (h := by decide) (bV := vcSampleBV)
      (rStar := 0) C vcSample_transfer_isUnit posDef_sampleStageWeightBlock
      posDef_sampleTerminalWeight Matrix.PosSemidef.zero
      (fun _ ↦ ⟨zero_lt_one, zero_le_one⟩)

/-- Positive definiteness of the projected Hessian on `vcSampleMPCProblemOne` (`rStar = 1`). -/
theorem vcSample_posDef_projectedHessian_one :
    let B := augTransferMat sampleMPCProblem.bUe vcSampleBV (by decide)
    let C := nullSpaceCoupling sampleMPCProblem.aXe B B⁻¹
    let N := sparseNullBasis (T := 2) vcSampleMPCProblemOne.bUe C
    (Nᵀ * mpcHessian vcSampleMPCProblemOne * N).PosDef := by
  intro B C N
  simpa only [vcSampleMPCProblemOne_def, N] using
    posDef_projectedVCHessian (P := sampleMPCProblem) (h := by decide) (bV := vcSampleBV)
      (rStar := 1) C vcSample_transfer_isUnit posDef_sampleStageWeightBlock
      posDef_sampleTerminalWeight Matrix.PosSemidef.one

/-- Non-positive-definiteness of the unprojected Hessian on `vcSampleMPCProblemZero`. -/
theorem vcSample_not_posDef_hessian_zero :
    ¬ (mpcHessian vcSampleMPCProblemZero).PosDef := by
  rw [vcSampleMPCProblemZero_def]
  exact not_posDef_vcHessian_zero sampleMPCProblem (by decide) (by decide) vcSampleBV

/-- Empty strict primal inequality interior on `vcSampleMPCProblemZero`. -/
theorem vcSample_not_exists_strict_primal_zero :
    ¬ ∃ y : MPCVarIdx 2 2 2 → ℝ,
      ∀ r : MPCIneqIdx 2 4,
        mpcIneqVec vcSampleMPCProblemZero sampleInitialState r <
          (mpcIneqMat vcSampleMPCProblemZero *ᵥ y) r := by
  rw [vcSampleMPCProblemZero_def]
  exact not_exists_strict_primal_interior_vcMPCProblem sampleMPCProblem (by decide) (by decide)
    vcSampleBV 0 sampleInitialState

/-- Nonempty equality-feasible strict slack-multiplier primal-dual interior on
`sampleMPCProblem` with `rStar = 0`. -/
theorem vcSample_strict_primalDual_interior_zero :
    ∃ (bV : Matrix (Fin 2) (Fin 1) ℝ)
      (y : MPCVarIdx 2 2 2 → ℝ)
      (wI lamI : MPCIneqIdx 2 4 → ℝ),
      IsUnit (augTransferMat sampleMPCProblem.bUe bV (by decide)) ∧
      mpcEqMat (vcMPCProblem sampleMPCProblem (by decide) bV 0) *ᵥ y =
        mpcEqVec (vcMPCProblem sampleMPCProblem (by decide) bV 0) sampleInitialState ∧
      (∀ j, 0 < wI j ∧ 0 < lamI j) :=
  exists_strict_primalDual_interior_vcMPCProblem sampleMPCProblem (by decide) rank_sampleBUe 0
    sampleInitialState

end Witness

end Papers.arxiv_2109_03338
