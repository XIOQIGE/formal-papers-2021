module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, Ziyan Luo, "Tubal Matrices",
   arXiv:2105.00793, https://arxiv.org/abs/2105.00793. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2105_00793.BSingularValues

/-!
# B-Rank and Second Eckart–Young-Like Theorem

Formalization of Section 3.3 of Qi and Luo (`arXiv:2105.00793`): the unconditional Eckart–Young
lower bound `ν_j² ≤ ‖A - B‖_F²` for `Rank_b(B) ≤ j`, the Second Eckart–Young-like theorem (`t3.5`)
under conjugate-pair-preserving truncation (and unconditionally whenever `μ_{j-1} > μ_j`), an
explicit tie-splitting counterexample for `t3.5` when `μ_{j-1} = μ_j`, and non-degenerate
joint-hypothesis witnesses for both Eckart–Young-like theorems.

## Main declarations

- `bTailEnergy_sq_le_tubalFrobNorm_sub_sq`: unconditional lower bound `ν_j² ≤ ‖A - B‖_F²` for all
  `B` with `Rank_b(B) ≤ j`.
- `bTruncatedSingularTubal`, `bTruncatedApprox`, `second_eckart_young`,
  `second_eckart_young_of_strict_gap`: Theorem 3.5 (`t3.5`) and its spectral-gap corollary.
- `exists_bRank_tie_counterexample`: explicit counterexample on `𝕂_3^{1 × 1}` with
  `L = (1/√3) F_3` and `j = 1` when `μ_0 = μ_1 = 1` splits a conjugate pair.
- `exists_nondegenerate_first_eckart_young`, `exists_nondegenerate_second_eckart_young`:
  non-degenerate joint-hypothesis witness theorems for Theorems 3.4 and 3.5.

## Source correspondence

Corresponds to Section 3.3 (`t3.5`) of `main.tex`.
-/

public section

namespace Papers.arxiv_2105_00793

open scoped Matrix.Norms.Frobenius

/-! ### Unconditional Eckart–Young Lower Bound and Theorem 3.5 -/

/-- Unconditional lower bound in Section 3.3: for any doubly real-preserving unitary `L`, any
`A, B ∈ 𝕂_p^{m × n}`, and any cutoff `j : ℕ`, if `Rank_b(B) ≤ j`, then
`ν_j² ≤ ‖A - B‖_F²`. -/
theorem bTailEnergy_sq_le_tubalFrobNorm_sub_sq {p m n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreservingUnitary L) (A B : TubalMatrix p m n) {j : ℕ}
    (hB : bRank L B ≤ j) :
    bTailEnergy L A j ^ 2 ≤ tubalFrobNorm (A - B) ^ 2 := by
  have hmey := Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le
    (bldgTransform L A) hB
  have hdiff : bldgTransform L A - bldgTransform L B = bldgTransform L (A - B) := by
    ext ⟨r, k⟩ ⟨c, k'⟩
    simp only [Matrix.sub_apply, bldgTransform_def, Matrix.blockDiagonal_apply,
      sliceTransform_apply, Pi.sub_apply, phiMap_apply, Complex.ofReal_sub, mul_sub,
      Finset.sum_sub_distrib]
    split_ifs <;> simp
  rw [hdiff, frobenius_bldgTransform_sq hL] at hmey
  rw [bTailEnergy, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hreidx :
      (∑ l ∈ Finset.univ.filter (fun l : Fin (p * min m n) ↦ j ≤ (l : ℕ)),
        bSingularValue L A l ^ 2) =
      ∑ l ∈ Finset.univ.filter
          (fun l : Fin (min (Fintype.card (Fin n × Fin p)) (Fintype.card (Fin m × Fin p))) ↦
            j ≤ (l : ℕ)),
        ((Matrix.toEuclideanLin (bldgTransform L A)).singularValues (l : ℕ)) ^ 2 := by
    have hcard : min (Fintype.card (Fin n × Fin p)) (Fintype.card (Fin m × Fin p)) =
        p * min m n := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      cases le_total m n with
      | inl h =>
        rw [min_eq_left h, min_eq_right (Nat.mul_le_mul_right p h), Nat.mul_comm]
      | inr h =>
        rw [min_eq_right h, min_eq_left (Nat.mul_le_mul_right p h), Nat.mul_comm]
    refine Finset.sum_bij
      (fun (l : Fin (p * min m n)) _ ↦
        (⟨(l : ℕ), by rw [hcard]; exact l.2⟩ :
          Fin (min (Fintype.card (Fin n × Fin p)) (Fintype.card (Fin m × Fin p)))))
      ?_ ?_ ?_ ?_
    · intro l hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩
    · intro l₁ _ l₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro l hl
      exact ⟨⟨(l : ℕ), by rw [← hcard]; exact l.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩, Fin.ext rfl⟩
    · intro l _; rfl
  exact hreidx ▸ hmey

/-- Truncated s-diagonal factor `S_j` for B-rank approximation: keeps `d_{ii}(k)` when
`η(i, k) < j` (0-indexed) and sets other entries to `0`. -/
noncomputable def bTruncatedSingularTubal {p m n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ)
    (A : TubalMatrix p m n) (η : Fin (min m n) × Fin p ≃ Fin (p * min m n)) (j : ℕ) :
    TubalMatrix p m n :=
  diagTubalMatrix fun i : Fin (min m n) ↦
    phiInvMap L fun k : Fin p ↦
      if (η (i, k) : ℕ) < j then
        ((Matrix.toEuclideanLin (sliceTransform L A k)).singularValues (i : ℕ) : ℂ)
      else 0

/-- B-rank-`j` T-SVD approximation `A_j = U *_L S_j *_L Vᵀ` (0-indexed cutoff `j`). -/
noncomputable def bTruncatedApprox {p m n : ℕ} (L : Matrix (Fin p) (Fin p) ℂ)
    (U : TubalMatrix p m m) (V : TubalMatrix p n n) (A : TubalMatrix p m n)
    (η : Fin (min m n) × Fin p ≃ Fin (p * min m n)) (j : ℕ) :
    TubalMatrix p m n :=
  tubalMatMul L (tubalMatMul L U (bTruncatedSingularTubal L A η j)) (tubalMatTranspose L V)

private lemma matrix_map_star_singularValues {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (i : ℕ) :
    (Matrix.toEuclideanLin (M.map star)).singularValues i =
      (Matrix.toEuclideanLin M).singularValues i := by
  let eN := EuclideanSpace.basisFun (Fin n) ℂ
  let eM := EuclideanSpace.basisFun (Fin m) ℂ
  obtain ⟨U, V, hU⟩ := LinearMap.exists_linearIsometryEquiv_eq_comp_toLin_comp
    (Matrix.toEuclideanLin M) eN eM
  let Umat : Matrix (Fin m) (Fin m) ℂ :=
    LinearMap.toMatrix eM.toBasis eM.toBasis (U : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] _)
  let Vmat : Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.toMatrix eN.toBasis eN.toBasis (V : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] _)
  let diagMat : Matrix (Fin m) (Fin n) ℂ :=
    Matrix.of fun r c ↦ if (r : ℕ) = (c : ℕ) then
      (((Matrix.toEuclideanLin M).singularValues (c : ℕ) : ℝ) : ℂ) else 0
  have hdiag_lin :
      Matrix.toLin eN.toBasis eM.toBasis diagMat = Matrix.toEuclideanLin diagMat := by
    ext v r
    simp [eN, eM, Matrix.toLin_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      EuclideanSpace.basisFun_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
      Finset.mem_univ, ↓reduceIte, mul_one]
  have hM_eq : M = Umat * diagMat * Vmat := by
    have htoMat : ∀ (X : Matrix (Fin m) (Fin n) ℂ),
        LinearMap.toMatrix eN.toBasis eM.toBasis (Matrix.toEuclideanLin X) = X := by
      intro X
      ext r c
      simp [eN, eM, LinearMap.toMatrix_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        EuclideanSpace.basisFun_apply]
    have hcomp := congr_arg (LinearMap.toMatrix eN.toBasis eM.toBasis) hU
    change LinearMap.toMatrix eN.toBasis eM.toBasis (Matrix.toEuclideanLin M) =
      LinearMap.toMatrix eN.toBasis eM.toBasis
        ((U : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] _) ∘ₗ
          Matrix.toLin eN.toBasis eM.toBasis diagMat ∘ₗ
          (V : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] _)) at hcomp
    rw [htoMat M, hdiag_lin, LinearMap.toMatrix_comp _ eM.toBasis,
      LinearMap.toMatrix_comp _ eN.toBasis, htoMat diagMat, ← Matrix.mul_assoc] at hcomp
    exact hcomp
  have hdiag_star : diagMat.map star = diagMat := by
    ext r c
    simp only [diagMat, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  have hM_star : M.map star = Umat.map star * diagMat * Vmat.map star := by
    have hds : ∀ a b, (starRingEnd ℂ) (diagMat a b) = diagMat a b :=
      fun a b ↦ congr_fun (congr_fun hdiag_star a) b
    rw [hM_eq]
    ext r c
    simp [Matrix.mul_apply, Matrix.map_apply, hds]
  have hU_unit : Umat ∈ Matrix.unitaryGroup (Fin m) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext r c
    have h1 := U.inner_map_map (eM r) (eM c)
    simp only [OrthonormalBasis.inner_eq_ite] at h1
    have h2 : inner ℂ (U (eM r)) (U (eM c)) = ∑ k : Fin m, star (Umat k r) * Umat k c := by
      simp only [Umat, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        PiLp.inner_apply, RCLike.inner_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_comm]; rfl
    rw [h2] at h1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h1
  have hV_unit : Vmat ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext r c
    have h1 := V.inner_map_map (eN r) (eN c)
    simp only [OrthonormalBasis.inner_eq_ite] at h1
    have h2 : inner ℂ (V (eN r)) (V (eN c)) = ∑ k : Fin n, star (Vmat k r) * Vmat k c := by
      simp only [Vmat, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        PiLp.inner_apply, RCLike.inner_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_comm]; rfl
    rw [h2] at h1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h1
  have hmap_unit : ∀ {q : ℕ} (W : Matrix (Fin q) (Fin q) ℂ),
      W ∈ Matrix.unitaryGroup (Fin q) ℂ → W.map star ∈ Matrix.unitaryGroup (Fin q) ℂ := by
    intro q W hW
    rw [Matrix.mem_unitaryGroup_iff] at hW ⊢
    ext r c
    have hrc := congr_arg star (congr_fun (congr_fun hW r) c)
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.map_apply, Matrix.one_apply] using hrc
  let U' := Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨Umat.map star, hmap_unit Umat hU_unit⟩
  let V' := Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨Vmat.map star, hmap_unit Vmat hV_unit⟩
  have hlin_star : Matrix.toEuclideanLin (M.map star) =
      (U' : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m)) ∘ₗ
        (Matrix.toEuclideanLin diagMat ∘ₗ
          (V' : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))) := by
    ext v i
    have h1 := congr_arg (fun w ↦ w.ofLp i)
      (congr_arg (fun f ↦ f v) (congr_arg Matrix.toEuclideanLin hM_star))
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul, U', V',
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toLpLin_apply,
      LinearMap.comp_apply] using h1
  have hlin_M : Matrix.toEuclideanLin M =
      (U : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m)) ∘ₗ
        (Matrix.toEuclideanLin diagMat ∘ₗ
          (V : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))) := by
    change Matrix.toEuclideanLin M =
      (U : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m)) ∘ₗ
        (Matrix.toLin eN.toBasis eM.toBasis diagMat ∘ₗ
          (V : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))) at hU
    simpa [hdiag_lin] using hU
  rw [hlin_star, hlin_M, LinearMap.singularValues_linearIsometryEquiv_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv,
    LinearMap.singularValues_linearIsometryEquiv_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv]

private lemma sliceTransform_singularValues_conjInvol {p m n : ℕ}
    {L : Matrix (Fin p) (Fin p) ℂ} (hL : IsDoublyRealPreserving L) (A : TubalMatrix p m n)
    (k : Fin p) (i : ℕ) :
    (Matrix.toEuclideanLin (sliceTransform L A (conjInvol hL k))).singularValues i =
      (Matrix.toEuclideanLin (sliceTransform L A k)).singularValues i := by
  have hconj : sliceTransform L A (conjInvol hL k) = (sliceTransform L A k).map star := by
    ext r c
    simpa [sliceTransform_apply, Matrix.map_apply] using phiMap_conjInvol hL (A r c) k
  rw [hconj]
  exact matrix_map_star_singularValues (sliceTransform L A k) i

private lemma phiMap_tubalDiagEntry_bTruncatedSingularTubal {p m n : ℕ}
    {L : Matrix (Fin p) (Fin p) ℂ} (hL : IsDoublyRealPreserving L) (A : TubalMatrix p m n)
    (η : Fin (min m n) × Fin p ≃ Fin (p * min m n)) (j : ℕ)
    (hconj : ∀ (i : Fin (min m n)) (k : Fin p),
      ((η (i, conjInvol hL k) : ℕ) < j ↔ (η (i, k) : ℕ) < j))
    (i : Fin (min m n)) (k : Fin p) :
    phiMap L (tubalDiagEntry (bTruncatedSingularTubal L A η j) i) k =
      if (η (i, k) : ℕ) < j then
        ((Matrix.toEuclideanLin (sliceTransform L A k)).singularValues (i : ℕ) : ℂ)
      else 0 := by
  have hdiag : tubalDiagEntry (bTruncatedSingularTubal L A η j) i =
      phiInvMap L fun q : Fin p ↦
        if (η (i, q) : ℕ) < j then
          ((Matrix.toEuclideanLin (sliceTransform L A q)).singularValues (i : ℕ) : ℂ)
        else 0 := by
    simp [bTruncatedSingularTubal, tubalDiagEntry, diagTubalMatrix_apply, i.2]
  rw [hdiag]
  have hsym : ∀ q : Fin p,
      (if (η (i, conjInvol hL q) : ℕ) < j then
        ((Matrix.toEuclideanLin (sliceTransform L A (conjInvol hL q))).singularValues (i : ℕ) : ℂ)
      else 0) =
      star (if (η (i, q) : ℕ) < j then
        ((Matrix.toEuclideanLin (sliceTransform L A q)).singularValues (i : ℕ) : ℂ)
      else 0) := by
    intro q
    by_cases hq : (η (i, q) : ℕ) < j
    · have hcq : (η (i, conjInvol hL q) : ℕ) < j := (hconj i q).mpr hq
      simp [hq, hcq, sliceTransform_singularValues_conjInvol hL]
    · have hcq : ¬ (η (i, conjInvol hL q) : ℕ) < j := fun h ↦ hq ((hconj i q).mp h)
      simp [hq, hcq]
  exact congr_fun (phiMap_phiInvMap_of_conj_inv hL hsym) k

/-- B-rank bound `Rank_b(A_j) ≤ j` for the B-truncated T-SVD approximation under a
`conjInvol`-invariant cutoff. -/
theorem bRank_bTruncatedApprox_le {p m n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreserving L) (U : TubalMatrix p m m) (V : TubalMatrix p n n)
    (A : TubalMatrix p m n) (η : Fin (min m n) × Fin p ≃ Fin (p * min m n)) (j : ℕ)
    (hconj : ∀ (i : Fin (min m n)) (k : Fin p),
      ((η (i, conjInvol hL k) : ℕ) < j ↔ (η (i, k) : ℕ) < j)) :
    bRank L (bTruncatedApprox L U V A η j) ≤ j := by
  have hbldg : bldgTransform L (bTruncatedApprox L U V A η j) =
      bldgTransform L U * bldgTransform L (bTruncatedSingularTubal L A η j) *
        bldgTransform L (tubalMatTranspose L V) := by
    rw [bTruncatedApprox, bldgTransform_def, bldgTransform_def, bldgTransform_def,
      bldgTransform_def, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
    congr 1
    funext k
    rw [sliceTransform_tubalMatMul hL.1, sliceTransform_tubalMatMul hL.1]
  have hS_rank : (bldgTransform L (bTruncatedSingularTubal L A η j)).rank ≤ j := by
    let D_j := bldgTransform L (bTruncatedSingularTubal L A η j)
    let support := Finset.univ.filter fun a : Fin (min m n) × Fin p ↦ (η a : ℕ) < j
    have hcard : support.card ≤ j := by
      have hbij :
          support.card = (Finset.univ.filter fun l : Fin (p * min m n) ↦ (l : ℕ) < j).card := by
        refine Finset.card_bij (fun a _ ↦ η a) ?_ ?_ ?_
        · intro a ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
        · intro a₁ _ a₂ _ h; exact η.injective h
        · intro l hl
          exact ⟨η.symm l, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa using (Finset.mem_filter.mp hl).2⟩, η.apply_symm_apply l⟩
      rw [hbij]
      have hsub : (Finset.univ.filter fun l : Fin (p * min m n) ↦ (l : ℕ) < j).card ≤
          (Finset.range j).card := by
        refine Finset.card_le_card_of_injOn (fun l ↦ (l : ℕ)) ?_ ?_
        · intro l hl; exact Finset.mem_range.mpr (Finset.mem_filter.mp hl).2
        · intro l₁ _ l₂ _ h; exact Fin.ext h
      exact le_trans hsub (by simp)
    -- Factor `D_j` through `Fin support.card`
    let eSupp : Fin support.card ≃ support := support.equivFin.symm
    let M1 : Matrix (Fin m × Fin p) (Fin support.card) ℂ :=
      Matrix.of fun ⟨r, k⟩ s ↦
        let a := (eSupp s).1
        if (r : ℕ) = (a.1 : ℕ) ∧ k = a.2 then D_j (r, k)
          (⟨(a.1 : ℕ), Nat.lt_of_lt_of_le a.1.2 (Nat.min_le_right m n)⟩, a.2) else 0
    let M2 : Matrix (Fin support.card) (Fin n × Fin p) ℂ :=
      Matrix.of fun s ⟨c, k'⟩ ↦
        let a := (eSupp s).1
        if (c : ℕ) = (a.1 : ℕ) ∧ k' = a.2 then 1 else 0
    have hD_fac : D_j = M1 * M2 := by
      ext ⟨r, k⟩ ⟨c, k'⟩
      simp only [M1, M2, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
      by_cases hcond : ∃ (hr : (r : ℕ) < min m n),
          (r : ℕ) = (c : ℕ) ∧ k = k' ∧ (η (⟨(r : ℕ), hr⟩, k) : ℕ) < j
      · rcases hcond with ⟨hr, hrc, hkk', hηr⟩
        let a : Fin (min m n) × Fin p := (⟨(r : ℕ), hr⟩, k)
        have ha_mem : a ∈ support := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hηr⟩
        let s₀ : Fin support.card := eSupp.symm ⟨a, ha_mem⟩
        have hs₀ : (eSupp s₀).1 = a := by simp [s₀]
        rw [Finset.sum_eq_single s₀]
        · simp [hs₀, a, hrc, hkk']
        · intro s _ hne
          split_ifs with h1 h2
          · exfalso
            apply hne
            apply eSupp.injective
            apply Subtype.ext
            rw [hs₀]
            exact Prod.ext (Fin.ext (h1.1.symm.trans hrc.symm)) (h1.2.symm.trans hkk'.symm)
          · rfl
          · rfl
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      · have hzero : D_j (r, k) (c, k') = 0 := by
          simp only [D_j, bldgTransform_def, Matrix.blockDiagonal_apply, sliceTransform_apply]
          by_cases hkk' : k = k'
          · subst hkk'
            simp only [↓reduceIte, bTruncatedSingularTubal, diagTubalMatrix_apply]
            by_cases hrc : (r : ℕ) = (c : ℕ)
            · have hr : (r : ℕ) < min m n := Nat.lt_min.mpr ⟨r.2, hrc ▸ c.2⟩
              have hc : (c : ℕ) < min m n := hrc ▸ hr
              have hnotη : ¬ (η (⟨(c : ℕ), hc⟩, k) : ℕ) < j := by
                intro hlt
                apply hcond
                refine ⟨hr, hrc, rfl, ?_⟩
                have hfin : (⟨(r : ℕ), hr⟩ : Fin (min m n)) = ⟨(c : ℕ), hc⟩ := Fin.ext hrc
                simpa [hfin] using hlt
              have hphi := phiMap_tubalDiagEntry_bTruncatedSingularTubal hL A η j hconj
                ⟨(c : ℕ), hc⟩ k
              simp only [bTruncatedSingularTubal, tubalDiagEntry, diagTubalMatrix_apply,
                ↓reduceIte, hc, ↓reduceDIte] at hphi
              simp only [hrc, ↓reduceIte, hc, ↓reduceDIte]
              rw [hphi, ite_eq_right_iff]
              intro hlt
              exact False.elim (hnotη hlt)
            · simp [hrc]
          · simp [hkk']
        rw [hzero]
        symm
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        split_ifs with h1 h2
        · exfalso
          apply hcond
          have ha_mem := (eSupp s).2
          have hηa : (η (eSupp s).1 : ℕ) < j := (Finset.mem_filter.mp ha_mem).2
          have hr : (r : ℕ) < min m n := by rw [h2.1]; exact (eSupp s).1.1.2
          have hfin : (⟨(r : ℕ), hr⟩ : Fin (min m n)) = (eSupp s).1.1 := Fin.ext h2.1
          have hpair : ((⟨(r : ℕ), hr⟩, k) : Fin (min m n) × Fin p) = (eSupp s).1 :=
            Prod.ext hfin h2.2
          refine ⟨hr, h2.1.trans h1.1.symm, h2.2.trans h1.2.symm, ?_⟩
          rwa [hpair]
        · rfl
        · rfl
    have hM1_rank : M1.rank ≤ support.card := by
      rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
      exact le_trans (LinearMap.finrank_range_le _)
        (by simp [finrank_euclideanSpace, Fintype.card_fin])
    calc
      D_j.rank = (M1 * M2).rank := congr_arg Matrix.rank hD_fac
      _ ≤ M1.rank := Matrix.rank_mul_le_left M1 M2
      _ ≤ support.card := hM1_rank
      _ ≤ j := hcard
  rw [bRank, hbldg]
  calc
    (bldgTransform L U * bldgTransform L (bTruncatedSingularTubal L A η j) *
        bldgTransform L (tubalMatTranspose L V)).rank
      ≤ (bldgTransform L U * bldgTransform L (bTruncatedSingularTubal L A η j)).rank :=
        Matrix.rank_mul_le_left _ _
    _ ≤ (bldgTransform L (bTruncatedSingularTubal L A η j)).rank :=
        Matrix.rank_mul_le_right _ _
    _ ≤ j := hS_rank

/-- Approximation error identity `‖A - A_j‖_F² = ν_j²` in Theorem 3.5 under a
`conjInvol`-invariant cutoff. -/
theorem tubalFrobNorm_sub_bTruncatedApprox_sq {p m n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreservingUnitary L) {U : TubalMatrix p m m} {V : TubalMatrix p n n}
    (hU : IsOrthogonalTubalMatrix L U) (hV : IsOrthogonalTubalMatrix L V)
    {A : TubalMatrix p m n}
    (hdecomp : A = tubalMatMul L (tubalMatMul L U (tsvdSingularTubal L A)) (tubalMatTranspose L V))
    (η : Fin (min m n) × Fin p ≃ Fin (p * min m n))
    (hη : ∀ a b : Fin (min m n) × Fin p, η a ≤ η b →
      (Matrix.toEuclideanLin (sliceTransform L A b.2)).singularValues (b.1 : ℕ) ≤
        (Matrix.toEuclideanLin (sliceTransform L A a.2)).singularValues (a.1 : ℕ))
    (j : ℕ)
    (hconj : ∀ (i : Fin (min m n)) (k : Fin p),
      ((η (i, conjInvol hL.1 k) : ℕ) < j ↔ (η (i, k) : ℕ) < j)) :
    tubalFrobNorm (A - bTruncatedApprox L U V A η j) ^ 2 = bTailEnergy L A j ^ 2 := by
  have hsub_left : ∀ (X : TubalMatrix p m m) (Y Z : TubalMatrix p m n),
      tubalMatMul L X (Y - Z) = tubalMatMul L X Y - tubalMatMul L X Z := by
    intro X Y Z
    ext r c k
    simp only [tubalMatMul_apply, Matrix.sub_apply, Pi.sub_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hsub : Y s c - Z s c = Y s c + (-1 : ℝ) • Z s c := by ext q; simp [sub_eq_add_neg]
    rw [hsub, tubalMul_add hL.1.1, tubalMul_comm hL.1.1 (X r s) (-1 • Z s c),
      tubalMul_smul hL.1.1, tubalMul_comm hL.1.1 (Z s c) (X r s)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul, ← sub_eq_add_neg]
  have hsub_right : ∀ (X Y : TubalMatrix p m n) (Z : TubalMatrix p n n),
      tubalMatMul L (X - Y) Z = tubalMatMul L X Z - tubalMatMul L Y Z := by
    intro X Y Z
    ext r c k
    simp only [tubalMatMul_apply, Matrix.sub_apply, Pi.sub_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hsub : X r s - Y r s = X r s + (-1 : ℝ) • Y r s := by ext q; simp [sub_eq_add_neg]
    rw [hsub, add_tubalMul hL.1.1, tubalMul_comm hL.1.1, tubalMul_smul hL.1.1,
      tubalMul_comm hL.1.1]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul, ← sub_eq_add_neg]
  have hdiff : A - bTruncatedApprox L U V A η j =
      tubalMatMul L (tubalMatMul L U (tsvdSingularTubal L A - bTruncatedSingularTubal L A η j))
        (tubalMatTranspose L V) := by
    conv_lhs => arg 1; rw [hdecomp]
    rw [bTruncatedApprox, ← hsub_right, ← hsub_left]
  rw [hdiff, tubalFrobNorm_tubalMatMul_right_orthogonal hL _ hV,
    tubalFrobNorm_tubalMatMul_of_isOrthogonal hL hU, tubalFrobNorm_sq_eq_sum_slice hL]
  have hdiag : ∀ (k : Fin p) (r : Fin m) (c : Fin n),
      Complex.normSq
        (sliceTransform L (tsvdSingularTubal L A - bTruncatedSingularTubal L A η j) k r c) =
        if (r : ℕ) = (c : ℕ) ∧ ∃ (hr : (r : ℕ) < min m n), j ≤ (η (⟨(r : ℕ), hr⟩, k) : ℕ) then
          ((Matrix.toEuclideanLin (sliceTransform L A k)).singularValues (r : ℕ)) ^ 2
        else 0 := by
    intro k r c
    by_cases hrc : (r : ℕ) = (c : ℕ)
    · have hr : (r : ℕ) < min m n := Nat.lt_min.mpr ⟨r.2, hrc ▸ c.2⟩
      have hc : (c : ℕ) < min m n := hrc ▸ hr
      have hphi1 := phiMap_tubalDiagEntry_tsvdSingularTubal hL.1 A ⟨(c : ℕ), hc⟩ k
      have hphi2 := phiMap_tubalDiagEntry_bTruncatedSingularTubal hL.1 A η j hconj
        ⟨(c : ℕ), hc⟩ k
      have hdiag_entry :
          sliceTransform L (tsvdSingularTubal L A - bTruncatedSingularTubal L A η j) k r c =
            phiMap L (tubalDiagEntry (tsvdSingularTubal L A) ⟨(c : ℕ), hc⟩) k -
              phiMap L (tubalDiagEntry (bTruncatedSingularTubal L A η j) ⟨(c : ℕ), hc⟩) k := by
        simp only [sliceTransform_apply, Matrix.sub_apply, Pi.sub_apply, phiMap_apply,
          Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]
        congr 1
        · simp only [tsvdSingularTubal, tubalDiagEntry, diagTubalMatrix_apply, hrc, ↓reduceIte, hc,
            ↓reduceDIte]
        · simp only [bTruncatedSingularTubal, tubalDiagEntry, diagTubalMatrix_apply, hrc,
            ↓reduceIte, hc, ↓reduceDIte]
      rw [hdiag_entry, hphi1, hphi2]
      by_cases hηc : (η (⟨(c : ℕ), hc⟩, k) : ℕ) < j
      · have hno : ¬ ((r : ℕ) = (c : ℕ) ∧
            ∃ (hr' : (r : ℕ) < min m n), j ≤ (η (⟨(r : ℕ), hr'⟩, k) : ℕ)) := by
          rintro ⟨_, hr', hge⟩
          have hfin : (⟨(r : ℕ), hr'⟩ : Fin (min m n)) = ⟨(c : ℕ), hc⟩ := Fin.ext hrc
          rw [hfin] at hge
          omega
        rw [ite_eq_left hηc, sub_self, Complex.normSq_zero,
          ite_eq_right_iff.mpr (fun hy ↦ False.elim (hno hy))]
      · have hyes : (r : ℕ) = (c : ℕ) ∧
            ∃ (hr' : (r : ℕ) < min m n), j ≤ (η (⟨(r : ℕ), hr'⟩, k) : ℕ) := by
          refine ⟨hrc, hr, ?_⟩
          have hfin : (⟨(r : ℕ), hr⟩ : Fin (min m n)) = ⟨(c : ℕ), hc⟩ := Fin.ext hrc
          rw [hfin]
          omega
        rw [ite_eq_right hηc, sub_zero,
          ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hyes))]
        simp [Complex.normSq_ofReal, sq, hrc]
    · simp [sliceTransform_apply, Matrix.sub_apply, tsvdSingularTubal,
        bTruncatedSingularTubal, diagTubalMatrix_apply, hrc]
  simp_rw [hdiag]
  rw [bTailEnergy, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  -- Collapse `(k, r, c)` sum to `(i, k) : Fin (min m n) × Fin p` with `j ≤ η (i, k)`
  have hprod :
      (∑ k : Fin p, ∑ r : Fin m, ∑ c : Fin n,
        if (r : ℕ) = (c : ℕ) ∧ ∃ (hr : (r : ℕ) < min m n), j ≤ (η (⟨(r : ℕ), hr⟩, k) : ℕ) then
          ((Matrix.toEuclideanLin (sliceTransform L A k)).singularValues (r : ℕ)) ^ 2
        else 0) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin (min m n) × Fin p ↦ j ≤ (η a : ℕ)),
        ((Matrix.toEuclideanLin (sliceTransform L A a.2)).singularValues (a.1 : ℕ)) ^ 2 := by
    rw [Finset.sum_comm]
    have hfilt :
        (∑ r : Fin m, ∑ k : Fin p, ∑ c : Fin n,
          if (r : ℕ) = (c : ℕ) ∧ ∃ (hr : (r : ℕ) < min m n), j ≤ (η (⟨(r : ℕ), hr⟩, k) : ℕ) then
            ((Matrix.toEuclideanLin (sliceTransform L A k)).singularValues (r : ℕ)) ^ 2
          else 0) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ (r : ℕ) < n),
          ∑ k : Fin p, ∑ c : Fin n,
            if (r : ℕ) = (c : ℕ) ∧ ∃ (hr : (r : ℕ) < min m n), j ≤ (η (⟨(r : ℕ), hr⟩, k) : ℕ) then
              ((Matrix.toEuclideanLin (sliceTransform L A k)).singularValues (r : ℕ)) ^ 2
            else 0 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hnot ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
      split_ifs with h
      · omega
      · rfl
    rw [hfilt]
    have hinner :
        (∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ (r : ℕ) < n),
          ∑ k : Fin p, ∑ c : Fin n,
            if (r : ℕ) = (c : ℕ) ∧ ∃ (hr : (r : ℕ) < min m n), j ≤ (η (⟨(r : ℕ), hr⟩, k) : ℕ) then
              ((Matrix.toEuclideanLin (sliceTransform L A k)).singularValues (r : ℕ)) ^ 2
            else 0) =
        ∑ i : Fin (min m n), ∑ k : Fin p,
          if j ≤ (η (i, k) : ℕ) then
            ((Matrix.toEuclideanLin (sliceTransform L A k)).singularValues (i : ℕ)) ^ 2
          else 0 := by
      refine Finset.sum_bij
        (fun (r : Fin m) (hr : r ∈ Finset.univ.filter (fun r : Fin m ↦ (r : ℕ) < n)) ↦
          (⟨(r : ℕ), Nat.lt_min.mpr ⟨r.2, (Finset.mem_filter.mp hr).2⟩⟩ : Fin (min m n)))
        ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_univ _
      · intro r₁ _ r₂ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro i _
        exact ⟨⟨(i : ℕ), Nat.lt_of_lt_of_le i.2 (Nat.min_le_left m n)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Nat.lt_of_lt_of_le i.2 (Nat.min_le_right m n)⟩, Fin.ext rfl⟩
      · intro r hr
        have hrn := (Finset.mem_filter.mp hr).2
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single (⟨(r : ℕ), hrn⟩ : Fin n)]
        · simp [hrn]
        · intro c _ hne
          split_ifs with h
          · exact False.elim (hne (Fin.ext h.1.symm))
          · rfl
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [hinner, ← Fintype.sum_prod_type', ← Finset.sum_filter]
  rw [hprod]
  refine Finset.sum_bij
    (fun (a : Fin (min m n) × Fin p) _ ↦ η a)
    ?_ ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
  · intro a₁ _ a₂ _ h
    exact η.injective h
  · intro l hl
    refine ⟨η.symm l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, η.apply_symm_apply l⟩
    simpa using (Finset.mem_filter.mp hl).2
  · intro a _
    rw [bSingularValue_eq_slice_singularValue hL.1 A η hη (η a)]
    simp

/-- Theorem 3.5 (`t3.5`, Second Eckart–Young-like theorem): if `L` is a doubly real-preserving
unitary transformation, `A = U *_L G(A) *_L Vᵀ` is a T-SVD factorization of `A`, `η` orders the
slice singular values `d_{ii}(k)` in nonincreasing order, and the cutoff `j` does not split a
conjugate-paired index `{k, conjInvol hL.1 k}`, then `A_j = U *_L S_j *_L Vᵀ` satisfies
`Rank_b(A_j) ≤ j`, `‖A - A_j‖_F² = ν_j²`, and `‖A - A_j‖_F ≤ ‖A - B‖_F` for every
`B ∈ 𝕂_p^{m × n}` with `Rank_b(B) ≤ j`. -/
theorem second_eckart_young {p m n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreservingUnitary L) {U : TubalMatrix p m m} {V : TubalMatrix p n n}
    (hU : IsOrthogonalTubalMatrix L U) (hV : IsOrthogonalTubalMatrix L V)
    {A : TubalMatrix p m n}
    (hdecomp : A = tubalMatMul L (tubalMatMul L U (tsvdSingularTubal L A)) (tubalMatTranspose L V))
    (η : Fin (min m n) × Fin p ≃ Fin (p * min m n))
    (hη : ∀ a b : Fin (min m n) × Fin p, η a ≤ η b →
      (Matrix.toEuclideanLin (sliceTransform L A b.2)).singularValues (b.1 : ℕ) ≤
        (Matrix.toEuclideanLin (sliceTransform L A a.2)).singularValues (a.1 : ℕ))
    (j : ℕ)
    (hconj : ∀ (i : Fin (min m n)) (k : Fin p),
      ((η (i, conjInvol hL.1 k) : ℕ) < j ↔ (η (i, k) : ℕ) < j)) :
    bRank L (bTruncatedApprox L U V A η j) ≤ j ∧
      tubalFrobNorm (A - bTruncatedApprox L U V A η j) ^ 2 = bTailEnergy L A j ^ 2 ∧
      ∀ B : TubalMatrix p m n, bRank L B ≤ j →
        tubalFrobNorm (A - bTruncatedApprox L U V A η j) ≤ tubalFrobNorm (A - B) := by
  refine ⟨bRank_bTruncatedApprox_le hL.1 U V A η j hconj,
    tubalFrobNorm_sub_bTruncatedApprox_sq hL hU hV hdecomp η hη j hconj, fun B hB ↦ ?_⟩
  have h1 := tubalFrobNorm_nonneg (A - bTruncatedApprox L U V A η j)
  have h2 := tubalFrobNorm_nonneg (A - B)
  have hsq : tubalFrobNorm (A - bTruncatedApprox L U V A η j) ^ 2 ≤ tubalFrobNorm (A - B) ^ 2 := by
    rw [tubalFrobNorm_sub_bTruncatedApprox_sq hL hU hV hdecomp η hη j hconj]
    exact bTailEnergy_sq_le_tubalFrobNorm_sub_sq hL A B hB
  nlinarith

/-- Spectral-gap corollary to Theorem 3.5: the `conjInvol`-invariance condition holds
automatically whenever `j = 0`, `p * min m n ≤ j`, or `0 < j` with strict spectral gap
`μ_j < μ_{j - 1}`. -/
theorem second_eckart_young_of_strict_gap {p m n : ℕ} {L : Matrix (Fin p) (Fin p) ℂ}
    (hL : IsDoublyRealPreservingUnitary L) {U : TubalMatrix p m m} {V : TubalMatrix p n n}
    (hU : IsOrthogonalTubalMatrix L U) (hV : IsOrthogonalTubalMatrix L V)
    {A : TubalMatrix p m n}
    (hdecomp : A = tubalMatMul L (tubalMatMul L U (tsvdSingularTubal L A)) (tubalMatTranspose L V))
    (η : Fin (min m n) × Fin p ≃ Fin (p * min m n))
    (hη : ∀ a b : Fin (min m n) × Fin p, η a ≤ η b →
      (Matrix.toEuclideanLin (sliceTransform L A b.2)).singularValues (b.1 : ℕ) ≤
        (Matrix.toEuclideanLin (sliceTransform L A a.2)).singularValues (a.1 : ℕ))
    (j : ℕ)
    (hgap : j = 0 ∨ p * min m n ≤ j ∨
      (0 < j ∧ bSingularValue L A j < bSingularValue L A (j - 1))) :
    bRank L (bTruncatedApprox L U V A η j) ≤ j ∧
      tubalFrobNorm (A - bTruncatedApprox L U V A η j) ^ 2 = bTailEnergy L A j ^ 2 ∧
      ∀ B : TubalMatrix p m n, bRank L B ≤ j →
        tubalFrobNorm (A - bTruncatedApprox L U V A η j) ≤ tubalFrobNorm (A - B) := by
  have hconj : ∀ (i : Fin (min m n)) (k : Fin p),
      ((η (i, conjInvol hL.1 k) : ℕ) < j ↔ (η (i, k) : ℕ) < j) := by
    intro i k
    rcases hgap with rfl | hge | ⟨hjpos, hstrict⟩
    · simp
    · simp [lt_of_lt_of_le (η _).2 hge]
    · have hdeq :
          (Matrix.toEuclideanLin (sliceTransform L A (conjInvol hL.1 k))).singularValues (i : ℕ) =
          (Matrix.toEuclideanLin (sliceTransform L A k)).singularValues (i : ℕ) :=
        sliceTransform_singularValues_conjInvol hL.1 A k (i : ℕ)
      have hchar : ∀ q : Fin p,
          ((η (i, q) : ℕ) < j ↔
            bSingularValue L A (j - 1) ≤
              (Matrix.toEuclideanLin (sliceTransform L A q)).singularValues (i : ℕ)) := by
        intro q
        have hμ := bSingularValue_eq_slice_singularValue hL.1 A η hη (η (i, q))
        simp only [Equiv.symm_apply_apply] at hμ
        constructor
        · intro hlt
          rw [← hμ]
          exact bSingularValue_antitone L A (Nat.le_sub_one_of_lt hlt)
        · intro hle
          by_contra hnot
          have hj_le : j ≤ (η (i, q) : ℕ) := Nat.not_lt.mp hnot
          have hle2 : bSingularValue L A (η (i, q)) ≤ bSingularValue L A j :=
            bSingularValue_antitone L A hj_le
          rw [hμ] at hle2
          linarith
      rw [hchar (conjInvol hL.1 k), hchar k, hdeq]
  exact second_eckart_young hL hU hV hdecomp η hη j hconj

/-! ### Explicit Tie-Splitting Counterexample for Theorem 3.5 (`μ_{j-1} = μ_j`) -/

/-- Counterexample showing that Theorem 3.5 (`t3.5`) requires the cutoff `j` not to split a
conjugate-paired tie `μ_{j-1} = μ_j`: for `p = 3`, `m = n = 1`, `L = (1/√3) F_3`,
`A = [[(2/√3, -1/√3, -1/√3)]]`, and `j = 1` (`μ_0 = μ_1 = 1, μ_2 = 0`), any tie-splitting
ordering `η` produces `A_1 = (1/2) A` with `Rank_b(A_1) = 2 > 1` and `‖A - A_1‖_F² = 1/2 ≠ 1`,
while every real `B ∈ 𝕂_3^{1 × 1}` with `Rank_b(B) ≤ 1` satisfies `‖A - B‖_F² ≥ 2 > 1 = ν_1²`. -/
theorem exists_bRank_tie_counterexample :
    ∃ (L : Matrix (Fin 3) (Fin 3) ℂ) (U V A : TubalMatrix 3 1 1)
      (η : Fin (min 1 1) × Fin 3 ≃ Fin (3 * min 1 1)),
      IsDoublyRealPreservingUnitary L ∧
      IsOrthogonalTubalMatrix L U ∧
      IsOrthogonalTubalMatrix L V ∧
      A = tubalMatMul L (tubalMatMul L U (tsvdSingularTubal L A)) (tubalMatTranspose L V) ∧
      (∀ a b : Fin (min 1 1) × Fin 3, η a ≤ η b →
        (Matrix.toEuclideanLin (sliceTransform L A b.2)).singularValues (b.1 : ℕ) ≤
          (Matrix.toEuclideanLin (sliceTransform L A a.2)).singularValues (a.1 : ℕ)) ∧
      1 < bRank L (bTruncatedApprox L U V A η 1) ∧
      tubalFrobNorm (A - bTruncatedApprox L U V A η 1) ^ 2 ≠ bTailEnergy L A 1 ^ 2 ∧
      ∀ B : TubalMatrix 3 1 1, bRank L B ≤ 1 →
        bTailEnergy L A 1 ^ 2 + 1 ≤ tubalFrobNorm (A - B) ^ 2 := by
  let L := normDftMatrix 3
  have hL : IsDoublyRealPreservingUnitary L := normDftMatrix_isDoublyRealPreservingUnitary 3
  let s3 : ℝ := Real.sqrt 3
  have hs3_pos : (0 : ℝ) < s3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_ne : s3 ≠ 0 := ne_of_gt hs3_pos
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let a : Fin 3 → ℝ := ![2 / s3, -1 / s3, -1 / s3]
  let A : TubalMatrix 3 1 1 := fun _ _ ↦ a
  let U : TubalMatrix 3 1 1 := eyeTubalMatrix L
  let V : TubalMatrix 3 1 1 := eyeTubalMatrix L
  let ω : ℂ := Complex.exp (-(2 * Real.pi * Complex.I / 3))
  have hω3 : ω ^ 3 = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : (3 : ℕ) * (-(2 * Real.pi * Complex.I / 3)) = -(2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  have hω_ne : ω ≠ 1 := by
    intro h1
    have him := congr_arg Complex.im h1
    dsimp only [ω] at him
    have hre_im : -(2 * Real.pi * Complex.I / 3) = ((-2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hre_im, Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    have hsin : Real.sin (-2 * Real.pi / 3) = -Real.sin (2 * Real.pi / 3) := by
      rw [show (-2 * Real.pi / 3 : ℝ) = -(2 * Real.pi / 3) by ring, Real.sin_neg]
    rw [hsin, neg_eq_zero] at him
    have hpos : 0 < Real.sin (2 * Real.pi / 3) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    linarith
  have hω_sum : ω ^ 2 + ω + 1 = 0 := by
    have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
      calc
        (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
        _ = 1 - 1 := by rw [hω3]
        _ = 0 := sub_self 1
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne)
  have hL_entry : ∀ k q : Fin 3, L k q = ((1 / s3 : ℝ) : ℂ) * ω ^ ((k : ℕ) * (q : ℕ)) := by
    intro k q
    simp only [L, normDftMatrix, Matrix.dftMatrix, Matrix.of_apply, s3, one_div,
      Complex.ofReal_inv]
    rw [← Complex.exp_nat_mul]
    congr 2
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    ring
  have h011_0 : (![0, 1, 1] : Fin 3 → ℂ) 0 = 0 := rfl
  have h011_1 : (![0, 1, 1] : Fin 3 → ℂ) 1 = 1 := rfl
  have h011_2 : (![0, 1, 1] : Fin 3 → ℂ) 2 = 1 := rfl
  have hphi_a : phiMap L a = ![0, 1, 1] := by
    have ha0 : a 0 = 2 / s3 := rfl
    have ha1 : a 1 = -1 / s3 := rfl
    have ha2 : a 2 = -1 / s3 := rfl
    ext k
    fin_cases k
    · simp only [phiMap_apply, Fin.sum_univ_three, hL_entry, Fin.zero_eta, Fin.val_zero, zero_mul,
        pow_zero, mul_one, ha0, ha1, ha2, h011_0, Complex.ofReal_div, Complex.ofReal_ofNat,
        Complex.ofReal_neg, Complex.ofReal_one]
      ring
    · simp only [phiMap_apply, Fin.sum_univ_three, hL_entry, Fin.mk_one, Fin.val_one, Fin.val_zero,
        Fin.val_two, one_mul, mul_one, pow_zero, pow_one, ha0, ha1, ha2, h011_1,
        Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_one]
      have hs3c : ((s3 : ℂ)) ^ 2 = 3 := by exact_mod_cast hs3_sq
      have hs3c_ne : (s3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs3_ne
      calc
        1 / (s3 : ℂ) * (2 / (s3 : ℂ)) + 1 / (s3 : ℂ) * ω * (-1 / (s3 : ℂ)) +
            1 / (s3 : ℂ) * ω ^ 2 * (-1 / (s3 : ℂ))
          = (2 - (ω ^ 2 + ω + 1) + 1) / ((s3 : ℂ) ^ 2) := by
              field_simp; ring
        _ = (2 - 0 + 1) / 3 := by rw [hω_sum, hs3c]
        _ = 1 := by norm_num
    · simp only [phiMap_apply, Fin.sum_univ_three, hL_entry, Fin.reduceFinMk, Fin.val_two,
        Fin.val_zero, Fin.val_one, mul_zero, mul_one, pow_zero, ha0, ha1, ha2, h011_2,
        Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_one]
      have hω4 : ω ^ (2 * 2) = ω := by
        calc
          ω ^ (2 * 2) = ω ^ 3 * ω := by ring
          _ = 1 * ω := by rw [hω3]
          _ = ω := one_mul ω
      rw [hω4]
      have hs3c : ((s3 : ℂ)) ^ 2 = 3 := by exact_mod_cast hs3_sq
      have hs3c_ne : (s3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs3_ne
      calc
        1 / (s3 : ℂ) * (2 / (s3 : ℂ)) + 1 / (s3 : ℂ) * ω ^ 2 * (-1 / (s3 : ℂ)) +
            1 / (s3 : ℂ) * ω * (-1 / (s3 : ℂ))
          = (2 - (ω ^ 2 + ω + 1) + 1) / ((s3 : ℂ) ^ 2) := by
              field_simp; ring
        _ = (2 - 0 + 1) / 3 := by rw [hω_sum, hs3c]
        _ = 1 := by norm_num
  -- Singular values of `1 × 1` slice matrices
  have hsing_1x1 : ∀ (c : ℂ),
      (Matrix.toEuclideanLin (fun (_ : Fin 1) (_ : Fin 1) ↦ c)).singularValues 0 = ‖c‖ := by
    intro c
    let M : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ ↦ c
    let b1 := (EuclideanSpace.basisFun (Fin 1) ℂ).reindex (Equiv.refl (Fin 1))
    have heig1 : ∀ y : Fin 1,
        (LinearMap.adjoint (Matrix.toEuclideanLin M) ∘ₗ Matrix.toEuclideanLin M) (b1 y) =
          ((‖c‖ ^ 2 : ℝ) : ℂ) • b1 y := by
      intro y
      have hy : y = 0 := Subsingleton.elim y 0
      subst hy
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      ext idx
      fin_cases idx
      have hb0 : ∀ i : Fin 1, (b1 0).ofLp i = 1 := fun i ↦ by
        fin_cases i; simp [b1, EuclideanSpace.basisFun_apply]
      have hM00 : ∀ i j : Fin 1, M i j = c := fun _ _ ↦ rfl
      simp only [LinearMap.comp_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.conjTranspose_apply, Complex.star_def, hb0, hM00, mul_one]
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hsq := LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      (Matrix.toEuclideanLin M) b1 (fun i j _ ↦ by fin_cases i; fin_cases j; exact le_rfl) heig1 0
    simp only [Fin.val_zero] at hsq
    change (Matrix.toEuclideanLin M).singularValues 0 ^ 2 = ‖c‖ ^ 2 at hsq
    have h0a : 0 ≤ (Matrix.toEuclideanLin M).singularValues 0 := LinearMap.singularValues_nonneg _ _
    have h0b : 0 ≤ ‖c‖ := norm_nonneg _
    nlinarith
  have hd_vals : ∀ k : Fin 3,
      (Matrix.toEuclideanLin (sliceTransform L A k)).singularValues 0 =
        if k = 0 then 0 else 1 := by
    intro k
    have hslice : sliceTransform L A k = fun (_ : Fin 1) (_ : Fin 1) ↦ phiMap L a k := by
      ext r c; rfl
    rw [hslice, hsing_1x1, hphi_a]
    fin_cases k <;> simp
  -- Lift `hconj_ω : star ω = ω ^ 2` once for reuse
  have hconj_ω : star ω = ω ^ 2 := by
    have hstar_mul : star ω * ω = 1 := by
      have h1 : star ω = Complex.exp (2 * Real.pi * Complex.I / 3) := by
        simp only [ω, Complex.star_def, ← Complex.exp_conj, map_neg, map_div₀, map_mul,
          map_ofNat, Complex.conj_ofReal, Complex.conj_I]
        congr 1
        ring
      rw [h1, show ω = Complex.exp (-(2 * Real.pi * Complex.I / 3)) from rfl, ← Complex.exp_add]
      have h0 : 2 * Real.pi * Complex.I / 3 + -(2 * Real.pi * Complex.I / 3) = 0 :=
        add_neg_cancel _
      rw [h0, Complex.exp_zero]
    have hmul3 : ω ^ 2 * ω = 1 := by rw [← pow_succ, hω3]
    calc
      star ω = star ω * 1 := (mul_one _).symm
      _ = star ω * (ω * ω ^ 2) := by rw [mul_comm ω (ω ^ 2), hmul3]
      _ = (star ω * ω) * ω ^ 2 := by ring
      _ = 1 * ω ^ 2 := by rw [hstar_mul]
      _ = ω ^ 2 := one_mul _
  -- Bijection `η` placing `(0, 1)` at `0`, `(0, 2)` at `1`, and `(0, 0)` at `2`
  let z0 : Fin (min 1 1) := ⟨0, by decide⟩
  let f0 : Fin (3 * min 1 1) := ⟨0, by decide⟩
  let f1 : Fin (3 * min 1 1) := ⟨1, by decide⟩
  let f2 : Fin (3 * min 1 1) := ⟨2, by decide⟩
  let η : Fin (min 1 1) × Fin 3 ≃ Fin (3 * min 1 1) :=
    { toFun := fun ⟨_, k⟩ ↦ ![f2, f0, f1] k
      invFun := fun l ↦ (z0, ![1, 2, 0] l)
      left_inv := fun ⟨i, k⟩ ↦ by fin_cases i; fin_cases k <;> rfl
      right_inv := fun l ↦ by fin_cases l <;> rfl }
  have hη : ∀ x y : Fin (min 1 1) × Fin 3, η x ≤ η y →
      (Matrix.toEuclideanLin (sliceTransform L A y.2)).singularValues (y.1 : ℕ) ≤
        (Matrix.toEuclideanLin (sliceTransform L A x.2)).singularValues (x.1 : ℕ) := by
    rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ hle
    fin_cases i₁; fin_cases i₂
    fin_cases k₁ <;> fin_cases k₂ <;> simp [η, f0, f1, f2, Fin.le_def, hd_vals] at hle ⊢
  have hU_orth : IsOrthogonalTubalMatrix L U := by
    rw [isOrthogonalTubalMatrix_iff_slice_unitary hL.1]
    intro k
    have heye : sliceTransform L U k = 1 := sliceTransform_eyeTubalMatrix hL.1.1 k
    rw [heye, Matrix.mem_unitaryGroup_iff]
    simp
  have hS_eq_A : tsvdSingularTubal L A = A := by
    apply sliceTransform_injective hL.1.1.1
    ext k r c
    fin_cases r; fin_cases c
    have hphi := phiMap_tubalDiagEntry_tsvdSingularTubal hL.1 A z0 k
    simp only [tsvdSingularTubal, tubalDiagEntry, diagTubalMatrix_apply, ↓reduceIte] at hphi
    change phiMap L (tsvdSingularTubal L A z0 z0) k = phiMap L a k
    dsimp only [tsvdSingularTubal, diagTubalMatrix_apply]
    simp only [↓reduceIte]
    rw [hphi, hd_vals k, hphi_a]
    fin_cases k <;> simp
  have heye_tr : tubalMatTranspose L (eyeTubalMatrix (n := 1) L) = eyeTubalMatrix L := by
    apply sliceTransform_injective hL.1.1.1
    ext k r c
    rw [sliceTransform_tubalMatTranspose hL.1, sliceTransform_eyeTubalMatrix hL.1.1]
    fin_cases r; fin_cases c; simp
  have hdecomp : A = tubalMatMul L (tubalMatMul L U (tsvdSingularTubal L A))
      (tubalMatTranspose L V) := by
    rw [hS_eq_A, tubalMatMul_eye_left hL.1.1, heye_tr, tubalMatMul_eye_right hL.1.1]
  -- Compute `A_1 = bTruncatedApprox L U V A η 1`
  have hA1_eq : bTruncatedApprox L U V A η 1 = bTruncatedSingularTubal L A η 1 := by
    rw [bTruncatedApprox, tubalMatMul_eye_left hL.1.1, heye_tr, tubalMatMul_eye_right hL.1.1]
  have hL_inv : L⁻¹ = L.conjTranspose :=
    Matrix.inv_eq_left_inv ((Matrix.mem_unitaryGroup_iff').mp hL.2)
  have hL_sym : L.transpose = L := by
    ext k q; simp [hL_entry, Nat.mul_comm]
  have hs1 : bTruncatedSingularTubal L A η 1 0 0 = (1 / 2 : ℝ) • a := by
    ext q
    have h0lt : (0 : ℕ) < min 1 1 := by decide
    simp only [bTruncatedSingularTubal, diagTubalMatrix_apply, ↓reduceIte, h0lt, ↓reduceDIte,
      Fin.val_zero, Pi.smul_apply, smul_eq_mul]
    rw [phiInvMap_apply, Fin.sum_univ_three]
    have h0eq : (⟨0, h0lt⟩ : Fin (min 1 1)) = z0 := rfl
    rw [h0eq]
    have hη0 : ¬ (η (z0, 0) : ℕ) < 1 := by decide
    have hη1 : (η (z0, 1) : ℕ) < 1 := by decide
    have hη2 : ¬ (η (z0, 2) : ℕ) < 1 := by decide
    simp only [hη0, hη1, hη2, ↓reduceIte, hd_vals, one_ne_zero, mul_zero, zero_add, add_zero,
      Complex.ofReal_one, mul_one]
    have hinv_q1 : (L⁻¹ q 1).re = (L q 1).re := by
      rw [hL_inv, Matrix.conjTranspose_apply]
      have hsym1 : L 1 q = L q 1 := congr_fun (congr_fun hL_sym q) 1
      rw [hsym1, Complex.star_def, Complex.conj_re]
    rw [hinv_q1]
    have hω_re : ω.re = -1 / 2 := by
      have hre := congr_arg Complex.re hω_sum
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
      have hω_sq_re : (ω ^ 2).re = ω.re := by
        rw [← hconj_ω, Complex.star_def, Complex.conj_re]
      linarith
    fin_cases q
    · simp [hL_entry, a, s3]; field_simp; rw [Real.sq_sqrt (by norm_num)]
    · simp [hL_entry, a, s3, hω_re]; field_simp; rw [Real.sq_sqrt (by norm_num)]
    · have hω2_re : (ω ^ 2).re = -1 / 2 := by
        have hre := congr_arg Complex.re hω_sum
        simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
        linarith
      simp [hL_entry, a, s3, hω2_re]; field_simp; rw [Real.sq_sqrt (by norm_num)]
  have hA1_half : bTruncatedApprox L U V A η 1 = (1 / 2 : ℝ) • A := by
    rw [hA1_eq]
    ext r c q; fin_cases r; fin_cases c
    exact congr_fun hs1 q
  -- `bRank L A_1 = 2 > 1`
  have hbRank_A1 : 1 < bRank L (bTruncatedApprox L U V A η 1) := by
    rw [hA1_half, bRank_eq_card_bSingularValue_ne_zero]
    have hslice_half : ∀ k : Fin 3,
        sliceTransform L ((1 / 2 : ℝ) • A) k =
          fun (_ : Fin 1) (_ : Fin 1) ↦ (1 / 2 : ℂ) * phiMap L a k := by
      intro k
      ext r c; fin_cases r; fin_cases c
      simp only [sliceTransform_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
        phiMap_apply, Complex.ofReal_mul]
      have hhalf : (((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by norm_num
      rw [hhalf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      ring
    have hsl : ∀ k : Fin 3,
        (Matrix.toEuclideanLin (sliceTransform L ((1 / 2 : ℝ) • A) k)).singularValues 0 =
          if k = 0 then 0 else 1 / 2 := by
      intro k
      rw [hslice_half, hsing_1x1, hphi_a]
      fin_cases k <;> simp
    have hη_half : ∀ x y : Fin (min 1 1) × Fin 3, η x ≤ η y →
        (Matrix.toEuclideanLin (sliceTransform L ((1 / 2 : ℝ) • A) y.2)).singularValues
            (y.1 : ℕ) ≤
          (Matrix.toEuclideanLin (sliceTransform L ((1 / 2 : ℝ) • A) x.2)).singularValues
            (x.1 : ℕ) := by
      rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ hle
      fin_cases i₁; fin_cases i₂
      change (Matrix.toEuclideanLin (sliceTransform L ((1 / 2 : ℝ) • A) k₂)).singularValues 0 ≤
        (Matrix.toEuclideanLin (sliceTransform L ((1 / 2 : ℝ) • A) k₁)).singularValues 0
      rw [hsl k₁, hsl k₂]
      fin_cases k₁ <;> fin_cases k₂ <;> simp [η, f0, f1, f2, Fin.le_def] at hle ⊢
    have h1 : bSingularValue L ((1 / 2 : ℝ) • A) (f0 : ℕ) ≠ 0 := by
      rw [bSingularValue_eq_slice_singularValue hL.1 ((1 / 2 : ℝ) • A) η hη_half f0]
      change (Matrix.toEuclideanLin (sliceTransform L ((1 / 2 : ℝ) • A) 1)).singularValues 0 ≠ 0
      rw [hsl 1]; norm_num
    have h2 : bSingularValue L ((1 / 2 : ℝ) • A) (f1 : ℕ) ≠ 0 := by
      rw [bSingularValue_eq_slice_singularValue hL.1 ((1 / 2 : ℝ) • A) η hη_half f1]
      change (Matrix.toEuclideanLin (sliceTransform L ((1 / 2 : ℝ) • A) 2)).singularValues 0 ≠ 0
      rw [hsl 2]; norm_num
    have hsub : ({f0, f1} : Finset (Fin (3 * min 1 1))) ⊆
        Finset.univ.filter fun j : Fin (3 * min 1 1) ↦
          bSingularValue L ((1 / 2 : ℝ) • A) (j : ℕ) ≠ 0 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
    have hcard2 : ({f0, f1} : Finset (Fin (3 * min 1 1))).card = 2 := Finset.card_pair (by decide)
    have hle_card := Finset.card_le_card hsub
    omega
  have hnu1_sq : bTailEnergy L A 1 ^ 2 = 1 := by
    rw [bTailEnergy, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hfilt : (Finset.univ.filter fun i : Fin (3 * min 1 1) ↦ 1 ≤ (i : ℕ)) = {f1, f2} := by
      ext x; fin_cases x <;> decide
    rw [hfilt, Finset.sum_pair (by decide)]
    have hb1 : bSingularValue L A (f1 : ℕ) = 1 := by
      rw [bSingularValue_eq_slice_singularValue hL.1 A η hη f1]; simp [η, f1, hd_vals]
    have hb2 : bSingularValue L A (f2 : ℕ) = 0 := by
      rw [bSingularValue_eq_slice_singularValue hL.1 A η hη f2]; simp [η, f2, hd_vals]
    rw [hb1, hb2]; norm_num
  have herr_A1 : tubalFrobNorm (A - bTruncatedApprox L U V A η 1) ^ 2 ≠ bTailEnergy L A 1 ^ 2 := by
    have hslice_sub : ∀ k : Fin 3,
        sliceTransform L (A - (1 / 2 : ℝ) • A) k =
          fun (_ : Fin 1) (_ : Fin 1) ↦ (1 / 2 : ℂ) * phiMap L a k := by
      intro k
      ext r c; fin_cases r; fin_cases c
      simp only [sliceTransform_apply, Matrix.sub_apply, Matrix.smul_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, phiMap_apply, Complex.ofReal_sub, Complex.ofReal_mul]
      have hhalf : (((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by norm_num
      rw [hhalf]
      change ∑ q : Fin 3, L k q * ((a q : ℂ) - 1 / 2 * (a q : ℂ)) =
        (1 / 2 : ℂ) * ∑ q : Fin 3, L k q * (a q : ℂ)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hA1_half, hnu1_sq, tubalFrobNorm_sq_eq_sum_slice hL]
    simp only [Fin.sum_univ_three, Fin.sum_univ_one, hslice_sub, hphi_a]
    norm_num
  have hlower_B : ∀ B : TubalMatrix 3 1 1, bRank L B ≤ 1 →
      bTailEnergy L A 1 ^ 2 + 1 ≤ tubalFrobNorm (A - B) ^ 2 := by
    intro B hB
    rw [hnu1_sq, tubalFrobNorm_sq_eq_sum_slice hL]
    have hconj12 : conjInvol hL.1 1 = 2 := by
      have hrow12 : ∀ q : Fin 3, L 2 q = star (L 1 q) := by
        intro q
        fin_cases q
        · simp [hL_entry]
        · simp [hL_entry, hconj_ω]
        · simp only [hL_entry, Fin.val_two, Fin.val_one, one_mul, star_mul', star_pow, hconj_ω]
          congr 1 <;> [simp; ring]
      have hrow_eq : ∀ q : Fin 3, L (conjInvol hL.1 1) q = L 2 q := by
        intro q
        let e : Fin 3 → ℝ := Pi.single q (1 : ℝ)
        have h1 := phiMap_conjInvol hL.1 e 1
        simp only [phiMap_apply] at h1
        have hsum_eq : ∀ i : Fin 3, ∑ x : Fin 3, L i x * ((e x : ℝ) : ℂ) = L i q := by
          intro i
          rw [Finset.sum_eq_single q]
          · simp [e]
          · intro x _ hxq; simp [e, hxq]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        rw [hsum_eq (conjInvol hL.1 1), hsum_eq 1] at h1
        rw [h1, hrow12 q]
      have hunit_mul : L * L.conjTranspose = 1 := (Matrix.mem_unitaryGroup_iff).mp hL.2
      have h22 : (L * L.conjTranspose) 2 2 = 1 := by rw [hunit_mul]; simp
      have hc2 : (L * L.conjTranspose) (conjInvol hL.1 1) 2 = 1 := by
        simp only [Matrix.mul_apply, hrow_eq]
        simpa [Matrix.mul_apply] using h22
      by_contra hne
      have h0 : (L * L.conjTranspose) (conjInvol hL.1 1) 2 = 0 := by
        rw [hunit_mul, Matrix.one_apply_ne hne]
      rw [h0] at hc2
      exact zero_ne_one hc2
    have hphiB_conj : phiMap L (B 0 0) 2 = star (phiMap L (B 0 0) 1) := by
      rw [← hconj12]
      exact phiMap_conjInvol hL.1 (B 0 0) 1
    have hphiB1_zero : phiMap L (B 0 0) 1 = 0 := by
      by_contra hne1
      have hne2 : phiMap L (B 0 0) 2 ≠ 0 := by
        rw [hphiB_conj]; exact star_ne_zero.mpr hne1
      set z1 := phiMap L (B 0 0) 1
      set z2 := phiMap L (B 0 0) 2
      let M2 : Matrix (Fin 2) (Fin 2) ℂ := ![![z1, 0], ![0, z2]]
      let M2inv : Matrix (Fin 2) (Fin 2) ℂ := ![![z1⁻¹, 0], ![0, z2⁻¹]]
      have hM2_mul : M2 * M2inv = 1 := by
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [M2, M2inv, hne1, hne2]
      have hsub_eq : M2 = (bldgTransform L B).submatrix (fun i : Fin 2 ↦ (0, ![1, 2] i))
          (fun j : Fin 2 ↦ (0, ![1, 2] j)) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [M2, z1, z2, bldgTransform_def,
          Matrix.blockDiagonal_apply, sliceTransform_apply]
      have hrank2 : M2.rank = 2 := by
        have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).rank = 2 := by
          rw [Matrix.rank_one, Fintype.card_fin]
        have hle1 : 2 ≤ M2.rank :=
          calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℂ).rank := h1.symm
            _ = (M2 * M2inv).rank := by rw [hM2_mul]
            _ ≤ M2.rank := Matrix.rank_mul_le_left M2 M2inv
        have hle2 : M2.rank ≤ 2 := by simpa using M2.rank_le_height
        omega
      have hle_rank : M2.rank ≤ bRank L B := by
        rw [hsub_eq, bRank]; exact Matrix.rank_submatrix_le _ _ _
      omega
    have hphiB2_zero : phiMap L (B 0 0) 2 = 0 := by rw [hphiB_conj, hphiB1_zero, star_zero]
    have hslice_B : ∀ k : Fin 3, sliceTransform L (A - B) k =
        fun (_ : Fin 1) (_ : Fin 1) ↦ phiMap L a k - phiMap L (B 0 0) k := by
      intro k; ext r c; fin_cases r; fin_cases c
      simp only [sliceTransform_apply, Matrix.sub_apply, Pi.sub_apply, phiMap_apply,
        Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]; rfl
    simp only [Fin.sum_univ_three, Fin.sum_univ_one, hslice_B, hphi_a, hphiB1_zero, hphiB2_zero,
      h011_0, h011_1, h011_2, sub_zero, Complex.normSq_one]
    have hnn : 0 ≤ Complex.normSq (0 - phiMap L (B 0 0) 0) := Complex.normSq_nonneg _
    linarith
  exact ⟨L, U, V, A, η, hL, hU_orth, hU_orth, hdecomp, hη, hbRank_A1, herr_A1, hlower_B⟩

/-! ### Non-Degenerate Joint-Hypothesis Witnesses for Both Eckart–Young Theorems -/

private noncomputable def witnessA0 : Fin 3 → ℝ :=
  ![2 * Real.sqrt 3, 0, 0]

private noncomputable def witnessA1 : Fin 3 → ℝ :=
  ![2 / Real.sqrt 3, -1 / Real.sqrt 3, -1 / Real.sqrt 3]

private noncomputable def witnessA : TubalMatrix 3 2 2 :=
  diagTubalMatrix ![witnessA0, witnessA1]

private lemma phiMap_normDft3_witnessA0 :
    phiMap (normDftMatrix 3) witnessA0 = ![2, 2, 2] := by
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  ext k
  have h0 : witnessA0 0 = 2 * Real.sqrt 3 := rfl
  have h1 : witnessA0 1 = 0 := rfl
  have h2 : witnessA0 2 = 0 := rfl
  have hr : (![2, 2, 2] : Fin 3 → ℂ) k = 2 := by fin_cases k <;> rfl
  rw [phiMap_apply, Fin.sum_univ_three, h0, h1, h2, hr]
  simp only [Complex.ofReal_zero, mul_zero, add_zero, normDftMatrix, Matrix.dftMatrix,
    Matrix.of_apply, Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat, mul_zero, zero_div,
    Complex.exp_zero, mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [hs3_ne]

private lemma phiMap_normDft3_witnessA1 :
    phiMap (normDftMatrix 3) witnessA1 = ![0, 1, 1] := by
  let L := normDftMatrix 3
  let s3 : ℝ := Real.sqrt 3
  have hs3_pos : (0 : ℝ) < s3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_ne : s3 ≠ 0 := ne_of_gt hs3_pos
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let ω : ℂ := Complex.exp (-(2 * Real.pi * Complex.I / 3))
  have hω3 : ω ^ 3 = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : (3 : ℕ) * (-(2 * Real.pi * Complex.I / 3)) = -(2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  have hω_ne : ω ≠ 1 := by
    intro h1
    have him := congr_arg Complex.im h1
    dsimp only [ω] at him
    have hre_im : -(2 * Real.pi * Complex.I / 3) = ((-2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hre_im, Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    have hsin : Real.sin (-2 * Real.pi / 3) = -Real.sin (2 * Real.pi / 3) := by
      rw [show (-2 * Real.pi / 3 : ℝ) = -(2 * Real.pi / 3) by ring, Real.sin_neg]
    rw [hsin, neg_eq_zero] at him
    have hpos : 0 < Real.sin (2 * Real.pi / 3) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    linarith
  have hω_sum : ω ^ 2 + ω + 1 = 0 := by
    have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
      calc
        (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
        _ = 1 - 1 := by rw [hω3]
        _ = 0 := sub_self 1
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne)
  have hL_entry : ∀ k q : Fin 3, L k q = ((1 / s3 : ℝ) : ℂ) * ω ^ ((k : ℕ) * (q : ℕ)) := by
    intro k q
    simp only [L, normDftMatrix, Matrix.dftMatrix, Matrix.of_apply, s3, one_div,
      Complex.ofReal_inv]
    rw [← Complex.exp_nat_mul]
    congr 2
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    ring
  have ha0 : witnessA1 0 = 2 / s3 := rfl
  have ha1 : witnessA1 1 = -1 / s3 := rfl
  have ha2 : witnessA1 2 = -1 / s3 := rfl
  have h011_0 : (![0, 1, 1] : Fin 3 → ℂ) 0 = 0 := rfl
  have h011_1 : (![0, 1, 1] : Fin 3 → ℂ) 1 = 1 := rfl
  have h011_2 : (![0, 1, 1] : Fin 3 → ℂ) 2 = 1 := rfl
  have hs3c : ((s3 : ℂ)) ^ 2 = 3 := by exact_mod_cast hs3_sq
  have hs3c_ne : (s3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs3_ne
  change phiMap L witnessA1 = ![0, 1, 1]
  ext k
  fin_cases k
  · simp only [phiMap_apply, Fin.sum_univ_three, hL_entry, Fin.zero_eta, Fin.val_zero, zero_mul,
      pow_zero, mul_one, ha0, ha1, ha2, h011_0, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.ofReal_neg, Complex.ofReal_one]
    ring
  · simp only [phiMap_apply, Fin.sum_univ_three, hL_entry, Fin.mk_one, Fin.val_one, Fin.val_zero,
      Fin.val_two, one_mul, mul_one, pow_zero, pow_one, ha0, ha1, ha2, h011_1,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_one]
    calc
      1 / (s3 : ℂ) * (2 / (s3 : ℂ)) + 1 / (s3 : ℂ) * ω * (-1 / (s3 : ℂ)) +
          1 / (s3 : ℂ) * ω ^ 2 * (-1 / (s3 : ℂ))
        = (2 - (ω ^ 2 + ω + 1) + 1) / ((s3 : ℂ) ^ 2) := by
            field_simp [hs3c_ne]; ring
      _ = (2 - 0 + 1) / 3 := by rw [hω_sum, hs3c]
      _ = 1 := by norm_num
  · simp only [phiMap_apply, Fin.sum_univ_three, hL_entry, Fin.reduceFinMk, Fin.val_two,
      Fin.val_zero, Fin.val_one, mul_zero, mul_one, pow_zero, ha0, ha1, ha2, h011_2,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_one]
    have hω4 : ω ^ (2 * 2) = ω := by
      calc
        ω ^ (2 * 2) = ω ^ 3 * ω := by ring
        _ = 1 * ω := by rw [hω3]
        _ = ω := one_mul ω
    rw [hω4]
    calc
      1 / (s3 : ℂ) * (2 / (s3 : ℂ)) + 1 / (s3 : ℂ) * ω ^ 2 * (-1 / (s3 : ℂ)) +
          1 / (s3 : ℂ) * ω * (-1 / (s3 : ℂ))
        = (2 - (ω ^ 2 + ω + 1) + 1) / ((s3 : ℂ) ^ 2) := by
            field_simp [hs3c_ne]; ring
      _ = (2 - 0 + 1) / 3 := by rw [hω_sum, hs3c]
      _ = 1 := by norm_num

private lemma witnessA_setup :
    let L := normDftMatrix 3
    let U : TubalMatrix 3 2 2 := eyeTubalMatrix L
    IsDoublyRealPreservingUnitary L ∧
    IsOrthogonalTubalMatrix L U ∧
    tsvdSingularTubal L witnessA = witnessA ∧
    witnessA = tubalMatMul L (tubalMatMul L U (tsvdSingularTubal L witnessA))
      (tubalMatTranspose L U) ∧
    witnessA ≠ 0 ∧
    (∀ (i : Fin (min 2 2)) (k : Fin 3),
      (Matrix.toEuclideanLin (sliceTransform L witnessA k)).singularValues (i : ℕ) =
        if (i : ℕ) = 0 then 2 else if k = 0 then 0 else 1) := by
  intro L U
  have hL : IsDoublyRealPreservingUnitary L := normDftMatrix_isDoublyRealPreservingUnitary 3
  have hU_orth : IsOrthogonalTubalMatrix L U := by
    rw [isOrthogonalTubalMatrix_iff_slice_unitary hL.1]
    intro k
    rw [sliceTransform_eyeTubalMatrix hL.1.1 k, Matrix.mem_unitaryGroup_iff]
    simp
  have hsym_of_real : ∀ a : Fin 3 → ℝ, IsRealVec (phiMap L a) → IsSymmetricTubal L a := by
    intro a ha
    have hconj : conjVec (phiMap L a) = phiMap L a := by
      ext k
      simp only [conjVec_apply, Complex.star_def]
      exact Complex.conj_eq_iff_im.mpr (ha k)
    rw [IsSymmetricTubal, tubalTranspose_def, psiComplex_def, hconj,
      phiInvComplex_phiMap hL.1.1.1 a, reVec_ofRealVec]
  have hreal0 : IsRealVec (phiMap L witnessA0) := by
    intro k; rw [phiMap_normDft3_witnessA0]; fin_cases k <;> simp
  have hreal1 : IsRealVec (phiMap L witnessA1) := by
    intro k; rw [phiMap_normDft3_witnessA1]; fin_cases k <;> simp
  have hdiag0 : tubalDiagEntry witnessA ⟨0, by decide⟩ = witnessA0 := by
    simp [witnessA, tubalDiagEntry, diagTubalMatrix_apply]
  have hdiag1 : tubalDiagEntry witnessA ⟨1, by decide⟩ = witnessA1 := by
    simp [witnessA, tubalDiagEntry, diagTubalMatrix_apply]
  have hA_sdiag : IsSDiagTubalMatrix L witnessA := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r c hrc; simp [witnessA, diagTubalMatrix_apply, hrc]
    · intro i; fin_cases i
      · exact hsym_of_real witnessA0 hreal0
      · exact hsym_of_real witnessA1 hreal1
    · intro i; fin_cases i
      · refine ⟨hsym_of_real witnessA0 hreal0, fun k ↦ ?_⟩
        rw [hdiag0, phiMap_normDft3_witnessA0]; fin_cases k <;> norm_num
      · refine ⟨hsym_of_real witnessA1 hreal1, fun k ↦ ?_⟩
        rw [hdiag1, phiMap_normDft3_witnessA1]; fin_cases k <;> norm_num
    · intro i j hij k
      fin_cases i <;> fin_cases j
      · exact le_rfl
      · rw [hdiag0, hdiag1, phiMap_normDft3_witnessA0, phiMap_normDft3_witnessA1]
        fin_cases k <;> norm_num
      · exact False.elim (by exact absurd hij (by decide))
      · exact le_rfl
  have hS_eq : tsvdSingularTubal L witnessA = witnessA :=
    hA_sdiag.tsvdSingularTubal_eq_self hL.1
  have heye_tr : tubalMatTranspose L U = U := by
    apply sliceTransform_injective hL.1.1.1
    ext k r c
    rw [sliceTransform_tubalMatTranspose hL.1, sliceTransform_eyeTubalMatrix hL.1.1]
    fin_cases r <;> fin_cases c <;> simp
  have hdecomp : witnessA = tubalMatMul L (tubalMatMul L U (tsvdSingularTubal L witnessA))
      (tubalMatTranspose L U) := by
    rw [hS_eq, tubalMatMul_eye_left hL.1.1, heye_tr, tubalMatMul_eye_right hL.1.1]
  have hA_ne : witnessA ≠ 0 := by
    intro h0
    have h00 : witnessA 0 0 0 = 0 := congr_fun (congr_fun (congr_fun h0 0) 0) 0
    have hval : witnessA 0 0 0 = 2 * Real.sqrt 3 := by
      simp [witnessA, diagTubalMatrix_apply, witnessA0]
    have hpos : (0 : ℝ) < 2 * Real.sqrt 3 := by positivity
    linarith
  have hsv : ∀ (i : Fin (min 2 2)) (k : Fin 3),
      (Matrix.toEuclideanLin (sliceTransform L witnessA k)).singularValues (i : ℕ) =
        if (i : ℕ) = 0 then 2 else if k = 0 then 0 else 1 := by
    intro i k
    have hphi := phiMap_tubalDiagEntry_tsvdSingularTubal hL.1 witnessA i k
    rw [hS_eq] at hphi
    have hre := congr_arg Complex.re hphi
    simp only [Complex.ofReal_re] at hre
    rw [← hre]
    fin_cases i
    · rw [hdiag0, phiMap_normDft3_witnessA0]; fin_cases k <;> norm_num
    · rw [hdiag1, phiMap_normDft3_witnessA1]; fin_cases k <;> norm_num
  exact ⟨hL, hU_orth, hS_eq, hdecomp, hA_ne, hsv⟩

/-- Non-degenerate joint-hypothesis witness for the First Eckart–Young-like theorem
(`first_eckart_young`): on `𝕂_3^{2 × 2}` with `L = (1/√3) F_3`, there exist orthogonal tubal
matrices `U, V`, a nonzero tubal matrix `A` with `Rank_t(A) = 2`, and a nontrivial cutoff
`0 < i < min 2 2` with strictly positive tail energy `τ_i > 0` satisfying all hypotheses and
conclusions of `first_eckart_young`. -/
theorem exists_nondegenerate_first_eckart_young :
    ∃ (L : Matrix (Fin 3) (Fin 3) ℂ) (U V A : TubalMatrix 3 2 2) (i : ℕ),
      IsDoublyRealPreservingUnitary L ∧
      IsOrthogonalTubalMatrix L U ∧
      IsOrthogonalTubalMatrix L V ∧
      A = tubalMatMul L (tubalMatMul L U (tsvdSingularTubal L A)) (tubalMatTranspose L V) ∧
      0 < i ∧ i < min 2 2 ∧
      A ≠ 0 ∧
      tubalRank L A = 2 ∧
      0 < tubalTailEnergy L A i ∧
      tubalRank L (tsvdTruncatedApprox L U V A i) ≤ i ∧
      tubalFrobNorm (A - tsvdTruncatedApprox L U V A i) ^ 2 = tubalTailEnergy L A i ^ 2 ∧
      ∀ B : TubalMatrix 3 2 2, tubalRank L B ≤ i →
        tubalFrobNorm (A - tsvdTruncatedApprox L U V A i) ≤ tubalFrobNorm (A - B) := by
  obtain ⟨hL, hU_orth, hS_eq, hdecomp, hA_ne, _⟩ := witnessA_setup
  let L := normDftMatrix 3
  let U : TubalMatrix 3 2 2 := eyeTubalMatrix L
  have hA0_ne : witnessA0 ≠ 0 := by
    intro h
    have h0 : witnessA0 0 = 0 := congr_fun h 0
    have hpos : (0 : ℝ) < 2 * Real.sqrt 3 := by positivity
    change 2 * Real.sqrt 3 = 0 at h0
    linarith
  have hA1_ne : witnessA1 ≠ 0 := by
    intro h
    have h0 : witnessA1 0 = 0 := congr_fun h 0
    have hpos : (0 : ℝ) < 2 / Real.sqrt 3 := by positivity
    change 2 / Real.sqrt 3 = 0 at h0
    linarith
  have htsv : ∀ l : Fin (min 2 2), tSingularValue L witnessA l ≠ 0 := by
    intro l
    rw [tSingularValue, hS_eq, ne_eq, tubalNorm_eq_zero]
    fin_cases l
    · simpa [witnessA, tubalDiagEntry, diagTubalMatrix_apply] using hA0_ne
    · simpa [witnessA, tubalDiagEntry, diagTubalMatrix_apply] using hA1_ne
  have hrank : tubalRank L witnessA = 2 := by
    rw [tubalRank]
    have hfilt : (Finset.univ.filter fun l : Fin (min 2 2) ↦ tSingularValue L witnessA l ≠ 0) =
        Finset.univ := Finset.filter_true_of_mem fun l _ ↦ htsv l
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
    decide
  have htail_pos : 0 < tubalTailEnergy L witnessA 1 := by
    rw [tubalTailEnergy, Real.sqrt_pos]
    have h1mem : (⟨1, by decide⟩ : Fin (min 2 2)) ∈
        Finset.univ.filter (fun l : Fin (min 2 2) ↦ 1 ≤ (l : ℕ)) := by
      decide
    have hpos1 : 0 < tSingularValue L witnessA ⟨1, by decide⟩ ^ 2 :=
      sq_pos_of_ne_zero (htsv ⟨1, by decide⟩)
    exact lt_of_lt_of_le hpos1 (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) h1mem)
  obtain ⟨hArank, hAnorm, hAopt⟩ := first_eckart_young hL hU_orth hU_orth hdecomp 1
  exact ⟨L, U, U, witnessA, 1, hL, hU_orth, hU_orth, hdecomp, by decide, by decide, hA_ne, hrank,
    htail_pos, hArank, hAnorm, hAopt⟩

/-- Non-degenerate joint-hypothesis witness for the Second Eckart–Young-like theorem
(`second_eckart_young` and `second_eckart_young_of_strict_gap`): on `𝕂_3^{2 × 2}` with
`L = (1/√3) F_3`, there exist orthogonal tubal matrices `U, V`, a nonzero tubal matrix `A` with
`Rank_b(A) = 5`, a nonincreasing singular-value ordering `η`, and a nontrivial cutoff
`0 < j < 3 * min 2 2` with strict spectral gap `μ_j < μ_{j - 1}`, conjugate-pair-invariant
truncation set, and strictly positive B-tail energy `ν_j > 0`, satisfying all hypotheses and
conclusions of `second_eckart_young` and `second_eckart_young_of_strict_gap`. -/
theorem exists_nondegenerate_second_eckart_young :
    ∃ (L : Matrix (Fin 3) (Fin 3) ℂ) (hL : IsDoublyRealPreservingUnitary L)
      (U V A : TubalMatrix 3 2 2)
      (η : Fin (min 2 2) × Fin 3 ≃ Fin (3 * min 2 2)) (j : ℕ),
      IsOrthogonalTubalMatrix L U ∧
      IsOrthogonalTubalMatrix L V ∧
      A = tubalMatMul L (tubalMatMul L U (tsvdSingularTubal L A)) (tubalMatTranspose L V) ∧
      (∀ a b : Fin (min 2 2) × Fin 3, η a ≤ η b →
        (Matrix.toEuclideanLin (sliceTransform L A b.2)).singularValues (b.1 : ℕ) ≤
          (Matrix.toEuclideanLin (sliceTransform L A a.2)).singularValues (a.1 : ℕ)) ∧
      0 < j ∧ j < 3 * min 2 2 ∧
      bSingularValue L A j < bSingularValue L A (j - 1) ∧
      (∀ (i : Fin (min 2 2)) (k : Fin 3),
        ((η (i, conjInvol hL.1 k) : ℕ) < j ↔ (η (i, k) : ℕ) < j)) ∧
      A ≠ 0 ∧
      bRank L A = 5 ∧
      0 < bTailEnergy L A j ∧
      bRank L (bTruncatedApprox L U V A η j) ≤ j ∧
      tubalFrobNorm (A - bTruncatedApprox L U V A η j) ^ 2 = bTailEnergy L A j ^ 2 ∧
      ∀ B : TubalMatrix 3 2 2, bRank L B ≤ j →
        tubalFrobNorm (A - bTruncatedApprox L U V A η j) ≤ tubalFrobNorm (A - B) := by
  obtain ⟨hL, hU_orth, _, hdecomp, hA_ne, hsv⟩ := witnessA_setup
  let L := normDftMatrix 3
  let U : TubalMatrix 3 2 2 := eyeTubalMatrix L
  let i0 : Fin (min 2 2) := ⟨0, by decide⟩
  let i1 : Fin (min 2 2) := ⟨1, by decide⟩
  let f0 : Fin (3 * min 2 2) := ⟨0, by decide⟩
  let f1 : Fin (3 * min 2 2) := ⟨1, by decide⟩
  let f2 : Fin (3 * min 2 2) := ⟨2, by decide⟩
  let f3 : Fin (3 * min 2 2) := ⟨3, by decide⟩
  let f4 : Fin (3 * min 2 2) := ⟨4, by decide⟩
  let f5 : Fin (3 * min 2 2) := ⟨5, by decide⟩
  let η : Fin (min 2 2) × Fin 3 ≃ Fin (3 * min 2 2) :=
    { toFun := fun ⟨i, k⟩ ↦ if (i : ℕ) = 0 then ![f0, f1, f2] k else ![f5, f3, f4] k
      invFun := ![(i0, 0), (i0, 1), (i0, 2), (i1, 1), (i1, 2), (i1, 0)]
      left_inv := fun ⟨i, k⟩ ↦ by fin_cases i <;> fin_cases k <;> rfl
      right_inv := fun l ↦ by fin_cases l <;> rfl }
  have hη : ∀ a b : Fin (min 2 2) × Fin 3, η a ≤ η b →
      (Matrix.toEuclideanLin (sliceTransform L witnessA b.2)).singularValues (b.1 : ℕ) ≤
        (Matrix.toEuclideanLin (sliceTransform L witnessA a.2)).singularValues (a.1 : ℕ) := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hle
    rw [hsv a₁ a₂, hsv b₁ b₂]
    by_cases ha : (a₁ : ℕ) = 0
    · simp only [ha, ↓reduceIte]
      split_ifs <;> norm_num
    · have ha1 : a₁ = i1 := by fin_cases a₁ <;> [exact False.elim (ha rfl); rfl]
      have hb_ne : (b₁ : ℕ) ≠ 0 := by
        intro hb0
        have hb0' : b₁ = i0 := by
          fin_cases b₁
          · rfl
          · exact False.elim (by simp at hb0)
        subst ha1; subst hb0'
        fin_cases a₂ <;> fin_cases b₂ <;> exact absurd hle (by decide)
      simp only [ha, hb_ne, ↓reduceIte]
      by_cases ha2 : a₂ = 0
      · have hb2 : b₂ = 0 := by
          have hb1 : b₁ = i1 := by fin_cases b₁ <;> [exact False.elim (hb_ne rfl); rfl]
          subst ha1; subst ha2; subst hb1
          fin_cases b₂ <;> [rfl; exact absurd hle (by decide); exact absurd hle (by decide)]
        simp [ha2, hb2]
      · simp only [ha2, ↓reduceIte]
        split_ifs <;> norm_num
  have hbval : ∀ l : Fin (3 * min 2 2),
      bSingularValue L witnessA (l : ℕ) =
        if (l : ℕ) < 3 then 2 else if (l : ℕ) < 5 then 1 else 0 := by
    intro l
    rw [bSingularValue_eq_slice_singularValue hL.1 witnessA η hη l, hsv]
    fin_cases l <;> simp [η, i0, i1]
  have hgap : bSingularValue L witnessA 3 < bSingularValue L witnessA (3 - 1) := by
    have h3 := hbval f3
    have h2 := hbval f2
    change bSingularValue L witnessA 3 = 1 at h3
    change bSingularValue L witnessA 2 = 2 at h2
    rw [show (3 - 1 : ℕ) = 2 by rfl, h3, h2]
    norm_num
  have hconj : ∀ (i : Fin (min 2 2)) (k : Fin 3),
      ((η (i, conjInvol hL.1 k) : ℕ) < 3 ↔ (η (i, k) : ℕ) < 3) := by
    intro i k
    have hlt0 : ∀ q : Fin 3, (η (i0, q) : ℕ) < 3 := fun q ↦ by fin_cases q <;> decide
    have hge1 : ∀ q : Fin 3, ¬ (η (i1, q) : ℕ) < 3 := fun q ↦ by fin_cases q <;> decide
    fin_cases i
    · exact ⟨fun _ ↦ hlt0 k, fun _ ↦ hlt0 (conjInvol hL.1 k)⟩
    · exact ⟨fun h ↦ False.elim (hge1 (conjInvol hL.1 k) h), fun h ↦ False.elim (hge1 k h)⟩
  have hbRank : bRank L witnessA = 5 := by
    rw [bRank_eq_card_bSingularValue_ne_zero]
    have hfilt : (Finset.univ.filter fun l : Fin (3 * min 2 2) ↦
        bSingularValue L witnessA (l : ℕ) ≠ 0) = Finset.univ.erase f5 := by
      ext l
      rw [Finset.mem_filter, Finset.mem_erase]
      simp only [Finset.mem_univ, true_and, and_true, hbval l]
      fin_cases l <;> norm_num [f5]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    decide
  have hbtail_pos : 0 < bTailEnergy L witnessA 3 := by
    rw [bTailEnergy, Real.sqrt_pos]
    have h3mem : f3 ∈ Finset.univ.filter (fun l : Fin (3 * min 2 2) ↦ 3 ≤ (l : ℕ)) := by
      decide
    have hpos3 : 0 < bSingularValue L witnessA (f3 : ℕ) ^ 2 := by
      rw [hbval f3]
      norm_num [f3]
    exact lt_of_lt_of_le hpos3
      (Finset.single_le_sum
        (f := fun l : Fin (3 * min 2 2) ↦ bSingularValue L witnessA (l : ℕ) ^ 2)
        (fun _ _ ↦ sq_nonneg _) h3mem)
  obtain ⟨hArank, hAnorm, hAopt⟩ :=
    second_eckart_young_of_strict_gap hL hU_orth hU_orth hdecomp η hη 3
      (Or.inr (Or.inr ⟨by decide, hgap⟩))
  exact ⟨L, hL, U, U, witnessA, η, 3, hU_orth, hU_orth, hdecomp, hη, by decide, by decide, hgap,
    hconj, hA_ne, hbRank, hbtail_pos, hArank, hAnorm, hAopt⟩

end Papers.arxiv_2105_00793
