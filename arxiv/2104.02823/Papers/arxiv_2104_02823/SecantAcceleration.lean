module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. G. Birgin, J. M. Martínez, "Accelerated
   derivative-free nonlinear least-squares applied to the estimation of Manning coefficients",
   arXiv:2104.02823, https://arxiv.org/abs/2104.02823, DOI:
   https://doi.org/10.1007/s10589-021-00344-w. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue

/-!
# Sequential Secant Method and Trial-Augmented Acceleration

This module formalizes the pure Sequential Secant Method of Section 1 (``) and the
trial-augmented Sequential Secant Acceleration Algorithm of Subsection 3.3 (``)
from E. G. Birgin and J. M. Martínez, *Accelerated derivative-free nonlinear least-squares applied
to the estimation of Manning coefficients* (`arXiv:2104.02823v1`), under standard Lean axioms:

1. **Column linear operator (`Papers.arxiv_2104_02823.secantColMap`)**: builds the linear map
   `EuclideanSpace ℝ (Fin q) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)` sending `w ↦ ∑ j, w j • cols j`,
   identifies its range with `Submodule.span ℝ (Set.range cols)`, and proves orthogonal
   column-permutation invariance of `S Y⁺`.
2. **Pure Sequential Secant Method and affine-subspace confinement (``)**: defines
   the sliding-window secant step `Papers.arxiv_2104_02823.pureSecantNext`, window shift
   `Papers.arxiv_2104_02823.pureSecantWindowStep`, history
   `Papers.arxiv_2104_02823.pureSecantHistory`, and iterate
   sequence `Papers.arxiv_2104_02823.pureSecantIter`, and proves that every iterate remains
   confined to the
   initial affine subspace `x⁰ + span {s⁻¹, ..., s⁻ᵖ}`
   (`Papers.arxiv_2104_02823.pureSecantIter_mem_affineSubspace`) and is trapped in a fixed affine
   subspace of
   dimension strictly smaller than `n` whenever `p < n` or when `p ≤ n` and the step vectors
   become linearly dependent.
3. **Trial-augmented Sequential Secant Acceleration (``)**: defines the
   trial-augmented secant and residual matrices `Papers.arxiv_2104_02823.accelSecantMap` and
   `Papers.arxiv_2104_02823.accelResidualMap`, the accelerated candidate
   `Papers.arxiv_2104_02823.accelCandidate`, and
   the acceptance rule `Papers.arxiv_2104_02823.accelNextIter`; proves unconditional residual-norm
   descent,
   unique minimum-norm least-squares optimality of the Moore--Penrose secant weights, exact
   affine-subspace residual optimality and guaranteed candidate acceptance on affine residual
   models, and an explicit planar separation witness where pure sequential secant iterates stay
   trapped at residual norm at least `1` while trial-augmented acceleration escapes the initial
   affine subspace to achieve zero residual in one step.

## Main declarations

* `Papers.arxiv_2104_02823.secantColMap`, `Papers.arxiv_2104_02823.range_secantColMap`,
  `Papers.arxiv_2104_02823.secantColMap_moorePenroseInverse_perm`.
* `Papers.arxiv_2104_02823.pureSecantStepVecs`, `Papers.arxiv_2104_02823.pureSecantResVecs`,
  `Papers.arxiv_2104_02823.pureSecantNext`, `Papers.arxiv_2104_02823.pureSecantWindowStep`,
  `Papers.arxiv_2104_02823.pureSecantHistory`, `Papers.arxiv_2104_02823.pureSecantIter`.
* `Papers.arxiv_2104_02823.pureSecantNext_sub_mem_span`,
  `Papers.arxiv_2104_02823.span_pureSecantStepVecs_windowStep_le`,
  `Papers.arxiv_2104_02823.span_pureSecantStepVecs_history_le`,
  `Papers.arxiv_2104_02823.pureSecantIter_mem_affineSubspace`,
  `Papers.arxiv_2104_02823.finrank_pureSecant_span_lt_of_lt`,
  `Papers.arxiv_2104_02823.finrank_pureSecant_span_lt_of_not_linearIndependent`,
  `Papers.arxiv_2104_02823.exists_affineSubspace_finrank_lt_of_lt`,
  `Papers.arxiv_2104_02823.exists_affineSubspace_finrank_lt_of_not_linearIndependent`.
* `Papers.arxiv_2104_02823.accelSecantStepVecs`,
  `Papers.arxiv_2104_02823.accelResidualDiffVecs`,
  `Papers.arxiv_2104_02823.accelSecantMap`, `Papers.arxiv_2104_02823.accelResidualMap`,
  `Papers.arxiv_2104_02823.accelCandidate`, `Papers.arxiv_2104_02823.accelNextIter`.
* `Papers.arxiv_2104_02823.half_norm_sq_accelNextIter_le`,
  `Papers.arxiv_2104_02823.norm_accelNextIter_le`,
  `Papers.arxiv_2104_02823.isLeastSquaresSol_neg_moorePenroseInverse_accelResidualMap`,
  `Papers.arxiv_2104_02823.existsUnique_minNorm_secant_weights`,
  `Papers.arxiv_2104_02823.accelResidualMap_eq_comp_of_affine`,
  `Papers.arxiv_2104_02823.norm_accelCandidate_le_of_affine`,
  `Papers.arxiv_2104_02823.accelNextIter_eq_accelCandidate_of_affine`,
  `Papers.arxiv_2104_02823.exists_secant_subspace_escape_witness`.

## Source correspondence

* `bmsesem.tex` (`arXiv:2104.02823v1`), Section 1
  (``, lines 173–209):
  `Papers.arxiv_2104_02823.pureSecantStepVecs`, `Papers.arxiv_2104_02823.pureSecantResVecs`,
  `Papers.arxiv_2104_02823.pureSecantNext`, `Papers.arxiv_2104_02823.pureSecantNext_eq_revPerm`,
  `Papers.arxiv_2104_02823.pureSecantWindowStep`, `Papers.arxiv_2104_02823.pureSecantHistory`,
  `Papers.arxiv_2104_02823.pureSecantIter`,
  `Papers.arxiv_2104_02823.pureSecantNext_sub_mem_span`,
  `Papers.arxiv_2104_02823.span_pureSecantStepVecs_windowStep_le`,
  `Papers.arxiv_2104_02823.span_pureSecantStepVecs_history_le`,
  `Papers.arxiv_2104_02823.pureSecantIter_mem_affineSubspace`,
  `Papers.arxiv_2104_02823.finrank_pureSecant_span_lt_of_lt`,
  `Papers.arxiv_2104_02823.finrank_pureSecant_span_lt_of_not_linearIndependent`,
  `Papers.arxiv_2104_02823.exists_affineSubspace_finrank_lt_of_lt`,
  `Papers.arxiv_2104_02823.exists_affineSubspace_finrank_lt_of_not_linearIndependent`.
* `bmsesem.tex` (`arXiv:2104.02823v1`), Subsection 3.3
  (``, lines 698–746):
  `Papers.arxiv_2104_02823.accelSecantStepVecs`,
  `Papers.arxiv_2104_02823.accelResidualDiffVecs`,
  `Papers.arxiv_2104_02823.accelSecantMap`, `Papers.arxiv_2104_02823.accelResidualMap`,
  `Papers.arxiv_2104_02823.accelCandidate`, `Papers.arxiv_2104_02823.accelNextIter`,
  `Papers.arxiv_2104_02823.half_norm_sq_accelNextIter_le`,
  `Papers.arxiv_2104_02823.norm_accelNextIter_le`,
  `Papers.arxiv_2104_02823.existsUnique_minNorm_secant_weights`,
  `Papers.arxiv_2104_02823.norm_accelCandidate_le_of_affine`,
  `Papers.arxiv_2104_02823.accelNextIter_eq_accelCandidate_of_affine`,
  `Papers.arxiv_2104_02823.exists_secant_subspace_escape_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Module InnerProductSpace

namespace Papers.arxiv_2104_02823

/-! ### Column linear operator and Moore--Penrose pseudoinverse plumbing -/

section ColumnMap

/-- Linear operator `EuclideanSpace ℝ (Fin q) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)` whose `j`-th column
is `cols j`, sending `w ↦ ∑ j : Fin q, w j • cols j`. -/
def secantColMap {q d : ℕ} (cols : Fin q → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin q) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun w := ∑ j : Fin q, w j • cols j
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c u := by simp [mul_smul, Finset.smul_sum]

/-- Function-level unfolding identity for `secantColMap`. -/
theorem secantColMap_def {q d : ℕ} (cols : Fin q → EuclideanSpace ℝ (Fin d)) :
    ⇑(secantColMap cols) = fun w ↦ ∑ j : Fin q, w j • cols j := rfl

@[simp, grind =]
theorem secantColMap_apply {q d : ℕ} (cols : Fin q → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin q)) :
    secantColMap cols w = ∑ j : Fin q, w j • cols j := rfl

@[grind =]
theorem secantColMap_single {q d : ℕ} (cols : Fin q → EuclideanSpace ℝ (Fin d))
    (j : Fin q) (c : ℝ) :
    secantColMap cols (EuclideanSpace.single j c) = c • cols j := by
  simp [secantColMap_apply, PiLp.single_apply]

/-- The range of `secantColMap cols` equals the linear span of its column family. -/
theorem range_secantColMap {q d : ℕ} (cols : Fin q → EuclideanSpace ℝ (Fin d)) :
    LinearMap.range (secantColMap cols) = Submodule.span ℝ (Set.range cols) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩
    rw [secantColMap_apply]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ (w j) (Submodule.subset_span ⟨j, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨EuclideanSpace.single j 1, by simp⟩

private lemma moorePenroseInverse_comp_linearIsometryEquiv {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (Y : E →ₗ[ℝ] F) (U : G ≃ₗᵢ[ℝ] E) :
    (Y ∘ₗ U.toLinearMap).moorePenroseInverse = U.symm.toLinearMap ∘ₗ Y.moorePenroseInverse := by
  have hY := Y.isMoorePenroseInverse_moorePenroseInverse
  have hU_symm : U.toLinearMap ∘ₗ U.symm.toLinearMap = LinearMap.id :=
    U.toLinearEquiv.comp_symm
  have hsymm_U : U.symm.toLinearMap ∘ₗ U.toLinearMap = LinearMap.id :=
    U.toLinearEquiv.symm_comp
  symm
  rw [← LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    have h1 : U (U.symm (Y.moorePenroseInverse (Y (U x)))) = Y.moorePenroseInverse (Y (U x)) :=
      LinearMap.congr_fun hU_symm _
    simpa [LinearMap.comp_apply, h1] using hY.apply_apply_apply (U x)
  · ext y
    have h1 : U (U.symm (Y.moorePenroseInverse y)) = Y.moorePenroseInverse y :=
      LinearMap.congr_fun hU_symm _
    simpa [LinearMap.comp_apply, h1] using congrArg U.symm (hY.apply_apply_apply' y)
  · have heq : (Y ∘ₗ U.toLinearMap) ∘ₗ (U.symm.toLinearMap ∘ₗ Y.moorePenroseInverse) =
        Y ∘ₗ Y.moorePenroseInverse := by
      ext y
      have h1 : U (U.symm (Y.moorePenroseInverse y)) = Y.moorePenroseInverse y :=
        LinearMap.congr_fun hU_symm _
      simp [LinearMap.comp_apply, h1]
    rw [heq]
    exact hY.isSymmetric_comp
  · intro u v
    have h1 : U (U.symm (Y.moorePenroseInverse (Y (U u)))) = Y.moorePenroseInverse (Y (U u)) :=
      LinearMap.congr_fun hU_symm _
    have h2 : U (U.symm (Y.moorePenroseInverse (Y (U v)))) = Y.moorePenroseInverse (Y (U v)) :=
      LinearMap.congr_fun hU_symm _
    calc
      inner ℝ (((U.symm.toLinearMap ∘ₗ Y.moorePenroseInverse) ∘ₗ (Y ∘ₗ U.toLinearMap)) u) v
          = inner ℝ (U (U.symm (Y.moorePenroseInverse (Y (U u))))) (U v) := by
            simpa [LinearMap.comp_apply] using
              (U.inner_map_map (U.symm (Y.moorePenroseInverse (Y (U u)))) v).symm
      _ = inner ℝ ((Y.moorePenroseInverse ∘ₗ Y) (U u)) (U v) := by
            rw [h1, LinearMap.comp_apply]
      _ = inner ℝ (U u) ((Y.moorePenroseInverse ∘ₗ Y) (U v)) :=
            hY.isSymmetric_comp' (U u) (U v)
      _ = inner ℝ (U u) (U (U.symm (Y.moorePenroseInverse (Y (U v))))) := by
            rw [h2, LinearMap.comp_apply]
      _ = inner ℝ u (((U.symm.toLinearMap ∘ₗ Y.moorePenroseInverse) ∘ₗ
            (Y ∘ₗ U.toLinearMap)) v) := by
            simpa [LinearMap.comp_apply] using
              U.inner_map_map u (U.symm (Y.moorePenroseInverse (Y (U v))))

/-- Permuting paired secant and residual columns by any permutation `σ : Fin q ≃ Fin q` leaves the
secant correction `S (Y⁺ z)` unchanged. -/
theorem secantColMap_moorePenroseInverse_perm {q n m : ℕ}
    (sCols : Fin q → EuclideanSpace ℝ (Fin n)) (yCols : Fin q → EuclideanSpace ℝ (Fin m))
    (σ : Fin q ≃ Fin q) (z : EuclideanSpace ℝ (Fin m)) :
    secantColMap (sCols ∘ σ) ((secantColMap (yCols ∘ σ)).moorePenroseInverse z) =
      secantColMap sCols ((secantColMap yCols).moorePenroseInverse z) := by
  let b : OrthonormalBasis (Fin q) ℝ (EuclideanSpace ℝ (Fin q)) :=
    EuclideanSpace.basisFun (Fin q) ℝ
  let U : EuclideanSpace ℝ (Fin q) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin q) := b.equiv b σ
  have hUb : ∀ i : Fin q, U (b i) = b (σ i) := by
    intro i
    simp [U, OrthonormalBasis.equiv_apply]
  have hUw : ∀ (w : EuclideanSpace ℝ (Fin q)) (k : Fin q), (U w) k = w (σ.symm k) := by
    intro w k
    calc
      (U w) k = inner ℝ (b k) (U w) := (EuclideanSpace.basisFun_inner (Fin q) ℝ (U w) k).symm
      _ = inner ℝ (U (b (σ.symm k))) (U w) := by rw [hUb, σ.apply_symm_apply]
      _ = inner ℝ (b (σ.symm k)) w := U.inner_map_map _ _
      _ = w (σ.symm k) := EuclideanSpace.basisFun_inner (Fin q) ℝ w (σ.symm k)
  have hcomp : ∀ {d : ℕ} (c : Fin q → EuclideanSpace ℝ (Fin d)),
      secantColMap (c ∘ σ) = secantColMap c ∘ₗ U.toLinearMap := by
    intro d c
    refine LinearMap.ext fun w ↦ ?_
    rw [LinearMap.comp_apply, secantColMap_apply, secantColMap_apply]
    calc
      ∑ j : Fin q, w j • c (σ j) = ∑ k : Fin q, w (σ.symm k) • c k := by
        simpa using σ.sum_comp (fun k ↦ w (σ.symm k) • c k)
      _ = ∑ k : Fin q, (U w) k • c k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hUw w k]
  rw [hcomp sCols, hcomp yCols, moorePenroseInverse_comp_linearIsometryEquiv]
  have h1 : U (U.symm ((secantColMap yCols).moorePenroseInverse z)) =
      (secantColMap yCols).moorePenroseInverse z :=
    U.apply_symm_apply _
  simp [LinearMap.comp_apply, h1]

end ColumnMap

/-! ### Pure Sequential Secant Method and affine-subspace confinement -/

section PureSequentialSecant

/-- Step increments `s^{k-p+j} = x^{k-p+j+1} - x^{k-p+j}` of a `(p + 1)`-point iterate window
`win = (x^{k-p}, ..., x^k)`. -/
def pureSecantStepVecs {n p : ℕ} (win : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (j : Fin p) : EuclideanSpace ℝ (Fin n) :=
  win j.succ - win j.castSucc

/-- Unfolding identity for `pureSecantStepVecs`. -/
theorem pureSecantStepVecs_def {n p : ℕ} (win : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :
    pureSecantStepVecs win = fun j ↦ win j.succ - win j.castSucc := rfl

@[simp, grind =]
theorem pureSecantStepVecs_apply {n p : ℕ} (win : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (j : Fin p) : pureSecantStepVecs win j = win j.succ - win j.castSucc := rfl

/-- Residual increments `y^{k-p+j} = F(x^{k-p+j+1}) - F(x^{k-p+j})` of a `(p + 1)`-point iterate
window `win = (x^{k-p}, ..., x^k)`. -/
def pureSecantResVecs {n m p : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (win : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (j : Fin p) : EuclideanSpace ℝ (Fin m) :=
  F (win j.succ) - F (win j.castSucc)

/-- Unfolding identity for `pureSecantResVecs`. -/
theorem pureSecantResVecs_def {n m p : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (win : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :
    pureSecantResVecs F win = fun j ↦ F (win j.succ) - F (win j.castSucc) := rfl

@[simp, grind =]
theorem pureSecantResVecs_apply {n m p : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (win : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (j : Fin p) :
    pureSecantResVecs F win j = F (win j.succ) - F (win j.castSucc) := rfl

/-- Next iterate `x^{k+1} = x^k - S_k Y_k⁺ F(x^k)` of the pure Sequential Secant Method from
window `win = (x^{k-p}, ..., x^k)`. -/
noncomputable def pureSecantNext {n m p : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (win : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  win (Fin.last p) -
    secantColMap (pureSecantStepVecs win)
      ((secantColMap (pureSecantResVecs F win)).moorePenroseInverse (F (win (Fin.last p))))

/-- Unfolding identity for `pureSecantNext`. -/
theorem pureSecantNext_def {n m p : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (win : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :
    pureSecantNext F win = win (Fin.last p) -
      secantColMap (pureSecantStepVecs win)
        ((secantColMap (pureSecantResVecs F win)).moorePenroseInverse (F (win (Fin.last p)))) := rfl

/-- Ordering columns in reverse chronological order `(s^{k-1}, ..., s^{k-p})` via `Fin.revPerm`
produces the identical pure Sequential Secant update `x^{k+1}`. -/
theorem pureSecantNext_eq_revPerm {n m p : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (win : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :
    pureSecantNext F win =
      win (Fin.last p) -
        secantColMap (pureSecantStepVecs win ∘ Fin.revPerm)
          ((secantColMap (pureSecantResVecs F win ∘ Fin.revPerm)).moorePenroseInverse
            (F (win (Fin.last p)))) := by
  rw [pureSecantNext_def,
    secantColMap_moorePenroseInverse_perm (pureSecantStepVecs win)
      (pureSecantResVecs F win) Fin.revPerm]

/-- Sliding-window transition sending `(x^{k-p}, ..., x^k)` to `(x^{k-p+1}, ..., x^k, x^{k+1})`. -/
noncomputable def pureSecantWindowStep {n m p : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (win : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :
    Fin (p + 1) → EuclideanSpace ℝ (Fin n) :=
  Fin.lastCases (pureSecantNext F win) (fun j : Fin p ↦ win j.succ)

/-- Unfolding identity for `pureSecantWindowStep`. -/
theorem pureSecantWindowStep_def {n m p : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (win : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :
    pureSecantWindowStep F win =
      Fin.lastCases (pureSecantNext F win) (fun j : Fin p ↦ win j.succ) := rfl

@[simp, grind =]
theorem pureSecantWindowStep_castSucc {n m p : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (win : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (j : Fin p) :
    pureSecantWindowStep F win j.castSucc = win j.succ := by
  simp [pureSecantWindowStep_def]

@[simp, grind =]
theorem pureSecantWindowStep_last {n m p : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (win : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :
    pureSecantWindowStep F win (Fin.last p) = pureSecantNext F win := by
  simp [pureSecantWindowStep_def]

/-- Window history `(x^{k-p}, ..., x^k)` after `k` steps of the pure Sequential Secant Method
starting from initial window `xInit = (x^{-p}, ..., x^0)`. -/
noncomputable def pureSecantHistory {n m p : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xInit : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    Fin (p + 1) → EuclideanSpace ℝ (Fin n) :=
  (pureSecantWindowStep F)^[k] xInit

/-- Unfolding identity for `pureSecantHistory`. -/
theorem pureSecantHistory_def {n m p : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xInit : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pureSecantHistory F xInit k = (pureSecantWindowStep F)^[k] xInit := rfl

@[simp, grind =]
theorem pureSecantHistory_zero {n m p : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xInit : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :
    pureSecantHistory F xInit 0 = xInit := rfl

@[simp, grind =]
theorem pureSecantHistory_succ {n m p : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xInit : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pureSecantHistory F xInit (k + 1) =
      pureSecantWindowStep F (pureSecantHistory F xInit k) := by
  rw [pureSecantHistory_def, Function.iterate_succ_apply', ← pureSecantHistory_def]

/-- Semigroup identity for `pureSecantHistory` under index addition. -/
theorem pureSecantHistory_add {n m p : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xInit : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (k j : ℕ) :
    pureSecantHistory F xInit (k + j) =
      pureSecantHistory F (pureSecantHistory F xInit k) j := by
  rw [pureSecantHistory_def, Nat.add_comm k j, Function.iterate_add_apply]
  rfl

/-- Sequence of iterates `x^k` (`k ≥ 0`) generated by the pure Sequential Secant Method from
initial window `xInit = (x^{-p}, ..., x^0)`, with `x^0 = xInit (Fin.last p)`. -/
noncomputable def pureSecantIter {n m p : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xInit : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  pureSecantHistory F xInit k (Fin.last p)

/-- Unfolding identity for `pureSecantIter`. -/
theorem pureSecantIter_def {n m p : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xInit : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pureSecantIter F xInit k = pureSecantHistory F xInit k (Fin.last p) := rfl

@[simp, grind =]
theorem pureSecantIter_zero {n m p : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xInit : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :
    pureSecantIter F xInit 0 = xInit (Fin.last p) := rfl

@[simp, grind =]
theorem pureSecantIter_succ {n m p : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xInit : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pureSecantIter F xInit (k + 1) =
      pureSecantNext F (pureSecantHistory F xInit k) := by
  rw [pureSecantIter_def, pureSecantHistory_succ, pureSecantWindowStep_last]

/-- Time-shift identity for `pureSecantIter`: `x^{k+j}` equals the `j`-th iterate restarted from
the `k`-th window `pureSecantHistory F xInit k`. -/
theorem pureSecantIter_add {n m p : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xInit : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (k j : ℕ) :
    pureSecantIter F xInit (k + j) =
      pureSecantIter F (pureSecantHistory F xInit k) j := by
  rw [pureSecantIter_def, pureSecantHistory_add, ← pureSecantIter_def]

/-- Each pure Sequential Secant step displacement `x^{k+1} - x^k` lies in the subspace spanned by
the current window increments `{s^{k-p}, ..., s^{k-1}}`. -/
theorem pureSecantNext_sub_mem_span {n m p : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (win : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :
    pureSecantNext F win - win (Fin.last p) ∈
      Submodule.span ℝ (Set.range (pureSecantStepVecs win)) := by
  rw [pureSecantNext_def, sub_sub_cancel_left, ← range_secantColMap]
  exact Submodule.neg_mem _ ⟨_, rfl⟩

/-- Advancing the pure Sequential Secant window by one step can only shrink or preserve the linear
span of the step vectors. -/
theorem span_pureSecantStepVecs_windowStep_le {n m p : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (win : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :
    Submodule.span ℝ (Set.range (pureSecantStepVecs (pureSecantWindowStep F win))) ≤
      Submodule.span ℝ (Set.range (pureSecantStepVecs win)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, rfl⟩
  rw [pureSecantStepVecs_apply, pureSecantWindowStep_castSucc]
  rcases Fin.eq_castSucc_or_eq_last j.succ with ⟨j', hj'⟩ | hj
  · rw [hj', pureSecantWindowStep_castSucc]
    exact Submodule.subset_span ⟨j', rfl⟩
  · rw [hj, pureSecantWindowStep_last]
    exact pureSecantNext_sub_mem_span F win

/-- At every iteration `k`, the span of the step vectors in `pureSecantHistory F xInit k` is
contained in the span of the initial step vectors `pureSecantStepVecs xInit`. -/
theorem span_pureSecantStepVecs_history_le {n m p : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xInit : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    Submodule.span ℝ (Set.range (pureSecantStepVecs (pureSecantHistory F xInit k))) ≤
      Submodule.span ℝ (Set.range (pureSecantStepVecs xInit)) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [pureSecantHistory_succ]
    exact (span_pureSecantStepVecs_windowStep_le F _).trans ih

/-- Every point of the initial window `(x^{-p}, ..., x^0)` lies in the affine subspace passing
through `x^0 = xInit (Fin.last p)` spanned by the initial step vectors `{s^{-p}, ..., s^{-1}}`. -/
theorem xInit_mem_affineSubspace {n p : ℕ}
    (xInit : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (i : Fin (p + 1)) :
    xInit i ∈
      AffineSubspace.mk' (xInit (Fin.last p))
        (Submodule.span ℝ (Set.range (pureSecantStepVecs xInit))) := by
  have hzero : ∀ (r : ℕ) (hr : r ≤ p),
      xInit ⟨r, Nat.lt_succ_of_le hr⟩ - xInit 0 ∈
        Submodule.span ℝ (Set.range (pureSecantStepVecs xInit)) := by
    intro r
    induction r with
    | zero =>
      intro _
      have heq : (⟨0, Nat.zero_lt_succ p⟩ : Fin (p + 1)) = 0 := rfl
      rw [heq, sub_self]
      exact Submodule.zero_mem _
    | succ r ih =>
      intro hr
      let j : Fin p := ⟨r, hr⟩
      have hsucc : j.succ = ⟨r + 1, Nat.lt_succ_of_le hr⟩ := rfl
      have hcast : j.castSucc = ⟨r, Nat.lt_succ_of_le (Nat.le_of_lt hr)⟩ := rfl
      have hsplit : xInit ⟨r + 1, Nat.lt_succ_of_le hr⟩ - xInit 0 =
          pureSecantStepVecs xInit j +
            (xInit ⟨r, Nat.lt_succ_of_le (Nat.le_of_lt hr)⟩ - xInit 0) := by
        rw [pureSecantStepVecs_apply, hsucc, hcast, sub_add_sub_cancel]
      rw [hsplit]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨j, rfl⟩) (ih (Nat.le_of_lt hr))
  rw [AffineSubspace.mem_mk', vsub_eq_sub]
  have hdecomp : xInit i - xInit (Fin.last p) =
      (xInit ⟨i.val, i.isLt⟩ - xInit 0) -
        (xInit ⟨p, Nat.lt_succ_self p⟩ - xInit 0) := by
    change xInit i - xInit (Fin.last p) = (xInit i - xInit 0) - (xInit (Fin.last p) - xInit 0)
    abel
  rw [hdecomp]
  exact Submodule.sub_mem _ (hzero i.val (Nat.le_of_lt_succ i.isLt)) (hzero p le_rfl)

/-- **Global affine-subspace confinement**: for all `k : ℕ`, the pure Sequential Secant iterate
`x^k = pureSecantIter F xInit k` lies in the fixed affine subspace passing through
`x^0 = xInit (Fin.last p)` and spanned by `{s^{-p}, ..., s^{-1}}`. -/
theorem pureSecantIter_mem_affineSubspace {n m p : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xInit : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pureSecantIter F xInit k ∈
      AffineSubspace.mk' (xInit (Fin.last p))
        (Submodule.span ℝ (Set.range (pureSecantStepVecs xInit))) := by
  rw [AffineSubspace.mem_mk', vsub_eq_sub]
  induction k with
  | zero =>
    rw [pureSecantIter_zero, sub_self]
    exact Submodule.zero_mem _
  | succ k ih =>
    rw [pureSecantIter_succ]
    have hstep : pureSecantNext F (pureSecantHistory F xInit k) - pureSecantIter F xInit k ∈
        Submodule.span ℝ (Set.range (pureSecantStepVecs xInit)) :=
      span_pureSecantStepVecs_history_le F xInit k
        (pureSecantNext_sub_mem_span F (pureSecantHistory F xInit k))
    have hsplit :
        pureSecantNext F (pureSecantHistory F xInit k) - xInit (Fin.last p) =
          (pureSecantNext F (pureSecantHistory F xInit k) - pureSecantIter F xInit k) +
            (pureSecantIter F xInit k - xInit (Fin.last p)) := by
      abel
    rw [hsplit]
    exact Submodule.add_mem _ hstep ih

/-- For any `k, j : ℕ`, all subsequent pure Sequential Secant iterates `x^{k+j}` lie in the affine
subspace passing through `x^k` spanned by the step vectors at iteration `k`. -/
theorem pureSecantIter_add_mem_affineSubspace {n m p : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xInit : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (k j : ℕ) :
    pureSecantIter F xInit (k + j) ∈
      AffineSubspace.mk' (pureSecantIter F xInit k)
        (Submodule.span ℝ (Set.range (pureSecantStepVecs (pureSecantHistory F xInit k)))) := by
  rw [pureSecantIter_add, pureSecantIter_def]
  exact pureSecantIter_mem_affineSubspace F (pureSecantHistory F xInit k) j

/-- When `p < n`, the step-vector span at any iteration `k` has `Module.finrank ℝ` strictly
smaller than `n`. -/
theorem finrank_pureSecant_span_lt_of_lt {n m p : ℕ} (hp : p < n)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xInit : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    Module.finrank ℝ
      (Submodule.span ℝ (Set.range (pureSecantStepVecs (pureSecantHistory F xInit k)))) < n := by
  rw [← range_secantColMap]
  have hle : Module.finrank ℝ
      (LinearMap.range
        (secantColMap (pureSecantStepVecs (pureSecantHistory F xInit k)))) ≤ p := by
    simpa [finrank_euclideanSpace_fin] using
      LinearMap.finrank_range_le (secantColMap (pureSecantStepVecs (pureSecantHistory F xInit k)))
  exact lt_of_le_of_lt hle hp

/-- When `p ≤ n` and the step vectors at iteration `k` are linearly dependent, the step-vector
span at iteration `k` has `Module.finrank ℝ` strictly smaller than `n`. -/
theorem finrank_pureSecant_span_lt_of_not_linearIndependent {n m p : ℕ} (hp : p ≤ n)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xInit : Fin (p + 1) → EuclideanSpace ℝ (Fin n)} {k : ℕ}
    (hdep : ¬ LinearIndependent ℝ (pureSecantStepVecs (pureSecantHistory F xInit k))) :
    Module.finrank ℝ
      (Submodule.span ℝ (Set.range (pureSecantStepVecs (pureSecantHistory F xInit k)))) < n := by
  set S := secantColMap (pureSecantStepVecs (pureSecantHistory F xInit k))
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  rcases hdep with ⟨μ, hμ_sum, i₀, hi₀_ne⟩
  let w : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 μ
  have hw_ker : w ∈ LinearMap.ker S := by
    rw [LinearMap.mem_ker, secantColMap_apply]
    exact hμ_sum
  have hw_ne : w ≠ 0 := by
    intro hw0
    exact hi₀_ne (by simpa [w] using congrArg (fun z : EuclideanSpace ℝ (Fin p) ↦ z i₀) hw0)
  have hker_ne : LinearMap.ker S ≠ ⊥ := by
    intro hbot
    exact hw_ne (Submodule.mem_bot ℝ |>.mp (hbot ▸ hw_ker))
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker S) := by
    by_contra hnot
    exact hker_ne (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_not_pos hnot))
  have hrn : Module.finrank ℝ (LinearMap.range S) + Module.finrank ℝ (LinearMap.ker S) = p := by
    simpa [finrank_euclideanSpace_fin] using LinearMap.finrank_range_add_finrank_ker S
  rw [← range_secantColMap]
  change Module.finrank ℝ (LinearMap.range S) < n
  omega

/-- When `p < n`, all pure Sequential Secant iterates `x^k` (`k : ℕ`) are confined to a single
affine subspace of `EuclideanSpace ℝ (Fin n)` whose direction has `Module.finrank ℝ < n`. -/
theorem exists_affineSubspace_finrank_lt_of_lt {n m p : ℕ} (hp : p < n)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xInit : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :
    ∃ W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ W.direction < n ∧ ∀ k : ℕ, pureSecantIter F xInit k ∈ W := by
  refine ⟨AffineSubspace.mk' (xInit (Fin.last p))
    (Submodule.span ℝ (Set.range (pureSecantStepVecs xInit))), ?_,
    pureSecantIter_mem_affineSubspace F xInit⟩
  rw [AffineSubspace.direction_mk']
  exact finrank_pureSecant_span_lt_of_lt hp F xInit 0

/-- **Proper-subspace trap under linear dependence**: even when `p = n` (and more generally
`p ≤ n`), if at iteration `k` the step vectors `pureSecantStepVecs (pureSecantHistory F xInit k)`
become linearly dependent, then all subsequent iterates `x^{k+j}` (`j : ℕ`) are confined to a
fixed affine subspace of `EuclideanSpace ℝ (Fin n)` whose direction has `Module.finrank ℝ < n`. -/
theorem exists_affineSubspace_finrank_lt_of_not_linearIndependent {n m p : ℕ} (hp : p ≤ n)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xInit : Fin (p + 1) → EuclideanSpace ℝ (Fin n)} {k : ℕ}
    (hdep : ¬ LinearIndependent ℝ (pureSecantStepVecs (pureSecantHistory F xInit k))) :
    ∃ W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ W.direction < n ∧ ∀ j : ℕ, pureSecantIter F xInit (k + j) ∈ W := by
  refine ⟨AffineSubspace.mk' (pureSecantIter F xInit k)
    (Submodule.span ℝ (Set.range (pureSecantStepVecs (pureSecantHistory F xInit k)))), ?_,
    pureSecantIter_add_mem_affineSubspace F xInit k⟩
  rw [AffineSubspace.direction_mk']
  exact finrank_pureSecant_span_lt_of_not_linearIndependent hp hdep

end PureSequentialSecant

/-! ### Trial-augmented Sequential Secant Acceleration -/

section SecantAcceleration

/-- Trial-augmented secant step vectors `s^{kOld + r}` (`r : Fin (k - kOld + 1)`):
`s^j = x^{j+1} - x^j` for `j = kOld, ..., k - 1` when `kOld + r.val < k`, and
`s^k = xTrial - x^k` at the final column. -/
def accelSecantStepVecs {n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n))
    (xTrial : EuclideanSpace ℝ (Fin n)) (k kOld : ℕ)
    (r : Fin (k - kOld + 1)) : EuclideanSpace ℝ (Fin n) :=
  if kOld + r.val < k then x (kOld + r.val + 1) - x (kOld + r.val) else xTrial - x k

/-- Unfolding identity for `accelSecantStepVecs`. -/
theorem accelSecantStepVecs_def {n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n))
    (xTrial : EuclideanSpace ℝ (Fin n)) (k kOld : ℕ) :
    accelSecantStepVecs x xTrial k kOld =
      fun r ↦ if kOld + r.val < k then x (kOld + r.val + 1) - x (kOld + r.val) else xTrial - x k :=
  rfl

@[grind =]
theorem accelSecantStepVecs_apply {n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n))
    (xTrial : EuclideanSpace ℝ (Fin n)) (k kOld : ℕ) (r : Fin (k - kOld + 1)) :
    accelSecantStepVecs x xTrial k kOld r =
      if kOld + r.val < k then x (kOld + r.val + 1) - x (kOld + r.val) else xTrial - x k := rfl

theorem accelSecantStepVecs_of_lt {n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n))
    (xTrial : EuclideanSpace ℝ (Fin n)) {k kOld : ℕ} {r : Fin (k - kOld + 1)}
    (hr : kOld + r.val < k) :
    accelSecantStepVecs x xTrial k kOld r = x (kOld + r.val + 1) - x (kOld + r.val) := by
  rw [accelSecantStepVecs, ite_eq_left hr]

@[simp, grind =]
theorem accelSecantStepVecs_last {n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n))
    (xTrial : EuclideanSpace ℝ (Fin n)) (k kOld : ℕ) :
    accelSecantStepVecs x xTrial k kOld (Fin.last (k - kOld)) = xTrial - x k := by
  rw [accelSecantStepVecs, ite_eq_right]
  simp only [Fin.val_last]
  omega

/-- Trial-augmented residual difference vectors
`y^j = F(x^j + s^j) - F(x^j)` for `j = kOld + r.val` (`r : Fin (k - kOld + 1)`). -/
def accelResidualDiffVecs {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xTrial : EuclideanSpace ℝ (Fin n))
    (k kOld : ℕ) (r : Fin (k - kOld + 1)) : EuclideanSpace ℝ (Fin m) :=
  F (x (kOld + r.val) + accelSecantStepVecs x xTrial k kOld r) - F (x (kOld + r.val))

/-- Unfolding identity for `accelResidualDiffVecs`. -/
theorem accelResidualDiffVecs_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xTrial : EuclideanSpace ℝ (Fin n)) (k kOld : ℕ) :
    accelResidualDiffVecs F x xTrial k kOld =
      fun r ↦ F (x (kOld + r.val) + accelSecantStepVecs x xTrial k kOld r) -
        F (x (kOld + r.val)) := rfl

@[simp, grind =]
theorem accelResidualDiffVecs_apply {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xTrial : EuclideanSpace ℝ (Fin n))
    (k kOld : ℕ) (r : Fin (k - kOld + 1)) :
    accelResidualDiffVecs F x xTrial k kOld r =
      F (x (kOld + r.val) + accelSecantStepVecs x xTrial k kOld r) - F (x (kOld + r.val)) := rfl

/-- For historical columns `kOld + r.val < k`, `y^{kOld + r}` equals
`F(x^{kOld + r + 1}) - F(x^{kOld + r})`. -/
theorem accelResidualDiffVecs_of_lt {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xTrial : EuclideanSpace ℝ (Fin n))
    {k kOld : ℕ} {r : Fin (k - kOld + 1)} (hr : kOld + r.val < k) :
    accelResidualDiffVecs F x xTrial k kOld r =
      F (x (kOld + r.val + 1)) - F (x (kOld + r.val)) := by
  rw [accelResidualDiffVecs_apply, accelSecantStepVecs_of_lt x xTrial hr, add_sub_cancel]

/-- At the final column `Fin.last (k - kOld)` when `kOld ≤ k`, `y^k` equals
`F(xTrial) - F(x^k)`. -/
theorem accelResidualDiffVecs_last {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xTrial : EuclideanSpace ℝ (Fin n))
    {k kOld : ℕ} (hk : kOld ≤ k) :
    accelResidualDiffVecs F x xTrial k kOld (Fin.last (k - kOld)) = F xTrial - F (x k) := by
  have hidx : kOld + (Fin.last (k - kOld)).val = k := by
    simp only [Fin.val_last]
    omega
  rw [accelResidualDiffVecs_apply, accelSecantStepVecs_last, hidx, add_sub_cancel]

/-- Trial-augmented secant step operator `S_k = (s^{kOld}, ..., s^k)`. -/
def accelSecantMap {n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n))
    (xTrial : EuclideanSpace ℝ (Fin n)) (k kOld : ℕ) :
    EuclideanSpace ℝ (Fin (k - kOld + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  secantColMap (accelSecantStepVecs x xTrial k kOld)

/-- Unfolding identity for `accelSecantMap`. -/
theorem accelSecantMap_def {n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n))
    (xTrial : EuclideanSpace ℝ (Fin n)) (k kOld : ℕ) :
    accelSecantMap x xTrial k kOld = secantColMap (accelSecantStepVecs x xTrial k kOld) := rfl

@[simp, grind =]
theorem accelSecantMap_apply {n : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n))
    (xTrial : EuclideanSpace ℝ (Fin n)) (k kOld : ℕ)
    (w : EuclideanSpace ℝ (Fin (k - kOld + 1))) :
    accelSecantMap x xTrial k kOld w =
      ∑ r : Fin (k - kOld + 1), w r • accelSecantStepVecs x xTrial k kOld r := rfl

/-- Trial-augmented residual difference operator `Y_k = (y^{kOld}, ..., y^k)`. -/
def accelResidualMap {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xTrial : EuclideanSpace ℝ (Fin n)) (k kOld : ℕ) :
    EuclideanSpace ℝ (Fin (k - kOld + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
  secantColMap (accelResidualDiffVecs F x xTrial k kOld)

/-- Unfolding identity for `accelResidualMap`. -/
theorem accelResidualMap_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xTrial : EuclideanSpace ℝ (Fin n)) (k kOld : ℕ) :
    accelResidualMap F x xTrial k kOld = secantColMap (accelResidualDiffVecs F x xTrial k kOld) :=
  rfl

@[simp, grind =]
theorem accelResidualMap_apply {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xTrial : EuclideanSpace ℝ (Fin n))
    (k kOld : ℕ) (w : EuclideanSpace ℝ (Fin (k - kOld + 1))) :
    accelResidualMap F x xTrial k kOld w =
      ∑ r : Fin (k - kOld + 1), w r • accelResidualDiffVecs F x xTrial k kOld r := rfl

/-- Trial-augmented secant accelerated candidate point `x^k_{accel} = x^k - S_k Y_k⁺ F(x^k)`. -/
noncomputable def accelCandidate {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xTrial : EuclideanSpace ℝ (Fin n))
    (k kOld : ℕ) : EuclideanSpace ℝ (Fin n) :=
  x k - accelSecantMap x xTrial k kOld
    ((accelResidualMap F x xTrial k kOld).moorePenroseInverse (F (x k)))

/-- Unfolding identity for `accelCandidate`. -/
theorem accelCandidate_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xTrial : EuclideanSpace ℝ (Fin n)) (k kOld : ℕ) :
    accelCandidate F x xTrial k kOld = x k - accelSecantMap x xTrial k kOld
      ((accelResidualMap F x xTrial k kOld).moorePenroseInverse (F (x k))) := rfl

/-- Next iterate `x^{k+1}` of trial-augmented sequential secant acceleration: returns `xTrial`
when `k = 0`, and when `k > 0` accepts `accelCandidate F x xTrial k kOld` if
`(1 / 2) ‖F(x^k_{accel})‖² ≤ (1 / 2) ‖F(xTrial)‖²` and falls back to `xTrial` otherwise. -/
noncomputable def accelNextIter {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xTrial : EuclideanSpace ℝ (Fin n))
    (k kOld : ℕ) : EuclideanSpace ℝ (Fin n) :=
  if k = 0 then xTrial
  else if (1 / 2 : ℝ) * ‖F (accelCandidate F x xTrial k kOld)‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖F xTrial‖ ^ 2
    then accelCandidate F x xTrial k kOld
    else xTrial

/-- Unfolding identity for `accelNextIter`. -/
theorem accelNextIter_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xTrial : EuclideanSpace ℝ (Fin n))
    (k kOld : ℕ) :
    accelNextIter F x xTrial k kOld =
      if k = 0 then xTrial
      else if (1 / 2 : ℝ) * ‖F (accelCandidate F x xTrial k kOld)‖ ^ 2 ≤
          (1 / 2 : ℝ) * ‖F xTrial‖ ^ 2
        then accelCandidate F x xTrial k kOld
        else xTrial :=
  rfl

@[simp, grind =]
theorem accelNextIter_zero {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xTrial : EuclideanSpace ℝ (Fin n))
    (kOld : ℕ) :
    accelNextIter F x xTrial 0 kOld = xTrial := by
  simp [accelNextIter_def]

/-- For `k > 0`, `accelNextIter` selects `accelCandidate` whenever its least-squares objective is
at most that of `xTrial`. -/
theorem accelNextIter_pos_of_le {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xTrial : EuclideanSpace ℝ (Fin n)}
    {k kOld : ℕ} (hk : 0 < k)
    (hle : (1 / 2 : ℝ) * ‖F (accelCandidate F x xTrial k kOld)‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖F xTrial‖ ^ 2) :
    accelNextIter F x xTrial k kOld = accelCandidate F x xTrial k kOld := by
  rw [accelNextIter_def, ite_eq_right hk.ne', ite_eq_left hle]

/-- For `k > 0`, `accelNextIter` falls back to `xTrial` whenever the candidate least-squares
objective strictly exceeds that of `xTrial`. -/
theorem accelNextIter_pos_of_gt {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xTrial : EuclideanSpace ℝ (Fin n)}
    {k kOld : ℕ} (hk : 0 < k)
    (hgt : (1 / 2 : ℝ) * ‖F xTrial‖ ^ 2 <
      (1 / 2 : ℝ) * ‖F (accelCandidate F x xTrial k kOld)‖ ^ 2) :
    accelNextIter F x xTrial k kOld = xTrial := by
  rw [accelNextIter_def, ite_eq_right hk.ne', ite_eq_right (not_le_of_gt hgt)]

/-- **Unconditional least-squares descent**: for all `F`, `x`, `xTrial`, `k`, and `kOld`,
the output `x^{k+1} = accelNextIter F x xTrial k kOld` satisfies
`(1 / 2) ‖F(x^{k+1})‖² ≤ (1 / 2) ‖F(xTrial)‖²`. -/
theorem half_norm_sq_accelNextIter_le {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xTrial : EuclideanSpace ℝ (Fin n))
    (k kOld : ℕ) :
    (1 / 2 : ℝ) * ‖F (accelNextIter F x xTrial k kOld)‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖F xTrial‖ ^ 2 := by
  rw [accelNextIter_def]
  split_ifs with hk hle
  · exact le_rfl
  · exact hle
  · exact le_rfl

/-- **Unconditional residual-norm descent**: `‖F(accelNextIter F x xTrial k kOld)‖ ≤ ‖F(xTrial)‖`
for all inputs. -/
theorem norm_accelNextIter_le {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xTrial : EuclideanSpace ℝ (Fin n))
    (k kOld : ℕ) :
    ‖F (accelNextIter F x xTrial k kOld)‖ ≤ ‖F xTrial‖ := by
  have hle := half_norm_sq_accelNextIter_le F x xTrial k kOld
  have hsq : ‖F (accelNextIter F x xTrial k kOld)‖ ^ 2 ≤ ‖F xTrial‖ ^ 2 := by linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Equivalence between `ContinuousLinearMap.IsLeastSquaresSol` for `Y_k w ≈ -F(x^k)` and
minimizing the linearized secant residual norm `‖Y_k w + F(x^k)‖²`. -/
theorem isLeastSquaresSol_accelResidualMap_iff_sq {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xTrial : EuclideanSpace ℝ (Fin n))
    (k kOld : ℕ) (w : EuclideanSpace ℝ (Fin (k - kOld + 1))) :
    ContinuousLinearMap.IsLeastSquaresSol
        (accelResidualMap F x xTrial k kOld).toContinuousLinearMap (-F (x k)) w ↔
      ∀ u : EuclideanSpace ℝ (Fin (k - kOld + 1)),
        ‖accelResidualMap F x xTrial k kOld w + F (x k)‖ ^ 2 ≤
          ‖accelResidualMap F x xTrial k kOld u + F (x k)‖ ^ 2 := by
  rw [ContinuousLinearMap.isLeastSquaresSol_iff_sq]
  refine forall_congr' fun u ↦ ?_
  simp [sub_neg_eq_add]

/-- The secant weight vector `-(accelResidualMap F x xTrial k kOld).moorePenroseInverse (F (x k))`
is a least-squares solution to `Y_k w ≈ -F(x^k)`. -/
theorem isLeastSquaresSol_neg_moorePenroseInverse_accelResidualMap {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xTrial : EuclideanSpace ℝ (Fin n))
    (k kOld : ℕ) :
    ContinuousLinearMap.IsLeastSquaresSol
      (accelResidualMap F x xTrial k kOld).toContinuousLinearMap (-F (x k))
      (-(accelResidualMap F x xTrial k kOld).moorePenroseInverse (F (x k))) := by
  let A := (accelResidualMap F x xTrial k kOld).toContinuousLinearMap
  have hmp : A.toLinearMap.moorePenroseInverse (-F (x k)) =
      -(accelResidualMap F x xTrial k kOld).moorePenroseInverse (F (x k)) :=
    map_neg _ _
  rw [← hmp]
  exact ContinuousLinearMap.isLeastSquaresSol_moorePenroseInverse A (-F (x k))

/-- **Minimum-norm secant least-squares optimality**: the weight vector
`wStar = -(accelResidualMap F x xTrial k kOld).moorePenroseInverse (F (x k))` is the unique
minimum-norm minimizer of `w ↦ ‖accelResidualMap F x xTrial k kOld w + F (x k)‖ ^ 2`. -/
theorem existsUnique_minNorm_secant_weights {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xTrial : EuclideanSpace ℝ (Fin n))
    (k kOld : ℕ) :
    (∀ u : EuclideanSpace ℝ (Fin (k - kOld + 1)),
        ‖accelResidualMap F x xTrial k kOld
            (-(accelResidualMap F x xTrial k kOld).moorePenroseInverse (F (x k))) +
            F (x k)‖ ^ 2 ≤
          ‖accelResidualMap F x xTrial k kOld u + F (x k)‖ ^ 2) ∧
    (∀ w : EuclideanSpace ℝ (Fin (k - kOld + 1)),
        (∀ u, ‖accelResidualMap F x xTrial k kOld w + F (x k)‖ ^ 2 ≤
          ‖accelResidualMap F x xTrial k kOld u + F (x k)‖ ^ 2) →
        ‖-(accelResidualMap F x xTrial k kOld).moorePenroseInverse (F (x k))‖ ≤ ‖w‖) ∧
    ∃! wStar : EuclideanSpace ℝ (Fin (k - kOld + 1)),
      (∀ u, ‖accelResidualMap F x xTrial k kOld wStar + F (x k)‖ ^ 2 ≤
        ‖accelResidualMap F x xTrial k kOld u + F (x k)‖ ^ 2) ∧
      ∀ w, (∀ u, ‖accelResidualMap F x xTrial k kOld w + F (x k)‖ ^ 2 ≤
        ‖accelResidualMap F x xTrial k kOld u + F (x k)‖ ^ 2) → ‖wStar‖ ≤ ‖w‖ := by
  let A := (accelResidualMap F x xTrial k kOld).toContinuousLinearMap
  have hmp : A.toLinearMap.moorePenroseInverse (-F (x k)) =
      -(accelResidualMap F x xTrial k kOld).moorePenroseInverse (F (x k)) :=
    map_neg _ _
  have hex := ContinuousLinearMap.existsUnique_minNorm_isLeastSquaresSol A (-F (x k))
  have hsol : ContinuousLinearMap.IsLeastSquaresSol A (-F (x k))
      (-(accelResidualMap F x xTrial k kOld).moorePenroseInverse (F (x k))) :=
    isLeastSquaresSol_neg_moorePenroseInverse_accelResidualMap F x xTrial k kOld
  have hmin : ∀ w, ContinuousLinearMap.IsLeastSquaresSol A (-F (x k)) w →
      ‖-(accelResidualMap F x xTrial k kOld).moorePenroseInverse (F (x k))‖ ≤ ‖w‖ := by
    intro w hw
    rw [← hmp]
    exact ContinuousLinearMap.norm_moorePenroseInverse_le_of_isLeastSquaresSol hw
  refine ⟨(isLeastSquaresSol_accelResidualMap_iff_sq F x xTrial k kOld _).mp hsol,
    fun w hw ↦ hmin w ((isLeastSquaresSol_accelResidualMap_iff_sq F x xTrial k kOld w).mpr hw),
    ?_⟩
  rcases hex with ⟨w₀, ⟨hw₀_sol, hw₀_min⟩, hw₀_uniq⟩
  refine ⟨w₀, ⟨(isLeastSquaresSol_accelResidualMap_iff_sq F x xTrial k kOld w₀).mp hw₀_sol,
    fun w hw ↦ hw₀_min w
      ((isLeastSquaresSol_accelResidualMap_iff_sq F x xTrial k kOld w).mpr hw)⟩, ?_⟩
  rintro w ⟨hw_sol, hw_min⟩
  exact hw₀_uniq w ⟨(isLeastSquaresSol_accelResidualMap_iff_sq F x xTrial k kOld w).mpr hw_sol,
    fun v hv ↦ hw_min v ((isLeastSquaresSol_accelResidualMap_iff_sq F x xTrial k kOld v).mp hv)⟩

/-- The accelerated candidate `accelCandidate F x xTrial k kOld` belongs to the trial-augmented
secant affine subspace `x^k + range (accelSecantMap x xTrial k kOld)`. -/
theorem accelCandidate_mem_affineSubspace {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xTrial : EuclideanSpace ℝ (Fin n))
    (k kOld : ℕ) :
    accelCandidate F x xTrial k kOld ∈
      AffineSubspace.mk' (x k) (LinearMap.range (accelSecantMap x xTrial k kOld)) := by
  rw [AffineSubspace.mem_mk', vsub_eq_sub, accelCandidate_def, sub_sub_cancel_left]
  exact Submodule.neg_mem _ ⟨_, rfl⟩

/-- The trial point `xTrial` always lies in the trial-augmented secant affine subspace
`x^k + range (accelSecantMap x xTrial k kOld)` via the final column `s^k = xTrial - x^k`. -/
theorem xTrial_mem_affineSubspace_accelSecantMap {n : ℕ}
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xTrial : EuclideanSpace ℝ (Fin n))
    (k kOld : ℕ) :
    xTrial ∈ AffineSubspace.mk' (x k) (LinearMap.range (accelSecantMap x xTrial k kOld)) := by
  rw [AffineSubspace.mem_mk', vsub_eq_sub]
  refine ⟨EuclideanSpace.single (Fin.last (k - kOld)) 1, ?_⟩
  rw [accelSecantMap_def, secantColMap_single, accelSecantStepVecs_last, one_smul]

/-- For any affine residual map `F(z) = A z + b`, the residual difference operator satisfies the
exact secant factorization `Y_k = A ∘ₗ S_k`. -/
theorem accelResidualMap_eq_comp_of_affine {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m))
    (hF : ∀ z, F z = A z + b)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xTrial : EuclideanSpace ℝ (Fin n))
    (k kOld : ℕ) :
    accelResidualMap F x xTrial k kOld = A.comp (accelSecantMap x xTrial k kOld) := by
  refine LinearMap.ext fun w ↦ ?_
  rw [LinearMap.comp_apply, accelResidualMap_apply, accelSecantMap_apply, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, accelResidualDiffVecs, hF, hF, map_add]
  congr 1
  abel

/-- **Exact affine-subspace optimality of `accelCandidate`**: on any affine residual model
`F(z) = A z + b`, `accelCandidate F x xTrial k kOld` achieves the minimum residual norm `‖F z‖`
among all points `z` in the affine subspace `x^k + range S_k`. -/
theorem norm_accelCandidate_le_of_affine {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m))
    (hF : ∀ z, F z = A z + b)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xTrial : EuclideanSpace ℝ (Fin n))
    (k kOld : ℕ)
    {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ AffineSubspace.mk' (x k) (LinearMap.range (accelSecantMap x xTrial k kOld))) :
    ‖F (accelCandidate F x xTrial k kOld)‖ ≤ ‖F z‖ := by
  rw [AffineSubspace.mem_mk', vsub_eq_sub] at hz
  rcases hz with ⟨w, hw⟩
  have hz_eq : z = x k + accelSecantMap x xTrial k kOld w := by
    rw [hw, add_sub_cancel]
  have hY := accelResidualMap_eq_comp_of_affine A b hF x xTrial k kOld
  have hFz : F z = accelResidualMap F x xTrial k kOld w + F (x k) := by
    rw [hz_eq, hF, hF, hY, LinearMap.comp_apply, map_add]
    abel
  let wStar := -(accelResidualMap F x xTrial k kOld).moorePenroseInverse (F (x k))
  have hFc : F (accelCandidate F x xTrial k kOld) =
      accelResidualMap F x xTrial k kOld wStar + F (x k) := by
    have hcand : accelCandidate F x xTrial k kOld =
        x k + accelSecantMap x xTrial k kOld wStar := by
      simp [accelCandidate_def, wStar, sub_eq_add_neg]
    rw [hcand, hF, hF, hY, LinearMap.comp_apply, map_add]
    abel
  have hsol := isLeastSquaresSol_neg_moorePenroseInverse_accelResidualMap F x xTrial k kOld
  have hle : ‖accelResidualMap F x xTrial k kOld wStar - (-F (x k))‖ ≤
      ‖accelResidualMap F x xTrial k kOld w - (-F (x k))‖ :=
    ContinuousLinearMap.isLeastSquaresSol_iff.mp hsol w
  rw [sub_neg_eq_add, sub_neg_eq_add, ← hFc, ← hFz] at hle
  exact hle

/-- **Guaranteed acceptance of `accelCandidate` on affine residual models**: when
`F(z) = A z + b` and `kOld < k`, the least-squares acceptance condition always holds and
`accelNextIter F x xTrial k kOld = accelCandidate F x xTrial k kOld`. -/
theorem accelNextIter_eq_accelCandidate_of_affine {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m))
    (hF : ∀ z, F z = A z + b)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xTrial : EuclideanSpace ℝ (Fin n))
    {k kOld : ℕ} (hk : kOld < k) :
    accelNextIter F x xTrial k kOld = accelCandidate F x xTrial k kOld := by
  have hnorm : ‖F (accelCandidate F x xTrial k kOld)‖ ≤ ‖F xTrial‖ :=
    norm_accelCandidate_le_of_affine A b hF x xTrial k kOld
      (xTrial_mem_affineSubspace_accelSecantMap x xTrial k kOld)
  have hsq : ‖F (accelCandidate F x xTrial k kOld)‖ ^ 2 ≤ ‖F xTrial‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm
  refine accelNextIter_pos_of_le (Nat.zero_lt_of_lt hk) ?_
  linarith

/-! ### Subspace-escape separation between pure secant and trial-augmented acceleration -/

/-- **Planar subspace-escape separation witness**: there exist a map
`F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)`, an initial `p = 1` window
`xInit : Fin 2 → EuclideanSpace ℝ (Fin 2)`, a matching iterate history `x`
(`x 0 = xInit 0`, `x 1 = xInit 1`), and an off-subspace trial point `xTrial` with `‖F xTrial‖ = 1`
such that:
1. every pure Sequential Secant iterate `pureSecantIter F xInit j` (`j : ℕ`) stays confined to the
   1-dimensional initial affine subspace with residual norm at least `1`;
2. at `k = 1, kOld = 0`, the trial-augmented update `accelNextIter F x xTrial 1 0` escapes the
   initial 1-dimensional affine subspace and achieves exact zero residual
   `F (accelNextIter F x xTrial 1 0) = 0`. -/
theorem exists_secant_subspace_escape_witness :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xInit : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (x : ℕ → EuclideanSpace ℝ (Fin 2))
      (xTrial : EuclideanSpace ℝ (Fin 2)),
      x 0 = xInit 0 ∧
      x 1 = xInit 1 ∧
      ‖F xTrial‖ = 1 ∧
      (∀ j : ℕ, 1 ≤ ‖F (pureSecantIter F xInit j)‖) ∧
      accelNextIter F x xTrial 1 0 ∉
        AffineSubspace.mk' (xInit (Fin.last 1))
          (Submodule.span ℝ (Set.range (pureSecantStepVecs xInit))) ∧
      F (accelNextIter F x xTrial 1 0) = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let xInit : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₁, e₀ + e₁]
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ if k = 0 then e₁ else e₀ + e₁
  let xTrial : EuclideanSpace ℝ (Fin 2) := e₀
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have he₀_1 : e₀ 1 = 0 := by simp [e₀]
  have he₁_0 : e₁ 0 = 0 := by simp [e₁]
  have he₁_1 : e₁ 1 = 1 := by simp [e₁]
  have hstep0 : pureSecantStepVecs xInit 0 = e₀ := by
    rw [pureSecantStepVecs_apply]
    change xInit 1 - xInit 0 = e₀
    simp [xInit]
  have hrange_init : Set.range (pureSecantStepVecs xInit) = {e₀} := by
    ext v
    simp only [Set.mem_range, Fin.exists_fin_one, hstep0, Set.mem_singleton_iff, eq_comm]
  have hcoord1_of_mem : ∀ z ∈ AffineSubspace.mk' (xInit (Fin.last 1))
      (Submodule.span ℝ (Set.range (pureSecantStepVecs xInit))), z 1 = 1 := by
    intro z hz
    rw [AffineSubspace.mem_mk', vsub_eq_sub, hrange_init, Submodule.mem_span_singleton] at hz
    rcases hz with ⟨c, hc⟩
    have hz_eq : z = xInit 1 + c • e₀ := by
      change c • e₀ = z - xInit 1 at hc
      rw [hc, add_sub_cancel]
    have hx1_1 : (xInit 1) 1 = 1 := by simp [xInit, he₀_1, he₁_1]
    simp [hz_eq, hx1_1, he₀_1]
  have hnorm_trial : ‖F xTrial‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, he₀_0, he₀_1]
      norm_num
    change ‖e₀‖ = 1
    nlinarith [norm_nonneg e₀]
  have hpure_ge : ∀ j : ℕ, 1 ≤ ‖F (pureSecantIter F xInit j)‖ := by
    intro j
    have hmem := pureSecantIter_mem_affineSubspace F xInit j
    have hc1 : (pureSecantIter F xInit j) 1 = 1 := hcoord1_of_mem _ hmem
    have hsq : 1 ≤ ‖pureSecantIter F xInit j‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hc1]
      have h1 : ‖(1 : ℝ)‖ ^ 2 = 1 := by norm_num
      rw [h1]
      nlinarith [sq_nonneg ‖(pureSecantIter F xInit j) 0‖]
    change 1 ≤ ‖pureSecantIter F xInit j‖
    nlinarith [norm_nonneg (pureSecantIter F xInit j)]
  have hzero_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      AffineSubspace.mk' (x 1) (LinearMap.range (accelSecantMap x xTrial 1 0)) := by
    rw [AffineSubspace.mem_mk', vsub_eq_sub, zero_sub]
    refine ⟨-EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1, ?_⟩
    rw [map_add, map_neg, accelSecantMap_def, secantColMap_single, secantColMap_single,
      one_smul, one_smul]
    have hs0 : accelSecantStepVecs x xTrial 1 0 0 = e₀ := by
      rw [accelSecantStepVecs_of_lt x xTrial (by decide : 0 + (0 : Fin 2).val < 1)]
      simp [x]
    have hs1 : accelSecantStepVecs x xTrial 1 0 1 = -e₁ := by
      change accelSecantStepVecs x xTrial 1 0 (Fin.last (1 - 0)) = -e₁
      rw [accelSecantStepVecs_last]
      simp [x, xTrial]
    rw [hs0, hs1]
    simp [x]
    abel
  let idMap : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.id
  have hAff : ∀ z : EuclideanSpace ℝ (Fin 2), F z = idMap z + 0 := fun z ↦ by simp [F, idMap]
  have haccel_eq : accelNextIter F x xTrial 1 0 = accelCandidate F x xTrial 1 0 :=
    accelNextIter_eq_accelCandidate_of_affine idMap 0 hAff x xTrial (by decide : 0 < 1)
  have haccel_norm : ‖F (accelNextIter F x xTrial 1 0)‖ ≤ 0 := by
    have hle0 := norm_accelCandidate_le_of_affine idMap 0 hAff x xTrial 1 0 hzero_mem
    rw [haccel_eq]
    simpa [F] using hle0
  have haccel_zero : F (accelNextIter F x xTrial 1 0) = 0 :=
    norm_le_zero_iff.mp haccel_norm
  have haccel_pt_zero : accelNextIter F x xTrial 1 0 = 0 := haccel_zero
  have hnot_mem : accelNextIter F x xTrial 1 0 ∉
      AffineSubspace.mk' (xInit (Fin.last 1))
        (Submodule.span ℝ (Set.range (pureSecantStepVecs xInit))) := by
    intro hmem
    have hc1 := hcoord1_of_mem _ hmem
    rw [haccel_pt_zero] at hc1
    simp at hc1
  exact ⟨F, xInit, x, xTrial, by simp [x, xInit], by simp [x, xInit], hnorm_trial, hpure_ge,
    hnot_mem, haccel_zero⟩

end SecantAcceleration

end Papers.arxiv_2104_02823
