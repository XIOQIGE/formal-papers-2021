module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingna Li, Zhen Li, Alain Zemkoho, "Bilevel
   hyperparameter optimization for support vector classification: theoretical analysis and a
   solution method", arXiv:2110.01697 (v1), https://arxiv.org/abs/2110.01697. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.ScholtesRelaxation
public import Papers.arxiv_2110_01697.Model
public import Mathlib.Basic.Real.Sign

/-!
# Single-Level MPEC Reformulation, Index Classifications, and Scholtes Relaxation

Formalizes the lower-level index-set classification, upper-level linear programming and KKT
reformulation, compact affine MPEC construction, validation index-set classification, Scholtes
global relaxation properties, and post-processing/evaluation quantities from `arXiv:2110.01697v1`
under standard Lean axioms:

1. **Lower-level index sets & classification**: `trainResidual`, `lambda1`–`lambda6`, `lambda3Pos`,
   `lambda3Eq`, `lambdaU`, `IsSupportVector`, disjointness and exact partition under `0 < C`, and
   the six-part geometric classification (`lower_index_classification`).
2. **Upper-level LP & KKT reformulation**: `IsUpperLPFeasible`, `IsUpperLPOpt`, `IsUpperLPKKT`,
   `isUpperLPOpt_iff_exists_isUpperLPKKT`, `upperLPIndicator`, `sum_eq_l0Norm_posPart_neg`,
   `l0Norm_posPart_neg_le_sum_of_isUpperLPOpt`, and uniqueness under nonvanishing scores.
3. **Compact affine MPEC**: `MPECColIdx`, `MPECConIdx`, `MPECVar`, `packMPECVar`, component
   projections (`varC`, `varZeta`, `varZ`, `varAlpha`, `varXi`), `mpecObjVec`, `mpecOffsetA`,
   `mpecMatrixP`, `mpecMatrixQ`, `svcMPEC`, `svcMPEC_isAffine`, exact gradient formulas, block and
   foldwise feasibility equivalences, and bilevel–MPEC objective correspondence.
4. **Validation index sets & classification**: `valResidual`, `psi1`, `psi1Zero`, `psi1Pos`,
   `psi1One`, `psi2`, `psi3`, disjointness, exact partition (incorporating the boundary set
   `psi1One`), and the geometric classification (`val_index_classification`).
5. **Global relaxation & evaluation**: `constraintViolation`, `svcScholtesNLP`,
   `IsSVCCStationary`, `HasSVCMPECMFCQ`, local persistence of relaxed MFCQ
   (`svc_exists_nhds_hasMFCQ_scholtesNLP`), convergence of relaxed KKT sequences to C-stationary
   points (`svc_isCStationary_of_tendsto_isKKTPoint`), `rescaledHyperparameter`, and `testError`.

## Source correspondence

Anchored to `Paper03October2021.tex` (`arXiv:2110.01697v1`, Sections 2.2.2, 3.1, 3.2, 3.3, 5):
``–``, ``–``, ``, Proposition 3
(``), ``, ``, ``, ``, ``,
``, ``–``, ``, ``, Proposition 4
(``), ``, ``, ``, ``, Definitions 1–2
(``), Theorems 1–2 (``, ``), and Section 5 rescaling and test
error formulas.

## Formalization Notes

- In Proposition 3(e) (``), the support-vector conclusion `0 < α p` on `lambda5`
  requires `0 < C` (at `C = 0`, points with `α = 0, ξ = 1` lie in `lambda5` with `α p = 0`);
  parts (a)–(d), (f), and the geometric part of (e) hold unconditionally.
- In Section 3.2 (``–``), the boundary set `psi1One`
  (`ζ p = 1, valResidual = 0, z p = 0`) is needed alongside `psi1`, `psi2`, `psi3` to partition
  all validation indices at feasible points of the first two complementarity systems.
-/

@[expose] public section

open Matrix Filter
open scoped BigOperators InnerProductSpace Gradient Topology

namespace Papers.arxiv_2110_01697

/-! ### 1. Lower-Level Index Sets and Training Point Classification -/

section LowerIndexSets
variable {T m₁ m₂ n : ℕ} (F : CrossValidationFolds T m₁ m₂ n)

/-- Training complementarity residual `(B Bᵀ α)_p - 1 + ξ_p` at training index `p`. -/
def trainResidual (α ξ : Fin T × Fin m₂ → ℝ) (p : Fin T × Fin m₂) : ℝ :=
  ((F.trainMatrix * F.trainMatrixᵀ) *ᵥ α) p - 1 + ξ p
lemma trainResidual_def (α ξ : Fin T × Fin m₂ → ℝ) (p : Fin T × Fin m₂) :
    trainResidual F α ξ p = ((F.trainMatrix * F.trainMatrixᵀ) *ᵥ α) p - 1 + ξ p := rfl
/-- Under `stackWeights w = Bᵀ α`, the training residual equals `y_p ⟪w_{p.1}, x_p⟫ - 1 + ξ_p`. -/
theorem trainResidual_eq_score {w : Fin T → EuclideanSpace ℝ (Fin n)} {α : Fin T × Fin m₂ → ℝ}
    (ξ : Fin T × Fin m₂ → ℝ) (hw : (stackWeights w).ofLp = F.trainMatrixᵀ *ᵥ α)
    (p : Fin T × Fin m₂) : trainResidual F α ξ p =
      (F.trainSample p.1 p.2).2 * ⟪w p.1, (F.trainSample p.1 p.2).1⟫_ℝ - 1 + ξ p := by
  rw [trainResidual_def, ← foldTrainMatrix_mulVec_eq_trainMatrix_mul_trainMatrix_transpose F hw,
    F.foldTrainMatrix_mulVec]

/-- Lower-level index set $\Lambda_1$: `α_p = 0`, residual `0`, `ξ_p = 0`. -/
def lambda1 (α ξ : Fin T × Fin m₂ → ℝ) : Set (Fin T × Fin m₂) :=
  {p | α p = 0 ∧ trainResidual F α ξ p = 0 ∧ ξ p = 0}
/-- Lower-level index set $\Lambda_2$: `α_p = 0`, residual `> 0`, `ξ_p = 0`. -/
def lambda2 (α ξ : Fin T × Fin m₂ → ℝ) : Set (Fin T × Fin m₂) :=
  {p | α p = 0 ∧ 0 < trainResidual F α ξ p ∧ ξ p = 0}
/-- Lower-level index set $\Lambda_3$: `0 < α_p ≤ C`, residual `0`, `ξ_p = 0`. -/
def lambda3 (C : ℝ) (α ξ : Fin T × Fin m₂ → ℝ) : Set (Fin T × Fin m₂) :=
  {p | 0 < α p ∧ α p ≤ C ∧ trainResidual F α ξ p = 0 ∧ ξ p = 0}
/-- Interior subset $\Lambda_3^+$ of $\Lambda_3$: `0 < α_p < C`, residual `0`, `ξ_p = 0`. -/
def lambda3Pos (C : ℝ) (α ξ : Fin T × Fin m₂ → ℝ) : Set (Fin T × Fin m₂) :=
  {p | 0 < α p ∧ α p < C ∧ trainResidual F α ξ p = 0 ∧ ξ p = 0}
/-- Upper-bound subset $\Lambda_3^c$ of $\Lambda_3$: `α_p = C`, residual `0`, `ξ_p = 0`. -/
def lambda3Eq (C : ℝ) (α ξ : Fin T × Fin m₂ → ℝ) : Set (Fin T × Fin m₂) :=
  {p | α p = C ∧ trainResidual F α ξ p = 0 ∧ ξ p = 0}
/-- Lower-level index set $\Lambda_4$: `α_p = C`, residual `0`, `0 < ξ_p < 1`. -/
def lambda4 (C : ℝ) (α ξ : Fin T × Fin m₂ → ℝ) : Set (Fin T × Fin m₂) :=
  {p | α p = C ∧ trainResidual F α ξ p = 0 ∧ 0 < ξ p ∧ ξ p < 1}
/-- Lower-level index set $\Lambda_5$: `α_p = C`, residual `0`, `ξ_p = 1`. -/
def lambda5 (C : ℝ) (α ξ : Fin T × Fin m₂ → ℝ) : Set (Fin T × Fin m₂) :=
  {p | α p = C ∧ trainResidual F α ξ p = 0 ∧ ξ p = 1}
/-- Lower-level index set $\Lambda_6$: `α_p = C`, residual `0`, `1 < ξ_p`. -/
def lambda6 (C : ℝ) (α ξ : Fin T × Fin m₂ → ℝ) : Set (Fin T × Fin m₂) :=
  {p | α p = C ∧ trainResidual F α ξ p = 0 ∧ 1 < ξ p}
/-- Positive-slack lower-level index set $\Lambda_u$: `α_p = C`, residual `0`, `0 < ξ_p`. -/
def lambdaU (C : ℝ) (α ξ : Fin T × Fin m₂ → ℝ) : Set (Fin T × Fin m₂) :=
  {p | α p = C ∧ trainResidual F α ξ p = 0 ∧ 0 < ξ p}

section LambdaAPI
variable {F} {C : ℝ} {α ξ : Fin T × Fin m₂ → ℝ} {p : Fin T × Fin m₂}
@[simp, grind =] lemma mem_lambda1_iff :
    p ∈ lambda1 F α ξ ↔ α p = 0 ∧ trainResidual F α ξ p = 0 ∧ ξ p = 0 := Iff.rfl
@[simp, grind =] lemma mem_lambda2_iff :
    p ∈ lambda2 F α ξ ↔ α p = 0 ∧ 0 < trainResidual F α ξ p ∧ ξ p = 0 := Iff.rfl
@[simp, grind =] lemma mem_lambda3_iff :
    p ∈ lambda3 F C α ξ ↔ 0 < α p ∧ α p ≤ C ∧ trainResidual F α ξ p = 0 ∧ ξ p = 0 := Iff.rfl
@[simp, grind =] lemma mem_lambda3Pos_iff :
    p ∈ lambda3Pos F C α ξ ↔ 0 < α p ∧ α p < C ∧ trainResidual F α ξ p = 0 ∧ ξ p = 0 := Iff.rfl
@[simp, grind =] lemma mem_lambda3Eq_iff :
    p ∈ lambda3Eq F C α ξ ↔ α p = C ∧ trainResidual F α ξ p = 0 ∧ ξ p = 0 := Iff.rfl
@[simp, grind =] lemma mem_lambda4_iff :
    p ∈ lambda4 F C α ξ ↔ α p = C ∧ trainResidual F α ξ p = 0 ∧ 0 < ξ p ∧ ξ p < 1 := Iff.rfl
@[simp, grind =] lemma mem_lambda5_iff :
    p ∈ lambda5 F C α ξ ↔ α p = C ∧ trainResidual F α ξ p = 0 ∧ ξ p = 1 := Iff.rfl
@[simp, grind =] lemma mem_lambda6_iff :
    p ∈ lambda6 F C α ξ ↔ α p = C ∧ trainResidual F α ξ p = 0 ∧ 1 < ξ p := Iff.rfl
@[simp, grind =] lemma mem_lambdaU_iff :
    p ∈ lambdaU F C α ξ ↔ α p = C ∧ trainResidual F α ξ p = 0 ∧ 0 < ξ p := Iff.rfl
end LambdaAPI

/-- For `0 < C`, `lambda3` decomposes as the union of `lambda3Pos` and `lambda3Eq`. -/
theorem lambda3_eq_union {C : ℝ} (hC : 0 < C) (α ξ : Fin T × Fin m₂ → ℝ) :
    lambda3 F C α ξ = lambda3Pos F C α ξ ∪ lambda3Eq F C α ξ := by
  ext p; simp only [Set.mem_union, mem_lambda3_iff, mem_lambda3Pos_iff, mem_lambda3Eq_iff]
  refine ⟨fun ⟨hpos, hle, hr, hξ⟩ ↦ (lt_or_eq_of_le hle).elim (fun h ↦ Or.inl ⟨hpos, h, hr, hξ⟩)
      fun h ↦ Or.inr ⟨h, hr, hξ⟩,
    fun h ↦ h.elim (fun ⟨hpos, hlt, hr, hξ⟩ ↦ ⟨hpos, hlt.le, hr, hξ⟩)
      fun ⟨heq, hr, hξ⟩ ↦ ⟨heq.symm ▸ hC, heq.le, hr, hξ⟩⟩
/-- `lambdaU` decomposes unconditionally as the union of `lambda4`, `lambda5`, and `lambda6`. -/
theorem lambdaU_eq_union (C : ℝ) (α ξ : Fin T × Fin m₂ → ℝ) :
    lambdaU F C α ξ = lambda4 F C α ξ ∪ lambda5 F C α ξ ∪ lambda6 F C α ξ := by
  ext p
  simp only [Set.mem_union, mem_lambdaU_iff, mem_lambda4_iff, mem_lambda5_iff, mem_lambda6_iff]
  refine ⟨fun ⟨hα, hr, hξ⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases lt_trichotomy (ξ p) 1 with hlt | heq | hgt
    · exact Or.inl (Or.inl ⟨hα, hr, hξ, hlt⟩)
    · exact Or.inl (Or.inr ⟨hα, hr, heq⟩)
    · exact Or.inr ⟨hα, hr, hgt⟩
  · rcases h with (⟨hα, hr, hξ, _⟩ | ⟨hα, hr, hξ⟩) | ⟨hα, hr, hξ⟩
    · exact ⟨hα, hr, hξ⟩
    · exact ⟨hα, hr, by linarith⟩
    · exact ⟨hα, hr, by linarith⟩
/-- Pairwise disjointness among `lambda1`, `lambda2`, `lambda3`, `lambda4`, `lambda5`, `lambda6`. -/
theorem lambda_pairwiseDisjoint (C : ℝ) (α ξ : Fin T × Fin m₂ → ℝ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin 6))
      ![lambda1 F α ξ, lambda2 F α ξ, lambda3 F C α ξ,
        lambda4 F C α ξ, lambda5 F C α ξ, lambda6 F C α ξ] := by
  intro i _ j _ hij; refine Set.disjoint_left.2 fun p hi hj ↦ ?_
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp at hi hj; linarith)
/-- `lambda3Pos` and `lambda3Eq` are disjoint. -/
theorem disjoint_lambda3Pos_lambda3Eq (C : ℝ) (α ξ : Fin T × Fin m₂ → ℝ) :
    Disjoint (lambda3Pos F C α ξ) (lambda3Eq F C α ξ) :=
  Set.disjoint_left.2 fun _ h₁ h₂ ↦ by linarith [h₁.2.1, h₂.1]
/-- For `0 < C`, `lambda1` and `lambda3Eq` are disjoint. -/
theorem disjoint_lambda1_lambda3Eq {C : ℝ} (hC : 0 < C) (α ξ : Fin T × Fin m₂ → ℝ) :
    Disjoint (lambda1 F α ξ) (lambda3Eq F C α ξ) :=
  Set.disjoint_left.2 fun _ h₁ h₂ ↦ by linarith [h₁.1, h₂.1]
/-- `lambda3` and `lambdaU` are disjoint. -/
theorem disjoint_lambda3_lambdaU (C : ℝ) (α ξ : Fin T × Fin m₂ → ℝ) :
    Disjoint (lambda3 F C α ξ) (lambdaU F C α ξ) :=
  Set.disjoint_left.2 fun _ h₁ h₂ ↦ by linarith [h₁.2.2.2, h₂.2.2]
/-- Under `0 < C` and reduced lower-level KKT, every training index falls into one of `lambda1`,
`lambda2`, `lambda3Pos`, `lambda3Eq`, `lambda4`, `lambda5`, or `lambda6`. -/
theorem mem_lambda_cases_of_pos {C : ℝ} (hC : 0 < C) {α ξ : Fin T × Fin m₂ → ℝ}
    (hred : IsReducedLowerKKT F.trainMatrix C α ξ) (p : Fin T × Fin m₂) :
    p ∈ lambda1 F α ξ ∨ p ∈ lambda2 F α ξ ∨ p ∈ lambda3Pos F C α ξ ∨ p ∈ lambda3Eq F C α ξ ∨
      p ∈ lambda4 F C α ξ ∨ p ∈ lambda5 F C α ξ ∨ p ∈ lambda6 F C α ξ := by
  obtain ⟨hα_nn, hr_nn, hαr⟩ := hred.1 p
  obtain ⟨hξ_nn, hCα_nn, hξCα⟩ := hred.2 p
  change 0 ≤ trainResidual F α ξ p at hr_nn; change α p * trainResidual F α ξ p = 0 at hαr
  rcases hξ_nn.eq_or_lt with hξ0 | hξpos
  · rcases hα_nn.eq_or_lt with hα0 | hαpos
    · rcases hr_nn.eq_or_lt with hr0 | hrpos
      · exact Or.inl ⟨hα0.symm, hr0.symm, hξ0.symm⟩
      · exact Or.inr (Or.inl ⟨hα0.symm, hrpos, hξ0.symm⟩)
    · have hr0 : trainResidual F α ξ p = 0 := (mul_eq_zero.1 hαr).resolve_left hαpos.ne'
      rcases lt_or_eq_of_le (by linarith : α p ≤ C) with hlt | heq
      · exact Or.inr (Or.inr (Or.inl ⟨hαpos, hlt, hr0, hξ0.symm⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨heq, hr0, hξ0.symm⟩)))
  · have hαC : α p = C := by linarith [(mul_eq_zero.1 hξCα).resolve_left hξpos.ne']
    have hr0 : trainResidual F α ξ p = 0 := (mul_eq_zero.1 hαr).resolve_left (hαC.symm ▸ hC).ne'
    rcases lt_trichotomy (ξ p) 1 with hlt | heq | hgt
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hαC, hr0, hξpos, hlt⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hαC, hr0, heq⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hαC, hr0, hgt⟩)))))
/-- Exact seven-set partition of all training indices under `0 < C` and reduced lower-level KKT. -/
theorem lambda_partition_of_pos {C : ℝ} (hC : 0 < C) {α ξ : Fin T × Fin m₂ → ℝ}
    (hred : IsReducedLowerKKT F.trainMatrix C α ξ) :
    lambda1 F α ξ ∪ lambda2 F α ξ ∪ lambda3Pos F C α ξ ∪ lambda3Eq F C α ξ ∪
      lambda4 F C α ξ ∪ lambda5 F C α ξ ∪ lambda6 F C α ξ = Set.univ := by
  ext p; simp only [Set.mem_union, Set.mem_univ, iff_true]
  rcases mem_lambda_cases_of_pos F hC hred p with h | h | h | h | h | h | h
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h
/-- Coarse four-set partition `lambda1 ∪ lambda2 ∪ lambda3 ∪ lambdaU = Set.univ` under `0 < C`. -/
theorem lambda_partition_coarse_of_pos {C : ℝ} (hC : 0 < C) {α ξ : Fin T × Fin m₂ → ℝ}
    (hred : IsReducedLowerKKT F.trainMatrix C α ξ) :
    lambda1 F α ξ ∪ lambda2 F α ξ ∪ lambda3 F C α ξ ∪ lambdaU F C α ξ = Set.univ := by
  rw [lambda3_eq_union F hC, lambdaU_eq_union, ← lambda_partition_of_pos F hC hred]
  ext p; simp [or_assoc]

/-- Training index `p` is a support vector when its dual multiplier `α p` is positive. -/
def IsSupportVector (α : Fin T × Fin m₂ → ℝ) (p : Fin T × Fin m₂) : Prop := 0 < α p
@[simp, grind =] lemma isSupportVector_iff {α : Fin T × Fin m₂ → ℝ} {p : Fin T × Fin m₂} :
    IsSupportVector α p ↔ 0 < α p := Iff.rfl

private lemma pos_C_of_reduced_of_ne_one {F : CrossValidationFolds T m₁ m₂ n} {C : ℝ}
    {α ξ : Fin T × Fin m₂ → ℝ} (hred : IsReducedLowerKKT F.trainMatrix C α ξ)
    {p : Fin T × Fin m₂} (hr : trainResidual F α ξ p = 0) (hξ : ξ p ≠ 1) : 0 < C := by
  have hCnn : 0 ≤ C := by linarith [(hred.1 p).1, (hred.2 p).2.1]
  refine lt_of_le_of_ne hCnn fun hC0 ↦ hξ ?_
  have hα0 : α = 0 := funext fun q ↦ by change α q = 0; linarith [(hred.1 q).1, (hred.2 q).2.1]
  rw [trainResidual_def, hα0, mulVec_zero, Pi.zero_apply] at hr; linarith

/-- Training points in `lambda1` lie on the margin boundary, are correctly classified, and are not
support vectors. -/
theorem lower_index_classification_a {w : Fin T → EuclideanSpace ℝ (Fin n)}
    {α ξ : Fin T × Fin m₂ → ℝ} (hw : (stackWeights w).ofLp = F.trainMatrixᵀ *ᵥ α)
    {p : Fin T × Fin m₂} (hp : p ∈ lambda1 F α ξ) :
    OnMarginBoundary (w p.1) (F.trainSample p.1 p.2).1 (F.trainSample p.1 p.2).2 ∧
      IsCorrectlyClassified (w p.1) (F.trainSample p.1 p.2).1 (F.trainSample p.1 p.2).2 ∧
      ¬ IsSupportVector α p := by
  have hres := trainResidual_eq_score F ξ hw p; obtain ⟨hα, hr, hξ⟩ := hp
  have hcl := (training_point_signed_classification (w p.1) (F.trainSample p.1 p.2).1
    (F.trainSample_isBinaryLabel p.1 p.2)).2.2.2.1.mp (by linarith)
  exact ⟨hcl.1, hcl.2, by rw [isSupportVector_iff, hα]; exact lt_irrefl 0⟩
/-- Training points in `lambda2` lie strictly on the correctly classified side of the margin, are
correctly classified, and are not support vectors. -/
theorem lower_index_classification_b {w : Fin T → EuclideanSpace ℝ (Fin n)}
    {α ξ : Fin T × Fin m₂ → ℝ} (hw : (stackWeights w).ofLp = F.trainMatrixᵀ *ᵥ α)
    {p : Fin T × Fin m₂} (hp : p ∈ lambda2 F α ξ) :
    OnCorrectSideOfMargin (w p.1) (F.trainSample p.1 p.2).1 (F.trainSample p.1 p.2).2 ∧
      IsCorrectlyClassified (w p.1) (F.trainSample p.1 p.2).1 (F.trainSample p.1 p.2).2 ∧
      ¬ IsSupportVector α p := by
  have hres := trainResidual_eq_score F ξ hw p; obtain ⟨hα, hr, hξ⟩ := hp
  have hcl := (training_point_signed_classification (w p.1) (F.trainSample p.1 p.2).1
    (F.trainSample_isBinaryLabel p.1 p.2)).2.2.2.2.mp (by linarith)
  exact ⟨hcl.1, hcl.2, by rw [isSupportVector_iff, hα]; exact lt_irrefl 0⟩
/-- Training points in `lambda3` lie on the margin boundary, are correctly classified, and are
support vectors. -/
theorem lower_index_classification_c {C : ℝ} {w : Fin T → EuclideanSpace ℝ (Fin n)}
    {α ξ : Fin T × Fin m₂ → ℝ} (hw : (stackWeights w).ofLp = F.trainMatrixᵀ *ᵥ α)
    {p : Fin T × Fin m₂} (hp : p ∈ lambda3 F C α ξ) :
    OnMarginBoundary (w p.1) (F.trainSample p.1 p.2).1 (F.trainSample p.1 p.2).2 ∧
      IsCorrectlyClassified (w p.1) (F.trainSample p.1 p.2).1 (F.trainSample p.1 p.2).2 ∧
      IsSupportVector α p := by
  have hres := trainResidual_eq_score F ξ hw p; obtain ⟨hα, _, hr, hξ⟩ := hp
  have hcl := (training_point_signed_classification (w p.1) (F.trainSample p.1 p.2).1
    (F.trainSample_isBinaryLabel p.1 p.2)).2.2.2.1.mp (by linarith)
  exact ⟨hcl.1, hcl.2, hα⟩
/-- Training points in `lambda4` lie strictly between the hyperplane and margin, are correctly
classified, and are support vectors under reduced lower-level KKT. -/
theorem lower_index_classification_d {C : ℝ} {w : Fin T → EuclideanSpace ℝ (Fin n)}
    {α ξ : Fin T × Fin m₂ → ℝ} (hw : (stackWeights w).ofLp = F.trainMatrixᵀ *ᵥ α)
    (hred : IsReducedLowerKKT F.trainMatrix C α ξ) {p : Fin T × Fin m₂}
    (hp : p ∈ lambda4 F C α ξ) :
    BetweenHyperplaneAndMargin (w p.1) (F.trainSample p.1 p.2).1 (F.trainSample p.1 p.2).2 ∧
      IsCorrectlyClassified (w p.1) (F.trainSample p.1 p.2).1 (F.trainSample p.1 p.2).2 ∧
      IsSupportVector α p := by
  have hres := trainResidual_eq_score F ξ hw p; obtain ⟨hα, hr, hξpos, hξlt⟩ := hp
  have hcl := (training_point_signed_classification (w p.1) (F.trainSample p.1 p.2).1
    (F.trainSample_isBinaryLabel p.1 p.2)).2.2.1.mp ⟨by linarith, by linarith⟩
  exact ⟨hcl.1, hcl.2, by
    rw [isSupportVector_iff, hα]; exact pos_C_of_reduced_of_ne_one hred hr hξlt.ne⟩
/-- Training points in `lambda5` lie on the separating hyperplane and are correctly classified. -/
theorem lower_index_classification_e {C : ℝ} {w : Fin T → EuclideanSpace ℝ (Fin n)}
    {α ξ : Fin T × Fin m₂ → ℝ} (hw : (stackWeights w).ofLp = F.trainMatrixᵀ *ᵥ α)
    {p : Fin T × Fin m₂} (hp : p ∈ lambda5 F C α ξ) :
    OnSeparatingHyperplane (w p.1) (F.trainSample p.1 p.2).1 ∧
      IsCorrectlyClassified (w p.1) (F.trainSample p.1 p.2).1 (F.trainSample p.1 p.2).2 := by
  have hres := trainResidual_eq_score F ξ hw p; obtain ⟨_, hr, hξ⟩ := hp
  exact (training_point_signed_classification (w p.1) (F.trainSample p.1 p.2).1
    (F.trainSample_isBinaryLabel p.1 p.2)).2.1.mp (by linarith)
/-- For `0 < C`, every training point in `lambda5` is a support vector. -/
theorem lower_index_classification_e_supportVector {C : ℝ} (hC : 0 < C)
    {α ξ : Fin T × Fin m₂ → ℝ} {p : Fin T × Fin m₂} (hp : p ∈ lambda5 F C α ξ) :
    IsSupportVector α p := by rw [isSupportVector_iff, hp.1]; exact hC
/-- Training points in `lambda6` lie on the misclassified side of the separating hyperplane, are
misclassified, and are support vectors under reduced lower-level KKT. -/
theorem lower_index_classification_f {C : ℝ} {w : Fin T → EuclideanSpace ℝ (Fin n)}
    {α ξ : Fin T × Fin m₂ → ℝ} (hw : (stackWeights w).ofLp = F.trainMatrixᵀ *ᵥ α)
    (hred : IsReducedLowerKKT F.trainMatrix C α ξ) {p : Fin T × Fin m₂}
    (hp : p ∈ lambda6 F C α ξ) :
    OnMisclassifiedSide (w p.1) (F.trainSample p.1 p.2).1 (F.trainSample p.1 p.2).2 ∧
      IsMisclassified (w p.1) (F.trainSample p.1 p.2).1 (F.trainSample p.1 p.2).2 ∧
      IsSupportVector α p := by
  have hres := trainResidual_eq_score F ξ hw p; obtain ⟨hα, hr, hξgt⟩ := hp
  have hcl := (training_point_signed_classification (w p.1) (F.trainSample p.1 p.2).1
    (F.trainSample_isBinaryLabel p.1 p.2)).1.mp (by linarith)
  exact ⟨hcl.1, hcl.2, by
    rw [isSupportVector_iff, hα]; exact pos_C_of_reduced_of_ne_one hred hr hξgt.ne'⟩
/-- Combined six-part geometric and support-vector classification across `lambda1`–`lambda6`. -/
theorem lower_index_classification {C : ℝ} {w : Fin T → EuclideanSpace ℝ (Fin n)}
    {α ξ : Fin T × Fin m₂ → ℝ} (hw : (stackWeights w).ofLp = F.trainMatrixᵀ *ᵥ α)
    (hred : IsReducedLowerKKT F.trainMatrix C α ξ) (p : Fin T × Fin m₂) :
    (p ∈ lambda1 F α ξ →
      OnMarginBoundary (w p.1) (F.trainSample p.1 p.2).1 (F.trainSample p.1 p.2).2 ∧
        IsCorrectlyClassified (w p.1) (F.trainSample p.1 p.2).1 (F.trainSample p.1 p.2).2 ∧
        ¬ IsSupportVector α p) ∧
    (p ∈ lambda2 F α ξ →
      OnCorrectSideOfMargin (w p.1) (F.trainSample p.1 p.2).1 (F.trainSample p.1 p.2).2 ∧
        IsCorrectlyClassified (w p.1) (F.trainSample p.1 p.2).1 (F.trainSample p.1 p.2).2 ∧
        ¬ IsSupportVector α p) ∧
    (p ∈ lambda3 F C α ξ →
      OnMarginBoundary (w p.1) (F.trainSample p.1 p.2).1 (F.trainSample p.1 p.2).2 ∧
        IsCorrectlyClassified (w p.1) (F.trainSample p.1 p.2).1 (F.trainSample p.1 p.2).2 ∧
        IsSupportVector α p) ∧
    (p ∈ lambda4 F C α ξ →
      BetweenHyperplaneAndMargin (w p.1) (F.trainSample p.1 p.2).1 (F.trainSample p.1 p.2).2 ∧
        IsCorrectlyClassified (w p.1) (F.trainSample p.1 p.2).1 (F.trainSample p.1 p.2).2 ∧
        IsSupportVector α p) ∧
    (p ∈ lambda5 F C α ξ →
      OnSeparatingHyperplane (w p.1) (F.trainSample p.1 p.2).1 ∧
        IsCorrectlyClassified (w p.1) (F.trainSample p.1 p.2).1 (F.trainSample p.1 p.2).2 ∧
        (0 < C → IsSupportVector α p)) ∧
    (p ∈ lambda6 F C α ξ →
      OnMisclassifiedSide (w p.1) (F.trainSample p.1 p.2).1 (F.trainSample p.1 p.2).2 ∧
        IsMisclassified (w p.1) (F.trainSample p.1 p.2).1 (F.trainSample p.1 p.2).2 ∧
        IsSupportVector α p) :=
  ⟨lower_index_classification_a F hw, lower_index_classification_b F hw,
    lower_index_classification_c F hw, lower_index_classification_d F hw hred,
    fun hp ↦ let h := lower_index_classification_e F hw hp
      ⟨h.1, h.2, fun hC ↦ lower_index_classification_e_supportVector F hC hp⟩,
    lower_index_classification_f F hw hred⟩

end LowerIndexSets

/-! ### 2. Upper-Level Linear Program and KKT Characterization -/

section UpperLP
variable {ι : Type*}

/-- Feasibility predicate `0 ≤ ζ ≤ 1` for the upper-level linear program. -/
def IsUpperLPFeasible (ζ : ι → ℝ) : Prop := ∀ i, 0 ≤ ζ i ∧ ζ i ≤ 1
@[simp, grind =] lemma isUpperLPFeasible_iff {ζ : ι → ℝ} :
    IsUpperLPFeasible ζ ↔ ∀ i, 0 ≤ ζ i ∧ ζ i ≤ 1 := Iff.rfl
/-- Global optimality predicate for minimizing `∑ i, ζ i * s i` over `[0, 1]^ι`. -/
def IsUpperLPOpt [Fintype ι] (s ζ : ι → ℝ) : Prop :=
  IsUpperLPFeasible ζ ∧ ∀ u, IsUpperLPFeasible u → (∑ i, ζ i * s i) ≤ (∑ i, u i * s i)
@[simp, grind =] lemma isUpperLPOpt_iff [Fintype ι] {s ζ : ι → ℝ} :
    IsUpperLPOpt s ζ ↔
      IsUpperLPFeasible ζ ∧ ∀ u, IsUpperLPFeasible u → (∑ i, ζ i * s i) ≤ (∑ i, u i * s i) :=
  Iff.rfl
/-- Reduced KKT complementarity system for the upper-level linear program with score vector `s`. -/
def IsUpperLPKKT (s ζ z : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ ζ i ∧ 0 ≤ s i + z i ∧ ζ i * (s i + z i) = 0) ∧
    (∀ i, 0 ≤ z i ∧ 0 ≤ 1 - ζ i ∧ z i * (1 - ζ i) = 0)
@[simp, grind =] lemma isUpperLPKKT_iff {s ζ z : ι → ℝ} :
    IsUpperLPKKT s ζ z ↔
      (∀ i, 0 ≤ ζ i ∧ 0 ≤ s i + z i ∧ ζ i * (s i + z i) = 0) ∧
        (∀ i, 0 ≤ z i ∧ 0 ≤ 1 - ζ i ∧ z i * (1 - ζ i) = 0) := Iff.rfl

/-- Coordinatewise characterization of global optimality for the box-constrained upper-level LP. -/
theorem isUpperLPOpt_iff_coord [Fintype ι] (s ζ : ι → ℝ) :
    IsUpperLPOpt s ζ ↔
      IsUpperLPFeasible ζ ∧ (∀ i, 0 < s i → ζ i = 0) ∧ (∀ i, s i < 0 → ζ i = 1) := by
  classical
  constructor
  · rintro ⟨hfeas, hmin⟩
    refine ⟨hfeas, fun i hpos ↦ ?_, fun i hneg ↦ ?_⟩
    · have hle := hmin (Function.update ζ i 0) fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp
        · simpa [Function.update_of_ne hj] using hfeas j
      have hdiff : ∑ j : ι, (Function.update ζ i 0 j * s j - ζ j * s j) = -(ζ i * s i) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Function.update_of_ne hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [Finset.sum_sub_distrib] at hdiff
      exact le_antisymm (nonpos_of_mul_nonpos_left (by linarith) hpos) (hfeas i).1
    · have hle := hmin (Function.update ζ i 1) fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp
        · simpa [Function.update_of_ne hj] using hfeas j
      have hdiff : ∑ j : ι, (Function.update ζ i 1 j * s j - ζ j * s j) = s i - ζ i * s i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Function.update_of_ne hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [Finset.sum_sub_distrib] at hdiff
      exact le_antisymm (hfeas i).2 (by nlinarith)
  · rintro ⟨hfeas, hpos, hneg⟩
    refine ⟨hfeas, fun u hu ↦ Finset.sum_le_sum fun i _ ↦ ?_⟩
    rcases lt_trichotomy (s i) 0 with hlt | heq | hgt
    · rw [hneg i hlt]; nlinarith [(hu i).2]
    · simp [heq]
    · rw [hpos i hgt]; nlinarith [(hu i).1]

/-- Exact equivalence between global optimality of the upper-level LP and existence of a dual
multiplier `z` satisfying the reduced upper-level KKT conditions. -/
theorem isUpperLPOpt_iff_exists_isUpperLPKKT [Fintype ι] (s ζ : ι → ℝ) :
    IsUpperLPOpt s ζ ↔ ∃ z : ι → ℝ, IsUpperLPKKT s ζ z := by
  constructor
  · intro hopt
    obtain ⟨hfeas, hpos, hneg⟩ := (isUpperLPOpt_iff_coord s ζ).mp hopt
    refine ⟨fun i ↦ posPart (-s i), fun i ↦ ?_, fun i ↦ ?_⟩
    · refine ⟨(hfeas i).1, by linarith [le_posPart (-s i)], ?_⟩
      dsimp only; rcases lt_trichotomy (s i) 0 with hlt | heq | hgt
      · rw [posPart_def, max_eq_left (by linarith : (0 : ℝ) ≤ -s i)]; ring
      · rw [heq, neg_zero, posPart_zero, add_zero, mul_zero]
      · rw [hpos i hgt, zero_mul]
    · refine ⟨posPart_nonneg _, by linarith [(hfeas i).2], ?_⟩
      dsimp only; rcases lt_trichotomy (s i) 0 with hlt | heq | hgt
      · rw [hneg i hlt]; ring
      · rw [heq, neg_zero, posPart_zero, zero_mul]
      · rw [posPart_def, max_eq_right (by linarith : -s i ≤ 0), zero_mul]
  · rintro ⟨z, h1, h2⟩
    refine ⟨fun i ↦ ⟨(h1 i).1, by linarith [(h2 i).2.1]⟩, fun u hu ↦ Finset.sum_le_sum fun i _ ↦ ?_⟩
    have hnn1 : 0 ≤ u i * (s i + z i) := mul_nonneg (hu i).1 (h1 i).2.1
    have hnn2 : 0 ≤ (1 - u i) * z i := mul_nonneg (by linarith [(hu i).2]) (h2 i).1
    linarith [(h1 i).2.2, (h2 i).2.2]

/-- Canonical indicator solution `1_{s_i < 0}` of the upper-level linear program. -/
noncomputable def upperLPIndicator (s : ι → ℝ) (i : ι) : ℝ := if s i < 0 then 1 else 0
lemma upperLPIndicator_def (s : ι → ℝ) (i : ι) :
    upperLPIndicator s i = if s i < 0 then 1 else 0 := rfl
/-- The canonical indicator `upperLPIndicator s` is globally optimal for the upper-level LP. -/
theorem isUpperLPOpt_upperLPIndicator [Fintype ι] (s : ι → ℝ) :
    IsUpperLPOpt s (upperLPIndicator s) := by
  rw [isUpperLPOpt_iff_coord]
  refine ⟨fun i ↦ ?_, fun i hpos ↦ ?_, fun i hneg ↦ ?_⟩
  · dsimp only [upperLPIndicator]; split_ifs <;> norm_num
  · dsimp only [upperLPIndicator]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hpos.le)
  · dsimp only [upperLPIndicator]; exact ite_eq_left_iff.mpr fun h ↦ absurd hneg h
/-- Summing the canonical indicator `1_{s_i < 0}` recovers the $\ell_0$ quasi-norm `‖(-s)₊‖₀`. -/
theorem sum_eq_l0Norm_posPart_neg [Fintype ι] (s : ι → ℝ) :
    (∑ i : ι, upperLPIndicator s i) = (l0Norm (fun i ↦ posPart (-s i)) : ℝ) := by
  classical
  rw [l0Norm_posPart, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [upperLPIndicator]; have hiff : 0 < -s i ↔ s i < 0 := neg_pos; simp only [hiff]
/-- Every optimal solution `ζ` of the upper-level LP satisfies `‖(-s)₊‖₀ ≤ ∑ i, ζ i`. -/
theorem l0Norm_posPart_neg_le_sum_of_isUpperLPOpt [Fintype ι] {s ζ : ι → ℝ}
    (h : IsUpperLPOpt s ζ) : (l0Norm (fun i ↦ posPart (-s i)) : ℝ) ≤ ∑ i : ι, ζ i := by
  rw [← sum_eq_l0Norm_posPart_neg s]
  obtain ⟨hfeas, _, hneg⟩ := (isUpperLPOpt_iff_coord s ζ).mp h
  refine Finset.sum_le_sum fun i _ ↦ ?_
  dsimp only [upperLPIndicator]; split_ifs with hlt
  · rw [hneg i hlt]
  · exact (hfeas i).1
/-- When every entry of `s` is nonzero, the upper-level LP has unique optimal solution
`upperLPIndicator s`. -/
theorem eq_upperLPIndicator_of_isUpperLPOpt_of_ne_zero [Fintype ι] {s ζ : ι → ℝ}
    (h : IsUpperLPOpt s ζ) (hs : ∀ i, s i ≠ 0) : ζ = upperLPIndicator s := by
  obtain ⟨_, hpos, hneg⟩ := (isUpperLPOpt_iff_coord s ζ).mp h
  ext i; dsimp only [upperLPIndicator]
  rcases lt_or_gt_of_ne (hs i) with hlt | hgt
  · rw [hneg i hlt, ite_eq_left_iff.mpr fun h' ↦ absurd hlt h']
  · rw [hpos i hgt, ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_lt.mpr hgt.le)]

end UpperLP

/-! ### 3. Compact Affine MPEC Reformulation -/

section CompactMPEC

/-- Column index type for the packed MPEC variable `v = (C, ζ, z, α, ξ)`. -/
abbrev MPECColIdx (T m₁ m₂ : ℕ) :=
  Fin 1 ⊕ (Fin T × Fin m₁) ⊕ (Fin T × Fin m₁) ⊕ (Fin T × Fin m₂) ⊕ (Fin T × Fin m₂)
/-- Constraint index type for the four complementarity blocks of the MPEC. -/
abbrev MPECConIdx (T m₁ m₂ : ℕ) :=
  (Fin T × Fin m₁) ⊕ (Fin T × Fin m₁) ⊕ (Fin T × Fin m₂) ⊕ (Fin T × Fin m₂)
/-- Ambient Euclidean decision space of the compact SVC MPEC. -/
abbrev MPECVar (T m₁ m₂ : ℕ) := EuclideanSpace ℝ (MPECColIdx T m₁ m₂)

variable {T m₁ m₂ n : ℕ}

/-- Pack `(C, ζ, z, α, ξ)` into a single Euclidean vector `v : MPECVar T m₁ m₂`. -/
def packMPECVar (C : ℝ) (ζ z : Fin T × Fin m₁ → ℝ) (α ξ : Fin T × Fin m₂ → ℝ) :
    MPECVar T m₁ m₂ :=
  WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ C) (Sum.elim ζ (Sum.elim z (Sum.elim α ξ))))
lemma packMPECVar_def (C : ℝ) (ζ z : Fin T × Fin m₁ → ℝ) (α ξ : Fin T × Fin m₂ → ℝ) :
    packMPECVar C ζ z α ξ =
      WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ C) (Sum.elim ζ (Sum.elim z (Sum.elim α ξ)))) := rfl
/-- Extract the hyperparameter coordinate `C` from `v : MPECVar T m₁ m₂`. -/
def varC (v : MPECVar T m₁ m₂) : ℝ := v.ofLp (Sum.inl 0)
/-- Extract the upper-level variable block `ζ` from `v : MPECVar T m₁ m₂`. -/
def varZeta (v : MPECVar T m₁ m₂) : Fin T × Fin m₁ → ℝ := fun p ↦ v.ofLp (Sum.inr (Sum.inl p))
/-- Extract the upper-level dual block `z` from `v : MPECVar T m₁ m₂`. -/
def varZ (v : MPECVar T m₁ m₂) : Fin T × Fin m₁ → ℝ :=
  fun p ↦ v.ofLp (Sum.inr (Sum.inr (Sum.inl p)))
/-- Extract the lower-level dual block `α` from `v : MPECVar T m₁ m₂`. -/
def varAlpha (v : MPECVar T m₁ m₂) : Fin T × Fin m₂ → ℝ :=
  fun p ↦ v.ofLp (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))
/-- Extract the lower-level slack block `ξ` from `v : MPECVar T m₁ m₂`. -/
def varXi (v : MPECVar T m₁ m₂) : Fin T × Fin m₂ → ℝ :=
  fun p ↦ v.ofLp (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))

section PackAPI
variable (C : ℝ) (ζ z : Fin T × Fin m₁ → ℝ) (α ξ : Fin T × Fin m₂ → ℝ)
@[simp, grind =] lemma varC_packMPECVar : varC (packMPECVar C ζ z α ξ) = C := rfl
@[simp, grind =] lemma varZeta_packMPECVar : varZeta (packMPECVar C ζ z α ξ) = ζ := rfl
@[simp, grind =] lemma varZ_packMPECVar : varZ (packMPECVar C ζ z α ξ) = z := rfl
@[simp, grind =] lemma varAlpha_packMPECVar : varAlpha (packMPECVar C ζ z α ξ) = α := rfl
@[simp, grind =] lemma varXi_packMPECVar : varXi (packMPECVar C ζ z α ξ) = ξ := rfl
@[simp, grind =] theorem packMPECVar_eta (v : MPECVar T m₁ m₂) :
    packMPECVar (varC v) (varZeta v) (varZ v) (varAlpha v) (varXi v) = v := by
  ext k; rcases k with i | p | p | p | p
  · fin_cases i; rfl
  all_goals rfl
/-- Extensionality of `MPECVar` by its five variable blocks `(C, ζ, z, α, ξ)`. -/
theorem MPECVar.ext_components {u v : MPECVar T m₁ m₂}
    (hC : varC u = varC v) (hζ : varZeta u = varZeta v) (hz : varZ u = varZ v)
    (hα : varAlpha u = varAlpha v) (hξ : varXi u = varXi v) : u = v := by
  rw [← packMPECVar_eta u, ← packMPECVar_eta v, hC, hζ, hz, hα, hξ]
end PackAPI

/-- Linear objective vector `M` placing weight `1 / (T * m₁)` on each `ζ` coordinate. -/
noncomputable def mpecObjVec (T m₁ m₂ : ℕ) : MPECVar T m₁ m₂ :=
  packMPECVar 0 (fun _ ↦ (1 : ℝ) / ((T : ℝ) * (m₁ : ℝ))) 0 0 0
lemma mpecObjVec_def (T m₁ m₂ : ℕ) :
    mpecObjVec T m₁ m₂ = packMPECVar 0 (fun _ ↦ (1 : ℝ) / ((T : ℝ) * (m₁ : ℝ))) 0 0 0 := rfl
/-- Constant offset vector `a = (0, 1, -1, 0)` of the affine map `G(v) = P v + a`. -/
def mpecOffsetA (T m₁ m₂ : ℕ) : MPECConIdx T m₁ m₂ → ℝ :=
  Sum.elim (fun _ ↦ (0 : ℝ))
    (Sum.elim (fun _ ↦ (1 : ℝ)) (Sum.elim (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (0 : ℝ))))
lemma mpecOffsetA_def (T m₁ m₂ : ℕ) :
    mpecOffsetA T m₁ m₂ = Sum.elim (fun _ ↦ (0 : ℝ))
      (Sum.elim (fun _ ↦ (1 : ℝ)) (Sum.elim (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (0 : ℝ)))) := rfl
/-- Constraint matrix `Q = [0, I]` of the linear complementarity map `H(v) = Q v`. -/
def mpecMatrixQ (T m₁ m₂ : ℕ) : Matrix (MPECConIdx T m₁ m₂) (MPECColIdx T m₁ m₂) ℝ :=
  Matrix.of fun j k ↦ match k with
    | Sum.inl _ => 0
    | Sum.inr j' => if j = j' then 1 else 0
/-- General action of `mpecMatrixQ`: drops the `C` coordinate and selects coordinate `j`. -/
theorem mpecMatrixQ_mulVec (v : MPECVar T m₁ m₂) (j : MPECConIdx T m₁ m₂) :
    (mpecMatrixQ T m₁ m₂ *ᵥ v.ofLp) j = v.ofLp (Sum.inr j) := by
  have hsum : (mpecMatrixQ T m₁ m₂ *ᵥ v.ofLp) j =
      (∑ i : Fin 1, mpecMatrixQ T m₁ m₂ j (Sum.inl i) * v.ofLp (Sum.inl i)) +
        ∑ j' : MPECConIdx T m₁ m₂, mpecMatrixQ T m₁ m₂ j (Sum.inr j') * v.ofLp (Sum.inr j') :=
    Fintype.sum_sum_type _
  rw [hsum]; simp [mpecMatrixQ]

private lemma mulVec_eq_inner_row {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ) (j : ι)
    (v : EuclideanSpace ℝ κ) : (M *ᵥ v.ofLp) j = ⟪WithLp.toLp 2 (M j), v⟫_ℝ := by
  simp only [mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma gradient_inner_add_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (u : E) (c : ℝ) (v : E) :
    ∇ (fun y : E ↦ ⟪u, y⟫_ℝ + c) v = u := by
  have hf : HasFDerivAt (fun y : E ↦ ⟪u, y⟫_ℝ + c) (InnerProductSpace.toDual ℝ E u) v :=
    (InnerProductSpace.toDual ℝ E u).hasFDerivAt.add_const c
  rw [gradient, hf.fderiv, LinearIsometryEquiv.symm_apply_apply]

section SVCMPEC
variable (F : CrossValidationFolds T m₁ m₂ n)

/-- Constraint matrix `P` of the affine complementarity map `G(v) = P v + a`. -/
def mpecMatrixP : Matrix (MPECConIdx T m₁ m₂) (MPECColIdx T m₁ m₂) ℝ :=
  Matrix.of fun j k ↦ match j, k with
    | Sum.inl p, Sum.inr (Sum.inr (Sum.inl q)) => if p = q then 1 else 0
    | Sum.inl p, Sum.inr (Sum.inr (Sum.inr (Sum.inl q))) => (F.valMatrix * F.trainMatrixᵀ) p q
    | Sum.inr (Sum.inl p), Sum.inr (Sum.inl q) => if p = q then -1 else 0
    | Sum.inr (Sum.inr (Sum.inl p)), Sum.inr (Sum.inr (Sum.inr (Sum.inl q))) =>
        (F.trainMatrix * F.trainMatrixᵀ) p q
    | Sum.inr (Sum.inr (Sum.inl p)), Sum.inr (Sum.inr (Sum.inr (Sum.inr q))) =>
        if p = q then 1 else 0
    | Sum.inr (Sum.inr (Sum.inr _)), Sum.inl _ => 1
    | Sum.inr (Sum.inr (Sum.inr p)), Sum.inr (Sum.inr (Sum.inr (Sum.inl q))) =>
        if p = q then -1 else 0
    | _, _ => 0

/-- Action of `mpecMatrixP F` on the first constraint block: `(A Bᵀ α + z)_p`. -/
theorem mpecMatrixP_mulVec_part1 (v : MPECVar T m₁ m₂) (p : Fin T × Fin m₁) :
    (mpecMatrixP F *ᵥ v.ofLp) (Sum.inl p) =
      ((F.valMatrix * F.trainMatrixᵀ) *ᵥ varAlpha v) p + varZ v p := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, mpecMatrixP, Matrix.of_apply, zero_mul,
    Finset.sum_const_zero, zero_add, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, add_comm]
  rfl
/-- Action of `mpecMatrixP F` on the second constraint block: `-ζ_p`. -/
theorem mpecMatrixP_mulVec_part2 (v : MPECVar T m₁ m₂) (p : Fin T × Fin m₁) :
    (mpecMatrixP F *ᵥ v.ofLp) (Sum.inr (Sum.inl p)) = -varZeta v p := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, mpecMatrixP, Matrix.of_apply, zero_mul,
    Finset.sum_const_zero, zero_add, add_zero, ite_mul, neg_mul, one_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rfl
/-- Action of `mpecMatrixP F` on the third constraint block: `(B Bᵀ α)_p + ξ_p`. -/
theorem mpecMatrixP_mulVec_part3 (v : MPECVar T m₁ m₂) (p : Fin T × Fin m₂) :
    (mpecMatrixP F *ᵥ v.ofLp) (Sum.inr (Sum.inr (Sum.inl p))) =
      ((F.trainMatrix * F.trainMatrixᵀ) *ᵥ varAlpha v) p + varXi v p := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, mpecMatrixP, Matrix.of_apply, zero_mul,
    Finset.sum_const_zero, zero_add, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl
/-- Action of `mpecMatrixP F` on the fourth constraint block: `C - α_p`. -/
theorem mpecMatrixP_mulVec_part4 (v : MPECVar T m₁ m₂) (p : Fin T × Fin m₂) :
    (mpecMatrixP F *ᵥ v.ofLp) (Sum.inr (Sum.inr (Sum.inr p))) = varC v - varAlpha v p := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, mpecMatrixP, Matrix.of_apply, zero_mul,
    Finset.sum_const_zero, zero_add, add_zero, Fin.sum_univ_one, one_mul, ite_mul, neg_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_eq_add_neg]
  rfl

/-- The compact affine MPEC instance for bilevel $l_1$-loss SVC hyperparameter optimization. -/
noncomputable def svcMPEC : Complementarity.MPEC (MPECVar T m₁ m₂) (MPECConIdx T m₁ m₂) where
  obj v := ⟪mpecObjVec T m₁ m₂, v⟫_ℝ
  compG j v := (mpecMatrixP F *ᵥ v.ofLp) j + mpecOffsetA T m₁ m₂ j
  compH j v := (mpecMatrixQ T m₁ m₂ *ᵥ v.ofLp) j

/-- Explicit formula for the objective `(svcMPEC F).obj v`. -/
theorem svcMPEC_obj_eq (v : MPECVar T m₁ m₂) :
    (svcMPEC F).obj v = (1 / ((T : ℝ) * (m₁ : ℝ))) * ∑ p : Fin T × Fin m₁, varZeta v p := by
  simp only [svcMPEC, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
    mpecObjVec, packMPECVar, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, zero_add, add_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- First block of `(svcMPEC F).compG`: `(A Bᵀ α)_p + z_p`. -/
@[simp, grind =] theorem svcMPEC_compG_part1 (v : MPECVar T m₁ m₂) (p : Fin T × Fin m₁) :
    (svcMPEC F).compG (Sum.inl p) v =
      ((F.valMatrix * F.trainMatrixᵀ) *ᵥ varAlpha v) p + varZ v p := by
  simp [svcMPEC, mpecMatrixP_mulVec_part1, mpecOffsetA]
/-- Second block of `(svcMPEC F).compG`: `1 - ζ_p`. -/
@[simp, grind =] theorem svcMPEC_compG_part2 (v : MPECVar T m₁ m₂) (p : Fin T × Fin m₁) :
    (svcMPEC F).compG (Sum.inr (Sum.inl p)) v = 1 - varZeta v p := by
  simp [svcMPEC, mpecMatrixP_mulVec_part2, mpecOffsetA, sub_eq_add_neg, add_comm]
/-- Third block of `(svcMPEC F).compG`: `(B Bᵀ α)_p - 1 + ξ_p`. -/
@[simp, grind =] theorem svcMPEC_compG_part3 (v : MPECVar T m₁ m₂) (p : Fin T × Fin m₂) :
    (svcMPEC F).compG (Sum.inr (Sum.inr (Sum.inl p))) v =
      ((F.trainMatrix * F.trainMatrixᵀ) *ᵥ varAlpha v) p - 1 + varXi v p := by
  simp [svcMPEC, mpecMatrixP_mulVec_part3, mpecOffsetA]; ring
/-- Fourth block of `(svcMPEC F).compG`: `C - α_p`. -/
@[simp, grind =] theorem svcMPEC_compG_part4 (v : MPECVar T m₁ m₂) (p : Fin T × Fin m₂) :
    (svcMPEC F).compG (Sum.inr (Sum.inr (Sum.inr p))) v = varC v - varAlpha v p := by
  simp [svcMPEC, mpecMatrixP_mulVec_part4, mpecOffsetA]
/-- First block of `(svcMPEC F).compH`: `ζ_p`. -/
@[simp, grind =] theorem svcMPEC_compH_part1 (v : MPECVar T m₁ m₂) (p : Fin T × Fin m₁) :
    (svcMPEC F).compH (Sum.inl p) v = varZeta v p := mpecMatrixQ_mulVec v _
/-- Second block of `(svcMPEC F).compH`: `z_p`. -/
@[simp, grind =] theorem svcMPEC_compH_part2 (v : MPECVar T m₁ m₂) (p : Fin T × Fin m₁) :
    (svcMPEC F).compH (Sum.inr (Sum.inl p)) v = varZ v p := mpecMatrixQ_mulVec v _
/-- Third block of `(svcMPEC F).compH`: `α_p`. -/
@[simp, grind =] theorem svcMPEC_compH_part3 (v : MPECVar T m₁ m₂) (p : Fin T × Fin m₂) :
    (svcMPEC F).compH (Sum.inr (Sum.inr (Sum.inl p))) v = varAlpha v p := mpecMatrixQ_mulVec v _
/-- Fourth block of `(svcMPEC F).compH`: `ξ_p`. -/
@[simp, grind =] theorem svcMPEC_compH_part4 (v : MPECVar T m₁ m₂) (p : Fin T × Fin m₂) :
    (svcMPEC F).compH (Sum.inr (Sum.inr (Sum.inr p))) v = varXi v p := mpecMatrixQ_mulVec v _

/-- The compact SVC MPEC is affine. -/
theorem svcMPEC_isAffine : (svcMPEC F).IsAffine :=
  ⟨⟨InnerProductSpace.toDual ℝ _ (mpecObjVec T m₁ m₂), 0, funext fun v ↦ by simp [svcMPEC]⟩,
    fun j ↦ ⟨InnerProductSpace.toDual ℝ _ (WithLp.toLp 2 (mpecMatrixP F j)), mpecOffsetA T m₁ m₂ j,
      funext fun v ↦ by simp [svcMPEC, mulVec_eq_inner_row]⟩,
    fun j ↦ ⟨InnerProductSpace.toDual ℝ _ (WithLp.toLp 2 (mpecMatrixQ T m₁ m₂ j)), 0,
      funext fun v ↦ by simp [svcMPEC, mulVec_eq_inner_row]⟩⟩
/-- Exact gradient of the SVC MPEC objective: `∇ F(v) = M`. -/
theorem gradient_svcMPEC_obj (v : MPECVar T m₁ m₂) : ∇ (svcMPEC F).obj v = mpecObjVec T m₁ m₂ := by
  rw [show (svcMPEC F).obj = fun y ↦ ⟪mpecObjVec T m₁ m₂, y⟫_ℝ + 0 from
    funext fun _ ↦ by simp [svcMPEC], gradient_inner_add_const]
/-- Exact gradient of `(svcMPEC F).compG j`: the `j`-th row of `mpecMatrixP F`. -/
theorem gradient_svcMPEC_compG (j : MPECConIdx T m₁ m₂) (v : MPECVar T m₁ m₂) :
    ∇ ((svcMPEC F).compG j) v = WithLp.toLp 2 (mpecMatrixP F j) := by
  rw [show (svcMPEC F).compG j = fun y ↦ ⟪WithLp.toLp 2 (mpecMatrixP F j), y⟫_ℝ +
    mpecOffsetA T m₁ m₂ j from funext fun y ↦ by simp [svcMPEC, mulVec_eq_inner_row],
    gradient_inner_add_const]
/-- Exact gradient of `(svcMPEC F).compH j`: the `j`-th row of `mpecMatrixQ T m₁ m₂`. -/
theorem gradient_svcMPEC_compH (j : MPECConIdx T m₁ m₂) (v : MPECVar T m₁ m₂) :
    ∇ ((svcMPEC F).compH j) v = WithLp.toLp 2 (mpecMatrixQ T m₁ m₂ j) := by
  rw [show (svcMPEC F).compH j = fun y ↦ ⟪WithLp.toLp 2 (mpecMatrixQ T m₁ m₂ j), y⟫_ℝ + 0 from
    funext fun y ↦ by simp [svcMPEC, mulVec_eq_inner_row], gradient_inner_add_const]

/-- Feasibility of `svcMPEC F` is equivalent to the coupled upper-level LP KKT system and
stacked reduced lower-level KKT system. -/
theorem svcMPEC_isFeasible_iff (v : MPECVar T m₁ m₂) :
    (svcMPEC F).IsFeasible v ↔
      IsUpperLPKKT ((F.valMatrix * F.trainMatrixᵀ) *ᵥ varAlpha v) (varZeta v) (varZ v) ∧
        IsReducedLowerKKT F.trainMatrix (varC v) (varAlpha v) (varXi v) := by
  rw [Complementarity.MPEC.isFeasible_iff, Sum.forall, Sum.forall, Sum.forall]
  simp only [svcMPEC_compG_part1, svcMPEC_compG_part2, svcMPEC_compG_part3, svcMPEC_compG_part4,
    svcMPEC_compH_part1, svcMPEC_compH_part2, svcMPEC_compH_part3, svcMPEC_compH_part4,
    isUpperLPKKT_iff, isReducedLowerKKT_iff]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦
      ⟨⟨fun p ↦ ⟨(h1 p).2.1, (h1 p).1, by rw [mul_comm]; exact (h1 p).2.2⟩,
        fun p ↦ ⟨(h2 p).2.1, (h2 p).1, by rw [mul_comm]; exact (h2 p).2.2⟩⟩,
       ⟨fun p ↦ ⟨(h3 p).2.1, (h3 p).1, by rw [mul_comm]; exact (h3 p).2.2⟩,
        fun p ↦ ⟨(h4 p).2.1, (h4 p).1, by rw [mul_comm]; exact (h4 p).2.2⟩⟩⟩,
    fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦
      ⟨fun p ↦ ⟨(h1 p).2.1, (h1 p).1, by rw [mul_comm]; exact (h1 p).2.2⟩,
       fun p ↦ ⟨(h2 p).2.1, (h2 p).1, by rw [mul_comm]; exact (h2 p).2.2⟩,
       fun p ↦ ⟨(h3 p).2.1, (h3 p).1, by rw [mul_comm]; exact (h3 p).2.2⟩,
       fun p ↦ ⟨(h4 p).2.1, (h4 p).1, by rw [mul_comm]; exact (h4 p).2.2⟩⟩⟩
/-- Foldwise decomposition of `(svcMPEC F).IsFeasible v`. -/
theorem svcMPEC_isFeasible_iff_foldwise (v : MPECVar T m₁ m₂) :
    (svcMPEC F).IsFeasible v ↔
      ∀ t : Fin T,
        IsUpperLPKKT ((F.foldValMatrix t * (F.foldTrainMatrix t)ᵀ) *ᵥ fun j ↦ varAlpha v (t, j))
          (fun i ↦ varZeta v (t, i)) (fun i ↦ varZ v (t, i)) ∧
        IsReducedLowerKKT (F.foldTrainMatrix t) (varC v)
          (fun j ↦ varAlpha v (t, j)) (fun j ↦ varXi v (t, j)) := by
  rw [svcMPEC_isFeasible_iff, isReducedLowerKKT_trainMatrix_iff]
  simp only [isUpperLPKKT_iff, Prod.forall, F.valMatrix_mul_trainMatrix_transpose_mulVec]
  exact ⟨fun ⟨⟨h1, h2⟩, hred⟩ t ↦ ⟨⟨h1 t, h2 t⟩, hred t⟩,
    fun h ↦ ⟨⟨fun t ↦ (h t).1.1, fun t ↦ (h t).1.2⟩, fun t ↦ (h t).2⟩⟩
/-- When `0 < T` and `0 < m₂`, MPEC feasibility automatically implies `0 ≤ varC v`. -/
theorem svcMPEC_isFeasible_nonneg_varC (hT : 0 < T) (hm₂ : 0 < m₂) {v : MPECVar T m₁ m₂}
    (hv : (svcMPEC F).IsFeasible v) : 0 ≤ varC v := by
  have : Nonempty (Fin T × Fin m₂) := ⟨(⟨0, hT⟩, ⟨0, hm₂⟩)⟩
  exact ((svcMPEC_isFeasible_iff F v).mp hv).2.nonneg_C
/-- When `0 < T` and `0 < m₂`, appending `0 ≤ varC v` to the foldwise MPEC is equivalent to
`(svcMPEC F).IsFeasible v`. -/
theorem svcMPEC_isFeasible_iff_nonneg_varC_and_foldwise (hT : 0 < T) (hm₂ : 0 < m₂)
    (v : MPECVar T m₁ m₂) :
    (svcMPEC F).IsFeasible v ↔
      0 ≤ varC v ∧
        ∀ t : Fin T,
          IsUpperLPKKT ((F.foldValMatrix t * (F.foldTrainMatrix t)ᵀ) *ᵥ fun j ↦ varAlpha v (t, j))
            (fun i ↦ varZeta v (t, i)) (fun i ↦ varZ v (t, i)) ∧
          IsReducedLowerKKT (F.foldTrainMatrix t) (varC v)
            (fun j ↦ varAlpha v (t, j)) (fun j ↦ varXi v (t, j)) :=
  ⟨fun hv ↦ ⟨svcMPEC_isFeasible_nonneg_varC F hT hm₂ hv,
      (svcMPEC_isFeasible_iff_foldwise F v).mp hv⟩,
    fun h ↦ (svcMPEC_isFeasible_iff_foldwise F v).mpr h.2⟩
/-- Every feasible point `v` of `svcMPEC F` (with `0 < T`, `0 < m₂`) induces a bilevel-feasible
pair `(varC v, w)` whose cross-validation error is bounded above by `(svcMPEC F).obj v`. -/
theorem bilevel_of_svcMPEC_isFeasible (hT : 0 < T) (hm₂ : 0 < m₂) {v : MPECVar T m₁ m₂}
    (hv : (svcMPEC F).IsFeasible v) :
    let w : Fin T → EuclideanSpace ℝ (Fin n) :=
      fun t ↦ WithLp.toLp 2 ((F.foldTrainMatrix t)ᵀ *ᵥ fun j ↦ varAlpha v (t, j))
    IsBilevelFeasible F (varC v) w ∧ cvError F w ≤ (svcMPEC F).obj v := by
  intro w
  have hw : (stackWeights w).ofLp = F.trainMatrixᵀ *ᵥ varAlpha v :=
    (stackWeights_eq_trainMatrix_transpose_mulVec_iff F w (varAlpha v)).mpr fun _ ↦ rfl
  refine ⟨(isBilevelFeasible_iff_exists_reducedLowerKKT_of_pos F hT hm₂ (varC v) w).mpr
    ⟨varAlpha v, varXi v, hw, ((svcMPEC_isFeasible_iff F v).mp hv).2⟩, ?_⟩
  rw [cvError_def, svcMPEC_obj_eq, Fintype.sum_prod_type, ← Finset.mul_sum, ← mul_assoc,
    one_div_mul_one_div]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (by positivity)
  have hopt := (isUpperLPOpt_iff_exists_isUpperLPKKT _ _).mpr
    ⟨fun i ↦ varZ v (t, i), ((svcMPEC_isFeasible_iff_foldwise F v).mp hv t).1⟩
  simpa only [cvMisclassificationCount_def, w, mulVec_mulVec] using
    l0Norm_posPart_neg_le_sum_of_isUpperLPOpt hopt
/-- Every bilevel-feasible pair `(C, w)` lifts to a feasible point `v` of `svcMPEC F` with
`varC v = C` and exact objective equality `(svcMPEC F).obj v = cvError F w`. -/
theorem exists_svcMPEC_isFeasible_of_isBilevelFeasible {C : ℝ}
    {w : Fin T → EuclideanSpace ℝ (Fin n)} (hbi : IsBilevelFeasible F C w) :
    ∃ v : MPECVar T m₁ m₂, varC v = C ∧ (svcMPEC F).IsFeasible v ∧
      (svcMPEC F).obj v = cvError F w := by
  obtain ⟨_, α, ξ, hw, hred⟩ := (isBilevelFeasible_iff_exists_reducedLowerKKT F C w).mp hbi
  let s : Fin T × Fin m₁ → ℝ := (F.valMatrix * F.trainMatrixᵀ) *ᵥ α
  obtain ⟨z, hz⟩ := (isUpperLPOpt_iff_exists_isUpperLPKKT s (upperLPIndicator s)).mp
    (isUpperLPOpt_upperLPIndicator s)
  let v : MPECVar T m₁ m₂ := packMPECVar C (upperLPIndicator s) z α ξ
  refine ⟨v, rfl, (svcMPEC_isFeasible_iff F v).mpr ⟨hz, hred⟩, ?_⟩
  rw [svcMPEC_obj_eq, cvError_def, ← Finset.mul_sum, ← mul_assoc, one_div_mul_one_div]
  congr 1; change (∑ p : Fin T × Fin m₁, upperLPIndicator s p) = _; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hs : ∀ i : Fin m₁, s (t, i) = (F.foldValMatrix t *ᵥ (w t).ofLp) i := fun i ↦
    (foldValMatrix_mulVec_eq_valMatrix_mul_trainMatrix_transpose F hw t i).symm
  rw [cvMisclassificationCount_def]
  simpa only [hs, upperLPIndicator] using
    sum_eq_l0Norm_posPart_neg (fun i : Fin m₁ ↦ (F.foldValMatrix t *ᵥ (w t).ofLp) i)

end SVCMPEC
end CompactMPEC

/-! ### 4. Validation Index Sets and Validation Point Classification -/

section ValidationIndexSets
variable {T m₁ m₂ n : ℕ} (F : CrossValidationFolds T m₁ m₂ n)

/-- Validation complementarity residual `(A Bᵀ α)_p + z_p` at validation index `p`. -/
def valResidual (α : Fin T × Fin m₂ → ℝ) (z : Fin T × Fin m₁ → ℝ) (p : Fin T × Fin m₁) : ℝ :=
  ((F.valMatrix * F.trainMatrixᵀ) *ᵥ α) p + z p
lemma valResidual_def (α : Fin T × Fin m₂ → ℝ) (z : Fin T × Fin m₁ → ℝ) (p : Fin T × Fin m₁) :
    valResidual F α z p = ((F.valMatrix * F.trainMatrixᵀ) *ᵥ α) p + z p := rfl
/-- Under `stackWeights w = Bᵀ α`, the validation residual equals `y_p ⟪w_{p.1}, x_p⟫ + z_p`. -/
theorem valResidual_eq_score {w : Fin T → EuclideanSpace ℝ (Fin n)} {α : Fin T × Fin m₂ → ℝ}
    (z : Fin T × Fin m₁ → ℝ) (hw : (stackWeights w).ofLp = F.trainMatrixᵀ *ᵥ α)
    (p : Fin T × Fin m₁) : valResidual F α z p =
      (F.valSample p.1 p.2).2 * ⟪w p.1, (F.valSample p.1 p.2).1⟫_ℝ + z p := by
  rw [valResidual_def, ← foldValMatrix_mulVec_eq_valMatrix_mul_trainMatrix_transpose F hw,
    F.foldValMatrix_mulVec]

/-- Validation index set $\Psi_1$: `0 ≤ ζ_p < 1`, residual `0`, `z_p = 0`. -/
def psi1 (ζ z : Fin T × Fin m₁ → ℝ) (α : Fin T × Fin m₂ → ℝ) : Set (Fin T × Fin m₁) :=
  {p | 0 ≤ ζ p ∧ ζ p < 1 ∧ valResidual F α z p = 0 ∧ z p = 0}
/-- Zero-multiplier subset $\Psi_1^0$ of $\Psi_1$: `ζ_p = 0`, residual `0`, `z_p = 0`. -/
def psi1Zero (ζ z : Fin T × Fin m₁ → ℝ) (α : Fin T × Fin m₂ → ℝ) : Set (Fin T × Fin m₁) :=
  {p | ζ p = 0 ∧ valResidual F α z p = 0 ∧ z p = 0}
/-- Interior subset $\Psi_1^+$ of $\Psi_1$: `0 < ζ_p < 1`, residual `0`, `z_p = 0`. -/
def psi1Pos (ζ z : Fin T × Fin m₁ → ℝ) (α : Fin T × Fin m₂ → ℝ) : Set (Fin T × Fin m₁) :=
  {p | 0 < ζ p ∧ ζ p < 1 ∧ valResidual F α z p = 0 ∧ z p = 0}
/-- Boundary hyperplane index set $\Psi_1^1$: `ζ_p = 1`, residual `0`, `z_p = 0`. -/
def psi1One (ζ z : Fin T × Fin m₁ → ℝ) (α : Fin T × Fin m₂ → ℝ) : Set (Fin T × Fin m₁) :=
  {p | ζ p = 1 ∧ valResidual F α z p = 0 ∧ z p = 0}
/-- Validation index set $\Psi_2$: `ζ_p = 0`, residual `> 0`, `z_p = 0`. -/
def psi2 (ζ z : Fin T × Fin m₁ → ℝ) (α : Fin T × Fin m₂ → ℝ) : Set (Fin T × Fin m₁) :=
  {p | ζ p = 0 ∧ 0 < valResidual F α z p ∧ z p = 0}
/-- Validation index set $\Psi_3$: `ζ_p = 1`, residual `0`, `0 < z_p`. -/
def psi3 (ζ z : Fin T × Fin m₁ → ℝ) (α : Fin T × Fin m₂ → ℝ) : Set (Fin T × Fin m₁) :=
  {p | ζ p = 1 ∧ valResidual F α z p = 0 ∧ 0 < z p}

section PsiAPI
variable {F} {ζ z : Fin T × Fin m₁ → ℝ} {α : Fin T × Fin m₂ → ℝ} {p : Fin T × Fin m₁}
@[simp, grind =] lemma mem_psi1_iff :
    p ∈ psi1 F ζ z α ↔ 0 ≤ ζ p ∧ ζ p < 1 ∧ valResidual F α z p = 0 ∧ z p = 0 := Iff.rfl
@[simp, grind =] lemma mem_psi1Zero_iff :
    p ∈ psi1Zero F ζ z α ↔ ζ p = 0 ∧ valResidual F α z p = 0 ∧ z p = 0 := Iff.rfl
@[simp, grind =] lemma mem_psi1Pos_iff :
    p ∈ psi1Pos F ζ z α ↔ 0 < ζ p ∧ ζ p < 1 ∧ valResidual F α z p = 0 ∧ z p = 0 := Iff.rfl
@[simp, grind =] lemma mem_psi1One_iff :
    p ∈ psi1One F ζ z α ↔ ζ p = 1 ∧ valResidual F α z p = 0 ∧ z p = 0 := Iff.rfl
@[simp, grind =] lemma mem_psi2_iff :
    p ∈ psi2 F ζ z α ↔ ζ p = 0 ∧ 0 < valResidual F α z p ∧ z p = 0 := Iff.rfl
@[simp, grind =] lemma mem_psi3_iff :
    p ∈ psi3 F ζ z α ↔ ζ p = 1 ∧ valResidual F α z p = 0 ∧ 0 < z p := Iff.rfl
end PsiAPI

/-- `psi1` decomposes as the union of `psi1Zero` and `psi1Pos`. -/
theorem psi1_eq_union (ζ z : Fin T × Fin m₁ → ℝ) (α : Fin T × Fin m₂ → ℝ) :
    psi1 F ζ z α = psi1Zero F ζ z α ∪ psi1Pos F ζ z α := by
  ext p; simp only [Set.mem_union, mem_psi1_iff, mem_psi1Zero_iff, mem_psi1Pos_iff]
  refine ⟨fun ⟨hnn, hlt, hr, hz⟩ ↦ hnn.eq_or_lt.elim (fun h ↦ Or.inl ⟨h.symm, hr, hz⟩)
      fun h ↦ Or.inr ⟨h, hlt, hr, hz⟩,
    fun h ↦ h.elim (fun ⟨h0, hr, hz⟩ ↦ ⟨by linarith, by linarith, hr, hz⟩)
      fun ⟨hpos, hlt, hr, hz⟩ ↦ ⟨hpos.le, hlt, hr, hz⟩⟩
/-- Pairwise disjointness among `psi1Zero`, `psi1Pos`, `psi1One`, `psi2`, and `psi3`. -/
theorem psi_pairwiseDisjoint (ζ z : Fin T × Fin m₁ → ℝ) (α : Fin T × Fin m₂ → ℝ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin 5))
      ![psi1Zero F ζ z α, psi1Pos F ζ z α, psi1One F ζ z α, psi2 F ζ z α, psi3 F ζ z α] := by
  intro i _ j _ hij; refine Set.disjoint_left.2 fun p hi hj ↦ ?_
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp at hi hj; linarith)
/-- Pairwise disjointness among `psi1`, `psi1One`, `psi2`, and `psi3`. -/
theorem psi_coarse_pairwiseDisjoint (ζ z : Fin T × Fin m₁ → ℝ) (α : Fin T × Fin m₂ → ℝ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin 4))
      ![psi1 F ζ z α, psi1One F ζ z α, psi2 F ζ z α, psi3 F ζ z α] := by
  intro i _ j _ hij; refine Set.disjoint_left.2 fun p hi hj ↦ ?_
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp at hi hj; linarith)
/-- Under the upper-level LP KKT conditions, every validation index falls into `psi1Zero`,
`psi1Pos`, `psi1One`, `psi2`, or `psi3`. -/
theorem mem_psi_cases {ζ z : Fin T × Fin m₁ → ℝ} {α : Fin T × Fin m₂ → ℝ}
    (hkkt : IsUpperLPKKT ((F.valMatrix * F.trainMatrixᵀ) *ᵥ α) ζ z) (p : Fin T × Fin m₁) :
    p ∈ psi1Zero F ζ z α ∨ p ∈ psi1Pos F ζ z α ∨ p ∈ psi1One F ζ z α ∨
      p ∈ psi2 F ζ z α ∨ p ∈ psi3 F ζ z α := by
  obtain ⟨hζ_nn, hr_nn, hζr⟩ := hkkt.1 p; obtain ⟨hz_nn, h1ζ_nn, hz1ζ⟩ := hkkt.2 p
  change 0 ≤ valResidual F α z p at hr_nn; change ζ p * valResidual F α z p = 0 at hζr
  rcases hz_nn.eq_or_lt with hz0 | hzpos
  · rcases hζ_nn.eq_or_lt with hζ0 | hζpos
    · rcases hr_nn.eq_or_lt with hr0 | hrpos
      · exact Or.inl ⟨hζ0.symm, hr0.symm, hz0.symm⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hζ0.symm, hrpos, hz0.symm⟩)))
    · have hr0 : valResidual F α z p = 0 := (mul_eq_zero.1 hζr).resolve_left hζpos.ne'
      rcases lt_or_eq_of_le (by linarith : ζ p ≤ 1) with hlt | heq
      · exact Or.inr (Or.inl ⟨hζpos, hlt, hr0, hz0.symm⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨heq, hr0, hz0.symm⟩))
  · have hζ1 : ζ p = 1 := by linarith [(mul_eq_zero.1 hz1ζ).resolve_left hzpos.ne']
    have hr0 : valResidual F α z p = 0 :=
      (mul_eq_zero.1 hζr).resolve_left (by rw [hζ1]; exact one_ne_zero)
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hζ1, hr0, hzpos⟩)))
/-- Exact five-set partition of all validation indices under the upper-level LP KKT conditions. -/
theorem psi_partition {ζ z : Fin T × Fin m₁ → ℝ} {α : Fin T × Fin m₂ → ℝ}
    (hkkt : IsUpperLPKKT ((F.valMatrix * F.trainMatrixᵀ) *ᵥ α) ζ z) :
    psi1Zero F ζ z α ∪ psi1Pos F ζ z α ∪ psi1One F ζ z α ∪
      psi2 F ζ z α ∪ psi3 F ζ z α = Set.univ := by
  ext p; simp only [Set.mem_union, Set.mem_univ, iff_true]
  rcases mem_psi_cases F hkkt p with h | h | h | h | h
  · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h
/-- Coarse four-set partition `psi1 ∪ psi1One ∪ psi2 ∪ psi3 = Set.univ`. -/
theorem psi_partition_coarse {ζ z : Fin T × Fin m₁ → ℝ} {α : Fin T × Fin m₂ → ℝ}
    (hkkt : IsUpperLPKKT ((F.valMatrix * F.trainMatrixᵀ) *ᵥ α) ζ z) :
    psi1 F ζ z α ∪ psi1One F ζ z α ∪ psi2 F ζ z α ∪ psi3 F ζ z α = Set.univ := by
  rw [psi1_eq_union, psi_partition F hkkt]

/-- Validation points in `psi1` lie on the separating hyperplane and are correctly classified. -/
theorem val_index_classification_a {w : Fin T → EuclideanSpace ℝ (Fin n)}
    {ζ z : Fin T × Fin m₁ → ℝ} {α : Fin T × Fin m₂ → ℝ}
    (hw : (stackWeights w).ofLp = F.trainMatrixᵀ *ᵥ α) {p : Fin T × Fin m₁}
    (hp : p ∈ psi1 F ζ z α) :
    OnSeparatingHyperplane (w p.1) (F.valSample p.1 p.2).1 ∧
      IsCorrectlyClassified (w p.1) (F.valSample p.1 p.2).1 (F.valSample p.1 p.2).2 := by
  have hres := valResidual_eq_score F z hw p; obtain ⟨_, _, hr, hz⟩ := hp
  exact (validation_point_signed_classification (w p.1) (F.valSample p.1 p.2).1
    (F.valSample_isBinaryLabel p.1 p.2)).2.1.mp (by linarith)
/-- Validation points in `psi2` lie strictly on the correctly classified side of the separating
hyperplane and are correctly classified. -/
theorem val_index_classification_b {w : Fin T → EuclideanSpace ℝ (Fin n)}
    {ζ z : Fin T × Fin m₁ → ℝ} {α : Fin T × Fin m₂ → ℝ}
    (hw : (stackWeights w).ofLp = F.trainMatrixᵀ *ᵥ α) {p : Fin T × Fin m₁}
    (hp : p ∈ psi2 F ζ z α) :
    OnCorrectSide (w p.1) (F.valSample p.1 p.2).1 (F.valSample p.1 p.2).2 ∧
      IsCorrectlyClassified (w p.1) (F.valSample p.1 p.2).1 (F.valSample p.1 p.2).2 := by
  have hres := valResidual_eq_score F z hw p; obtain ⟨_, hr, hz⟩ := hp
  exact (validation_point_signed_classification (w p.1) (F.valSample p.1 p.2).1
    (F.valSample_isBinaryLabel p.1 p.2)).2.2.mp (by linarith)
/-- Validation points in `psi3` lie on the misclassified side of the separating hyperplane and are
misclassified. -/
theorem val_index_classification_c {w : Fin T → EuclideanSpace ℝ (Fin n)}
    {ζ z : Fin T × Fin m₁ → ℝ} {α : Fin T × Fin m₂ → ℝ}
    (hw : (stackWeights w).ofLp = F.trainMatrixᵀ *ᵥ α) {p : Fin T × Fin m₁}
    (hp : p ∈ psi3 F ζ z α) :
    OnMisclassifiedSide (w p.1) (F.valSample p.1 p.2).1 (F.valSample p.1 p.2).2 ∧
      IsMisclassified (w p.1) (F.valSample p.1 p.2).1 (F.valSample p.1 p.2).2 := by
  have hres := valResidual_eq_score F z hw p; obtain ⟨_, hr, hz⟩ := hp
  exact (validation_point_signed_classification (w p.1) (F.valSample p.1 p.2).1
    (F.valSample_isBinaryLabel p.1 p.2)).1.mp (by linarith)
/-- Validation points in the boundary set `psi1One` lie on the separating hyperplane and are
correctly classified. -/
theorem val_index_classification_psi1One {w : Fin T → EuclideanSpace ℝ (Fin n)}
    {ζ z : Fin T × Fin m₁ → ℝ} {α : Fin T × Fin m₂ → ℝ}
    (hw : (stackWeights w).ofLp = F.trainMatrixᵀ *ᵥ α) {p : Fin T × Fin m₁}
    (hp : p ∈ psi1One F ζ z α) :
    OnSeparatingHyperplane (w p.1) (F.valSample p.1 p.2).1 ∧
      IsCorrectlyClassified (w p.1) (F.valSample p.1 p.2).1 (F.valSample p.1 p.2).2 := by
  have hres := valResidual_eq_score F z hw p; obtain ⟨_, hr, hz⟩ := hp
  exact (validation_point_signed_classification (w p.1) (F.valSample p.1 p.2).1
    (F.valSample_isBinaryLabel p.1 p.2)).2.1.mp (by linarith)
/-- Combined three-part geometric classification across `psi1`, `psi2`, and `psi3`. -/
theorem val_index_classification {w : Fin T → EuclideanSpace ℝ (Fin n)}
    {ζ z : Fin T × Fin m₁ → ℝ} {α : Fin T × Fin m₂ → ℝ}
    (hw : (stackWeights w).ofLp = F.trainMatrixᵀ *ᵥ α) (p : Fin T × Fin m₁) :
    (p ∈ psi1 F ζ z α →
      OnSeparatingHyperplane (w p.1) (F.valSample p.1 p.2).1 ∧
        IsCorrectlyClassified (w p.1) (F.valSample p.1 p.2).1 (F.valSample p.1 p.2).2) ∧
    (p ∈ psi2 F ζ z α →
      OnCorrectSide (w p.1) (F.valSample p.1 p.2).1 (F.valSample p.1 p.2).2 ∧
        IsCorrectlyClassified (w p.1) (F.valSample p.1 p.2).1 (F.valSample p.1 p.2).2) ∧
    (p ∈ psi3 F ζ z α →
      OnMisclassifiedSide (w p.1) (F.valSample p.1 p.2).1 (F.valSample p.1 p.2).2 ∧
        IsMisclassified (w p.1) (F.valSample p.1 p.2).1 (F.valSample p.1 p.2).2) :=
  ⟨val_index_classification_a F hw, val_index_classification_b F hw,
    val_index_classification_c F hw⟩

end ValidationIndexSets

/-! ### 5. Constraint Violation, Scholtes Relaxation, Stationarity, and Evaluation -/

section ScholtesAndEvaluation
section MPECScholtes
variable {T m₁ m₂ n : ℕ} (F : CrossValidationFolds T m₁ m₂ n)

/-- Maximum complementarity constraint violation `‖min (G v) (H v)‖_∞` of the SVC MPEC. -/
noncomputable def constraintViolation (v : MPECVar T m₁ m₂) : ℝ :=
  ‖fun j : MPECConIdx T m₁ m₂ ↦ min ((svcMPEC F).compG j v) ((svcMPEC F).compH j v)‖
lemma constraintViolation_def (v : MPECVar T m₁ m₂) :
    constraintViolation F v =
      ‖fun j : MPECConIdx T m₁ m₂ ↦ min ((svcMPEC F).compG j v) ((svcMPEC F).compH j v)‖ := rfl
/-- The constraint violation is always nonnegative. -/
theorem constraintViolation_nonneg (v : MPECVar T m₁ m₂) : 0 ≤ constraintViolation F v :=
  norm_nonneg _
/-- The constraint violation vanishes if and only if `v` is feasible for `svcMPEC F`. -/
theorem constraintViolation_eq_zero_iff (v : MPECVar T m₁ m₂) :
    constraintViolation F v = 0 ↔ (svcMPEC F).IsFeasible v := by
  rw [constraintViolation_def, norm_eq_zero, funext_iff, (svcMPEC F).isFeasible_iff_min_eq_zero]
  rfl

/-- Scholtes global relaxation nonlinear program associated with `svcMPEC F` at parameter `t`. -/
noncomputable def svcScholtesNLP (t : ℝ) :
    Optimization.NonlinearProgram (MPECVar T m₁ m₂) Empty
      (MPECConIdx T m₁ m₂ ⊕ MPECConIdx T m₁ m₂ ⊕ MPECConIdx T m₁ m₂) :=
  (svcMPEC F).scholtesNLP t
lemma svcScholtesNLP_def (t : ℝ) : svcScholtesNLP F t = (svcMPEC F).scholtesNLP t := rfl
/-- Feasibility characterization of the Scholtes relaxation `svcScholtesNLP F t`. -/
theorem isFeasible_svcScholtesNLP_iff (t : ℝ) (v : MPECVar T m₁ m₂) :
    (svcScholtesNLP F t).IsFeasible v ↔
      ∀ j, 0 ≤ (svcMPEC F).compG j v ∧ 0 ≤ (svcMPEC F).compH j v ∧
        (svcMPEC F).compG j v * (svcMPEC F).compH j v ≤ t :=
  (svcMPEC F).isFeasible_scholtesNLP_iff t v

/-- Clarke stationarity (C-stationarity) of the compact SVC MPEC at `v`. -/
def IsSVCCStationary (v : MPECVar T m₁ m₂) : Prop := (svcMPEC F).IsCStationary v
lemma isSVCCStationary_def (v : MPECVar T m₁ m₂) :
    IsSVCCStationary F v = (svcMPEC F).IsCStationary v := rfl
@[simp, grind =] lemma isSVCCStationary_iff (v : MPECVar T m₁ m₂) :
    IsSVCCStationary F v ↔ (svcMPEC F).IsCStationary v := Iff.rfl
/-- Gradient characterization of `IsSVCCStationary`. -/
theorem isSVCCStationary_iff_gradient (v : MPECVar T m₁ m₂) :
    IsSVCCStationary F v ↔
      (svcMPEC F).IsFeasible v ∧
        ∃ (γ ν : MPECConIdx T m₁ m₂ → ℝ),
          ∇ (svcMPEC F).obj v - (∑ i, γ i • ∇ ((svcMPEC F).compG i) v) -
            (∑ i, ν i • ∇ ((svcMPEC F).compH i) v) = 0 ∧
          (∀ i ∈ (svcMPEC F).indexH v, γ i = 0) ∧
          (∀ i ∈ (svcMPEC F).indexG v, ν i = 0) ∧
          (∀ i ∈ (svcMPEC F).indexGH v, 0 ≤ γ i * ν i) :=
  (svcMPEC F).isCStationary_iff_gradient v

/-- MPEC Mangasarian–Fromovitz constraint qualification (MPEC-MFCQ) for `svcMPEC F` at `v`. -/
def HasSVCMPECMFCQ (v : MPECVar T m₁ m₂) : Prop := (svcMPEC F).HasMPECMFCQ v
lemma hasSVCMPECMFCQ_def (v : MPECVar T m₁ m₂) :
    HasSVCMPECMFCQ F v = (svcMPEC F).HasMPECMFCQ v := rfl
@[simp, grind =] lemma hasSVCMPECMFCQ_iff (v : MPECVar T m₁ m₂) :
    HasSVCMPECMFCQ F v ↔ (svcMPEC F).HasMPECMFCQ v := Iff.rfl
/-- Gradient positive-linear independence characterization of `HasSVCMPECMFCQ`. -/
theorem hasSVCMPECMFCQ_iff_gradient (v : MPECVar T m₁ m₂) :
    HasSVCMPECMFCQ F v ↔
      (svcMPEC F).IsFeasible v ∧
        ∀ (δ β : MPECConIdx T m₁ m₂ → ℝ), (∀ i, 0 ≤ δ i) → (∀ i, 0 ≤ β i) →
          (∀ i, i ∉ (svcMPEC F).indexG v ∪ (svcMPEC F).indexGH v → δ i = 0) →
          (∀ i, i ∉ (svcMPEC F).indexH v ∪ (svcMPEC F).indexGH v → β i = 0) →
          (∑ i, δ i • ∇ ((svcMPEC F).compG i) v) +
            (∑ i, β i • ∇ ((svcMPEC F).compH i) v) = 0 →
          (∀ i, δ i = 0) ∧ (∀ i, β i = 0) :=
  (svcMPEC F).hasMPECMFCQ_iff_gradient v
/-- Explicit matrix-row positive-linear independence characterization of `HasSVCMPECMFCQ`. -/
theorem hasSVCMPECMFCQ_iff_rows (v : MPECVar T m₁ m₂) :
    HasSVCMPECMFCQ F v ↔
      (svcMPEC F).IsFeasible v ∧
        ∀ (δ β : MPECConIdx T m₁ m₂ → ℝ), (∀ i, 0 ≤ δ i) → (∀ i, 0 ≤ β i) →
          (∀ i, i ∉ (svcMPEC F).indexG v ∪ (svcMPEC F).indexGH v → δ i = 0) →
          (∀ i, i ∉ (svcMPEC F).indexH v ∪ (svcMPEC F).indexGH v → β i = 0) →
          (∑ i, δ i • WithLp.toLp 2 (mpecMatrixP F i)) +
            (∑ i, β i • WithLp.toLp 2 (mpecMatrixQ T m₁ m₂ i)) = 0 →
          (∀ i, δ i = 0) ∧ (∀ i, β i = 0) := by
  simpa only [gradient_svcMPEC_compG, gradient_svcMPEC_compH] using
    hasSVCMPECMFCQ_iff_gradient F v

/-- Local persistence of standard MFCQ for `svcScholtesNLP F t` in a neighborhood of any point
satisfying `HasSVCMPECMFCQ F v`. -/
theorem svc_exists_nhds_hasMFCQ_scholtesNLP {v : MPECVar T m₁ m₂} (hmfcq : HasSVCMPECMFCQ F v) :
    ∃ N ∈ 𝓝 v, ∃ tBar : ℝ, 0 < tBar ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) tBar, ∀ y ∈ N,
        (svcScholtesNLP F t).IsFeasible y → (svcScholtesNLP F t).HasMFCQ y :=
  (svcMPEC F).exists_nhds_hasMFCQ_scholtesNLP_of_hasMPECMFCQ (svcMPEC_isAffine F) hmfcq
/-- Any limit point of a sequence of KKT points of `svcScholtesNLP F (t k)` as `t k → 0⁺` is a
C-stationary point of `svcMPEC F`. -/
theorem svc_isCStationary_of_tendsto_isKKTPoint {v : MPECVar T m₁ m₂} {t : ℕ → ℝ}
    (ht_pos : ∀ k, 0 < t k) (ht_zero : Tendsto t atTop (𝓝 0))
    {vSeq : ℕ → MPECVar T m₁ m₂} (hv_tendsto : Tendsto vSeq atTop (𝓝 v))
    (hkkt : ∀ k, ∃ (μ : Empty → ℝ)
      (lam : (MPECConIdx T m₁ m₂ ⊕ MPECConIdx T m₁ m₂ ⊕ MPECConIdx T m₁ m₂) → ℝ),
      (svcScholtesNLP F (t k)).IsKKTPoint (vSeq k) μ lam) : IsSVCCStationary F v :=
  (svcMPEC F).isCStationary_of_tendsto_isKKTPoint_scholtesNLP (svcMPEC_isAffine F)
    ht_pos ht_zero hv_tendsto hkkt

end MPECScholtes

/-- Post-processing hyperparameter rescaling `(T / (T - 1)) * cHat` for retraining on the full
cross-validation subset. -/
noncomputable def rescaledHyperparameter (T : ℕ) (cHat : ℝ) : ℝ :=
  ((T : ℝ) / ((T : ℝ) - 1)) * cHat
lemma rescaledHyperparameter_def (T : ℕ) (cHat : ℝ) :
    rescaledHyperparameter T cHat = ((T : ℝ) / ((T : ℝ) - 1)) * cHat := rfl
/-- For `1 < T` and `0 ≤ cHat`, the rescaled hyperparameter is nonnegative. -/
theorem rescaledHyperparameter_nonneg {T : ℕ} {cHat : ℝ} (hT : 1 < T) (hc : 0 ≤ cHat) :
    0 ≤ rescaledHyperparameter T cHat := by
  have hT1 : (1 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  rw [rescaledHyperparameter_def]
  exact mul_nonneg (div_nonneg (by linarith) (by linarith)) hc

/-- Hold-out test error `(1 / l₂) * ∑ i, (1 / 2) * |sign ⟪wHat, x_i⟫ - y_i|` of a classifier
`wHat` on labeled test samples. -/
noncomputable def testError {l₂ n : ℕ} (testSamples : Fin l₂ → EuclideanSpace ℝ (Fin n) × ℝ)
    (wHat : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (l₂ : ℝ)) *
    ∑ i : Fin l₂, (1 / 2 : ℝ) * |Real.sign ⟪wHat, (testSamples i).1⟫_ℝ - (testSamples i).2|
lemma testError_def {l₂ n : ℕ} (testSamples : Fin l₂ → EuclideanSpace ℝ (Fin n) × ℝ)
    (wHat : EuclideanSpace ℝ (Fin n)) :
    testError testSamples wHat = (1 / (l₂ : ℝ)) *
      ∑ i : Fin l₂, (1 / 2 : ℝ) * |Real.sign ⟪wHat, (testSamples i).1⟫_ℝ - (testSamples i).2| := rfl
/-- The hold-out test error is always nonnegative. -/
theorem testError_nonneg {l₂ n : ℕ} (testSamples : Fin l₂ → EuclideanSpace ℝ (Fin n) × ℝ)
    (wHat : EuclideanSpace ℝ (Fin n)) : 0 ≤ testError testSamples wHat := by
  rw [testError_def]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
/-- For binary-labeled test samples, the hold-out test error is bounded above by `1`. -/
theorem testError_le_one {l₂ n : ℕ} (testSamples : Fin l₂ → EuclideanSpace ℝ (Fin n) × ℝ)
    (hbin : ∀ i : Fin l₂, IsBinaryLabel (testSamples i).2) (wHat : EuclideanSpace ℝ (Fin n)) :
    testError testSamples wHat ≤ 1 := by
  rw [testError_def]
  rcases Nat.eq_zero_or_pos l₂ with rfl | hl₂
  · simp
  · have hsum :
        (∑ i : Fin l₂, (1 / 2 : ℝ) * |Real.sign ⟪wHat, (testSamples i).1⟫_ℝ - (testSamples i).2|) ≤
          (l₂ : ℝ) := by
      calc ∑ i : Fin l₂,
              (1 / 2 : ℝ) * |Real.sign ⟪wHat, (testSamples i).1⟫_ℝ - (testSamples i).2|
          ≤ ∑ _i : Fin l₂, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            rcases Real.sign_apply_eq ⟪wHat, (testSamples i).1⟫_ℝ with hs | hs | hs <;>
              rcases hbin i with hy | hy <;> simp [hs, hy] <;> norm_num
        _ = (l₂ : ℝ) := by simp
    have hl₂_pos : (0 : ℝ) < (l₂ : ℝ) := Nat.cast_pos.mpr hl₂
    calc (1 / (l₂ : ℝ)) * ∑ i : Fin l₂,
            (1 / 2 : ℝ) * |Real.sign ⟪wHat, (testSamples i).1⟫_ℝ - (testSamples i).2|
        ≤ (1 / (l₂ : ℝ)) * (l₂ : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := one_div_mul_cancel hl₂_pos.ne'

end ScholtesAndEvaluation

end Papers.arxiv_2110_01697
