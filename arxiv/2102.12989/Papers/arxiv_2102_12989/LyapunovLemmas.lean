module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyang Wu, He Wang, Jie Lu, "Distributed
   Optimization with Coupling Constraints", arXiv:2102.12989, https://arxiv.org/abs/2102.12989.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import Papers.arxiv_2102_12989.AlgorithmSequence

import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Convex.Extrema

/-!
# Matrix, Virtual-Queue, and Surrogate Difference Lemmas for Lyapunov Descent

Formalizes the technical building blocks in Appendix B (`ssec:proofoflemmaboundedsumF`) of
Wu, Wang, and Lu (`arXiv:2102.12989`):

1. **Weighted seminorm `‖a‖_M²`, finite-dimensional closed ranges, and `lem:matrixlemma`
   (`(33)`–`(34)`)**: `quadNormSq`, `inner_sub_le_half_quadNormSq`, and
   `inner_eq_inner_moorePenrose_comp`.
2. **Virtual-queue estimates (`lemma:qkproperties`, `(35)`)**: `IsIpluxSeq.q_nonneg`,
   `IsIpluxSeq.norm_liftG_le_norm_q_succ`, and `IsIpluxSeq.inner_q_liftG_ge`.
3. **Primal strong-convexity optimality inequality `(46)` (`eq:L12rhoBycL12rhoByc<=`)**:
   `SeparatedProblem.ipluxObjReal_sub_denseQuad_step_le`.
4. **One-step surrogate bounds `(49)`–`(56)`**: `SeparatedProblem.delta1_sub_le`,
   `SeparatedProblem.tildeDelta2_sub_le`, and `SeparatedProblem.tildeDelta3_sub_le`.

## Main declarations

- `Papers.«arxiv-2102.12989».quadNormSq`,
  `Papers.«arxiv-2102.12989».inner_sub_le_half_quadNormSq`,
  `Papers.«arxiv-2102.12989».inner_eq_inner_moorePenrose_comp`.
- `Papers.«arxiv-2102.12989».SeparatedProblem.IsIpluxSeq.q_nonneg`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.IsIpluxSeq.norm_liftG_le_norm_q_succ`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.IsIpluxSeq.inner_q_liftG_ge`.
- `Papers.«arxiv-2102.12989».SeparatedProblem.ipluxObjReal_sub_denseQuad_step_le`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.delta1_sub_le`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.tildeDelta2_sub_le`,
  `Papers.«arxiv-2102.12989».SeparatedProblem.tildeDelta3_sub_le`.

## Source correspondence

- `lem:matrixlemma` `(33)`–`(34)` (`nonseparable_JL08_arxiv.tex:889-902`):
  `inner_sub_le_half_quadNormSq`, `inner_eq_inner_moorePenrose_comp`.
- `lemma:qkproperties` `(35)` (`nonseparable_JL08_arxiv.tex:904-916`):
  `IsIpluxSeq.q_nonneg`, `IsIpluxSeq.norm_liftG_le_norm_q_succ`, `IsIpluxSeq.inner_q_liftG_ge`.
- `eq:L12rhoBycL12rhoByc<=` `(46)` (`nonseparable_JL08_arxiv.tex:861-866`):
  `ipluxObjReal_sub_denseQuad_step_le`.
- `eq:M2starminusM2yk1upperbound`, `eq:M1starminusM1yk1upperbound`,
  `eq:M3starminusM3yk1upperbound` (`nonseparable_JL08_arxiv.tex:918-1013`):
  `delta1_sub_le`, `tildeDelta2_sub_le`, `tildeDelta3_sub_le`.

## Formalization notes

None.
-/

public section

open Filter Set
open scoped BigOperators Gradient InnerProductSpace Matrix Topology

namespace Papers.arxiv_2102_12989

/-! ### 1. Matrix Seminorm `‖·‖_M²`, Moore–Penrose, and Lemma 1 (`lem:matrixlemma`) -/

section MatrixLemma

/-- Matrix-weighted squared seminorm `‖a‖_M² = ⟪a, M a⟫_ℝ`. -/
noncomputable def quadNormSq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : H →L[ℝ] H) (a : H) : ℝ :=
  ⟪a, M a⟫_ℝ

theorem quadNormSq_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : H →L[ℝ] H) (a : H) : quadNormSq M a = ⟪a, M a⟫_ℝ := by
  rw [quadNormSq]

@[simp]
theorem quadNormSq_neg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : H →L[ℝ] H) (a : H) : quadNormSq M (-a) = quadNormSq M a := by
  simp [quadNormSq]

theorem quadNormSq_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : H →L[ℝ] H} (hM : ∀ x : H, 0 ≤ ⟪x, M x⟫_ℝ) (a : H) : 0 ≤ quadNormSq M a :=
  hM a

theorem quadNormSq_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : H →L[ℝ] H) (c : ℝ) (a : H) : quadNormSq M (c • a) = c ^ 2 * quadNormSq M a := by
  simp only [quadNormSq, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

private lemma finiteDimensional_withLp_prod (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    FiniteDimensional ℝ (WithLp 2 (E × F)) :=
  (WithLp.linearEquiv 2 ℝ (E × F)).symm.finiteDimensional

private lemma finiteDimensional_piLp_of_finite (ι : Type*) [Finite ι] (E : ι → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] :
    FiniteDimensional ℝ (PiLp 2 E) :=
  (WithLp.linearEquiv 2 ℝ (∀ i, E i)).symm.finiteDimensional

/-- Every continuous linear map out of a finite-dimensional normed space has closed range. -/
theorem isClosed_range_of_finiteDimensional {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℝ H₁]
    [TopologicalSpace H₁] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [FiniteDimensional ℝ H₁]
    (A : H₁ →L[ℝ] H₂) : IsClosed (A.range : Set H₂) := by
  have hfin : Module.Finite ℝ (Submodule.map (A : H₁ →ₗ[ℝ] H₂) ⊤) := inferInstance
  have hfin' : FiniteDimensional ℝ (A.range) := by
    change Module.Finite ℝ (LinearMap.range (A : H₁ →ₗ[ℝ] H₂))
    rwa [LinearMap.range_eq_map]
  exact Submodule.isClosed_of_finiteDimensional A.range

theorem isClosed_range_ySpace {V : Type*} [Finite V] {d : V → ℕ} {pTilde : ℕ}
    {H₂ : Type*} [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] (A : YSpace V d pTilde →L[ℝ] H₂) :
    IsClosed (A.range : Set H₂) := by
  have : ∀ i : V, FiniteDimensional ℝ (LocalY (d i) pTilde) := fun i ↦
    finiteDimensional_withLp_prod _ _
  have : FiniteDimensional ℝ (YSpace V d pTilde) := finiteDimensional_piLp_of_finite V _
  exact isClosed_range_of_finiteDimensional A

theorem isClosed_range_uSpace {V : Type*} [Finite V] {mTilde pTilde : ℕ}
    {H₂ : Type*} [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] (A : USpace V mTilde pTilde →L[ℝ] H₂) :
    IsClosed (A.range : Set H₂) := by
  have : FiniteDimensional ℝ (LocalU mTilde pTilde) := finiteDimensional_withLp_prod _ _
  have : FiniteDimensional ℝ (USpace V mTilde pTilde) := finiteDimensional_piLp_of_finite V _
  exact isClosed_range_of_finiteDimensional A

theorem moorePenrose_adjoint_of_selfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {M : H →L[ℝ] H}
    (hM_adj : M.adjoint = M) (hM_closed : IsClosed (M.range : Set H)) :
    (M.moorePenrose hM_closed).adjoint = M.moorePenrose hM_closed := by
  have h := ContinuousLinearMap.moorePenrose_adjoint M hM_closed
  rw [← h]
  refine ContinuousLinearMap.ext fun y ↦ ?_
  have hmp : LinearMap.IsMoorePenroseInverse (M : H →ₗ[ℝ] H)
      (M.adjoint.moorePenrose (M.isClosed_range_adjoint_of_isClosed_range hM_closed) :
        H →ₗ[ℝ] H) := by
    simp [hM_adj]
  exact congrFun (congrArg DFunLike.coe
    ((ContinuousLinearMap.eq_moorePenrose_iff_isMoorePenroseInverse M hM_closed _).1 hmp)) y

theorem inner_moorePenrose_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {M : H →L[ℝ] H} (hM_adj : M.adjoint = M)
    (hM_psd : ∀ x : H, 0 ≤ ⟪x, M x⟫_ℝ) (hM_closed : IsClosed (M.range : Set H)) (x : H) :
    0 ≤ ⟪x, M.moorePenrose hM_closed x⟫_ℝ := by
  let y := M.moorePenrose hM_closed x
  have hmp := M.isMoorePenroseInverse_moorePenrose hM_closed
  have hy_eq : M.moorePenrose hM_closed (M y) = y := by
    have h0 := congrFun (congrArg DFunLike.coe hmp.comp_comp_self') x
    simpa [LinearMap.comp_apply, y] using h0
  have h_adj := moorePenrose_adjoint_of_selfAdjoint hM_adj hM_closed
  have heq : ⟪x, y⟫_ℝ = ⟪y, M y⟫_ℝ := by
    calc ⟪x, y⟫_ℝ = ⟪x, M.moorePenrose hM_closed (M y)⟫_ℝ := by rw [hy_eq]
      _ = ⟪(M.moorePenrose hM_closed).adjoint x, M y⟫_ℝ := by
          rw [← ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪y, M y⟫_ℝ := by rw [h_adj]
  rw [heq]
  exact hM_psd y

theorem adjoint_comp_self_range_eq_adjoint_range {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] (A : H₁ →L[ℝ] H₂) (hA : IsClosed (A.range : Set H₂)) :
    (A.adjoint.comp A).range = A.adjoint.range := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨A x, rfl⟩
  · rintro _ ⟨w, rfl⟩
    let y : H₁ := A.moorePenrose hA w
    refine ⟨y, ext_inner_left ℝ fun v ↦ ?_⟩
    have hmp := A.isMoorePenroseInverse_moorePenrose hA
    have hsym := hmp.isSymmetric_comp
    have h1 : A (A.moorePenrose hA (A v)) = A v := by
      have h0 := congrFun (congrArg DFunLike.coe hmp.comp_comp_self) v
      simpa [LinearMap.comp_apply] using h0
    calc ⟪v, (A.adjoint.comp A) y⟫_ℝ = ⟪v, A.adjoint (A y)⟫_ℝ := rfl
      _ = ⟪A v, A (A.moorePenrose hA w)⟫_ℝ := by rw [ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪((A : H₁ →ₗ[ℝ] H₂) ∘ₗ (A.moorePenrose hA : H₂ →ₗ[ℝ] H₁)) (A v), w⟫_ℝ :=
          (hsym (A v) w).symm
      _ = ⟪A v, w⟫_ℝ := by simp [LinearMap.comp_apply, h1]
      _ = ⟪v, A.adjoint w⟫_ℝ := by rw [ContinuousLinearMap.adjoint_inner_right]

/-- Lemma 1, part 1 (`lem:matrixlemma` `(33)`, line 892):
`⟪M (a' - a''), a''⟫_ℝ ≤ (1/2) * (‖a'‖_M² - ‖a''‖_M²)` for symmetric PSD `M`. -/
theorem inner_sub_le_half_quadNormSq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {M : H →L[ℝ] H} (hM_adj : M.adjoint = M)
    (hM_psd : ∀ x : H, 0 ≤ ⟪x, M x⟫_ℝ) (a' a'' : H) :
    ⟪M (a' - a''), a''⟫_ℝ ≤ (1 / 2 : ℝ) * (quadNormSq M a' - quadNormSq M a'') := by
  have hsym : ⟪M a', a''⟫_ℝ = ⟪a', M a''⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hM_adj]
  have hsym' : ⟪a'', M a'⟫_ℝ = ⟪a', M a''⟫_ℝ := by
    rw [real_inner_comm, hsym]
  have hdiff : quadNormSq M (a'' - a') =
      quadNormSq M a'' + quadNormSq M a' - 2 * ⟪a', M a''⟫_ℝ := by
    simp only [quadNormSq, map_sub, inner_sub_left, inner_sub_right]
    rw [hsym']
    ring
  have hlhs : ⟪M (a' - a''), a''⟫_ℝ = ⟪a', M a''⟫_ℝ - quadNormSq M a'' := by
    have ha'' : ⟪M a'', a''⟫_ℝ = quadNormSq M a'' := by
      rw [real_inner_comm, quadNormSq]
    rw [map_sub, inner_sub_left, hsym, ha'']
  have hnn := hM_psd (a'' - a')
  rw [← quadNormSq_def] at hnn
  linarith

/-- Lemma 1, part 2 (`lem:matrixlemma` `(34)`, line 896):
`⟪a', a''⟫_ℝ = ⟪a', M† (M a'')⟫_ℝ` whenever `M` is self-adjoint with closed range and
`a' ∈ M.range`. -/
theorem inner_eq_inner_moorePenrose_comp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {M : H →L[ℝ] H}
    (hM_adj : M.adjoint = M) (hM_closed : IsClosed (M.range : Set H))
    {a' : H} (ha' : a' ∈ M.range) (a'' : H) :
    ⟪a', a''⟫_ℝ = ⟪a', (M.moorePenrose hM_closed) (M a'')⟫_ℝ := by
  have h_adj := moorePenrose_adjoint_of_selfAdjoint hM_adj hM_closed
  symm
  calc
    ⟪a', (M.moorePenrose hM_closed) (M a'')⟫_ℝ
      = ⟪(M.moorePenrose hM_closed).adjoint a', M a''⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = ⟪(M.moorePenrose hM_closed) a', M a''⟫_ℝ := by rw [h_adj]
    _ = ⟪M.adjoint ((M.moorePenrose hM_closed) a'), a''⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = ⟪M ((M.moorePenrose hM_closed) a'), a''⟫_ℝ := by rw [hM_adj]
    _ = ⟪a', a''⟫_ℝ := by rw [M.apply_moorePenrose_of_mem_range hM_closed ha']

end MatrixLemma

/-! ### 2. Virtual Queue Properties (`lemma:qkproperties`, `(35)`) -/

section VirtualQueueProperties

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {pTilde mTilde : ℕ}
  {pS mS : V → ℕ} {P : SeparatedProblem V d pTilde mTilde pS mS}

/-- Lemma 2, part 1 (`lemma:qkproperties`): `q(ℓ) ≥ 0` for all `ℓ ≥ 0`. -/
theorem SeparatedProblem.IsIpluxSeq.q_nonneg {G : SimpleGraph V} {WA : WeightMatrixAssm V G}
    {params : IpluxParams} {y v : ℕ → YSpace V d pTilde} {u z : ℕ → USpace V mTilde pTilde}
    {q : ℕ → QSpace V P.V_in pTilde pS} (hseq : P.IsIpluxSeq WA params y v u z q) (ℓ : ℕ) :
    QSpace.le 0 (q ℓ) := by
  induction ℓ with
  | zero =>
    rw [hseq.q0_eq, QSpace.le_iff]
    intro i
    exact ⟨coordLE_iff.2 fun j ↦ by simp, coordLE_iff.2 fun j ↦ by simp⟩
  | succ k ih =>
    rw [hseq.q_step k, QSpace.le_iff]
    intro i
    have hq := QSpace.le_iff.1 ih i
    refine ⟨coordLE_iff.2 fun j ↦ ?_, coordLE_iff.2 fun j ↦ ?_⟩
    · have h0 : 0 ≤ (q k i).fst.ofLp j := by simpa using coordLE_iff.1 hq.1 j
      rw [QSpace.max_apply]
      simp only [PiLp.zero_apply, WithLp.zero_fst, WithLp.toLp_fst, coordMax_apply,
        PiLp.neg_apply, WithLp.neg_fst, PiLp.add_apply, WithLp.add_fst]
      rcases le_total 0 ((P.liftG (y (k + 1)) i).fst.ofLp j) with hb | hb
      · exact le_max_of_le_right (add_nonneg h0 hb)
      · exact le_max_of_le_left (neg_nonneg.2 hb)
    · have h0 : 0 ≤ (q k i).snd.ofLp j := by simpa using coordLE_iff.1 hq.2 j
      rw [QSpace.max_apply]
      simp only [PiLp.zero_apply, WithLp.zero_snd, WithLp.toLp_snd, coordMax_apply,
        PiLp.neg_apply, WithLp.neg_snd, PiLp.add_apply, WithLp.add_snd]
      rcases le_total 0 ((P.liftG (y (k + 1)) i).snd.ofLp j) with hb | hb
      · exact le_max_of_le_right (add_nonneg h0 hb)
      · exact le_max_of_le_left (neg_nonneg.2 hb)

/-- Lemma 2, part 2 (`lemma:qkproperties` `(35)`, line 908):
`‖G(y(ℓ+1))‖ ≤ ‖q(ℓ+1)‖` for all `ℓ ≥ 0`. -/
theorem SeparatedProblem.IsIpluxSeq.norm_liftG_le_norm_q_succ {G : SimpleGraph V}
    {WA : WeightMatrixAssm V G} {params : IpluxParams} {y v : ℕ → YSpace V d pTilde}
    {u z : ℕ → USpace V mTilde pTilde} {q : ℕ → QSpace V P.V_in pTilde pS}
    (hseq : P.IsIpluxSeq WA params y v u z q) (ℓ : ℕ) :
    ‖P.liftG (y (ℓ + 1))‖ ≤ ‖q (ℓ + 1)‖ := by
  have hqnn := QSpace.le_iff.1 (hseq.q_nonneg ℓ)
  have hcoord : ∀ a b : ℝ, 0 ≤ a → b ^ 2 ≤ max (-b) (a + b) ^ 2 := fun a b ha ↦ by
    rcases le_total 0 b with hb | hb
    · have hle : b ≤ max (-b) (a + b) := le_trans (by linarith) (le_max_right _ _)
      nlinarith
    · have hle : -b ≤ max (-b) (a + b) := le_max_left _ _
      nlinarith [show 0 ≤ -b by linarith]
  have hsq : ‖P.liftG (y (ℓ + 1))‖ ^ 2 ≤ ‖q (ℓ + 1)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (x := P.liftG (y (ℓ + 1))), PiLp.norm_sq_eq_of_L2 (x := q (ℓ + 1))]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) (Finset.sum_le_sum fun j _ ↦ ?_)
    · rw [hseq.q_step ℓ, QSpace.max_apply]
      simpa using hcoord ((q ℓ i).fst.ofLp j) ((P.liftG (y (ℓ + 1)) i).fst.ofLp j)
        (by simpa using coordLE_iff.1 (hqnn i).1 j)
    · rw [hseq.q_step ℓ, QSpace.max_apply]
      simpa using hcoord ((q ℓ i).snd.ofLp j) ((P.liftG (y (ℓ + 1)) i).snd.ofLp j)
        (by simpa using coordLE_iff.1 (hqnn i).2 j)
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Lemma 2, part 3 (`lemma:qkproperties` `(35)`, line 909):
`⟪q(ℓ), G(y(ℓ+1))⟫_ℝ ≥ (1/2) * (‖q(ℓ+1)‖² - ‖q(ℓ)‖²) - ‖G(y(ℓ+1))‖²`. -/
theorem SeparatedProblem.IsIpluxSeq.inner_q_liftG_ge {G : SimpleGraph V}
    {WA : WeightMatrixAssm V G} {params : IpluxParams} {y v : ℕ → YSpace V d pTilde}
    {u z : ℕ → USpace V mTilde pTilde} {q : ℕ → QSpace V P.V_in pTilde pS}
    (hseq : P.IsIpluxSeq WA params y v u z q) (ℓ : ℕ) :
    (1 / 2 : ℝ) * (‖q (ℓ + 1)‖ ^ 2 - ‖q ℓ‖ ^ 2) - ‖P.liftG (y (ℓ + 1))‖ ^ 2 ≤
      ⟪q ℓ, P.liftG (y (ℓ + 1))⟫_ℝ := by
  have hcoord : ∀ a b : ℝ, max (-b) (a + b) ^ 2 ≤ a ^ 2 + 2 * (b * a) + 2 * b ^ 2 := fun a b ↦ by
    rcases max_choice (-b) (a + b) with h | h <;> rw [h]
    · nlinarith [sq_nonneg (a + b)]
    · nlinarith [sq_nonneg b]
  have hsq : ‖q (ℓ + 1)‖ ^ 2 ≤
      ‖q ℓ‖ ^ 2 + 2 * ⟪q ℓ, P.liftG (y (ℓ + 1))⟫_ℝ + 2 * ‖P.liftG (y (ℓ + 1))‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (x := q (ℓ + 1)), PiLp.norm_sq_eq_of_L2 (x := q ℓ),
      PiLp.norm_sq_eq_of_L2 (x := P.liftG (y (ℓ + 1))), PiLp.inner_apply,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.ofLp_snd,
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      PiLp.inner_apply, PiLp.inner_apply]
    have h1 : ∑ j : Fin pTilde, ((q (ℓ + 1) i).fst.ofLp j) ^ 2 ≤
        ∑ j : Fin pTilde, ((q ℓ i).fst.ofLp j) ^ 2 +
          2 * ∑ j : Fin pTilde, ⟪(q ℓ i).fst.ofLp j, (P.liftG (y (ℓ + 1)) i).fst.ofLp j⟫_ℝ +
          2 * ∑ j : Fin pTilde, ((P.liftG (y (ℓ + 1)) i).fst.ofLp j) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [hseq.q_step ℓ, QSpace.max_apply]
      simpa [real_inner_eq_re_inner, mul_comm] using
        hcoord ((q ℓ i).fst.ofLp j) ((P.liftG (y (ℓ + 1)) i).fst.ofLp j)
    have h2 : ∑ j : Fin (qExtraDim P.V_in pS i), ((q (ℓ + 1) i).snd.ofLp j) ^ 2 ≤
        ∑ j : Fin (qExtraDim P.V_in pS i), ((q ℓ i).snd.ofLp j) ^ 2 +
          2 * ∑ j : Fin (qExtraDim P.V_in pS i),
            ⟪(q ℓ i).snd.ofLp j, (P.liftG (y (ℓ + 1)) i).snd.ofLp j⟫_ℝ +
          2 * ∑ j : Fin (qExtraDim P.V_in pS i), ((P.liftG (y (ℓ + 1)) i).snd.ofLp j) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [hseq.q_step ℓ, QSpace.max_apply]
      simpa [real_inner_eq_re_inner, mul_comm] using
        hcoord ((q ℓ i).snd.ofLp j) ((P.liftG (y (ℓ + 1)) i).snd.ofLp j)
    simp only [Real.norm_eq_abs, sq_abs]
    linarith
  linarith

end VirtualQueueProperties

/-! ### 3. Primal Optimality Inequality `(46)` and Surrogate Bounds `(49)`–`(56)` -/

section SurrogateDiffBounds

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {pTilde mTilde : ℕ}
  {pS mS : V → ℕ} (P : SeparatedProblem V d pTilde mTilde pS mS)

/-- Inequality `(46)` (`eq:L12rhoBycL12rhoByc<=`, lines 861–866): strong convexity optimality
bound around the primal minimizer `yNew` of `ipluxObjReal`. -/
theorem SeparatedProblem.ipluxObjReal_sub_denseQuad_step_le {G : SimpleGraph V}
    (WA : WeightMatrixAssm V G) (hbot : ∀ i x, P.h i x ≠ ⊥)
    (hdom : ∀ i, Convex ℝ {x | P.h i x ≠ ⊤})
    (hh : ∀ i, ConvexOn ℝ {x | P.h i x ≠ ⊤} (fun x ↦ (P.h i x).toReal))
    (hg_conv : ∀ i (ℓ : Fin pTilde), ConvexOn ℝ {x | P.h i x ≠ ⊤} (fun x ↦ (P.g i x).ofLp ℓ))
    (hgS_conv : ∀ i ∈ P.V_in, ∀ j ∈ P.S_in i, ∀ ℓ : Fin (pS i),
      ConvexOn ℝ {x | P.h j x ≠ ⊤} (fun x ↦ (P.gS i j x).ofLp ℓ))
    (params : IpluxParams) (yk vk : YSpace V d pTilde) (uk zk : USpace V mTilde pTilde)
    (qk : QSpace V P.V_in pTilde pS) (hq : QSpace.le 0 (qk + P.liftG yk))
    {yNew yStar : YSpace V d pTilde} (hyNew : yNew ∈ P.liftDom) (hyStar : yStar ∈ P.liftDom)
    (hmin : IsMinOn (P.ipluxObjReal WA params yk vk uk zk qk) P.liftDom yNew) :
    ((params.alpha + params.gamma * params.lam ^ 2) / 2) * ‖yStar - yNew‖ ^ 2 -
        params.rho⁻¹ * ⟪P.denseB yNew - P.denseC, P.denseB (yStar - yNew)⟫_ℝ ≤
      (P.ipluxObjReal WA params yk vk uk zk qk yStar -
          (2 * params.rho)⁻¹ * ‖P.denseB yStar - P.denseC‖ ^ 2) -
        (P.ipluxObjReal WA params yk vk uk zk qk yNew -
          (2 * params.rho)⁻¹ * ‖P.denseB yNew - P.denseC‖ ^ 2) := by
  have hstrong := P.strongConvexOn_ipluxObjReal_sub_denseQuad WA hbot hdom hh hg_conv hgS_conv
    params yk vk uk zk qk hq
  let m := params.alpha + params.gamma * params.lam ^ 2
  let φ : YSpace V d pTilde → ℝ := fun y ↦
    P.ipluxObjReal WA params yk vk uk zk qk y -
      (2 * params.rho)⁻¹ * ‖P.denseB y - P.denseC‖ ^ 2
  let u : YSpace V d pTilde → ℝ := fun y ↦ φ y - (m / 2) * ‖y‖ ^ 2
  have hu_conv : ConvexOn ℝ P.liftDom u := strongConvexOn_iff_convex.1 hstrong
  let g : YSpace V d pTilde → ℝ := fun y ↦
    -((m / 2) * ‖y‖ ^ 2 + (2 * params.rho)⁻¹ * ‖P.denseB y - P.denseC‖ ^ 2)
  have hg1 : HasFDerivAt (fun y : YSpace V d pTilde ↦ (m / 2) * ‖y‖ ^ 2)
      (m • innerSL ℝ yNew) yNew := by
    have h0 : HasFDerivAt (fun y : YSpace V d pTilde ↦ ‖y - 0‖ ^ 2)
        (2 • innerSL ℝ (yNew - 0)) yNew := TauCeti.hasFDerivAt_norm_sq_sub 0 yNew
    have h1 := h0.const_mul (m / 2)
    convert h1 using 1
    · ext y; simp
    · ext v; simp [smul_eq_mul, nsmul_eq_mul]; ring
  have hg2 : HasFDerivAt (fun y : YSpace V d pTilde ↦
        (2 * params.rho)⁻¹ * ‖P.denseB y - P.denseC‖ ^ 2)
      (params.rho⁻¹ • ((innerSL ℝ (P.denseB yNew - P.denseC)).comp P.denseB)) yNew := by
    have h0 : HasFDerivAt (fun y : YSpace V d pTilde ↦ ‖P.denseB y - P.denseC‖ ^ 2)
        ((2 • innerSL ℝ (P.denseB yNew - P.denseC)).comp P.denseB) yNew :=
      (TauCeti.hasFDerivAt_norm_sq_sub P.denseC (P.denseB yNew)).comp yNew P.denseB.hasFDerivAt
    have h1 := h0.const_mul (2 * params.rho)⁻¹
    convert h1 using 1
    ext v
    simp [smul_eq_mul, nsmul_eq_mul, mul_inv_rev]
    ring
  let ℓ : YSpace V d pTilde →L[ℝ] ℝ :=
    -(m • innerSL ℝ yNew +
      params.rho⁻¹ • ((innerSL ℝ (P.denseB yNew - P.denseC)).comp P.denseB))
  have hg_der : HasFDerivAt g ℓ yNew := (hg1.add hg2).neg
  have hloc : IsLocalMinOn (fun y ↦ u y - g y) P.liftDom yNew := by
    have heq : (fun y ↦ u y - g y) = P.ipluxObjReal WA params yk vk uk zk qk := by
      ext y; dsimp only [u, φ, g]; ring
    rw [heq]
    exact hmin.isLocalMinOn
  have hle := hu_conv.add_le_of_isLocalMinOn_sub hyNew hg_der.hasFDerivWithinAt hloc yStar hyStar
  have hℓ : ℓ (yStar - yNew) =
      -(m * ⟪yNew, yStar - yNew⟫_ℝ +
        params.rho⁻¹ * ⟪P.denseB yNew - P.denseC, P.denseB (yStar - yNew)⟫_ℝ) := by
    change -(m * ⟪yNew, yStar - yNew⟫_ℝ +
      params.rho⁻¹ * ⟪P.denseB yNew - P.denseC, P.denseB (yStar - yNew)⟫_ℝ) = _
    rfl
  have hnorm_id : ‖yStar‖ ^ 2 - ‖yNew‖ ^ 2 - 2 * ⟪yNew, yStar - yNew⟫_ℝ = ‖yStar - yNew‖ ^ 2 := by
    have h1 := norm_add_sq_real yNew (yStar - yNew)
    rw [add_sub_cancel] at h1
    linarith only [h1]
  have hquad_id : (m / 2) * ‖yStar‖ ^ 2 - (m / 2) * ‖yNew‖ ^ 2 - m * ⟪yNew, yStar - yNew⟫_ℝ =
      (m / 2) * ‖yStar - yNew‖ ^ 2 := by
    rw [← hnorm_id]
    ring
  dsimp only [u, φ] at hle
  rw [hℓ] at hle
  linarith only [hle, hquad_id]

private lemma delta1_sub_le_aux {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (B : H₁ →L[ℝ] H₂) (hB_closed : IsClosed (B.range : Set H₂))
    (hMs_closed : IsClosed ((B.adjoint.comp B).range : Set H₁)) (c : H₂)
    {gamma lam : ℝ} (hgamma : 0 < gamma) (hlam_pos : 0 < lam) (hlam : ‖B‖ ≤ lam)
    {yk yNew yStar vk vNew : H₁} (hvk : vk ∈ B.adjoint.range)
    (hvNew : vNew = vk + gamma • B.adjoint (B yNew - c)) (hyStar : B yStar = c) :
    let Ms := B.adjoint.comp B
    let MsPin := Ms.moorePenrose hMs_closed
    (⟪vk, yStar⟫_ℝ + ((gamma * lam ^ 2) / 2) *
        ‖yStar - yk + (lam ^ 2)⁻¹ • B.adjoint (B yk - c)‖ ^ 2) -
      (⟪vk, yNew⟫_ℝ + ((gamma * lam ^ 2) / 2) *
        ‖yNew - yk + (lam ^ 2)⁻¹ • B.adjoint (B yk - c)‖ ^ 2) ≤
      (gamma * lam ^ 2 / 2) * ‖yk - yStar‖ ^ 2 +
        (2 * gamma)⁻¹ * (quadNormSq MsPin vk - quadNormSq MsPin vNew) := by
  intro Ms MsPin
  have hMs_adj : Ms.adjoint = Ms := by
    dsimp only [Ms]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hMs_psd : ∀ z : H₁, 0 ≤ ⟪z, Ms z⟫_ℝ := fun z ↦ by
    change 0 ≤ ⟪z, B.adjoint (B z)⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hMsPin_adj : MsPin.adjoint = MsPin :=
    moorePenrose_adjoint_of_selfAdjoint hMs_adj hMs_closed
  have hvk_Ms : vk ∈ Ms.range := by
    rwa [adjoint_comp_self_range_eq_adjoint_range B hB_closed]
  have hB_eq : Ms (yStar - yNew) = gamma⁻¹ • (vk - vNew) := by
    have h1 : B.adjoint (B yNew - c) = gamma⁻¹ • (vNew - vk) := by
      rw [hvNew, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hgamma.ne', one_smul]
    calc Ms (yStar - yNew) = B.adjoint (B yStar - B yNew) := by
          simp [Ms, map_sub]
      _ = B.adjoint (-(B yNew - c)) := by rw [hyStar]; abel_nf
      _ = -B.adjoint (B yNew - c) := map_neg _ _
      _ = -(gamma⁻¹ • (vNew - vk)) := by rw [h1]
      _ = gamma⁻¹ • (vk - vNew) := by rw [← smul_neg, neg_sub]
  have hinner_v : ⟪vk, yStar⟫_ℝ - ⟪vk, yNew⟫_ℝ =
      (2 * gamma)⁻¹ * (quadNormSq MsPin vk - quadNormSq MsPin vNew) +
        (gamma / 2) * quadNormSq Ms (yNew - yStar) := by
    rw [← inner_sub_right, inner_eq_inner_moorePenrose_comp hMs_adj hMs_closed hvk_Ms,
      hB_eq, map_smul, real_inner_smul_right]
    have hsym : ⟪vk, MsPin (vk - vNew)⟫_ℝ = ⟪MsPin (vk - vNew), vk⟫_ℝ := real_inner_comm _ _
    have hquad_id : ⟪MsPin (vk - vNew), vk⟫_ℝ =
        (1 / 2 : ℝ) * (quadNormSq MsPin vk - quadNormSq MsPin vNew) +
          (1 / 2 : ℝ) * quadNormSq MsPin (vk - vNew) := by
      have hsub := quadNormSq_def MsPin (vk - vNew)
      have hinner_sub : ⟪vk - vNew, MsPin (vk - vNew)⟫_ℝ =
          2 * ⟪MsPin (vk - vNew), vk⟫_ℝ - quadNormSq MsPin vk + quadNormSq MsPin vNew := by
        have hadj : ⟪vNew, MsPin vk⟫_ℝ = ⟪MsPin vNew, vk⟫_ℝ := by
          rw [← ContinuousLinearMap.adjoint_inner_left, hMsPin_adj]
        have h1 : ⟪MsPin vk, vNew⟫_ℝ = ⟪vk, MsPin vNew⟫_ℝ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, hMsPin_adj]
        have h2 : ⟪MsPin (vk - vNew), vk⟫_ℝ = ⟪vk, MsPin vk⟫_ℝ - ⟪vNew, MsPin vk⟫_ℝ := by
          rw [map_sub, inner_sub_left, real_inner_comm (MsPin vk) vk, ← hadj]
        conv_lhs => simp only [map_sub, inner_sub_left, inner_sub_right]
        rw [h2, quadNormSq_def, quadNormSq_def, ← h1, real_inner_comm (MsPin vk) vNew]
        ring
      rw [← hsub] at hinner_sub
      linarith only [hinner_sub]
    have hquad_y : gamma⁻¹ * quadNormSq MsPin (vk - vNew) =
        gamma * quadNormSq Ms (yNew - yStar) := by
      have hkv : vk - vNew = gamma • Ms (yStar - yNew) := by
        rw [hB_eq, smul_smul, mul_inv_cancel₀ hgamma.ne', one_smul]
      have hMs_v : MsPin (vk - vNew) = gamma • MsPin (Ms (yStar - yNew)) := by
        rw [hkv, map_smul]
      have hinner_yy : ⟪Ms (yStar - yNew), MsPin (Ms (yStar - yNew))⟫_ℝ =
          ⟪yStar - yNew, Ms (yStar - yNew)⟫_ℝ := by
        have hmem : Ms (yStar - yNew) ∈ Ms.range := ⟨yStar - yNew, rfl⟩
        rw [← inner_eq_inner_moorePenrose_comp hMs_adj hMs_closed hmem, real_inner_comm]
      calc gamma⁻¹ * quadNormSq MsPin (vk - vNew)
          = gamma⁻¹ * ⟪gamma • Ms (yStar - yNew), gamma • MsPin (Ms (yStar - yNew))⟫_ℝ := by
              rw [quadNormSq_def, hMs_v, hkv]
        _ = gamma⁻¹ * (gamma * (gamma *
              ⟪Ms (yStar - yNew), MsPin (Ms (yStar - yNew))⟫_ℝ)) := by
            rw [real_inner_smul_left, real_inner_smul_right]
        _ = gamma * ⟪yStar - yNew, Ms (yStar - yNew)⟫_ℝ := by
            rw [hinner_yy]; field_simp [hgamma.ne']
        _ = gamma * quadNormSq Ms (yNew - yStar) := by
            rw [← quadNormSq_def, ← quadNormSq_neg Ms (yStar - yNew), neg_sub]
    rw [hsym, hquad_id]
    have h2g : gamma⁻¹ * ((1 / 2 : ℝ) * (quadNormSq MsPin vk - quadNormSq MsPin vNew)) =
        (2 * gamma)⁻¹ * (quadNormSq MsPin vk - quadNormSq MsPin vNew) := by
      field_simp [hgamma.ne']
    linarith only [h2g, hquad_y]
  let Bt : H₁ →L[ℝ] H₁ := ContinuousLinearMap.id ℝ _ - (lam ^ 2)⁻¹ • Ms
  have hBt_adj : Bt.adjoint = Bt := by
    dsimp only [Bt]
    rw [map_sub, ContinuousLinearMap.adjoint_id, map_smul, hMs_adj]
  have hBt_psd : ∀ z : H₁, 0 ≤ ⟪z, Bt z⟫_ℝ := fun z ↦ by
    change 0 ≤ ⟪z, z - (lam ^ 2)⁻¹ • Ms z⟫_ℝ
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hB_le : ⟪z, Ms z⟫_ℝ ≤ lam ^ 2 * ‖z‖ ^ 2 := by
      change ⟪z, B.adjoint (B z)⟫_ℝ ≤ lam ^ 2 * ‖z‖ ^ 2
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
      have h1 : ‖B z‖ ≤ lam * ‖z‖ :=
        (B.le_opNorm z).trans (mul_le_mul_of_nonneg_right hlam (norm_nonneg z))
      nlinarith only [h1, norm_nonneg (B z), norm_nonneg z, hlam_pos]
    have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam_pos
    rw [sub_nonneg, inv_mul_le_iff₀ hlam2]
    linarith only [hB_le]
  have hBt_y : yStar - yk + (lam ^ 2)⁻¹ • B.adjoint (B yk - c) = Bt (yStar - yk) := by
    have hsp : B yk - c = B (yk - yStar) := by rw [map_sub, hyStar]
    have hadj_sub : B.adjoint (B (yk - yStar)) = -(Ms (yStar - yk)) := by
      change Ms (yk - yStar) = -Ms (yStar - yk)
      rw [← map_neg, neg_sub]
    rw [hsp, hadj_sub, smul_neg]
    change yStar - yk + -((lam ^ 2)⁻¹ • Ms (yStar - yk)) =
      yStar - yk - (lam ^ 2)⁻¹ • Ms (yStar - yk)
    abel
  have hnorm_diff : ‖yStar - yk + (lam ^ 2)⁻¹ • B.adjoint (B yk - c)‖ ^ 2 -
      ‖yNew - yk + (lam ^ 2)⁻¹ • B.adjoint (B yk - c)‖ ^ 2 ≤
      -(lam ^ 2)⁻¹ * quadNormSq Ms (yNew - yStar) + ‖yk - yStar‖ ^ 2 := by
    let p := yStar - yk + (lam ^ 2)⁻¹ • B.adjoint (B yk - c)
    let q := yNew - yk + (lam ^ 2)⁻¹ • B.adjoint (B yk - c)
    have hq_split : q = p + (yNew - yStar) := by dsimp only [p, q]; abel
    have hnorm_eq : ‖p‖ ^ 2 - ‖q‖ ^ 2 =
        -‖yNew - yStar‖ ^ 2 - 2 * ⟪yNew - yStar, Bt (yStar - yk)⟫_ℝ := by
      have hp_eq : p = Bt (yStar - yk) := hBt_y
      rw [hq_split, norm_add_sq_real p (yNew - yStar), hp_eq, real_inner_comm]
      ring
    have hcs_Bt : -2 * ⟪yNew - yStar, Bt (yStar - yk)⟫_ℝ ≤
        quadNormSq Bt (yNew - yStar) + quadNormSq Bt (yStar - yk) := by
      have hnn := hBt_psd ((yNew - yStar) + (yStar - yk))
      have hsym : ⟪yStar - yk, Bt (yNew - yStar)⟫_ℝ = ⟪yNew - yStar, Bt (yStar - yk)⟫_ℝ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, hBt_adj, real_inner_comm]
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, hsym] at hnn
      simp only [quadNormSq]
      linarith only [hnn]
    have hBt_sub1 : -‖yNew - yStar‖ ^ 2 + quadNormSq Bt (yNew - yStar) =
        -(lam ^ 2)⁻¹ * quadNormSq Ms (yNew - yStar) := by
      rw [quadNormSq_def]
      simp only [Bt, sub_apply, ContinuousLinearMap.id_apply, smul_apply]
      rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_smul_right, quadNormSq_def]
      ring
    have hBt_sub2 : quadNormSq Bt (yStar - yk) ≤ ‖yk - yStar‖ ^ 2 := by
      rw [quadNormSq_def]
      simp only [Bt, sub_apply, ContinuousLinearMap.id_apply, smul_apply]
      rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_smul_right,
        norm_sub_rev yStar yk]
      have hnn : 0 ≤ (lam ^ 2)⁻¹ * ⟪yStar - yk, Ms (yStar - yk)⟫_ℝ :=
        mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (hMs_psd _)
      linarith only [hnn]
    change ‖p‖ ^ 2 - ‖q‖ ^ 2 ≤ _
    linarith only [hnorm_eq, hcs_Bt, hBt_sub1, hBt_sub2]
  have hscale : 0 ≤ gamma * lam ^ 2 / 2 :=
    div_nonneg (mul_nonneg hgamma.le (sq_nonneg _)) (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hnorm_diff hscale
  have hcancel : (gamma * lam ^ 2 / 2) *
      (-(lam ^ 2)⁻¹ * quadNormSq Ms (yNew - yStar) + ‖yk - yStar‖ ^ 2) =
      -(gamma / 2) * quadNormSq Ms (yNew - yStar) +
        (gamma * lam ^ 2 / 2) * ‖yk - yStar‖ ^ 2 := by
    have hlam2 : lam ^ 2 ≠ 0 := (sq_pos_of_pos hlam_pos).ne'
    field_simp [hlam2]
  linarith only [hinner_v, hmul, hcancel]

/-- Bound `(51)` (`eq:M2starminusM2yk1upperbound`, lines 920–953) for `Δ₁^ℓ(y*) - Δ₁^ℓ(y(ℓ+1))`.
-/
theorem SeparatedProblem.delta1_sub_le (params : IpluxParams) (hlam : ‖P.sparseB‖ ≤ params.lam)
    {yk yNew yStar vk vNew : YSpace V d pTilde} (hvk : vk ∈ P.sparseB.adjoint.range)
    (hvNew : vNew = vk + params.gamma • P.sparseB.adjoint (P.sparseB yNew - P.sparseC))
    (hyStar : P.sparseB yStar = P.sparseC) :
    let Ms := P.sparseB.adjoint.comp P.sparseB
    let MsPin := Ms.moorePenrose (isClosed_range_ySpace Ms)
    P.Delta1 params.gamma params.lam vk yk yStar -
        P.Delta1 params.gamma params.lam vk yk yNew ≤
      (params.gamma * params.lam ^ 2 / 2) * ‖yk - yStar‖ ^ 2 +
        (2 * params.gamma)⁻¹ * (quadNormSq MsPin vk - quadNormSq MsPin vNew) := by
  rw [SeparatedProblem.delta1_def, SeparatedProblem.delta1_def]
  exact delta1_sub_le_aux P.sparseB (isClosed_range_ySpace P.sparseB)
    (isClosed_range_ySpace (P.sparseB.adjoint.comp P.sparseB)) P.sparseC
    params.gamma_pos params.lam_pos hlam hvk hvNew hyStar

/-- Bound `(54)` (`eq:M1starminusM1yk1upperbound`, lines 955–999) for
`\tilde{Δ}_2^ℓ(y*) - \tilde{Δ}_2^ℓ(y(ℓ+1))`. -/
theorem SeparatedProblem.tildeDelta2_sub_le {G : SimpleGraph V} (WA : WeightMatrixAssm V G)
    (params : IpluxParams) {yNew yStar : YSpace V d pTilde}
    {uk uNew zk zNew zStar : USpace V mTilde pTilde}
    (huNew : uNew = WA.WMat mTilde pTilde uk +
      params.rho⁻¹ • (P.denseB yNew - P.denseC - zk))
    (hzNew : zNew = zk + params.rho • WA.HMat mTilde pTilde uNew)
    (hzStar : zStar = P.denseB yStar - P.denseC)
    (hzk_range : zk ∈ (WA.HMat mTilde pTilde).range)
    (hzStar_range : zStar ∈ (WA.HMat mTilde pTilde).range) :
    let H := WA.HMat mTilde pTilde
    let HPin := H.moorePenrose (isClosed_range_uSpace H)
    P.tildeDelta2 WA params.rho uk zk yStar - P.tildeDelta2 WA params.rho uk zk yNew ≤
      (2 * params.rho)⁻¹ *
          (quadNormSq HPin (zk - zStar) - quadNormSq HPin (zNew - zStar)) +
        (params.rho / 2) *
          (quadNormSq (WA.WMat mTilde pTilde) uk - quadNormSq (WA.WMat mTilde pTilde) uNew) -
        params.rho⁻¹ * ⟪P.denseB yNew - P.denseC, P.denseB (yStar - yNew)⟫_ℝ +
        (2 * params.rho)⁻¹ * ‖P.denseB yStar - P.denseC‖ ^ 2 -
        (2 * params.rho)⁻¹ * ‖P.denseB yNew - P.denseC‖ ^ 2 := by
  intro H HPin
  have hlin_id : ⟪WA.WMat mTilde pTilde uk - params.rho⁻¹ • zk, P.denseB yStar - P.denseC⟫_ℝ -
      ⟪WA.WMat mTilde pTilde uk - params.rho⁻¹ • zk, P.denseB yNew - P.denseC⟫_ℝ =
      ⟪uNew, P.denseB (yStar - yNew)⟫_ℝ -
        params.rho⁻¹ * ⟪P.denseB yNew - P.denseC, P.denseB (yStar - yNew)⟫_ℝ := by
    have hwu : WA.WMat mTilde pTilde uk - params.rho⁻¹ • zk =
        uNew - params.rho⁻¹ • (P.denseB yNew - P.denseC) := by
      rw [huNew, smul_sub]
      abel
    have hBy : (P.denseB yStar - P.denseC) - (P.denseB yNew - P.denseC) =
        P.denseB (yStar - yNew) := by
      rw [map_sub]; abel
    rw [← inner_sub_right, hBy, hwu, inner_sub_left, real_inner_smul_left]
  have hB_split : P.denseB (yStar - yNew) = (zStar - zNew) +
      params.rho • WA.WMat mTilde pTilde (uk - uNew) -
      params.rho • (uNew - WA.WMat mTilde pTilde uNew - H uNew) := by
    have hByNew : P.denseB yNew - P.denseC =
        zk + params.rho • (uNew - WA.WMat mTilde pTilde uk) := by
      rw [huNew, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ params.rho_pos.ne', one_smul]
      abel
    have hzk_eq : zk = zNew - params.rho • H uNew := by rw [hzNew]; abel
    rw [map_sub]
    calc P.denseB yStar - P.denseB yNew
        = (P.denseB yStar - P.denseC) - (P.denseB yNew - P.denseC) := by abel
      _ = zStar - (zk + params.rho • (uNew - WA.WMat mTilde pTilde uk)) := by
          rw [hzStar, hByNew]
      _ = zStar - (zNew - params.rho • H uNew +
            params.rho • (uNew - WA.WMat mTilde pTilde uk)) := by
          rw [hzk_eq]
      _ = (zStar - zNew) + params.rho • WA.WMat mTilde pTilde (uk - uNew) -
          params.rho • (uNew - WA.WMat mTilde pTilde uNew - H uNew) := by
          simp only [map_sub, smul_sub]
          abel
  have huNew_le : ⟪uNew, P.denseB (yStar - yNew)⟫_ℝ ≤
      ⟪uNew, zStar - zNew⟫_ℝ + params.rho * ⟪uNew, WA.WMat mTilde pTilde (uk - uNew)⟫_ℝ := by
    rw [hB_split, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right]
    have hWH : 0 ≤ params.rho * ⟪uNew, uNew - WA.WMat mTilde pTilde uNew - H uNew⟫_ℝ := by
      have hle := WA.WMat_add_HMat_le uNew
      have hnn : 0 ≤ ⟪uNew, uNew - WA.WMat mTilde pTilde uNew - H uNew⟫_ℝ := by
        rw [inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq]
        have hadd : ⟪uNew, WA.WMat mTilde pTilde uNew + H uNew⟫_ℝ =
            ⟪uNew, WA.WMat mTilde pTilde uNew⟫_ℝ + ⟪uNew, H uNew⟫_ℝ := inner_add_right _ _ _
        linarith
      exact mul_nonneg params.rho_pos.le hnn
    linarith
  have hzNew_range : zNew ∈ H.range := by
    rw [hzNew]
    exact Submodule.add_mem _ hzk_range (Submodule.smul_mem _ _ ⟨uNew, rfl⟩)
  have hz_diff_range : zStar - zNew ∈ H.range := Submodule.sub_mem _ hzStar_range hzNew_range
  have hHPin_adj := moorePenrose_adjoint_of_selfAdjoint (WA.HMat_adjoint mTilde pTilde)
    (isClosed_range_uSpace H)
  have hHPin_psd := inner_moorePenrose_nonneg (WA.HMat_adjoint mTilde pTilde)
    WA.inner_HMat_nonneg (isClosed_range_uSpace H)
  have huz_le : ⟪uNew, zStar - zNew⟫_ℝ ≤
      (2 * params.rho)⁻¹ * (quadNormSq HPin (zk - zStar) - quadNormSq HPin (zNew - zStar)) := by
    have hHu : H uNew = params.rho⁻¹ • (zNew - zk) := by
      rw [hzNew, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ params.rho_pos.ne', one_smul]
    calc ⟪uNew, zStar - zNew⟫_ℝ = ⟪zStar - zNew, uNew⟫_ℝ := real_inner_comm _ _
      _ = ⟪zStar - zNew, HPin (H uNew)⟫_ℝ :=
          inner_eq_inner_moorePenrose_comp (WA.HMat_adjoint mTilde pTilde)
            (isClosed_range_uSpace H) hz_diff_range uNew
      _ = params.rho⁻¹ * ⟪HPin (zNew - zk), zStar - zNew⟫_ℝ := by
          rw [hHu, map_smul, real_inner_smul_right, real_inner_comm]
      _ = params.rho⁻¹ * ⟪HPin ((zk - zStar) - (zNew - zStar)), zNew - zStar⟫_ℝ := by
          have h1 : zNew - zk = -((zk - zStar) - (zNew - zStar)) := by abel
          have h2 : zStar - zNew = -(zNew - zStar) := by abel
          rw [h1, h2, map_neg, inner_neg_left, inner_neg_right, neg_neg]
      _ ≤ params.rho⁻¹ * ((1 / 2 : ℝ) *
            (quadNormSq HPin (zk - zStar) - quadNormSq HPin (zNew - zStar))) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 params.rho_pos.le)
          exact inner_sub_le_half_quadNormSq hHPin_adj hHPin_psd (zk - zStar) (zNew - zStar)
      _ = (2 * params.rho)⁻¹ *
            (quadNormSq HPin (zk - zStar) - quadNormSq HPin (zNew - zStar)) := by
          field_simp [params.rho_pos.ne']
  have huW_le : params.rho * ⟪uNew, WA.WMat mTilde pTilde (uk - uNew)⟫_ℝ ≤
      (params.rho / 2) *
        (quadNormSq (WA.WMat mTilde pTilde) uk - quadNormSq (WA.WMat mTilde pTilde) uNew) := by
    rw [real_inner_comm]
    have hstep := inner_sub_le_half_quadNormSq (WA.WMat_adjoint mTilde pTilde)
      WA.inner_WMat_nonneg uk uNew
    have hmul := mul_le_mul_of_nonneg_left hstep params.rho_pos.le
    linarith only [hmul]
  rw [SeparatedProblem.tildeDelta2_def, SeparatedProblem.tildeDelta2_def]
  linarith only [hlin_id, huNew_le, huz_le, huW_le]

/-- Bound `(56)` (`eq:M3starminusM3yk1upperbound`, lines 1001–1013) for
`\tilde{Δ}_3^ℓ(y*) - \tilde{Δ}_3^ℓ(y(ℓ+1))`. -/
theorem SeparatedProblem.tildeDelta3_sub_le (params : IpluxParams) {L : ℝ}
    {yk yNew yStar : YSpace V d pTilde} {qk qNew : QSpace V P.V_in pTilde pS}
    (hqk : QSpace.le 0 (qk + P.liftG yk))
    (hyStar : QSpace.le (P.liftG yStar) 0)
    (hG_lip : ‖P.liftG yNew - P.liftG yk‖ ≤ L * ‖yNew - yk‖)
    (hq_inner : (1 / 2 : ℝ) * (‖qNew‖ ^ 2 - ‖qk‖ ^ 2) - ‖P.liftG yNew‖ ^ 2 ≤
      ⟪qk, P.liftG yNew⟫_ℝ) :
    P.tildeDelta3 params.alpha qk yk yStar - P.tildeDelta3 params.alpha qk yk yNew ≤
      (1 / 2 : ℝ) * (‖qk‖ ^ 2 - ‖qNew‖ ^ 2) +
        (params.alpha / 2) * ‖yStar - yk‖ ^ 2 +
        (1 / 2 : ℝ) * (‖P.liftG yNew‖ ^ 2 - ‖P.liftG yk‖ ^ 2) +
        ((L ^ 2 - params.alpha) / 2) * ‖yNew - yk‖ ^ 2 := by
  have hstar_nonpos : ⟪qk + P.liftG yk, P.liftG yStar⟫_ℝ ≤ 0 := by
    have hneg : QSpace.le 0 (-P.liftG yStar) := QSpace.le_iff.2 fun i ↦
      ⟨coordLE_iff.2 fun ℓ ↦ by simpa using coordLE_iff.1 (QSpace.le_iff.1 hyStar i).1 ℓ,
       coordLE_iff.2 fun ℓ ↦ by simpa using coordLE_iff.1 (QSpace.le_iff.1 hyStar i).2 ℓ⟩
    have hnn := QSpace.inner_nonneg_of_le hqk hneg
    rw [inner_neg_right] at hnn
    linarith only [hnn]
  have hGG_ge : (1 / 2 : ℝ) * (‖P.liftG yk‖ ^ 2 + ‖P.liftG yNew‖ ^ 2) -
      (L ^ 2 / 2) * ‖yNew - yk‖ ^ 2 ≤ ⟪P.liftG yk, P.liftG yNew⟫_ℝ := by
    have hnorm : ‖P.liftG yNew - P.liftG yk‖ ^ 2 =
        ‖P.liftG yNew‖ ^ 2 - 2 * ⟪P.liftG yk, P.liftG yNew⟫_ℝ + ‖P.liftG yk‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm (P.liftG yNew) (P.liftG yk)]
    have hsq : ‖P.liftG yNew - P.liftG yk‖ ^ 2 ≤ (L * ‖yNew - yk‖) ^ 2 := by
      nlinarith [norm_nonneg (P.liftG yNew - P.liftG yk)]
    linarith only [hnorm, hsq, hG_lip]
  rw [inner_add_left] at hstar_nonpos
  rw [SeparatedProblem.tildeDelta3_def, SeparatedProblem.tildeDelta3_def, inner_add_left,
    inner_add_left]
  linarith only [hstar_nonpos, hq_inner, hGG_ge]

end SurrogateDiffBounds

end Papers.arxiv_2102_12989
