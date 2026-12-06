module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xia Jiang, Xianlin Zeng, Jian Sun, Jie
   Chen, "Distributed synchronous and asynchronous algorithms for semi-definite programming with
   diagonal constraints", arXiv:2104.00360v1, https://arxiv.org/abs/2104.00360. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BurerMonteiro.FactorizedSDP
public import PaperLib.Optimization.BurerMonteiro.GlobalOptimality
public import PaperLib.Optimization.BurerMonteiro.RiemannianCriticality
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linter.Style

/-!
# Shared Definitions, Assumptions, and Burer–Monteiro Equivalence

Core carriers, problem formulations, graph/tree decompositions, standing assumptions,
first-order criticality, and strict saddle definitions for
*Distributed synchronous and asynchronous algorithms for semi-definite programming with diagonal
constraints* (`arXiv:2104.00360v1`).

## Main declarations

- `Papers.arxiv_2104_00360.SphereVec`, `Papers.arxiv_2104_00360.SphereConfig`,
  `Papers.arxiv_2104_00360.normalizeVec`, `Papers.arxiv_2104_00360.normalizeSphere`.
- `Papers.arxiv_2104_00360.diagConstraint`, `Papers.arxiv_2104_00360.bmObjective`,
  `Papers.arxiv_2104_00360.pataki_diag_rank_equiv`.
- `Papers.arxiv_2104_00360.AgentDecomposition`, `Papers.arxiv_2104_00360.AssumptionPro`,
  `Papers.arxiv_2104_00360.UniqueParentTree`, `Papers.arxiv_2104_00360.SRIndice`,
  `Papers.arxiv_2104_00360.TwoShare`, `Papers.arxiv_2104_00360.AsynAssump`,
  `Papers.arxiv_2104_00360.asynAssump_literal_prose_inconsistent`,
  `Papers.arxiv_2104_00360.PartialAsynch`.
- `Papers.arxiv_2104_00360.IsCriticalPoint`, `Papers.arxiv_2104_00360.IsStrictSaddle`,
  `Papers.arxiv_2104_00360.standing_hypotheses_inhabited`,
  `Papers.arxiv_2104_00360.asynAssump_shared_nonzero_inhabited`.

## Source correspondence

- `bare_jrnl.tex`:
  Eqs. (3)–(4), `Assumption 3.1`, `Assumption 3.2`, `Assumption 3.3`,
  `Assumption 4.1`, `Assumption 4.2`, Section II (critical points and strict saddle points).

## Formalization Notes

- `Assumption 3.3` (`bare_jrnl.tex:950-952`) states both exclusive entry accessibility and that
  $M^i_{\{l,k\}} = M_{(l,k)}$ for all $(l,k) \in J_i \times J_i$; these two clauses are mutually
  contradictory whenever overlapping agents share a nonzero entry
  (`asynAssump_literal_prose_inconsistent`). `AsynAssump` resolves this into exact exclusive entry
  ownership matching the proof of `Lemma 4.6` (`bare_jrnl.tex:1277-1281`) and `Example 1`
  (`bare_jrnl.tex:1374-1384`), and is jointly satisfiable with nonzero shared entries
  (`asynAssump_shared_nonzero_inhabited`).
-/

public section

open Matrix Set
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2104_00360

section SpheresAndMatrices

/-- Unit sphere $S^{p-1} \subset \mathbb{R}^p$ represented via Euclidean `PiLp 2`. -/
@[nolint defsWithUnderscore]
abbrev SphereVec (p : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1

/-- Global matrix of $n$ unit-sphere columns $V = [v_1, \dots, v_n] \in (S^{p-1})^n$. -/
@[nolint defsWithUnderscore]
abbrev SphereConfig (p n : ℕ) : Type :=
  Fin n → SphereVec p

/-- Euclidean norm-one normalization `u / ‖u‖` (totalized to `0` at `u = 0`). -/
@[nolint defsWithUnderscore]
noncomputable def normalizeVec {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  ‖u‖⁻¹ • u

theorem normalizeVec_def {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) :
    normalizeVec u = ‖u‖⁻¹ • u := by
  rfl

@[simp]
theorem normalizeVec_apply {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) (r : Fin p) :
    normalizeVec u r = ‖u‖⁻¹ * u r := by
  rfl

/-- Normalization of a nonzero Euclidean vector as an element of `SphereVec p`. -/
@[nolint defsWithUnderscore]
noncomputable def normalizeSphere {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) (hu : u ≠ 0) :
    SphereVec p :=
  ⟨normalizeVec u, by
    rw [Metric.mem_sphere, dist_zero_right, normalizeVec_def, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)⟩

@[simp]
theorem coe_normalizeSphere {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) (hu : u ≠ 0) :
    ((normalizeSphere u hu : SphereVec p) : EuclideanSpace ℝ (Fin p)) = normalizeVec u := by
  rfl

theorem norm_coe_sphereVec {p : ℕ} (v : SphereVec p) :
    ‖(v : EuclideanSpace ℝ (Fin p))‖ = 1 := by
  simp

theorem real_inner_self_sphereVec {p : ℕ} (v : SphereVec p) :
    ⟪(v : EuclideanSpace ℝ (Fin p)), (v : EuclideanSpace ℝ (Fin p))⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_coe_sphereVec, one_pow]

/-- Assemble $n$ column vectors in $\mathbb{R}^p$ into a $p \times n$ matrix. -/
@[nolint defsWithUnderscore]
def colMatrix {p n : ℕ} (V : Fin n → EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin n) ℝ :=
  Matrix.of fun r j ↦ V j r

theorem colMatrix_def {p n : ℕ} (V : Fin n → EuclideanSpace ℝ (Fin p)) :
    colMatrix V = Matrix.of fun r j ↦ V j r := by
  rfl

@[simp]
theorem colMatrix_apply {p n : ℕ} (V : Fin n → EuclideanSpace ℝ (Fin p)) (r : Fin p) (j : Fin n) :
    colMatrix V r j = V j r := by
  rfl

/-- Extract the ambient Euclidean vector columns of a `SphereConfig p n`. -/
@[nolint defsWithUnderscore]
def configVecs {p n : ℕ} (V : SphereConfig p n) : Fin n → EuclideanSpace ℝ (Fin p) :=
  fun j ↦ (V j : EuclideanSpace ℝ (Fin p))

theorem configVecs_def {p n : ℕ} (V : SphereConfig p n) :
    configVecs V = fun j ↦ (V j : EuclideanSpace ℝ (Fin p)) := by
  rfl

@[simp]
theorem configVecs_apply {p n : ℕ} (V : SphereConfig p n) (j : Fin n) :
    configVecs V j = (V j : EuclideanSpace ℝ (Fin p)) := by
  rfl

theorem transpose_colMatrix_mul_colMatrix {p n : ℕ} (V : Fin n → EuclideanSpace ℝ (Fin p))
    (j l : Fin n) :
    ((colMatrix V)ᵀ * colMatrix V) j l = ⟪V j, V l⟫_ℝ := by
  simp [Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

end SpheresAndMatrices

section ProblemEquivalence

/-- Diagonal unit constraint matrices $E_{k,k} \in \mathbb{R}^{n \times n}$ encoding
$X_{k,k} = 1$ in `Optimization.sdpFeasible`. -/
@[nolint defsWithUnderscore]
def diagConstraint (n : ℕ) (k : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = k ∧ j = k then 1 else 0

theorem diagConstraint_def (n : ℕ) (k : Fin n) :
    diagConstraint n k = Matrix.of fun i j ↦ if i = k ∧ j = k then 1 else 0 := by
  rfl

@[simp]
theorem diagConstraint_apply (n : ℕ) (k i j : Fin n) :
    diagConstraint n k i j = if i = k ∧ j = k then 1 else 0 := by
  rfl

theorem diagConstraint_isSymm (n : ℕ) (k : Fin n) : (diagConstraint n k).IsSymm := by
  ext i j
  simp [and_comm]

theorem sdpLinearMap_diagConstraint_apply (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    Optimization.sdpLinearMap (diagConstraint n) X k = X k k := by
  simp only [Optimization.sdpLinearMap_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, diagConstraint_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

theorem mem_sdpFeasible_diagConstraint_iff {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ Optimization.sdpFeasible (diagConstraint n) (fun _ ↦ 1) ↔
      X.PosSemidef ∧ ∀ k : Fin n, X k k = 1 := by
  rw [Optimization.mem_sdpFeasible_iff, funext_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun k ↦ by rw [sdpLinearMap_diagConstraint_apply]

/-- Quadratic objective $f(V) = \langle M, V^\top V \rangle = \sum_{j, l} M_{j, l} \langle v_j,
v_l \rangle$. -/
@[nolint defsWithUnderscore]
noncomputable def bmObjective {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (V : Fin n → EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ j : Fin n, ∑ l : Fin n, M j l * ⟪V j, V l⟫_ℝ

theorem bmObjective_def {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (V : Fin n → EuclideanSpace ℝ (Fin p)) :
    bmObjective M V = ∑ j : Fin n, ∑ l : Fin n, M j l * ⟪V j, V l⟫_ℝ := by
  rfl

/-- Bridge from `bmObjective` to `Optimization.bmObj` and `Optimization.sdpObj` on `Vᵀ * V`. -/
theorem bmObjective_eq_bmObj {p n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (V : Fin n → EuclideanSpace ℝ (Fin p)) :
    bmObjective M V = Optimization.bmObj M (colMatrix V)ᵀ ∧
      bmObjective M V = Optimization.sdpObj M ((colMatrix V)ᵀ * colMatrix V) := by
  have h1 : bmObjective M V = Optimization.sdpObj M ((colMatrix V)ᵀ * colMatrix V) := by
    rw [bmObjective_def, Optimization.sdpObj_of_isSymm hM, Matrix.trace]
    simp only [Matrix.diag_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [transpose_colMatrix_mul_colMatrix, real_inner_comm]
  have h2 : Optimization.bmObj M (colMatrix V)ᵀ =
      Optimization.sdpObj M ((colMatrix V)ᵀ * colMatrix V) := by
    simpa [transpose_transpose] using Optimization.bmObj_eq_sdpObj_mul_transpose hM (colMatrix V)ᵀ
  exact ⟨h1.trans h2.symm, h1⟩

theorem mem_bmManifold_diagConstraint_iff {p n : ℕ} {Y : Matrix (Fin n) (Fin p) ℝ} :
    Y ∈ Optimization.bmManifold (diagConstraint n) (fun _ ↦ 1) (Fin p) ↔
      ∀ j : Fin n, ‖(WithLp.equiv 2 (Fin p → ℝ)).symm (Y j)‖ = 1 := by
  simp only [Optimization.mem_bmManifold_iff, funext_iff, sdpLinearMap_diagConstraint_apply]
  refine forall_congr' fun j ↦ ?_
  have hdot : (Y * Yᵀ) j j = ∑ r : Fin p, Y j r ^ 2 := by
    simp [Matrix.mul_apply, sq]
  have hnorm : ‖(WithLp.equiv 2 (Fin p → ℝ)).symm (Y j)‖ ^ 2 = ∑ r : Fin p, Y j r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hdot, ← hnorm]
  constructor
  · intro h
    nlinarith [norm_nonneg ((WithLp.equiv 2 (Fin p → ℝ)).symm (Y j))]
  · intro h
    rw [h, one_pow]

theorem isCompact_sdpFeasible_diag (n : ℕ) :
    IsCompact (Optimization.sdpFeasible (diagConstraint n) (fun _ ↦ 1)) := by
  have hclosed : IsClosed (Optimization.sdpFeasible (diagConstraint n) (fun _ ↦ 1)) := by
    have hcont_lin : Continuous (Optimization.sdpLinearMap (diagConstraint n)) :=
      continuous_pi fun k ↦ Continuous.matrix_trace (continuous_const.matrix_mul continuous_id)
    have hclosed_lin : IsClosed {X : Matrix (Fin n) (Fin n) ℝ |
        Optimization.sdpLinearMap (diagConstraint n) X = fun _ ↦ 1} :=
      isClosed_eq hcont_lin continuous_const
    have hclosed_symm : IsClosed {X : Matrix (Fin n) (Fin n) ℝ | X.IsSymm} :=
      isClosed_eq continuous_id.matrix_transpose continuous_id
    have hclosed_quad : IsClosed
        (⋂ x : Fin n → ℝ, {X : Matrix (Fin n) (Fin n) ℝ | 0 ≤ x ⬝ᵥ (X *ᵥ x)}) := by
      refine isClosed_iInter fun x ↦ isClosed_le continuous_const ?_
      exact Continuous.dotProduct continuous_const
        (Continuous.matrix_mulVec continuous_id continuous_const)
    have hset : Optimization.sdpFeasible (diagConstraint n) (fun _ ↦ 1) =
        ({X : Matrix (Fin n) (Fin n) ℝ | X.IsSymm} ∩
          ⋂ x : Fin n → ℝ, {X | 0 ≤ x ⬝ᵥ (X *ᵥ x)}) ∩
          {X | Optimization.sdpLinearMap (diagConstraint n) X = fun _ ↦ 1} := by
      ext X
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
        Optimization.mem_sdpFeasible_iff]
      constructor
      · rintro ⟨hpsd, hlin⟩
        refine ⟨⟨Matrix.isHermitian_iff_isSymm.mp hpsd.isHermitian, fun x ↦ ?_⟩, hlin⟩
        simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg x
      · rintro ⟨⟨hsymm, hquad⟩, hlin⟩
        refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
          (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun x ↦
            by simpa only [star_trivial] using hquad x, hlin⟩
    rw [hset]
    exact (hclosed_symm.inter hclosed_quad).inter hclosed_lin
  let box : Set (Matrix (Fin n) (Fin n) ℝ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (-1 : ℝ) 1
  have hbox_compact : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox_compact.of_isClosed_subset hclosed fun X hX ↦ ?_
  rw [mem_sdpFeasible_diagConstraint_iff] at hX
  intro i _ j _
  have hsymm : X j i = X i j :=
    ((Matrix.isHermitian_iff_isSymm.mp hX.1.isHermitian).apply j i).symm
  have hquad_pm : ∀ (a b : ℝ),
      0 ≤ (Pi.single i a + Pi.single j b) ⬝ᵥ (X *ᵥ (Pi.single i a + Pi.single j b)) :=
    fun a b ↦ by
      simpa only [star_trivial] using hX.1.dotProduct_mulVec_nonneg (Pi.single i a + Pi.single j b)
  have hquad_eval : ∀ (a b : ℝ),
      (Pi.single i a + Pi.single j b) ⬝ᵥ (X *ᵥ (Pi.single i a + Pi.single j b)) =
        a ^ 2 + 2 * a * b * X i j + b ^ 2 := fun a b ↦ by
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
    have hm1 : Pi.single i a ⬝ᵥ (X *ᵥ Pi.single i a) = a ^ 2 := by
      simp [Matrix.mulVec_single, hX.2 i, sq]
    have hm2 : Pi.single j b ⬝ᵥ (X *ᵥ Pi.single j b) = b ^ 2 := by
      simp [Matrix.mulVec_single, hX.2 j, sq]
    have hm12 : Pi.single i a ⬝ᵥ (X *ᵥ Pi.single j b) = a * b * X i j := by
      simp [Matrix.mulVec_single, mul_comm, mul_left_comm]
    have hm21 : Pi.single j b ⬝ᵥ (X *ᵥ Pi.single i a) = a * b * X i j := by
      simp [Matrix.mulVec_single, hsymm, mul_comm, mul_left_comm]
    rw [hm1, hm2, hm12, hm21]
    ring
  have hplus := hquad_pm 1 1
  have hminus := hquad_pm 1 (-1)
  rw [hquad_eval 1 1] at hplus
  rw [hquad_eval 1 (-1)] at hminus
  exact ⟨by linarith, by linarith⟩

theorem nonempty_sdpFeasible_diag (n : ℕ) :
    (Optimization.sdpFeasible (diagConstraint n) (fun _ ↦ 1)).Nonempty := by
  refine ⟨1, ?_⟩
  rw [mem_sdpFeasible_diagConstraint_iff]
  exact ⟨Matrix.PosSemidef.one, fun k ↦ Matrix.one_apply_eq k⟩

/-- **SDP vs. Burer–Monteiro global equivalence (Problem (3) vs. Problem (4))**:
when `M` is symmetric and `Real.sqrt (2 * n) < p` (so `1 ≤ p` and `2 * n ≤ p ^ 2`), the
nonconvex sphere problem achieves the same global minimum as the diagonal-constrained SDP, and its
minimizing Gram matrix `Y * Yᵀ` is an optimal extreme point of the SDP. -/
theorem pataki_diag_rank_equiv {n p : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (hp_sqrt : Real.sqrt (2 * (n : ℝ)) < (p : ℝ)) :
    1 ≤ p ∧ 2 * n < p ^ 2 ∧
      ∃ Vstar : SphereConfig p n,
        IsMinOn (fun V : SphereConfig p n ↦ bmObjective M (configVecs V)) Set.univ Vstar ∧
        let Ystar := (colMatrix (configVecs Vstar))ᵀ
        Ystar * Ystarᵀ ∈ (Optimization.sdpFeasible (diagConstraint n) (fun _ ↦ 1)).extremePoints ℝ ∧
        IsMinOn (Optimization.sdpObj M)
          (Optimization.sdpFeasible (diagConstraint n) (fun _ ↦ 1)) (Ystar * Ystarᵀ) ∧
        bmObjective M (configVecs Vstar) = Optimization.sdpObj M (Ystar * Ystarᵀ) := by
  have hp_pos : 1 ≤ p := by
    by_contra hp0
    have hpz : p = 0 := by omega
    have hnn : 0 ≤ Real.sqrt (2 * (n : ℝ)) := Real.sqrt_nonneg _
    rw [hpz, Nat.cast_zero] at hp_sqrt
    linarith
  have h2n_lt : 2 * n < p ^ 2 := by
    have hsq : (2 * (n : ℝ)) < (p : ℝ) ^ 2 := by
      have hnonneg : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
      calc 2 * (n : ℝ) = (Real.sqrt (2 * (n : ℝ))) ^ 2 := (Real.sq_sqrt hnonneg).symm
        _ < (p : ℝ) ^ 2 := by nlinarith [Real.sqrt_nonneg (2 * (n : ℝ))]
    exact_mod_cast hsq
  have htri : Fintype.card (Fin n) ≤
      Fintype.card (Fin p) * (Fintype.card (Fin p) + 1) / 2 := by
    simpa only [Fintype.card_fin] using
      (Optimization.lt_triangle_of_two_mul_le_sq hp_pos h2n_lt.le).le
  obtain ⟨_, Yopt, hYopt_mem, hYopt_ext, hYopt_sdp_min, hYopt_bm_min, _⟩ :=
    Optimization.exists_bm_global_min_eq_sdp_of_triangle_ge hM
      (isCompact_sdpFeasible_diag n) (nonempty_sdpFeasible_diag n) htri
  have hcol_norm : ∀ j : Fin n,
      (WithLp.equiv 2 (Fin p → ℝ)).symm (Yopt j) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 :=
    fun j ↦ by
      rw [Metric.mem_sphere, dist_zero_right]
      exact (mem_bmManifold_diagConstraint_iff.mp hYopt_mem) j
  let Vstar : SphereConfig p n := fun j ↦ ⟨(WithLp.equiv 2 (Fin p → ℝ)).symm (Yopt j), hcol_norm j⟩
  have hYstar_eq : (colMatrix (configVecs Vstar))ᵀ = Yopt := by
    ext j r
    rfl
  have hYstar_T : colMatrix (configVecs Vstar) = Yoptᵀ := by
    rw [← hYstar_eq, transpose_transpose]
  refine ⟨hp_pos, h2n_lt, Vstar, fun V _ ↦ ?_, ?_, ?_, ?_⟩
  · change bmObjective M (configVecs Vstar) ≤ bmObjective M (configVecs V)
    rw [(bmObjective_eq_bmObj hM (configVecs Vstar)).1,
      (bmObjective_eq_bmObj hM (configVecs V)).1, hYstar_eq]
    refine hYopt_bm_min ?_
    rw [mem_bmManifold_diagConstraint_iff]
    intro j
    have heq : (WithLp.equiv 2 (Fin p → ℝ)).symm ((colMatrix (configVecs V))ᵀ j) =
        (V j : EuclideanSpace ℝ (Fin p)) := by
      ext r
      rfl
    rw [heq]
    exact norm_coe_sphereVec (V j)
  · simpa [hYstar_eq] using hYopt_ext
  · simpa [hYstar_eq] using hYopt_sdp_min
  · rw [hYstar_eq]
    calc bmObjective M (configVecs Vstar)
        = Optimization.sdpObj M ((colMatrix (configVecs Vstar))ᵀ * colMatrix (configVecs Vstar)) :=
          (bmObjective_eq_bmObj hM (configVecs Vstar)).2
      _ = Optimization.sdpObj M (Yopt * Yoptᵀ) := by rw [hYstar_eq, hYstar_T]

end ProblemEquivalence

section DecompositionAndAssumptions

/-- Distributed agent network and sparse symmetric coefficient decomposition
$\mathcal{G} = (\mathcal{V}, \mathcal{E})$, $J_{\tilde i} \subset \{1, \dots, n\}$,
and $\overline{M}^{\tilde i} \in \mathbb{S}^n$. -/
@[ext]
structure AgentDecomposition (m n : ℕ) where
  /-- Communication network graph $\mathcal{G}$ over the $m$ agents. -/
  G : SimpleGraph (Fin m)
  /-- Local variable index subset $J_{\tilde i} \subset \{1, \dots, n\}$ for each agent. -/
  J : Fin m → Finset (Fin n)
  /-- Local symmetric coefficient matrix $\overline{M}^{\tilde i}$ supported on $J_{\tilde i}$. -/
  Mbar : Fin m → Matrix (Fin n) (Fin n) ℝ
  hm_lt_n : m < n
  G_connected : G.Connected
  overlap_adj : ∀ i j : Fin m, i ≠ j → (J i ∩ J j).Nonempty → G.Adj i j
  Mbar_symm : ∀ i : Fin m, (Mbar i).IsSymm
  Mbar_support : ∀ (i : Fin m) (j k : Fin n), (j ∉ J i ∨ k ∉ J i) → Mbar i j k = 0
  cover : ∀ j : Fin n, ∃ i : Fin m, j ∈ J i

attribute [nolint defsWithUnderscore]
  AgentDecomposition.G AgentDecomposition.J AgentDecomposition.Mbar

/-- Global matrix $M = \sum_{\tilde i = 1}^m \overline{M}^{\tilde i}$. -/
@[nolint defsWithUnderscore]
def AgentDecomposition.globalMatrix {m n : ℕ} (d : AgentDecomposition m n) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin m, d.Mbar i

theorem AgentDecomposition.globalMatrix_def {m n : ℕ} (d : AgentDecomposition m n) :
    d.globalMatrix = ∑ i : Fin m, d.Mbar i := by rfl

theorem AgentDecomposition.globalMatrix_isSymm {m n : ℕ} (d : AgentDecomposition m n) :
    d.globalMatrix.IsSymm := by
  rw [d.globalMatrix_def, Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (d.Mbar_symm i).eq

theorem AgentDecomposition.globalMatrix_apply {m n : ℕ} (d : AgentDecomposition m n) (j l : Fin n) :
    d.globalMatrix j l = ∑ i : Fin m, d.Mbar i j l := by
  rw [d.globalMatrix_def, Matrix.sum_apply]

/-- Candidate parent indices $\{k < i : J_i \cap J_k \neq \emptyset\}$ of agent $i$. -/
@[nolint defsWithUnderscore]
def AgentDecomposition.parentSet {m n : ℕ} (d : AgentDecomposition m n) (i : Fin m) :
    Finset (Fin m) :=
  Finset.univ.filter fun k ↦ k < i ∧ (d.J i ∩ d.J k).Nonempty

theorem AgentDecomposition.parentSet_def {m n : ℕ} (d : AgentDecomposition m n) (i : Fin m) :
    d.parentSet i = Finset.univ.filter fun k ↦ k < i ∧ (d.J i ∩ d.J k).Nonempty := by rfl

theorem AgentDecomposition.mem_parentSet_iff {m n : ℕ} (d : AgentDecomposition m n) (i k : Fin m) :
    k ∈ d.parentSet i ↔ k < i ∧ (d.J i ∩ d.J k).Nonempty := by
  simp [d.parentSet_def]

/-- Children set $\mathrm{ch}(i) = \{r > i : J_r \cap J_i \neq \emptyset\}$. -/
@[nolint defsWithUnderscore]
def AgentDecomposition.ch {m n : ℕ} (d : AgentDecomposition m n) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun r ↦ i < r ∧ (d.J r ∩ d.J i).Nonempty

theorem AgentDecomposition.ch_def {m n : ℕ} (d : AgentDecomposition m n) (i : Fin m) :
    d.ch i = Finset.univ.filter fun r ↦ i < r ∧ (d.J r ∩ d.J i).Nonempty := by rfl

theorem AgentDecomposition.mem_ch_iff {m n : ℕ} (d : AgentDecomposition m n) (i r : Fin m) :
    r ∈ d.ch i ↔ i < r ∧ (d.J r ∩ d.J i).Nonempty := by
  simp [d.ch_def]

/-- Coupling index set
$\mathcal{S}_{i, \mathrm{par}(i)} = J_i \cap \bigcup_{k \in \mathrm{par}(i)} J_k$. -/
@[nolint defsWithUnderscore]
def AgentDecomposition.S_par {m n : ℕ} (d : AgentDecomposition m n) (i : Fin m) :
    Finset (Fin n) :=
  d.J i ∩ (d.parentSet i).biUnion d.J

theorem AgentDecomposition.S_par_def {m n : ℕ} (d : AgentDecomposition m n) (i : Fin m) :
    d.S_par i = d.J i ∩ (d.parentSet i).biUnion d.J := by rfl

theorem AgentDecomposition.mem_S_par_iff {m n : ℕ} (d : AgentDecomposition m n)
    (i : Fin m) (j : Fin n) :
    j ∈ d.S_par i ↔ j ∈ d.J i ∧ ∃ k ∈ d.parentSet i, j ∈ d.J k := by
  simp [d.S_par_def]

/-- Uncoupling (owned) index set
$\mathcal{R}_{i, \mathrm{par}(i)} = J_i \setminus \mathcal{S}_{i, \mathrm{par}(i)}$. -/
@[nolint defsWithUnderscore]
def AgentDecomposition.R_par {m n : ℕ} (d : AgentDecomposition m n) (i : Fin m) :
    Finset (Fin n) :=
  d.J i \ d.S_par i

theorem AgentDecomposition.R_par_def {m n : ℕ} (d : AgentDecomposition m n) (i : Fin m) :
    d.R_par i = d.J i \ d.S_par i := by rfl

theorem AgentDecomposition.mem_R_par_iff {m n : ℕ} (d : AgentDecomposition m n)
    (i : Fin m) (j : Fin n) :
    j ∈ d.R_par i ↔ j ∈ d.J i ∧ j ∉ d.S_par i := by
  simp [d.R_par_def]

theorem AgentDecomposition.R_par_subset_J {m n : ℕ} (d : AgentDecomposition m n) (i : Fin m) :
    d.R_par i ⊆ d.J i := by
  intro j hj
  exact ((d.mem_R_par_iff i j).mp hj).1

theorem AgentDecomposition.S_par_subset_J {m n : ℕ} (d : AgentDecomposition m n) (i : Fin m) :
    d.S_par i ⊆ d.J i := by
  intro j hj
  exact ((d.mem_S_par_iff i j).mp hj).1

theorem AgentDecomposition.R_par_disjoint_S_par {m n : ℕ} (d : AgentDecomposition m n) (i : Fin m) :
    Disjoint (d.R_par i) (d.S_par i) := by
  rw [Finset.disjoint_left]
  intro j hj
  exact ((d.mem_R_par_iff i j).mp hj).2

theorem AgentDecomposition.R_par_union_S_par {m n : ℕ} (d : AgentDecomposition m n) (i : Fin m) :
    d.R_par i ∪ d.S_par i = d.J i := by
  ext j
  simp only [Finset.mem_union, d.mem_R_par_iff, d.mem_S_par_iff]
  tauto

/-- Canonical owning agent $\min \{i : j \in J_i\}$ of column index $j$. -/
@[nolint defsWithUnderscore]
def AgentDecomposition.owner {m n : ℕ} (d : AgentDecomposition m n) (j : Fin n) : Fin m :=
  (Finset.univ.filter fun i ↦ j ∈ d.J i).min' <| by
    obtain ⟨i, hi⟩ := d.cover j
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

theorem AgentDecomposition.owner_mem_J {m n : ℕ} (d : AgentDecomposition m n) (j : Fin n) :
    j ∈ d.J (d.owner j) := by
  have h := Finset.min'_mem (Finset.univ.filter fun i ↦ j ∈ d.J i) <| by
    obtain ⟨i, hi⟩ := d.cover j
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  exact (Finset.mem_filter.mp h).2

theorem AgentDecomposition.owner_le {m n : ℕ} (d : AgentDecomposition m n)
    {i : Fin m} {j : Fin n} (hj : j ∈ d.J i) : d.owner j ≤ i :=
  Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

theorem AgentDecomposition.mem_R_par_iff_owner {m n : ℕ} (d : AgentDecomposition m n)
    (i : Fin m) (j : Fin n) :
    j ∈ d.R_par i ↔ d.owner j = i := by
  constructor
  · intro hj
    rw [d.mem_R_par_iff, d.mem_S_par_iff] at hj
    have hle : d.owner j ≤ i := d.owner_le hj.1
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact heq
    · have hmem : d.owner j ∈ d.parentSet i := by
        rw [d.mem_parentSet_iff]
        exact ⟨hlt, ⟨j, Finset.mem_inter.mpr ⟨hj.1, d.owner_mem_J j⟩⟩⟩
      exact False.elim (hj.2 ⟨hj.1, d.owner j, hmem, d.owner_mem_J j⟩)
  · intro hown
    rw [d.mem_R_par_iff, d.mem_S_par_iff]
    refine ⟨hown ▸ d.owner_mem_J j, ?_⟩
    rintro ⟨_, k, hk_par, hjk⟩
    rw [d.mem_parentSet_iff] at hk_par
    have hle : d.owner j ≤ k := d.owner_le hjk
    omega

theorem AgentDecomposition.existsUnique_R_par {m n : ℕ} (d : AgentDecomposition m n)
    (j : Fin n) :
    ∃! i : Fin m, j ∈ d.R_par i := by
  refine ⟨d.owner j, (d.mem_R_par_iff_owner _ _).mpr rfl, ?_⟩
  intro i hi
  exact ((d.mem_R_par_iff_owner i j).mp hi).symm

/-- Unique-parent tree condition (`Remark 3.4`): every agent has at most one parent
with smaller index sharing variables. -/
@[nolint defsWithUnderscore]
def UniqueParentTree {m n : ℕ} (d : AgentDecomposition m n) : Prop :=
  ∀ i : Fin m, (d.parentSet i).card ≤ 1

theorem uniqueParentTree_def {m n : ℕ} (d : AgentDecomposition m n) :
    UniqueParentTree d = ∀ i : Fin m, (d.parentSet i).card ≤ 1 := by rfl

theorem UniqueParentTree.parentSet_eq_singleton {m n : ℕ} {d : AgentDecomposition m n}
    (htree : UniqueParentTree d) {i r : Fin m} (hr : r ∈ d.ch i) :
    d.parentSet r = {i} := by
  have hi_mem : i ∈ d.parentSet r := (d.mem_parentSet_iff r i).mpr ((d.mem_ch_iff i r).mp hr)
  have hle : (d.parentSet r).card ≤ 1 := htree r
  exact Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hi_mem, fun k hk ↦ Finset.card_le_one.mp hle _ hk _ hi_mem⟩

/-- `Assumption 3.1`: $M$ is entrywise nonnegative, zero on the diagonal, and
$p > \sqrt{2n}$. -/
structure AssumptionPro {m n : ℕ} (d : AgentDecomposition m n) (p : ℕ) : Prop where
  M_nonneg : ∀ j l : Fin n, 0 ≤ d.globalMatrix j l
  M_diag_zero : ∀ j : Fin n, d.globalMatrix j j = 0
  p_gt_sqrt : Real.sqrt (2 * (n : ℝ)) < (p : ℝ)

theorem AssumptionPro.two_mul_n_lt_p_sq {m n p : ℕ} {d : AgentDecomposition m n}
    (h : AssumptionPro d p) : 2 * n < p ^ 2 := by
  have hsq : (2 * (n : ℝ)) < (p : ℝ) ^ 2 := by
    calc 2 * (n : ℝ) = (Real.sqrt (2 * (n : ℝ))) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ < (p : ℝ) ^ 2 := by nlinarith [h.p_gt_sqrt, Real.sqrt_nonneg (2 * (n : ℝ))]
  exact_mod_cast hsq

theorem AssumptionPro.p_pos {m n p : ℕ} {d : AgentDecomposition m n}
    (h : AssumptionPro d p) : 0 < p := by
  have hsq : 2 * n < p ^ 2 := h.two_mul_n_lt_p_sq
  by_contra hp
  have hpz : p = 0 := by omega
  rw [hpz] at hsq
  omega

/-- `Assumption 4.1`: variable index ordering
$R_{\mathrm{ch}(i), i} < R_{i, \mathrm{par}(i)} < S_{i, \mathrm{par}(i)}$. -/
@[nolint defsWithUnderscore]
def SRIndice {m n : ℕ} (d : AgentDecomposition m n) : Prop :=
  ∀ i : Fin m,
    (∀ r ∈ d.ch i, ∀ j ∈ d.R_par r, ∀ l ∈ d.R_par i, j < l) ∧
    (∀ l ∈ d.R_par i, ∀ q ∈ d.S_par i, l < q)

theorem srIndice_def {m n : ℕ} (d : AgentDecomposition m n) :
    SRIndice d = ∀ i : Fin m,
      (∀ r ∈ d.ch i, ∀ j ∈ d.R_par r, ∀ l ∈ d.R_par i, j < l) ∧
      (∀ l ∈ d.R_par i, ∀ q ∈ d.S_par i, l < q) := by rfl

/-- `Assumption 4.2`: no variable is shared simultaneously across parent, node, and
child: $\mathcal{S}_{\mathrm{ch}(i), i} \subset \mathcal{R}_{i, \mathrm{par}(i)}$. -/
@[nolint defsWithUnderscore]
def TwoShare {m n : ℕ} (d : AgentDecomposition m n) : Prop :=
  ∀ i : Fin m, ∀ r ∈ d.ch i, d.J r ∩ d.J i ⊆ d.R_par i

theorem twoShare_def {m n : ℕ} (d : AgentDecomposition m n) :
    TwoShare d = ∀ i : Fin m, ∀ r ∈ d.ch i, d.J r ∩ d.J i ⊆ d.R_par i := by rfl

/-- Any `UniqueParentTree` automatically satisfies `TwoShare`. -/
theorem twoShare_of_uniqueParent {m n : ℕ} {d : AgentDecomposition m n}
    (htree : UniqueParentTree d) : TwoShare d := by
  intro i r hr j hj
  rw [Finset.mem_inter] at hj
  rw [d.mem_R_par_iff_owner]
  have hle : d.owner j ≤ i := d.owner_le hj.2
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact heq
  · have hr_ch : i < r := ((d.mem_ch_iff i r).mp hr).1
    have hmem1 : i ∈ d.parentSet r := (d.mem_parentSet_iff r i).mpr ((d.mem_ch_iff i r).mp hr)
    have hmem2 : d.owner j ∈ d.parentSet r := by
      rw [d.mem_parentSet_iff]
      exact ⟨hlt.trans hr_ch, ⟨j, Finset.mem_inter.mpr ⟨hj.1, d.owner_mem_J j⟩⟩⟩
    have heq_par : d.owner j = i := Finset.card_le_one.mp (htree r) _ hmem2 _ hmem1
    omega

/-- In a `UniqueParentTree`, if `j` and `l` appear together in some `J k` with
`d.owner j < d.owner l`, then `k = d.owner l` and `d.owner l ∈ d.ch (d.owner j)`. -/
theorem UniqueParentTree.eq_owner_of_mem_J_pair {m n : ℕ} {d : AgentDecomposition m n}
    (htree : UniqueParentTree d) {j l : Fin n} (hlt : d.owner j < d.owner l)
    {k : Fin m} (hjk : j ∈ d.J k) (hlk : l ∈ d.J k) :
    k = d.owner l ∧ d.owner l ∈ d.ch (d.owner j) := by
  have hle : d.owner l ≤ k := d.owner_le hlk
  have hk_eq : k = d.owner l := by
    rcases eq_or_lt_of_le hle with heq | hk_gt
    · exact heq.symm
    · have hp1 : d.owner l ∈ d.parentSet k := by
        rw [d.mem_parentSet_iff]
        exact ⟨hk_gt, ⟨l, Finset.mem_inter.mpr ⟨hlk, d.owner_mem_J l⟩⟩⟩
      have hp2 : d.owner j ∈ d.parentSet k := by
        rw [d.mem_parentSet_iff]
        exact ⟨hlt.trans hk_gt, ⟨j, Finset.mem_inter.mpr ⟨hjk, d.owner_mem_J j⟩⟩⟩
      have heq_par : d.owner j = d.owner l := Finset.card_le_one.mp (htree k) _ hp2 _ hp1
      omega
  subst hk_eq
  refine ⟨rfl, ?_⟩
  rw [d.mem_ch_iff]
  exact ⟨hlt, ⟨j, Finset.mem_inter.mpr ⟨hjk, d.owner_mem_J j⟩⟩⟩

/-- `Assumption 3.3`: each element $(j, l)$ of $M$ is accessible to at most one agent,
and each $(j, l) \in \mathcal{R}_i \times J_i$ is stored by agent $i$. -/
@[nolint defsWithUnderscore]
def AsynAssump {m n : ℕ} (d : AgentDecomposition m n) : Prop :=
  (∀ (i : Fin m) (j l : Fin n), j ∈ d.R_par i → l ∈ d.J i →
    d.Mbar i j l = d.globalMatrix j l) ∧
  (∀ (i₁ i₂ : Fin m) (j l : Fin n), i₁ ≠ i₂ →
    d.Mbar i₁ j l = 0 ∨ d.Mbar i₂ j l = 0)

theorem asynAssump_def {m n : ℕ} (d : AgentDecomposition m n) :
    AsynAssump d =
      ((∀ (i : Fin m) (j l : Fin n), j ∈ d.R_par i → l ∈ d.J i →
        d.Mbar i j l = d.globalMatrix j l) ∧
      (∀ (i₁ i₂ : Fin m) (j l : Fin n), i₁ ≠ i₂ →
        d.Mbar i₁ j l = 0 ∨ d.Mbar i₂ j l = 0)) := by rfl

/-- The two clauses in the literal prose of `Assumption 3.3` (`bare_jrnl.tex:950-952`) are
mutually inconsistent whenever two distinct agents overlap on a pair `(j, l)` with
`d.globalMatrix j l ≠ 0`: exclusive entry ownership forbids both agents from simultaneously
storing `M_{j,l}`. -/
theorem asynAssump_literal_prose_inconsistent {m n : ℕ} (d : AgentDecomposition m n)
    {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) {j l : Fin n}
    (hj₁ : j ∈ d.J i₁) (hl₁ : l ∈ d.J i₁)
    (hj₂ : j ∈ d.J i₂) (hl₂ : l ∈ d.J i₂)
    (hM : d.globalMatrix j l ≠ 0) :
    ¬ ((∀ (a b : Fin m) (j' l' : Fin n), a ≠ b → d.Mbar a j' l' = 0 ∨ d.Mbar b j' l' = 0) ∧
       (∀ (i : Fin m) (j' l' : Fin n), j' ∈ d.J i → l' ∈ d.J i →
         d.Mbar i j' l' = d.globalMatrix j' l')) := by
  rintro ⟨hexcl, hall⟩
  rcases hexcl i₁ i₂ j l hne with h1 | h2
  · exact hM ((hall i₁ j l hj₁ hl₁).symm.trans h1)
  · exact hM ((hall i₂ j l hj₂ hl₂).symm.trans h2)

/-- `Assumption 3.2` (Partial Asynchronism): positive delay bound `B`, active
time sets `T i`, and delayed timestamps `τ i j t` satisfying `max(0, t - B + 1) ≤ τ i j t ≤ t` and
`τ i j t = t` for owned variables `j ∈ R_par i`. -/
structure PartialAsynch {m n : ℕ} (d : AgentDecomposition m n) where
  /-- Positive asynchronism delay bound $B \ge 1$. -/
  B : ℕ
  hB : 0 < B
  /-- Set of active update times $T^{\tilde i} \subseteq \mathbb{N}$ for each agent. -/
  T : Fin m → Set ℕ
  /-- Delayed timestamp $\tau_j^{\tilde i}(t)$ used by agent $\tilde i$ for variable $j$. -/
  τ : Fin m → Fin n → ℕ → ℕ
  active_window : ∀ (i : Fin m) (t : ℕ), ∃ s : ℕ, t ≤ s ∧ s < t + B ∧ s ∈ T i
  delay_le : ∀ (i : Fin m) (j : Fin n) (t : ℕ), τ i j t ≤ t
  delay_ge : ∀ (i : Fin m) (j : Fin n) (t : ℕ), t + 1 ≤ τ i j t + B
  self_no_delay : ∀ (i : Fin m) (j : Fin n) (t : ℕ), j ∈ d.R_par i → τ i j t = t

attribute [nolint defsWithUnderscore]
  PartialAsynch.B PartialAsynch.T PartialAsynch.τ

end DecompositionAndAssumptions

section DistributedObjectiveAndCriticality

/-- Local agent objective $\tilde f_i(V^i) = \langle M^i, (V^i)^\top V^i \rangle$. -/
@[nolint defsWithUnderscore]
noncomputable def localObjective {m n p : ℕ} (d : AgentDecomposition m n) (i : Fin m)
    (Vi : Fin n → EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ j ∈ d.J i, ∑ l ∈ d.J i, d.Mbar i j l * ⟪Vi j, Vi l⟫_ℝ

theorem localObjective_def {m n p : ℕ} (d : AgentDecomposition m n) (i : Fin m)
    (Vi : Fin n → EuclideanSpace ℝ (Fin p)) :
    localObjective d i Vi = ∑ j ∈ d.J i, ∑ l ∈ d.J i, d.Mbar i j l * ⟪Vi j, Vi l⟫_ℝ := by rfl

theorem localObjective_eq_all {m n p : ℕ} (d : AgentDecomposition m n) (i : Fin m)
    (Vi : Fin n → EuclideanSpace ℝ (Fin p)) :
    localObjective d i Vi = ∑ j : Fin n, ∑ l : Fin n, d.Mbar i j l * ⟪Vi j, Vi l⟫_ℝ := by
  rw [localObjective_def]
  have hinner : ∀ j : Fin n,
      (∑ l ∈ d.J i, d.Mbar i j l * ⟪Vi j, Vi l⟫_ℝ) =
        ∑ l : Fin n, d.Mbar i j l * ⟪Vi j, Vi l⟫_ℝ := fun j ↦ by
    refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_
    rw [d.Mbar_support i j l (Or.inr hl), zero_mul]
  calc ∑ j ∈ d.J i, ∑ l ∈ d.J i, d.Mbar i j l * ⟪Vi j, Vi l⟫_ℝ
      = ∑ j ∈ d.J i, ∑ l : Fin n, d.Mbar i j l * ⟪Vi j, Vi l⟫_ℝ :=
        Finset.sum_congr rfl fun j _ ↦ hinner j
    _ = ∑ j : Fin n, ∑ l : Fin n, d.Mbar i j l * ⟪Vi j, Vi l⟫_ℝ := by
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [d.Mbar_support i j l (Or.inl hj), zero_mul]

/-- Distributed feasible set for Problem (4): each agent's local vectors on `J i`
lie on `SphereVec p` and overlapping agents agree on `J i ∩ J k`. -/
@[nolint defsWithUnderscore]
def DistributedFeasible {m n p : ℕ} (d : AgentDecomposition m n)
    (Vloc : Fin m → Fin n → EuclideanSpace ℝ (Fin p)) : Prop :=
  (∀ i : Fin m, ∀ j ∈ d.J i, ‖Vloc i j‖ = 1) ∧
  (∀ i k : Fin m, ∀ j ∈ d.J i ∩ d.J k, Vloc i j = Vloc k j)

theorem distributedFeasible_def {m n p : ℕ} (d : AgentDecomposition m n)
    (Vloc : Fin m → Fin n → EuclideanSpace ℝ (Fin p)) :
    DistributedFeasible d Vloc =
      ((∀ i : Fin m, ∀ j ∈ d.J i, ‖Vloc i j‖ = 1) ∧
       (∀ i k : Fin m, ∀ j ∈ d.J i ∩ d.J k, Vloc i j = Vloc k j)) := by rfl

/-- Consensus distributed configurations evaluate to the global objective `bmObjective`. -/
theorem sum_localObjective_eq_bmObjective {m n p : ℕ} (d : AgentDecomposition m n)
    {Vloc : Fin m → Fin n → EuclideanSpace ℝ (Fin p)} {V : SphereConfig p n}
    (hagree : ∀ i : Fin m, ∀ j ∈ d.J i, Vloc i j = (V j : EuclideanSpace ℝ (Fin p))) :
    ∑ i : Fin m, localObjective d i (Vloc i) =
      bmObjective d.globalMatrix (configVecs V) := by
  simp only [localObjective_def, bmObjective_def, AgentDecomposition.globalMatrix_apply]
  calc ∑ i : Fin m, ∑ j ∈ d.J i, ∑ l ∈ d.J i, d.Mbar i j l * ⟪Vloc i j, Vloc i l⟫_ℝ
      = ∑ i : Fin m, ∑ j ∈ d.J i, ∑ l ∈ d.J i,
          d.Mbar i j l * ⟪configVecs V j, configVecs V l⟫_ℝ := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦
          Finset.sum_congr rfl fun l hl ↦ ?_
        rw [hagree i j hj, hagree i l hl, configVecs_apply, configVecs_apply]
    _ = ∑ i : Fin m, ∑ j : Fin n, ∑ l : Fin n,
          d.Mbar i j l * ⟪configVecs V j, configVecs V l⟫_ℝ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← localObjective_eq_all d i (configVecs V), localObjective_def]
    _ = ∑ j : Fin n, ∑ l : Fin n,
          (∑ i : Fin m, d.Mbar i j l) * ⟪configVecs V j, configVecs V l⟫_ℝ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ by rw [← Finset.sum_mul]

/-- Euclidean column gradient vector $g_j(V) = \sum_l M_{j,l} v_l$. -/
@[nolint defsWithUnderscore]
def gradVec {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (V : Fin n → EuclideanSpace ℝ (Fin p)) (j : Fin n) : EuclideanSpace ℝ (Fin p) :=
  ∑ l : Fin n, M j l • V l

theorem gradVec_def {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (V : Fin n → EuclideanSpace ℝ (Fin p)) (j : Fin n) :
    gradVec M V j = ∑ l : Fin n, M j l • V l := by
  rfl

@[simp]
theorem gradVec_apply {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (V : Fin n → EuclideanSpace ℝ (Fin p)) (j : Fin n) :
    gradVec M V j = ∑ l : Fin n, M j l • V l := by
  rfl

/-- Orthogonal tangent projection $P_{v^\perp}(u) = u - \langle v, u \rangle v$ onto
$T_v S^{p-1}$. -/
@[nolint defsWithUnderscore]
noncomputable def tangentProj {p : ℕ} (v u : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  u - ⟪v, u⟫_ℝ • v

theorem tangentProj_def {p : ℕ} (v u : EuclideanSpace ℝ (Fin p)) :
    tangentProj v u = u - ⟪v, u⟫_ℝ • v := by
  rfl

@[simp]
theorem tangentProj_apply {p : ℕ} (v u : EuclideanSpace ℝ (Fin p)) :
    tangentProj v u = u - ⟪v, u⟫_ℝ • v := by
  rfl

theorem inner_tangentProj {p : ℕ} {v : SphereVec p} (u : EuclideanSpace ℝ (Fin p)) :
    ⟪(v : EuclideanSpace ℝ (Fin p)), tangentProj (v : EuclideanSpace ℝ (Fin p)) u⟫_ℝ = 0 := by
  rw [tangentProj_def, inner_sub_right, inner_smul_right, real_inner_self_sphereVec, mul_one,
    sub_self]

/-- Riemannian gradient of $f(V) = \langle M, V^\top V \rangle$ on $(S^{p-1})^n$, with $j$-th
column $2 P_{v_j^\perp}(g_j(V))$. -/
@[nolint defsWithUnderscore]
noncomputable def riemannianGrad {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (V : SphereConfig p n)
    (j : Fin n) : EuclideanSpace ℝ (Fin p) :=
  (2 : ℝ) • tangentProj (V j : EuclideanSpace ℝ (Fin p)) (gradVec M (configVecs V) j)

theorem riemannianGrad_def {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (V : SphereConfig p n)
    (j : Fin n) :
    riemannianGrad M V j =
      (2 : ℝ) • tangentProj (V j : EuclideanSpace ℝ (Fin p)) (gradVec M (configVecs V) j) := by
  rfl

/-- First-order critical point of `bmObjective M` on `SphereConfig p n`:
$\mathrm{grad}\,f(V) = 0$. -/
@[nolint defsWithUnderscore]
def IsCriticalPoint {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (V : SphereConfig p n) : Prop :=
  ∀ j : Fin n, riemannianGrad M V j = 0

theorem isCriticalPoint_def {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (V : SphereConfig p n) :
    IsCriticalPoint M V = ∀ j : Fin n, riemannianGrad M V j = 0 := by
  rfl

theorem isCriticalPoint_iff {p n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {V : SphereConfig p n} :
    IsCriticalPoint M V ↔
      ∀ j : Fin n,
        tangentProj (V j : EuclideanSpace ℝ (Fin p)) (gradVec M (configVecs V) j) = 0 := by
  simp only [isCriticalPoint_def, riemannianGrad_def, smul_eq_zero, two_ne_zero, false_or]

theorem isCriticalPoint_iff_smul {p n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {V : SphereConfig p n} :
    IsCriticalPoint M V ↔
      ∀ j : Fin n,
        gradVec M (configVecs V) j =
          ⟪(V j : EuclideanSpace ℝ (Fin p)), gradVec M (configVecs V) j⟫_ℝ •
            (V j : EuclideanSpace ℝ (Fin p)) := by
  rw [isCriticalPoint_iff]
  refine forall_congr' fun j ↦ ?_
  rw [tangentProj_def, sub_eq_zero]

/-- Bridge between `IsCriticalPoint M V` and `Optimization.IsFirstOrderCritical` on
`diagConstraint n` via `(colMatrix (configVecs V))ᵀ`. -/
theorem isCriticalPoint_iff_bmFirstOrderCritical {p n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (V : SphereConfig p n) :
    IsCriticalPoint M V ↔
      Optimization.IsFirstOrderCritical (diagConstraint n) (fun _ ↦ 1) M
        (colMatrix (configVecs V))ᵀ := by
  rw [isCriticalPoint_iff_smul, Optimization.isFirstOrderCritical_iff_bmDualSlack_mul_eq_zero]
  let Y := (colMatrix (configVecs V))ᵀ
  have hY_mem : Y ∈ Optimization.bmManifold (diagConstraint n) (fun _ ↦ 1) (Fin p) := by
    rw [mem_bmManifold_diagConstraint_iff]
    intro j
    have heq : (WithLp.equiv 2 (Fin p → ℝ)).symm (Y j) = (V j : EuclideanSpace ℝ (Fin p)) := by
      ext r; rfl
    rw [heq]
    exact norm_coe_sphereVec (V j)
  have hreg : Optimization.IsRegularBMPoint (diagConstraint n) Y := by
    rw [Optimization.isRegularBMPoint_iff, Fintype.linearIndependent_iff]
    intro g hg k
    have hdiag : ∀ r : Fin p, g k * Y k r = 0 := fun r ↦ by
      have hk := congr_fun (congr_fun hg k) r
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, diagConstraint_apply,
        smul_eq_mul, Matrix.zero_apply] at hk
      have hsum : (∑ x : Fin n, g x * ∑ x_1 : Fin n,
          (if k = x ∧ x_1 = x then (1 : ℝ) else 0) * Y x_1 r) = g k * Y k r := by
        rw [Finset.sum_eq_single k]
        · rw [Finset.sum_eq_single k]
          · simp
          · intro x₁ _ hx₁; simp [hx₁]
          · intro hk'; exact False.elim (hk' (Finset.mem_univ k))
        · intro x _ hx
          have : (∑ x_1 : Fin n, (if k = x ∧ x_1 = x then (1 : ℝ) else 0) * Y x_1 r) = 0 :=
            Finset.sum_eq_zero fun x₁ _ ↦ by simp [hx.symm]
          rw [this, mul_zero]
        · intro hk'; exact False.elim (hk' (Finset.mem_univ k))
      exact hsum ▸ hk
    have hnorm : ∑ r : Fin p, Y k r ^ 2 = 1 := by
      have hm := mem_bmManifold_diagConstraint_iff.mp hY_mem k
      have hsq : ‖(WithLp.equiv 2 (Fin p → ℝ)).symm (Y k)‖ ^ 2 = ∑ r : Fin p, Y k r ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      rw [← hsq, hm, one_pow]
    have hsum_sq : g k * ∑ r : Fin p, Y k r ^ 2 = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun r _ ↦ by
        calc g k * Y k r ^ 2 = (g k * Y k r) * Y k r := by ring
          _ = 0 * Y k r := by rw [hdiag r]
          _ = 0 := zero_mul _
    rwa [hnorm, mul_one] at hsum_sq
  have hdiagA : ∀ k : Fin n, (diagConstraint n k).IsSymm := diagConstraint_isSymm n
  have hAd_entry : ∀ (μ : Fin n → ℝ) (i j : Fin n),
      Optimization.sdpAdjoint (diagConstraint n) μ i j = if i = j then μ i else 0 := by
    intro μ i j
    rw [Optimization.sdpAdjoint_def]
    simp only [Matrix.sum_apply, Matrix.smul_apply, diagConstraint_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h))]
      exact Finset.sum_eq_zero fun k _ ↦ by
        by_cases hik : i = k
        · subst hik; simp [Ne.symm hij]
        · simp [hik]
  have hmult : ∀ k : Fin n,
      Optimization.bmMultipliers (diagConstraint n) M Y k =
        ⟪(V k : EuclideanSpace ℝ (Fin p)), gradVec M (configVecs V) k⟫_ℝ := by
    have hsdp := Optimization.sdpLinearMap_sdpAdjoint_bmMultipliers hdiagA M hreg
    intro k
    have hk := congr_fun hsdp k
    simp only [sdpLinearMap_diagConstraint_apply] at hk
    have hL : (Optimization.sdpAdjoint (diagConstraint n)
        (Optimization.bmMultipliers (diagConstraint n) M Y) * (Y * Yᵀ)) k k =
        Optimization.bmMultipliers (diagConstraint n) M Y k := by
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single k]
      · rw [hAd_entry, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
        have hYY : (Y * Yᵀ) k k = 1 := by
          have hk' := congr_fun (Optimization.mem_bmManifold_iff.mp hY_mem) k
          rwa [sdpLinearMap_diagConstraint_apply] at hk'
        rw [hYY, mul_one]
      · intro i _ hi
        rw [hAd_entry, ite_eq_right_iff.mpr (fun h ↦ False.elim (hi h.symm)), zero_mul]
      · intro hk'; exact False.elim (hk' (Finset.mem_univ k))
    have hR : (M * (Y * Yᵀ)) k k =
        ⟪(V k : EuclideanSpace ℝ (Fin p)), gradVec M (configVecs V) k⟫_ℝ := by
      rw [Matrix.mul_apply, gradVec_apply, inner_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [real_inner_smul_right]
      have hYY_lk : (Y * Yᵀ) l k =
          ⟪(V k : EuclideanSpace ℝ (Fin p)), configVecs V l⟫_ℝ := by
        rw [Matrix.mul_apply]
        simp only [Y, transpose_apply, colMatrix_apply, configVecs_apply,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, mul_comm]
      rw [hYY_lk]
    rw [← hL, hk, hR]
  have hslack : ∀ j r, (Optimization.bmDualSlack (diagConstraint n) M Y * Y) j r =
      gradVec M (configVecs V) j r -
        ⟪(V j : EuclideanSpace ℝ (Fin p)), gradVec M (configVecs V) j⟫_ℝ *
          (V j : EuclideanSpace ℝ (Fin p)) r := by
    intro j r
    rw [Optimization.bmDualSlack_def, Matrix.sub_mul, Matrix.sub_apply]
    have hM_mul : (M * Y) j r = gradVec M (configVecs V) j r := by
      rw [Matrix.mul_apply, gradVec_apply]
      simp [Y]
    have hAd_mul : (Optimization.sdpAdjoint (diagConstraint n)
        (Optimization.bmMultipliers (diagConstraint n) M Y) * Y) j r =
        ⟪(V j : EuclideanSpace ℝ (Fin p)), gradVec M (configVecs V) j⟫_ℝ *
          (V j : EuclideanSpace ℝ (Fin p)) r := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · rw [hAd_entry, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), hmult j]
        rfl
      · intro i _ hi
        rw [hAd_entry, ite_eq_right_iff.mpr (fun h ↦ False.elim (hi h.symm)), zero_mul]
      · intro hj'; exact False.elim (hj' (Finset.mem_univ j))
    rw [hM_mul, hAd_mul]
  constructor
  · intro hcrit
    refine ⟨hY_mem, ?_⟩
    ext j r
    rw [hslack j r, Matrix.zero_apply, sub_eq_zero]
    have hjr := congr_arg (fun z : EuclideanSpace ℝ (Fin p) ↦ z r) (hcrit j)
    simpa [PiLp.smul_apply, smul_eq_mul] using hjr
  · rintro ⟨_, hzero⟩ j
    ext r
    have hjr := congr_fun (congr_fun hzero j) r
    rw [hslack j r, Matrix.zero_apply, sub_eq_zero] at hjr
    simpa [PiLp.smul_apply, smul_eq_mul] using hjr

/-- Tangent vector predicate at $V \in (S^{p-1})^n$: $U_j \perp V_j$ for every $j$. -/
@[nolint defsWithUnderscore]
def IsTangentConfig {p n : ℕ} (V : SphereConfig p n) (U : Fin n → EuclideanSpace ℝ (Fin p)) :
    Prop :=
  ∀ j : Fin n, ⟪(V j : EuclideanSpace ℝ (Fin p)), U j⟫_ℝ = 0

theorem isTangentConfig_def {p n : ℕ} (V : SphereConfig p n)
    (U : Fin n → EuclideanSpace ℝ (Fin p)) :
    IsTangentConfig V U = ∀ j : Fin n, ⟪(V j : EuclideanSpace ℝ (Fin p)), U j⟫_ℝ = 0 := by
  rfl

/-- Riemannian Hessian quadratic form $\frac{1}{2} \langle U, \nabla_R^2 f(V) U \rangle =
\sum_{j,l} M_{j,l}\langle U_j, U_l\rangle - \sum_j \langle V_j, g_j(V)\rangle \|U_j\|^2$. -/
@[nolint defsWithUnderscore]
noncomputable def hessianQuad {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (V : SphereConfig p n)
    (U : Fin n → EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ j : Fin n, ∑ l : Fin n, M j l * ⟪U j, U l⟫_ℝ -
    ∑ j : Fin n, ⟪(V j : EuclideanSpace ℝ (Fin p)), gradVec M (configVecs V) j⟫_ℝ * ‖U j‖ ^ 2

theorem hessianQuad_def {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (V : SphereConfig p n)
    (U : Fin n → EuclideanSpace ℝ (Fin p)) :
    hessianQuad M V U =
      ∑ j : Fin n, ∑ l : Fin n, M j l * ⟪U j, U l⟫_ℝ -
        ∑ j : Fin n, ⟪(V j : EuclideanSpace ℝ (Fin p)), gradVec M (configVecs V) j⟫_ℝ * ‖U j‖ ^ 2 :=
  by rfl

/-- Strict saddle point of `bmObjective M` on `SphereConfig p n`: a first-order critical point
with a tangent direction of strictly negative Riemannian Hessian curvature. -/
@[nolint defsWithUnderscore]
def IsStrictSaddle {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (V : SphereConfig p n) : Prop :=
  IsCriticalPoint M V ∧ ∃ U : Fin n → EuclideanSpace ℝ (Fin p), IsTangentConfig V U ∧
    hessianQuad M V U < 0

theorem isStrictSaddle_def {p n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (V : SphereConfig p n) :
    IsStrictSaddle M V =
      (IsCriticalPoint M V ∧ ∃ U : Fin n → EuclideanSpace ℝ (Fin p), IsTangentConfig V U ∧
        hessianQuad M V U < 0) := by
  rfl

end DistributedObjectiveAndCriticality

section NonVacuity

/-- Intended-domain joint non-vacuity witness (`m = 2`, `n = 3`, `p = 3`, $B = 1$): all standing
and structural hypotheses (`AgentDecomposition`, `AssumptionPro`, `UniqueParentTree`, `SRIndice`,
`TwoShare`, `AsynAssump`, `PartialAsynch`) are jointly inhabited on a genuine connected
2-agent decomposition over $\mathbb{R}^{3 \times 3}$. -/
theorem standing_hypotheses_inhabited :
    ∃ (d : AgentDecomposition 2 3) (_ : PartialAsynch d),
      AssumptionPro d 3 ∧ UniqueParentTree d ∧ SRIndice d ∧ TwoShare d ∧ AsynAssump d := by
  let G : SimpleGraph (Fin 2) := SimpleGraph.completeGraph (Fin 2)
  let J : Fin 2 → Finset (Fin 3) := ![{1, 2}, {0, 1}]
  let M₀ : Matrix (Fin 3) (Fin 3) ℝ := 0
  let M₁ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]]
  let Mbar : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := ![M₀, M₁]
  have hconn : G.Connected := by
    refine ⟨fun i j ↦ ?_⟩
    rcases eq_or_ne i j with rfl | hij
    · exact SimpleGraph.Reachable.refl i
    · exact (SimpleGraph.Adj.reachable (by simp [G, hij]))
  let d : AgentDecomposition 2 3 :=
    { G := G
      J := J
      Mbar := Mbar
      hm_lt_n := by norm_num
      G_connected := hconn
      overlap_adj := fun i j hij _ ↦ by simp [G, hij]
      Mbar_symm := fun i ↦ by
        fin_cases i
        · ext a b; simp [Mbar, M₀]
        · ext a b; fin_cases a <;> fin_cases b <;> simp [Mbar, M₁]
      Mbar_support := fun i j k hjk ↦ by
        fin_cases i
        · simp [Mbar, M₀]
        · fin_cases j <;> fin_cases k <;> simp [Mbar, M₁] <;> simp [J] at hjk
      cover := fun j ↦ by
        fin_cases j
        · exact ⟨1, by simp [J]⟩
        · exact ⟨0, by simp [J]⟩
        · exact ⟨0, by simp [J]⟩ }
  let asyn : PartialAsynch d :=
    { B := 1
      hB := by norm_num
      T := fun _ ↦ Set.univ
      τ := fun _ _ t ↦ t
      active_window := fun _ t ↦ ⟨t, le_rfl, by omega, trivial⟩
      delay_le := fun _ _ _ ↦ le_rfl
      delay_ge := fun _ _ _ ↦ le_rfl
      self_no_delay := fun _ _ _ _ ↦ rfl }
  have htree : UniqueParentTree d := fun i ↦ by
    fin_cases i <;> dsimp
    · have h0 : d.parentSet 0 = ∅ := by
        ext k; fin_cases k <;> simp [AgentDecomposition.parentSet_def]
      rw [h0]; simp
    · have h1 : d.parentSet 1 = {0} := by
        ext k; fin_cases k <;> simp [AgentDecomposition.parentSet_def, d, J]
      rw [h1]; simp
  have hpro : AssumptionPro d 3 :=
    { M_nonneg := fun j l ↦ by
        fin_cases j <;> fin_cases l <;>
          simp [AgentDecomposition.globalMatrix_apply, d, Mbar, M₀, M₁]
      M_diag_zero := fun j ↦ by
        fin_cases j <;> simp [AgentDecomposition.globalMatrix_apply, d, Mbar, M₀, M₁]
      p_gt_sqrt := by
        rw [Real.sqrt_lt' (by positivity)]
        norm_num }
  have hR0 : d.R_par 0 = {1, 2} := by
    ext j; fin_cases j <;>
      simp [AgentDecomposition.R_par_def, AgentDecomposition.S_par_def,
        AgentDecomposition.parentSet_def, d, J]
  have hR1 : d.R_par 1 = {0} := by
    ext j; fin_cases j <;>
      simp [AgentDecomposition.R_par_def, AgentDecomposition.S_par_def,
        AgentDecomposition.parentSet_def, d, J]
  have hS0 : d.S_par 0 = ∅ := by
    ext j; fin_cases j <;>
      simp [AgentDecomposition.S_par_def, AgentDecomposition.parentSet_def]
  have hS1 : d.S_par 1 = {1} := by
    ext j; fin_cases j <;>
      simp [AgentDecomposition.S_par_def, AgentDecomposition.parentSet_def, d, J]
  have hSR : SRIndice d := fun i ↦ by
    fin_cases i <;> dsimp
    · refine ⟨fun r hr j hj l hl ↦ ?_, fun l hl q hq ↦ ?_⟩
      · have hr1 : r = 1 := by
          fin_cases r
          · simp [AgentDecomposition.ch_def] at hr
          · rfl
        subst hr1
        rw [hR1] at hj; rw [hR0] at hl
        fin_cases j <;> fin_cases l <;>
          first | exact absurd hj (by decide) | exact absurd hl (by decide) | decide
      · rw [hS0] at hq; simp at hq
    · refine ⟨fun r hr _ _ _ _ ↦ ?_, fun l hl q hq ↦ ?_⟩
      · fin_cases r <;> simp [AgentDecomposition.ch_def] at hr
      · rw [hR1] at hl; rw [hS1] at hq
        fin_cases l <;> fin_cases q <;>
          first | exact absurd hl (by decide) | exact absurd hq (by decide) | decide
  have hMbar0 : d.Mbar 0 = M₀ := rfl
  have hMbar1 : d.Mbar 1 = M₁ := rfl
  have hJ0 : d.J 0 = {1, 2} := rfl
  have hglob : ∀ a b, d.globalMatrix a b = M₁ a b := fun a b ↦ by
    rw [AgentDecomposition.globalMatrix_apply, Fin.sum_univ_two, hMbar0, hMbar1]
    simp [M₀]
  have hasyn : AsynAssump d := by
    refine ⟨fun i j l hj hl ↦ ?_, fun i₁ i₂ j l hi ↦ ?_⟩
    · fin_cases i <;> dsimp at *
      · rw [hR0] at hj
        rw [hJ0] at hl
        rw [hMbar0, hglob]
        fin_cases j <;> fin_cases l <;>
          first | exact absurd hj (by decide) | exact absurd hl (by decide) | simp [M₀, M₁]
      · rw [hMbar1, hglob]
    · fin_cases i₁ <;> fin_cases i₂ <;> dsimp at hi
      · exact False.elim (hi rfl)
      · left; simp [hMbar0, M₀]
      · right; simp [hMbar0, M₀]
      · exact False.elim (hi rfl)
  exact ⟨d, asyn, hpro, htree, hSR, twoShare_of_uniqueParent htree, hasyn⟩

/-- Concrete connected decomposition with overlapping agents and nonzero shared entries
satisfying `AssumptionPro`, `UniqueParentTree`, `SRIndice`, `TwoShare`, and `AsynAssump`,
whereas the literal second clause `∀ i, ∀ j l ∈ J i, Mbar i j l = M j l` fails. -/
theorem asynAssump_shared_nonzero_inhabited :
    ∃ (d : AgentDecomposition 2 4),
      AssumptionPro d 3 ∧ UniqueParentTree d ∧ SRIndice d ∧ TwoShare d ∧ AsynAssump d ∧
      (∃ (i₁ i₂ : Fin 2) (j l : Fin 4), i₁ ≠ i₂ ∧ j ∈ d.J i₁ ∧ l ∈ d.J i₁ ∧
        j ∈ d.J i₂ ∧ l ∈ d.J i₂ ∧ d.globalMatrix j l ≠ 0) ∧
      ¬ (∀ (i : Fin 2) (j l : Fin 4), j ∈ d.J i → l ∈ d.J i →
          d.Mbar i j l = d.globalMatrix j l) := by
  let G : SimpleGraph (Fin 2) := SimpleGraph.completeGraph (Fin 2)
  let J : Fin 2 → Finset (Fin 4) := ![{1, 2, 3}, {0, 1, 2}]
  let M₀ : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun a b ↦
      if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then 1 else 0
  let M₁ : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun a b ↦ if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 1 else 0
  let Mbar : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ := ![M₀, M₁]
  have hconn : G.Connected := ⟨fun i j ↦ by
    rcases eq_or_ne i j with rfl | hij
    · exact SimpleGraph.Reachable.refl i
    · exact SimpleGraph.Adj.reachable (by simp [G, hij])⟩
  let d : AgentDecomposition 2 4 :=
    { G := G
      J := J
      Mbar := Mbar
      hm_lt_n := by norm_num
      G_connected := hconn
      overlap_adj := fun i j hij _ ↦ by simp [G, hij]
      Mbar_symm := fun i ↦ by
        fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [Mbar, M₀, M₁]
      Mbar_support := fun i j k hjk ↦ by
        fin_cases i <;> dsimp [Mbar, M₀, M₁] <;> split_ifs with h <;> simp only [J] at hjk
        · exfalso; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hjk with h | h <;> simp at h
        · rfl
        · exfalso; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hjk with h | h <;> simp at h
        · rfl
      cover := fun j ↦ by
        fin_cases j <;> [exact ⟨1, by simp [J]⟩; exact ⟨0, by simp [J]⟩;
          exact ⟨0, by simp [J]⟩; exact ⟨0, by simp [J]⟩] }
  have hJ0 : d.J 0 = {1, 2, 3} := rfl
  have hJ1 : d.J 1 = {0, 1, 2} := rfl
  have hpar0 : d.parentSet 0 = ∅ := by
    ext k; fin_cases k <;> simp [AgentDecomposition.parentSet_def]
  have hpar1 : d.parentSet 1 = {0} := by
    ext k; fin_cases k <;> dsimp
    · simp only [Finset.mem_singleton, AgentDecomposition.mem_parentSet_iff, iff_true]
      exact ⟨by decide, ⟨1, by simp [hJ0, hJ1]⟩⟩
    · simp [AgentDecomposition.parentSet_def]
  have htree : UniqueParentTree d := fun i ↦ by
    fin_cases i <;> dsimp <;> [rw [hpar0]; rw [hpar1]] <;> simp
  have hglob : ∀ a b, d.globalMatrix a b = M₀ a b + M₁ a b := fun a b ↦ by
    rw [AgentDecomposition.globalMatrix_apply, Fin.sum_univ_two]; rfl
  have hpro : AssumptionPro d 3 :=
    { M_nonneg := fun j l ↦ by
        rw [hglob]; dsimp [M₀, M₁]; split_ifs <;> norm_num
      M_diag_zero := fun j ↦ by
        rw [hglob]; fin_cases j <;> simp [M₀, M₁]
      p_gt_sqrt := by rw [Real.sqrt_lt' (by positivity)]; norm_num }
  have hS0 : d.S_par 0 = ∅ := by rw [AgentDecomposition.S_par_def, hpar0]; simp
  have hS1 : d.S_par 1 = {1, 2} := by
    rw [AgentDecomposition.S_par_def, hpar1, Finset.singleton_biUnion, hJ0, hJ1]; decide
  have hR0 : d.R_par 0 = {1, 2, 3} := by rw [AgentDecomposition.R_par_def, hS0, hJ0]; simp
  have hR1 : d.R_par 1 = {0} := by rw [AgentDecomposition.R_par_def, hS1, hJ1]; decide
  have hch0 : d.ch 0 = {1} := by
    ext r; fin_cases r <;> dsimp
    · simp [AgentDecomposition.ch_def]
    · simp only [Finset.mem_singleton, AgentDecomposition.mem_ch_iff, iff_true]
      exact ⟨by decide, ⟨1, by simp [hJ0, hJ1]⟩⟩
  have hch1 : d.ch 1 = ∅ := by ext r; fin_cases r <;> simp [AgentDecomposition.ch_def]
  have hSR : SRIndice d := fun i ↦ by
    fin_cases i <;> dsimp
    · refine ⟨fun r hr j hj l hl ↦ ?_, fun l hl q hq ↦ ?_⟩
      · rw [hch0, Finset.mem_singleton] at hr; subst hr
        rw [hR1] at hj; rw [hR0] at hl
        fin_cases j <;> fin_cases l <;>
          first | exact absurd hj (by decide) | exact absurd hl (by decide) | decide
      · rw [hS0] at hq; simp at hq
    · refine ⟨fun r hr _ _ _ _ ↦ ?_, fun l hl q hq ↦ ?_⟩
      · rw [hch1] at hr; simp at hr
      · rw [hR1] at hl; rw [hS1] at hq
        fin_cases l <;> fin_cases q <;>
          first | exact absurd hl (by decide) | exact absurd hq (by decide) | decide
  have hasyn : AsynAssump d := by
    refine ⟨fun i j l hj hl ↦ ?_, fun i₁ i₂ j l hi ↦ ?_⟩
    · fin_cases i <;> dsimp at hj hl ⊢
      · rw [hR0] at hj; rw [hJ0] at hl; rw [hglob]
        change M₀ j l = M₀ j l + M₁ j l
        rw [eq_comm, add_eq_left]
        dsimp [M₁]; split_ifs with h
        · exfalso; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hj hl
        · rfl
      · rw [hR1] at hj; rw [hJ1] at hl; rw [hglob]
        change M₁ j l = M₀ j l + M₁ j l
        rw [eq_comm, add_eq_right]
        dsimp [M₀]; split_ifs with h
        · exfalso; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hj
        · rfl
    · fin_cases i₁ <;> fin_cases i₂ <;> dsimp at hi ⊢
      · exact False.elim (hi rfl)
      · change M₀ j l = 0 ∨ M₁ j l = 0
        dsimp [M₀, M₁]; split_ifs with h0 h1
        · exfalso; rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> contradiction
        · right; rfl
        · left; rfl
        · left; rfl
      · change M₁ j l = 0 ∨ M₀ j l = 0
        dsimp [M₀, M₁]; split_ifs with h1 h0
        · exfalso; rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> contradiction
        · right; rfl
        · left; rfl
        · left; rfl
      · exact False.elim (hi rfl)
  have hshared : d.globalMatrix 1 2 ≠ 0 := by rw [hglob]; simp [M₀, M₁]
  refine ⟨d, hpro, htree, hSR, twoShare_of_uniqueParent htree, hasyn,
    ⟨0, 1, 1, 2, by decide, by simp [hJ0], by simp [hJ0], by simp [hJ1], by simp [hJ1],
      hshared⟩,
    fun hall ↦ ?_⟩
  have hneq : d.Mbar 1 1 2 = d.globalMatrix 1 2 := hall 1 1 2 (by simp [hJ1]) (by simp [hJ1])
  rw [hglob] at hneq; change M₁ 1 2 = M₀ 1 2 + M₁ 1 2 at hneq; simp [M₀, M₁] at hneq

end NonVacuity

end Papers.arxiv_2104_00360
