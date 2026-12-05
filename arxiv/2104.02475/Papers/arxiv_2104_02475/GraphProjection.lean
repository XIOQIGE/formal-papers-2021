module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jirong Yi, "Solving Large Scale Quadratic
   Constrained Basis Pursuit", arXiv:2104.02475, https://arxiv.org/abs/2104.02475. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MinimalCholesky
public import PaperLib.Optimization.ADMM.Basic

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Algebra.Order.Star.Real

/-!
# Graph Subspace Projection and KKT Linear System for QCBP

Formalization of the linear graph subspace $\mathcal{G} = \{(x, z) \mid A x = z\}$, its
indicator function $I_{\mathcal{G}}$, Euclidean nearest-point projection, KKT multiplier
characterization, and $2 \times 2$ block linear system from `arXiv:2104.02475v1`
(`qcbp_main.tex`).

## Main declarations

- `Papers.arxiv_2104_02475.qcbpGraphSet`, `Papers.arxiv_2104_02475.qcbpGraphSubmodule`,
  `Papers.arxiv_2104_02475.nonempty_qcbpGraphSet`,
  `Papers.arxiv_2104_02475.convex_qcbpGraphSet`,
  `Papers.arxiv_2104_02475.isClosed_qcbpGraphSet`,
  `Papers.arxiv_2104_02475.qcbpGraphIndicator`,
  `Papers.arxiv_2104_02475.isProper_qcbpGraphIndicator`,
  `Papers.arxiv_2104_02475.convex_epigraph_qcbpGraphIndicator`,
  `Papers.arxiv_2104_02475.lowerSemicontinuous_qcbpGraphIndicator`,
  `Papers.arxiv_2104_02475.qcbpGraphProj`, `Papers.arxiv_2104_02475.qcbpGraphProj_mem`,
  `Papers.arxiv_2104_02475.qcbpGraphProj_self`,
  `Papers.arxiv_2104_02475.qcbpGraphProj_eq_iff_isMinOn`,
  `Papers.arxiv_2104_02475.qcbpGraphProj_sub_adjoint_eq_zero`,
  `Papers.arxiv_2104_02475.mem_orthogonal_qcbpGraphSubmodule_iff`.
- `Papers.arxiv_2104_02475.IsGraphProjKKT`, `Papers.arxiv_2104_02475.IsGraphProjKKT.lam_eq`,
  `Papers.arxiv_2104_02475.toLp_eq_qcbpGraphProj_iff_exists_isGraphProjKKT`,
  `Papers.arxiv_2104_02475.toLp_eq_qcbpGraphProj_iff_existsUnique_isGraphProjKKT`,
  `Papers.arxiv_2104_02475.qcbpBlockMatrix`,
  `Papers.arxiv_2104_02475.toLp_eq_qcbpGraphProj_iff_blockMulVec`,
  `Papers.arxiv_2104_02475.blockMulVec_eq_iff_kktEqs`,
  `Papers.arxiv_2104_02475.toLp_eq_qcbpGraphProj_iff_kktEqs`,
  `Papers.arxiv_2104_02475.qcbpBlockMatrix_mulVec_injective`,
  `Papers.arxiv_2104_02475.qcbpBlockMatrix_mulVec_bijective`.

## Source correspondence

- `\eqref{Defn:GraphSet}`, `\eqref{Defn:ADMMiterates2inProjectionForm}`: graph subspace
  `qcbpGraphSet`, indicator `qcbpGraphIndicator`, and projection `qcbpGraphProj`.
- KKT conditions and $2 \times 2$ block linear system (`qcbp_main.tex`, lines 452--472):
  `IsGraphProjKKT`, `qcbpBlockMatrix`, and equivalences with `qcbpGraphProj`.

## Formalization Notes

Minor notation drift in lines 456--457 of `qcbp_main.tex` writing $(c, d)$ for the projection
target $(x, z)$ of `\eqref{Defn:ADMMiterates2inProjectionForm}`.
-/

@[expose] public section

namespace Papers.arxiv_2104_02475

open scoped Matrix InnerProductSpace

variable {m d : ℕ}

/-! ### Graph Subspace, Indicator, and Projection -/

section GraphSubspace

/-- The graph subspace $\mathcal{G} = \{(x, z) \in \mathbb{R}^d \times \mathbb{R}^m \mid Ax = z\}$
associated with a measurement matrix `A : Matrix (Fin m) (Fin d) ℝ`. -/
def qcbpGraphSet (A : Matrix (Fin m) (Fin d) ℝ) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) :=
  {p | A.toEuclideanLin p.ofLp.1 = p.ofLp.2}

/-- Definitional unfolding of `qcbpGraphSet`. -/
theorem qcbpGraphSet_def (A : Matrix (Fin m) (Fin d) ℝ) :
    qcbpGraphSet A = {p | A.toEuclideanLin p.ofLp.1 = p.ofLp.2} :=
  rfl

/-- Membership characterization of `qcbpGraphSet`. -/
@[simp, grind =]
theorem mem_qcbpGraphSet_iff {A : Matrix (Fin m) (Fin d) ℝ}
    {p : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))} :
    p ∈ qcbpGraphSet A ↔ A.toEuclideanLin p.ofLp.1 = p.ofLp.2 :=
  Iff.rfl

/-- The graph subspace $\mathcal{G}$ bundled as a real `Submodule`. -/
def qcbpGraphSubmodule (A : Matrix (Fin m) (Fin d) ℝ) :
    Submodule ℝ (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) where
  carrier := qcbpGraphSet A
  add_mem' {p q} hp hq := by
    simp only [mem_qcbpGraphSet_iff, WithLp.ofLp_add, Prod.fst_add,
      Prod.snd_add, map_add] at hp hq ⊢
    rw [hp, hq]
  zero_mem' := by simp [mem_qcbpGraphSet_iff]
  smul_mem' c {p} hp := by
    simp only [mem_qcbpGraphSet_iff, WithLp.ofLp_smul, Prod.smul_fst,
      Prod.smul_snd, map_smul] at hp ⊢
    rw [hp]

/-- Coercion of `qcbpGraphSubmodule` to a set equals `qcbpGraphSet`. -/
@[simp]
theorem coe_qcbpGraphSubmodule (A : Matrix (Fin m) (Fin d) ℝ) :
    (qcbpGraphSubmodule A :
      Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)))) = qcbpGraphSet A :=
  rfl

/-- Membership characterization of `qcbpGraphSubmodule`. -/
@[simp, grind =]
theorem mem_qcbpGraphSubmodule_iff {A : Matrix (Fin m) (Fin d) ℝ}
    {p : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))} :
    p ∈ qcbpGraphSubmodule A ↔ A.toEuclideanLin p.ofLp.1 = p.ofLp.2 :=
  Iff.rfl

/-- The graph subspace `qcbpGraphSet A` is nonempty (containing `0`). -/
theorem nonempty_qcbpGraphSet (A : Matrix (Fin m) (Fin d) ℝ) : (qcbpGraphSet A).Nonempty :=
  ⟨0, by simp⟩

/-- The graph subspace `qcbpGraphSet A` is convex over `ℝ`. -/
theorem convex_qcbpGraphSet (A : Matrix (Fin m) (Fin d) ℝ) : Convex ℝ (qcbpGraphSet A) :=
  (qcbpGraphSubmodule A).convex

/-- The graph subspace `qcbpGraphSet A` is closed. -/
theorem isClosed_qcbpGraphSet (A : Matrix (Fin m) (Fin d) ℝ) : IsClosed (qcbpGraphSet A) := by
  let L : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m) :=
    { toFun := fun p ↦ A.toEuclideanLin p.ofLp.1 - p.ofLp.2
      map_add' := fun p q ↦ by
        simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, map_add]
        abel
      map_smul' := fun c p ↦ by
        simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply,
          smul_sub] }
  have hcont : Continuous L := L.continuous_of_finiteDimensional
  have hset : qcbpGraphSet A = L ⁻¹' {0} := by
    ext p
    simp [L, sub_eq_zero]
  rw [hset]
  exact isClosed_singleton.preimage hcont

/-- Characteristic indicator function $I_{\mathcal{G}} : \mathbb{R}^{d+m} \to \overline{\mathbb{R}}$
of the graph subspace `qcbpGraphSet A`. -/
noncomputable def qcbpGraphIndicator (A : Matrix (Fin m) (Fin d) ℝ) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) → EReal :=
  VariationalAnalysis.charIndicator (qcbpGraphSet A)

/-- Definitional unfolding of `qcbpGraphIndicator`. -/
theorem qcbpGraphIndicator_def (A : Matrix (Fin m) (Fin d) ℝ) :
    qcbpGraphIndicator A = VariationalAnalysis.charIndicator (qcbpGraphSet A) :=
  rfl

/-- Inside `qcbpGraphSet A`, the graph indicator vanishes. -/
@[simp, grind =]
theorem qcbpGraphIndicator_of_mem {A : Matrix (Fin m) (Fin d) ℝ}
    {p : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))}
    (hp : p ∈ qcbpGraphSet A) : qcbpGraphIndicator A p = 0 :=
  VariationalAnalysis.charIndicator_of_mem hp

/-- Outside `qcbpGraphSet A`, the graph indicator equals `⊤`. -/
@[simp, grind =]
theorem qcbpGraphIndicator_of_notMem {A : Matrix (Fin m) (Fin d) ℝ}
    {p : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))}
    (hp : p ∉ qcbpGraphSet A) : qcbpGraphIndicator A p = ⊤ :=
  VariationalAnalysis.charIndicator_of_notMem hp

/-- The graph indicator `qcbpGraphIndicator A` never takes the value `⊥`. -/
@[simp, grind .]
theorem qcbpGraphIndicator_ne_bot (A : Matrix (Fin m) (Fin d) ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) :
    qcbpGraphIndicator A p ≠ ⊥ :=
  VariationalAnalysis.charIndicator_ne_bot _ p

/-- The graph indicator `qcbpGraphIndicator A` is proper: it never takes `⊥` and is finite at
`0`. -/
theorem isProper_qcbpGraphIndicator (A : Matrix (Fin m) (Fin d) ℝ) :
    (∀ p, qcbpGraphIndicator A p ≠ ⊥) ∧ ∃ p, qcbpGraphIndicator A p ≠ ⊤ :=
  ⟨qcbpGraphIndicator_ne_bot A, 0, by simp⟩

/-- The real epigraph of `qcbpGraphIndicator A` is convex. -/
theorem convex_epigraph_qcbpGraphIndicator (A : Matrix (Fin m) (Fin d) ℝ) :
    Convex ℝ {q : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) × ℝ |
      qcbpGraphIndicator A q.1 ≤ (q.2 : EReal)} :=
  VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr (convex_qcbpGraphSet A)

/-- The graph indicator `qcbpGraphIndicator A` is lower semicontinuous. -/
theorem lowerSemicontinuous_qcbpGraphIndicator (A : Matrix (Fin m) (Fin d) ℝ) :
    LowerSemicontinuous (qcbpGraphIndicator A) :=
  VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr (isClosed_qcbpGraphSet A)

/-- Euclidean nearest-point projection onto the graph subspace `qcbpGraphSet A`. -/
noncomputable def qcbpGraphProj (A : Matrix (Fin m) (Fin d) ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) :=
  Metric.nearestPointProj (qcbpGraphSet A) p

/-- Definitional unfolding of `qcbpGraphProj`. -/
theorem qcbpGraphProj_def (A : Matrix (Fin m) (Fin d) ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) :
    qcbpGraphProj A p = Metric.nearestPointProj (qcbpGraphSet A) p :=
  rfl

private lemma unpSet_qcbpGraphSet_eq_univ (A : Matrix (Fin m) (Fin d) ℝ) :
    Metric.unpSet (qcbpGraphSet A) = Set.univ :=
  Metric.unpSet_eq_univ_of_isClosed_convex (nonempty_qcbpGraphSet A) (isClosed_qcbpGraphSet A)
    (convex_qcbpGraphSet A)

/-- The graph projection `qcbpGraphProj A p` always belongs to `qcbpGraphSet A`. -/
theorem qcbpGraphProj_mem (A : Matrix (Fin m) (Fin d) ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) :
    qcbpGraphProj A p ∈ qcbpGraphSet A := by
  rw [qcbpGraphProj_def]
  exact Metric.nearestPointProj_mem_of_mem_unpSet (by rw [unpSet_qcbpGraphSet_eq_univ]; trivial)

/-- Any point already in `qcbpGraphSet A` is fixed by `qcbpGraphProj A`. -/
@[simp]
theorem qcbpGraphProj_self {A : Matrix (Fin m) (Fin d) ℝ}
    {p : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))}
    (hp : p ∈ qcbpGraphSet A) : qcbpGraphProj A p = p := by
  rw [qcbpGraphProj_def]
  exact Metric.nearestPointProj_of_mem hp

/-- Equivalence between `qcbpGraphProj A p = qStar` and solving the constrained quadratic
projection minimization problem on `qcbpGraphSet A`. -/
theorem qcbpGraphProj_eq_iff_isMinOn {A : Matrix (Fin m) (Fin d) ℝ}
    {p qStar : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))} :
    qcbpGraphProj A p = qStar ↔
      qStar ∈ qcbpGraphSet A ∧
        IsMinOn (fun q ↦ (1 / 2 : ℝ) * ‖q.ofLp.1 - p.ofLp.1‖ ^ 2 +
          (1 / 2 : ℝ) * ‖q.ofLp.2 - p.ofLp.2‖ ^ 2) (qcbpGraphSet A) qStar := by
  have hunp : p ∈ Metric.unpSet (qcbpGraphSet A) := by
    rw [unpSet_qcbpGraphSet_eq_univ]; trivial
  have hobj : ∀ q : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)),
      (1 / 2 : ℝ) * ‖q.ofLp.1 - p.ofLp.1‖ ^ 2 + (1 / 2 : ℝ) * ‖q.ofLp.2 - p.ofLp.2‖ ^ 2 =
        (1 / 2 : ℝ) * dist p q ^ 2 := fun q ↦ by
    have hsq : ‖q - p‖ ^ 2 = ‖q.ofLp.1 - p.ofLp.1‖ ^ 2 + ‖q.ofLp.2 - p.ofLp.2‖ ^ 2 := by
      simpa [WithLp.ofLp_fst, WithLp.ofLp_snd] using WithLp.prod_norm_sq_eq_of_L2 (q - p)
    rw [dist_eq_norm, norm_sub_rev p q, hsq]
    ring
  rw [qcbpGraphProj_def]
  constructor
  · rintro rfl
    have hproj := Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hunp
    rw [Metric.mem_metricProjSet_iff] at hproj
    refine ⟨hproj.1, isMinOn_iff.mpr fun q hq ↦ ?_⟩
    rw [hobj, hobj]
    have hle := hproj.2 q hq
    gcongr
  · rintro ⟨hqStar, hmin⟩
    have hmem : qStar ∈ Metric.metricProjSet (qcbpGraphSet A) p := by
      rw [Metric.mem_metricProjSet_iff]
      refine ⟨hqStar, fun q hq ↦ ?_⟩
      have hle : (1 / 2 : ℝ) * ‖qStar.ofLp.1 - p.ofLp.1‖ ^ 2 +
          (1 / 2 : ℝ) * ‖qStar.ofLp.2 - p.ofLp.2‖ ^ 2 ≤
          (1 / 2 : ℝ) * ‖q.ofLp.1 - p.ofLp.1‖ ^ 2 +
          (1 / 2 : ℝ) * ‖q.ofLp.2 - p.ofLp.2‖ ^ 2 := isMinOn_iff.mp hmin q hq
      rw [hobj, hobj] at hle
      have hsq : dist p qStar ^ 2 ≤ dist p q ^ 2 := by linarith
      nlinarith [dist_nonneg (x := p) (y := qStar), dist_nonneg (x := p) (y := q)]
    exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp hmem).symm

/-- Characterization of the orthogonal complement `(qcbpGraphSubmodule A)ᗮ`:
$q \in \mathcal{G}^\perp \iff A^{\mathrm{T}} q_2 + q_1 = 0$. -/
@[simp]
theorem mem_orthogonal_qcbpGraphSubmodule_iff {A : Matrix (Fin m) (Fin d) ℝ}
    {q : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))} :
    q ∈ (qcbpGraphSubmodule A)ᗮ ↔ Aᵀ.toEuclideanLin q.ofLp.2 + q.ofLp.1 = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h
    set v : EuclideanSpace ℝ (Fin d) := Aᵀ.toEuclideanLin q.ofLp.2 + q.ofLp.1
    have hv := h (WithLp.toLp 2 (v, A.toEuclideanLin v)) (by simp)
    have hinner : ⟪WithLp.toLp 2 (v, A.toEuclideanLin v), q⟫_ℝ = ⟪v, v⟫_ℝ := by
      rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp]
      dsimp only
      rw [real_inner_comm q.ofLp.2, Matrix.inner_toEuclideanLin_eq_inner_transpose,
        real_inner_comm v (Aᵀ.toEuclideanLin q.ofLp.2), ← inner_add_right, add_comm q.ofLp.1]
    rw [hinner, inner_self_eq_zero] at hv
    exact hv
  · intro hq w hw
    rw [mem_qcbpGraphSubmodule_iff] at hw
    rw [WithLp.prod_inner_apply]
    rw [← hw, real_inner_comm q.ofLp.2, Matrix.inner_toEuclideanLin_eq_inner_transpose,
      real_inner_comm w.ofLp.1 (Aᵀ.toEuclideanLin q.ofLp.2), ← inner_add_right, add_comm q.ofLp.1,
      hq, inner_zero_right]

private lemma sub_qcbpGraphProj_mem_orthogonal (A : Matrix (Fin m) (Fin d) ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) :
    p - qcbpGraphProj A p ∈ (qcbpGraphSubmodule A)ᗮ := by
  have hunp : p ∈ Metric.unpSet (qcbpGraphSet A) := by
    rw [unpSet_qcbpGraphSet_eq_univ]; trivial
  have hproj : qcbpGraphProj A p ∈ Metric.metricProjSet (qcbpGraphSet A) p := by
    rw [qcbpGraphProj_def]
    exact Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hunp
  have hinner := ((Metric.mem_metricProjSet_iff_inner_le_zero (convex_qcbpGraphSet A)).mp hproj).2
  rw [Submodule.mem_orthogonal]
  intro w hw
  have hp_mem : qcbpGraphProj A p ∈ qcbpGraphSubmodule A :=
    mem_qcbpGraphSubmodule_iff.mpr (mem_qcbpGraphSet_iff.mp (qcbpGraphProj_mem A p))
  have h1 := hinner (qcbpGraphProj A p + w) ((qcbpGraphSubmodule A).add_mem hp_mem hw)
  have h2 := hinner (qcbpGraphProj A p - w) ((qcbpGraphSubmodule A).sub_mem hp_mem hw)
  simp only [add_sub_cancel_left, sub_sub_cancel_left, inner_neg_right] at h1 h2
  rw [real_inner_comm]
  linarith

/-- Orthogonality invariant for the projection residual `r = p - qcbpGraphProj A p`:
$A^{\mathrm{T}} r_2 + r_1 = 0$. -/
theorem qcbpGraphProj_sub_adjoint_eq_zero (A : Matrix (Fin m) (Fin d) ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) :
    Aᵀ.toEuclideanLin (p - qcbpGraphProj A p).ofLp.2 + (p - qcbpGraphProj A p).ofLp.1 = 0 :=
  mem_orthogonal_qcbpGraphSubmodule_iff.mp (sub_qcbpGraphProj_mem_orthogonal A p)

private lemma qcbpGraphProj_eq_iff_mem_orthogonal {A : Matrix (Fin m) (Fin d) ℝ}
    {p qStar : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))} :
    qcbpGraphProj A p = qStar ↔ qStar ∈ qcbpGraphSet A ∧ p - qStar ∈ (qcbpGraphSubmodule A)ᗮ := by
  constructor
  · rintro rfl
    exact ⟨qcbpGraphProj_mem A p, sub_qcbpGraphProj_mem_orthogonal A p⟩
  · rintro ⟨hqStar, horth⟩
    have hunp : p ∈ Metric.unpSet (qcbpGraphSet A) := by
      rw [unpSet_qcbpGraphSet_eq_univ]; trivial
    have hmem : qStar ∈ Metric.metricProjSet (qcbpGraphSet A) p := by
      rw [Metric.mem_metricProjSet_iff_inner_le_zero (convex_qcbpGraphSet A)]
      refine ⟨hqStar, fun w hw ↦ ?_⟩
      have hsub : w - qStar ∈ qcbpGraphSubmodule A :=
        (qcbpGraphSubmodule A).sub_mem (mem_qcbpGraphSubmodule_iff.mpr hw)
          (mem_qcbpGraphSubmodule_iff.mpr hqStar)
      rw [Submodule.mem_orthogonal] at horth
      rw [real_inner_comm, horth _ hsub]
    rw [qcbpGraphProj_def]
    exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp hmem).symm

end GraphSubspace

/-! ### KKT Conditions and 2x2 Block Linear System -/

section KKTAndBlockSystem

/-- KKT optimality conditions for the graph-projection subproblem at `(x, z)` with primal pair
`(x', z')` and Lagrange multiplier `lam`. -/
def IsGraphProjKKT (A : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m))
    (x' : EuclideanSpace ℝ (Fin d)) (z' lam : EuclideanSpace ℝ (Fin m)) : Prop :=
  A.toEuclideanLin x' = z' ∧ x' - x + Aᵀ.toEuclideanLin lam = 0 ∧ z' - z - lam = 0

/-- Definitional unfolding of `IsGraphProjKKT`. -/
theorem isGraphProjKKT_def (A : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m))
    (x' : EuclideanSpace ℝ (Fin d)) (z' lam : EuclideanSpace ℝ (Fin m)) :
    IsGraphProjKKT A x z x' z' lam =
      (A.toEuclideanLin x' = z' ∧ x' - x + Aᵀ.toEuclideanLin lam = 0 ∧ z' - z - lam = 0) :=
  rfl

/-- Equivalence characterization of `IsGraphProjKKT`. -/
@[simp]
theorem isGraphProjKKT_iff {A : Matrix (Fin m) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {z : EuclideanSpace ℝ (Fin m)}
    {x' : EuclideanSpace ℝ (Fin d)} {z' lam : EuclideanSpace ℝ (Fin m)} :
    IsGraphProjKKT A x z x' z' lam ↔
      A.toEuclideanLin x' = z' ∧ x' - x + Aᵀ.toEuclideanLin lam = 0 ∧ z' - z - lam = 0 :=
  Iff.rfl

/-- Uniqueness of the KKT multiplier: any `lam` satisfying `IsGraphProjKKT` equals `z' - z`. -/
theorem IsGraphProjKKT.lam_eq {A : Matrix (Fin m) (Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {z : EuclideanSpace ℝ (Fin m)}
    {x' : EuclideanSpace ℝ (Fin d)} {z' lam : EuclideanSpace ℝ (Fin m)}
    (h : IsGraphProjKKT A x z x' z' lam) : lam = z' - z :=
  (sub_eq_zero.mp h.2.2).symm

/-- Equivalence between `WithLp.toLp 2 (x', z') = qcbpGraphProj A (WithLp.toLp 2 (x, z))` and
existence of a KKT multiplier `lam` satisfying `IsGraphProjKKT A x z x' z' lam`. -/
theorem toLp_eq_qcbpGraphProj_iff_exists_isGraphProjKKT (A : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m))
    (x' : EuclideanSpace ℝ (Fin d)) (z' : EuclideanSpace ℝ (Fin m)) :
    WithLp.toLp 2 (x', z') = qcbpGraphProj A (WithLp.toLp 2 (x, z)) ↔
      ∃ lam, IsGraphProjKKT A x z x' z' lam := by
  rw [eq_comm, qcbpGraphProj_eq_iff_mem_orthogonal, mem_qcbpGraphSet_iff,
    mem_orthogonal_qcbpGraphSubmodule_iff]
  simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
  constructor
  · rintro ⟨hgraph, hadj⟩
    refine ⟨z' - z, hgraph, ?_, sub_self _⟩
    have hneg : -(Aᵀ.toEuclideanLin (z - z') + (x - x')) = 0 := by rw [hadj, neg_zero]
    rw [show z - z' = -(z' - z) by abel, map_neg] at hneg
    rwa [show x' - x + Aᵀ.toEuclideanLin (z' - z) =
      -(-Aᵀ.toEuclideanLin (z' - z) + (x - x')) by abel]
  · rintro ⟨lam, hgraph, hx, hlam⟩
    have hlam_eq : lam = z' - z := (sub_eq_zero.mp hlam).symm
    subst hlam_eq
    refine ⟨hgraph, ?_⟩
    have hneg : -(x' - x + Aᵀ.toEuclideanLin (z' - z)) = 0 := by rw [hx, neg_zero]
    rwa [show z - z' = -(z' - z) by abel, map_neg,
      show -Aᵀ.toEuclideanLin (z' - z) + (x - x') =
        -(x' - x + Aᵀ.toEuclideanLin (z' - z)) by abel]

/-- Unique-multiplier KKT characterization of `qcbpGraphProj`. -/
theorem toLp_eq_qcbpGraphProj_iff_existsUnique_isGraphProjKKT (A : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m))
    (x' : EuclideanSpace ℝ (Fin d)) (z' : EuclideanSpace ℝ (Fin m)) :
    WithLp.toLp 2 (x', z') = qcbpGraphProj A (WithLp.toLp 2 (x, z)) ↔
      ∃! lam, IsGraphProjKKT A x z x' z' lam := by
  rw [toLp_eq_qcbpGraphProj_iff_exists_isGraphProjKKT]
  exact ⟨fun ⟨lam, hlam⟩ ↦ ⟨lam, hlam, fun μ hμ ↦ hμ.lam_eq.trans hlam.lam_eq.symm⟩,
    fun ⟨lam, hlam, _⟩ ↦ ⟨lam, hlam⟩⟩

/-- The $2 \times 2$ block matrix
$\begin{bmatrix} A & -I_m \\ I_d & A^{\mathrm{T}} \end{bmatrix}$
encoding the linear KKT system of the graph projection subproblem. -/
def qcbpBlockMatrix (A : Matrix (Fin m) (Fin d) ℝ) :
    Matrix (Fin m ⊕ Fin d) (Fin d ⊕ Fin m) ℝ :=
  Matrix.fromBlocks A (-1) 1 Aᵀ

/-- Definitional unfolding of `qcbpBlockMatrix`. -/
theorem qcbpBlockMatrix_def (A : Matrix (Fin m) (Fin d) ℝ) :
    qcbpBlockMatrix A = Matrix.fromBlocks A (-1) 1 Aᵀ :=
  rfl

/-- Action of `qcbpBlockMatrix A` on a partitioned vector `Sum.elim u v`. -/
@[simp]
theorem qcbpBlockMatrix_mulVec (A : Matrix (Fin m) (Fin d) ℝ) (u : Fin d → ℝ) (v : Fin m → ℝ) :
    (qcbpBlockMatrix A).mulVec (Sum.elim u v) =
      Sum.elim (A.mulVec u - v) (u + Aᵀ.mulVec v) := by
  rw [qcbpBlockMatrix_def, Matrix.fromBlocks_mulVec]
  simp [Matrix.neg_mulVec, sub_eq_add_neg]

/-- Equivalence between the block linear system
`(qcbpBlockMatrix A).mulVec (Sum.elim x'.ofLp z'.ofLp) = Sum.elim 0 (Aᵀ.mulVec z.ofLp + x.ofLp)`
and the componentwise KKT equations. -/
theorem blockMulVec_eq_iff_kktEqs (A : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m))
    (x' : EuclideanSpace ℝ (Fin d)) (z' : EuclideanSpace ℝ (Fin m)) :
    (qcbpBlockMatrix A).mulVec (Sum.elim x'.ofLp z'.ofLp) =
        Sum.elim (0 : Fin m → ℝ) (Aᵀ.mulVec z.ofLp + x.ofLp) ↔
      (A.toEuclideanLin x' - z' = 0 ∧
        x' + Aᵀ.toEuclideanLin z' = Aᵀ.toEuclideanLin z + x) := by
  rw [qcbpBlockMatrix_mulVec]
  have h1 : A.mulVec x'.ofLp - z'.ofLp = 0 ↔ A.toEuclideanLin x' - z' = 0 := by
    rw [← (WithLp.toLp_injective 2).eq_iff, Matrix.toLpLin_apply]
    simp [WithLp.toLp_sub]
  have h2 : x'.ofLp + Aᵀ.mulVec z'.ofLp = Aᵀ.mulVec z.ofLp + x.ofLp ↔
      x' + Aᵀ.toEuclideanLin z' = Aᵀ.toEuclideanLin z + x := by
    rw [← (WithLp.toLp_injective 2).eq_iff, Matrix.toLpLin_apply, Matrix.toLpLin_apply]
    simp [WithLp.toLp_add]
  rw [← h1, ← h2]
  constructor
  · intro h
    exact ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun j ↦ congrFun h (Sum.inr j)⟩
  · rintro ⟨ha, hb⟩
    ext (i | j)
    · exact congrFun ha i
    · exact congrFun hb j

/-- Equivalence between the graph projection `WithLp.toLp 2 (x', z') = qcbpGraphProj A
(WithLp.toLp 2 (x, z))` and the componentwise linear equations `A x' - z' = 0` and
`x' + Aᵀ z' = Aᵀ z + x`. -/
theorem toLp_eq_qcbpGraphProj_iff_kktEqs (A : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m))
    (x' : EuclideanSpace ℝ (Fin d)) (z' : EuclideanSpace ℝ (Fin m)) :
    WithLp.toLp 2 (x', z') = qcbpGraphProj A (WithLp.toLp 2 (x, z)) ↔
      (A.toEuclideanLin x' - z' = 0 ∧
        x' + Aᵀ.toEuclideanLin z' = Aᵀ.toEuclideanLin z + x) := by
  rw [toLp_eq_qcbpGraphProj_iff_exists_isGraphProjKKT]
  constructor
  · rintro ⟨lam, hgraph, hx, hlam⟩
    have hlam_eq : lam = z' - z := (sub_eq_zero.mp hlam).symm
    subst hlam_eq
    refine ⟨sub_eq_zero.mpr hgraph, ?_⟩
    rw [map_sub] at hx
    have hadd := congrArg (· + (x + Aᵀ.toEuclideanLin z)) hx
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hadd
  · rintro ⟨h1, h2⟩
    refine ⟨z' - z, sub_eq_zero.mp h1, ?_, sub_self _⟩
    rw [map_sub]
    have hsub := congrArg (· - (x + Aᵀ.toEuclideanLin z)) h2
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsub

/-- Equivalence between `WithLp.toLp 2 (x', z') = qcbpGraphProj A (WithLp.toLp 2 (x, z))` and
solving the $2 \times 2$ block linear system `(qcbpBlockMatrix A).mulVec (Sum.elim x'.ofLp z'.ofLp)
= Sum.elim 0 (Aᵀ.mulVec z.ofLp + x.ofLp)`. -/
theorem toLp_eq_qcbpGraphProj_iff_blockMulVec (A : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m))
    (x' : EuclideanSpace ℝ (Fin d)) (z' : EuclideanSpace ℝ (Fin m)) :
    WithLp.toLp 2 (x', z') = qcbpGraphProj A (WithLp.toLp 2 (x, z)) ↔
      (qcbpBlockMatrix A).mulVec (Sum.elim x'.ofLp z'.ofLp) =
        Sum.elim (0 : Fin m → ℝ) (Aᵀ.mulVec z.ofLp + x.ofLp) :=
  (toLp_eq_qcbpGraphProj_iff_kktEqs A x z x' z').trans
    (blockMulVec_eq_iff_kktEqs A x z x' z').symm

/-- Injectivity of `(qcbpBlockMatrix A).mulVec` for every matrix `A : Matrix (Fin m) (Fin d) ℝ`. -/
theorem qcbpBlockMatrix_mulVec_injective (A : Matrix (Fin m) (Fin d) ℝ) :
    Function.Injective (qcbpBlockMatrix A).mulVec := by
  change Function.Injective (qcbpBlockMatrix A).mulVecLin
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hv' : (qcbpBlockMatrix A).mulVec (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr)) = 0 := by
    simpa [Sum.elim_comp_inl_inr] using hv
  rw [qcbpBlockMatrix_mulVec] at hv'
  have h1 : A.mulVec (v ∘ Sum.inl) - (v ∘ Sum.inr) = 0 := funext fun i ↦ congrFun hv' (Sum.inl i)
  have h2 : (v ∘ Sum.inl) + Aᵀ.mulVec (v ∘ Sum.inr) = 0 := funext fun j ↦ congrFun hv' (Sum.inr j)
  have hvinr : v ∘ Sum.inr = A.mulVec (v ∘ Sum.inl) := (sub_eq_zero.mp h1).symm
  have hdot : (v ∘ Sum.inl) ⬝ᵥ ((v ∘ Sum.inl) + Aᵀ.mulVec (A.mulVec (v ∘ Sum.inl))) = 0 := by
    rw [← hvinr, h2, dotProduct_zero]
  rw [dotProduct_add, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at hdot
  have hsq : (v ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inl) = 0 := by
    have h1nn : 0 ≤ (v ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inl) := by
      simpa only [star_trivial] using dotProduct_star_self_nonneg (v ∘ Sum.inl)
    have h2nn : 0 ≤ A.mulVec (v ∘ Sum.inl) ⬝ᵥ A.mulVec (v ∘ Sum.inl) := by
      simpa only [star_trivial] using dotProduct_star_self_nonneg (A.mulVec (v ∘ Sum.inl))
    linarith
  have hlinl : v ∘ Sum.inl = 0 := dotProduct_self_eq_zero.mp hsq
  have hlinr : v ∘ Sum.inr = 0 := by rw [hvinr, hlinl, Matrix.mulVec_zero]
  ext (i | j)
  · exact congrFun hlinl i
  · exact congrFun hlinr j

/-- Bijectivity of `(qcbpBlockMatrix A).mulVec` for every matrix `A : Matrix (Fin m) (Fin d) ℝ`. -/
theorem qcbpBlockMatrix_mulVec_bijective (A : Matrix (Fin m) (Fin d) ℝ) :
    Function.Bijective (qcbpBlockMatrix A).mulVec := by
  have hrank : Module.finrank ℝ (Fin d ⊕ Fin m → ℝ) = Module.finrank ℝ (Fin m ⊕ Fin d → ℝ) := by
    simp [Module.finrank_fintype_fun_eq_card, add_comm]
  exact ⟨qcbpBlockMatrix_mulVec_injective A,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (qcbpBlockMatrix A).mulVecLin) hrank).mp
      (qcbpBlockMatrix_mulVec_injective A)⟩

end KKTAndBlockSystem

end Papers.arxiv_2104_02475
