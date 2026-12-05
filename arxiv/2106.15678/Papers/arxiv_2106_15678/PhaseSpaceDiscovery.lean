module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Pushpak Nandanoori, Subhrajit Sinha,
   Enoch Yeung, "Data-Driven Operator Theoretic Methods for Phase Space Learning and Analysis",
   arXiv:2106.15678v1, https://arxiv.org/abs/2106.15678v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.KoopmanSpectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2106_15678.Defs

import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Phase Space Discovery and Invariant Phase Space Decomposition

This module formalizes Subsections 4.1 (*Phase Space Discovery*) and 4.2 (*Invariant Phase Space
Decomposition Using Global Koopman Operator*) of Sai Pushpak Nandanoori, Subhrajit Sinha, and
Enoch Yeung, *Data-Driven Operator Theoretic Methods for Phase Space Learning and Analysis*
(`arXiv:2106.15678v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_15678.exists_koopmanPredError_steadyState_bound`,
  `Papers.arxiv_2106_15678.assumption3_unbounded_dmd_counterexample`,
  `Papers.arxiv_2106_15678.IsKoopmanInvariantOn.koopmanPredError_eq_zero`,
  `Papers.arxiv_2106_15678.koopmanPredError_le_of_isKoopmanInvariantOn`,
  `Papers.arxiv_2106_15678.koopmanPredError_eq_zero_or_lt_of_isKoopmanInvariantOn`
- `Papers.arxiv_2106_15678.unitEigenspaceExtend`,
  `Papers.arxiv_2106_15678.discreteKoopmanLinearMap_unitEigenspace_rank_le`,
  `Papers.arxiv_2106_15678.discreteKoopmanLinearMap_unitEigenspace_finrank_le`,
  `Papers.arxiv_2106_15678.matrix_eigenspace_finrank_le_of_intertwine`,
  `Papers.arxiv_2106_15678.prop_discovery_unconstrained_dmd_counterexample`
- `Papers.arxiv_2106_15678.ergodic_koopman_eigenspace_finrank_le_one`,
  `Papers.arxiv_2106_15678.ergodic_partition_eigenspace_finrank_le`,
  `Papers.arxiv_2106_15678.unit_eigenspace_finrank_eq_of_ergodic_partition`,
  `Papers.arxiv_2106_15678.exists_linearIndependent_eigenvectors_of_am_eq_gm`,
  `Papers.arxiv_2106_15678.exists_finset_invariant_supports_card_le`

## Source correspondence

- `Sections/global_phase_space.tex:26-45` (Assumption 3, `\label{eq_Koopman_learning_error}`):
  `bddAbove_koopmanPredError_image`, `norm_le_koopmanPredError_of_mem`,
  `koopmanPredError_nonneg_and_le`, `exists_koopmanPredError_steadyState_bound`,
  `assumption3_unbounded_dmd_counterexample`.
- `Sections/global_phase_space.tex:51-56` (Assumption 4, `\label{ass:Koopman-invariant}`):
  `IsKoopmanInvariantOn.iterate_map_apply`,
  `IsKoopmanInvariantOn.koopmanPredErrorENNReal_eq_zero`,
  `IsKoopmanInvariantOn.koopmanPredError_eq_zero`,
  `IsKoopmanInvariantOn.tendsto_koopmanPredError_zero`.
- `Sections/global_phase_space.tex:66-108` (Lemma 5, `\label{lemma_K_learning_error}`):
  `koopmanPredErrorENNReal_le_of_isKoopmanInvariantOn`,
  `koopmanPredError_le_of_isKoopmanInvariantOn`,
  `koopmanPredError_le_of_isKoopmanInvariantOn_of_isCompact_closure`, `IsKoopmanInvariantOn.mono`,
  `koopmanPredError_eq_of_subset_of_isKoopmanInvariantOn`,
  `koopmanPredError_eq_zero_or_lt_of_isKoopmanInvariantOn`,
  `isKoopmanInvariantOn_of_koopmanPredError_one_eq_zero`.
- `Sections/global_phase_space.tex:148-156` (Proposition 7, `\label{prop:discovery_inv_space}`):
  `unitEigenspaceExtend`, `unitEigenspaceExtend_apply_of_mem`, `unitEigenspaceExtend_injective`,
  `discreteKoopmanLinearMap_unitEigenspace_rank_le`,
  `discreteKoopmanLinearMap_unitEigenspace_finrank_le`,
  `discreteKoopmanLinearMap_unitEigenspace_finrank_succ_le_of_disjoint_invariant`,
  `matrix_eigenspace_finrank_le_of_intertwine`, `prop_discovery_unconstrained_dmd_counterexample`.
- `Sections/global_phase_space.tex:182-202` (Subsection 4.2, Lemma 8, `\label{lemma:am_gm}`):
  `ergodic_koopman_eigenspace_rank_le_one`, `ergodic_koopman_eigenspace_finrank_le_one`,
  `ergodic_partition_eigenspace_finrank_le`,
  `unit_eigenspace_finrank_eq_of_ergodic_partition`,
  `ergodic_partition_singleton_count_finrank_eq`,
  `exists_linearIndependent_eigenvectors_of_finrank_eigenspace_eq`,
  `exists_linearIndependent_eigenvectors_of_am_eq_gm`,
  `isPositivelyInvariant_preimage_of_discreteKoopmanLinearMap_eq`,
  `isPositivelyInvariant_support_of_discreteKoopmanLinearMap_smul`,
  `not_isPositivelyInvariant_support_zero_eigenvalue`, `exists_finset_invariant_supports_card_le`,
  `linearIndependent_and_card_supports_eq_of_pairwise_disjoint`.

## Formalization Notes

- `Sections/global_phase_space.tex:26-45` (Assumption 3, `\label{eq_Koopman_learning_error}`):
  compact closure of `M` guarantees finiteness of `koopmanPredError T M Ψ K k` for each fixed
  `k : ℕ`, but does not imply uniform boundedness in `k` without uniform power-boundedness of `K`
  (`assumption3_unbounded_dmd_counterexample` on `[0, 1]` under `T(x) = x(2 - x)` with DMD
  matrix `K = [3/2]`). Including uniform power-boundedness of `K` yields the steady-state bound
  `exists_koopmanPredError_steadyState_bound`. See `README.md#formalization-notes`.
- `Sections/global_phase_space.tex:148-156` (Proposition 7, `\label{prop:discovery_inv_space}`):
  for uncoupled finite-dimensional least-squares DMD approximations `K = Y_pr† Y_fw` on nested
  positively invariant subsets `M_p ⊂ M_q`, the geometric multiplicity of `λ = 1` can decrease when
  `M_q` is not Koopman-invariant for the chosen dictionary
  (`prop_discovery_unconstrained_dmd_counterexample`). Monotonicity holds unconditionally for the
  exact Koopman operator (`discreteKoopmanLinearMap_unitEigenspace_rank_le`,
  `discreteKoopmanLinearMap_unitEigenspace_finrank_le`) and for finite-dimensional Koopman matrices
  intertwined by an injective dictionary embedding (`matrix_eigenspace_finrank_le_of_intertwine`).
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2106_15678

open Dynamics.Semigroup Filter Function Matrix MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Compact-Closure Prediction Error Bounds (`Sections/global_phase_space.tex:26-45`) -/
section PredictionErrorBounds
private lemma continuous_mulVec {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] (A : Matrix n n 𝕜) :
    Continuous (fun v : n → 𝕜 ↦ A *ᵥ v) := by
  classical exact LinearMap.continuous_of_finiteDimensional A.mulVecLin

/-- If `M` has compact closure and `x₀ ↦ Ψ (T^[k] x₀)` and `Ψ` are continuous on `closure M`,
the `k`-step Euclidean Koopman prediction-error values over `M` are bounded above. -/
theorem bddAbove_koopmanPredError_image {X 𝕜 n : Type*} [TopologicalSpace X] [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {T : X → X} {M : Set X} {Ψ : X → n → 𝕜} (K : Matrix n n 𝕜)
    (k : ℕ) (hcomp : IsCompact (closure M))
    (hΨk : ContinuousOn (fun x₀ : X ↦ Ψ (T^[k] x₀)) (closure M))
    (hΨ : ContinuousOn Ψ (closure M)) :
    BddAbove ((fun x₀ : X ↦ ‖WithLp.toLp 2 (Ψ (T^[k] x₀) - (K ^ k) *ᵥ Ψ x₀)‖) '' M) := by
  have hnorm : ContinuousOn
      (fun x₀ : X ↦ ‖WithLp.toLp 2 (Ψ (T^[k] x₀) - (K ^ k) *ᵥ Ψ x₀)‖) (closure M) :=
    continuous_norm.comp_continuousOn ((PiLp.continuous_toLp 2 fun _ : n ↦ 𝕜).comp_continuousOn
      (hΨk.sub ((continuous_mulVec (K ^ k)).comp_continuousOn hΨ)))
  exact (hcomp.bddAbove_image hnorm).mono (Set.image_mono subset_closure)

/-- Pointwise upper bound on the `k`-step Euclidean Koopman prediction error at `x₀ ∈ M`. -/
theorem norm_le_koopmanPredError_of_mem {X 𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {T : X → X} {M : Set X} {Ψ : X → n → 𝕜} {K : Matrix n n 𝕜} {k : ℕ} {x₀ : X} (hx₀ : x₀ ∈ M)
    (hbdd : BddAbove ((fun x : X ↦ ‖WithLp.toLp 2 (Ψ (T^[k] x) - (K ^ k) *ᵥ Ψ x)‖) '' M)) :
    ‖WithLp.toLp 2 (Ψ (T^[k] x₀) - (K ^ k) *ᵥ Ψ x₀)‖ ≤ koopmanPredError T M Ψ K k := by
  rw [koopmanPredError_def]; exact le_csSup hbdd (Set.mem_image_of_mem _ hx₀)

/-- On a nonempty set `M` with compact closure and continuous observables, `koopmanPredError` is
nonnegative and dominates every pointwise `k`-step trajectory residual on `M`. -/
theorem koopmanPredError_nonneg_and_le {X 𝕜 n : Type*} [TopologicalSpace X] [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {T : X → X} {M : Set X} {Ψ : X → n → 𝕜} (K : Matrix n n 𝕜)
    (k : ℕ) (hM : M.Nonempty) (hcomp : IsCompact (closure M))
    (hΨk : ContinuousOn (fun x₀ : X ↦ Ψ (T^[k] x₀)) (closure M))
    (hΨ : ContinuousOn Ψ (closure M)) :
    0 ≤ koopmanPredError T M Ψ K k ∧ ∀ x₀ ∈ M,
      ‖WithLp.toLp 2 (Ψ (T^[k] x₀) - (K ^ k) *ᵥ Ψ x₀)‖ ≤ koopmanPredError T M Ψ K k := by
  have hbdd := bddAbove_koopmanPredError_image K k hcomp hΨk hΨ; obtain ⟨y₀, hy₀⟩ := hM
  exact ⟨(norm_nonneg _).trans (norm_le_koopmanPredError_of_mem hy₀ hbdd),
    fun _ hx₀ ↦ norm_le_koopmanPredError_of_mem hx₀ hbdd⟩

/-- Uniform steady-state Koopman prediction-error bound on a nonempty positively invariant subset
`M` with compact closure under a power-bounded Koopman matrix `K`. -/
theorem exists_koopmanPredError_steadyState_bound {X 𝕜 n : Type*} [TopologicalSpace X] [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {T : X → X} {M : Set X} {Ψ : X → n → 𝕜} {K : Matrix n n 𝕜}
    (hinv : IsPositivelyInvariant T M) (hM : M.Nonempty) (hcomp : IsCompact (closure M))
    (hΨ : ContinuousOn Ψ (closure M))
    (hK : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖LinearMap.toContinuousLinearMap (K ^ k).toEuclideanLin‖ ≤ C) :
    ∃ ε : ℝ, 0 ≤ ε ∧
      (∀ k : ℕ, BddAbove ((fun x₀ : X ↦
        ‖WithLp.toLp 2 (Ψ (T^[k] x₀) - (K ^ k) *ᵥ Ψ x₀)‖) '' M)) ∧
      (∀ k : ℕ, koopmanPredError T M Ψ K k ≤ ε) ∧
      (∀ L : ℝ, Tendsto (koopmanPredError T M Ψ K) atTop (𝓝 L) → L ≤ ε) := by
  rcases hK with ⟨C, hC_nonneg, hC⟩; obtain ⟨y₀, hy₀⟩ := hM
  let g : X → ℝ := fun x ↦ ‖WithLp.toLp 2 (Ψ x)‖
  have hg_bdd : BddAbove (g '' closure M) := hcomp.bddAbove_image (continuous_norm.comp_continuousOn
    ((PiLp.continuous_toLp 2 fun _ : n ↦ 𝕜).comp_continuousOn hΨ))
  let R : ℝ := sSup (g '' closure M)
  have hR_nonneg : 0 ≤ R :=
    (norm_nonneg _).trans (le_csSup hg_bdd (Set.mem_image_of_mem g (subset_closure hy₀)))
  let ε : ℝ := R + C * R
  have hpt : ∀ (k : ℕ) (x₀ : X), x₀ ∈ M →
      ‖WithLp.toLp 2 (Ψ (T^[k] x₀) - (K ^ k) *ᵥ Ψ x₀)‖ ≤ ε := fun k x₀ hx₀ ↦ by
    have h₁ := le_csSup hg_bdd (Set.mem_image_of_mem g (subset_closure (hinv.iterate_mem hx₀ k)))
    have h₂_x := le_csSup hg_bdd (Set.mem_image_of_mem g (subset_closure hx₀))
    let Lk := LinearMap.toContinuousLinearMap (K ^ k).toEuclideanLin
    have hlin : WithLp.toLp 2 ((K ^ k) *ᵥ Ψ x₀) = Lk (WithLp.toLp 2 (Ψ x₀)) := by
      simpa [Lk] using (Matrix.toLpLin_apply 2 2 (K ^ k) (WithLp.toLp 2 (Ψ x₀))).symm
    have h₂ : ‖WithLp.toLp 2 ((K ^ k) *ᵥ Ψ x₀)‖ ≤ C * R := hlin ▸
      (Lk.le_opNorm (WithLp.toLp 2 (Ψ x₀))).trans
        (mul_le_mul (hC k) h₂_x (norm_nonneg _) hC_nonneg)
    exact (norm_sub_le (WithLp.toLp 2 (Ψ (T^[k] x₀)))
      (WithLp.toLp 2 ((K ^ k) *ᵥ Ψ x₀))).trans (add_le_add h₁ h₂)
  have hle : ∀ k : ℕ, koopmanPredError T M Ψ K k ≤ ε := fun k ↦ by
    rw [koopmanPredError_def]
    exact csSup_le ⟨_, ⟨y₀, hy₀, rfl⟩⟩ (by rintro _ ⟨x₀, hx₀, rfl⟩; exact hpt k x₀ hx₀)
  exact ⟨ε, by positivity, fun k ↦ ⟨ε, by rintro _ ⟨x₀, hx₀, rfl⟩; exact hpt k x₀ hx₀⟩,
    hle, fun L hL ↦ le_of_tendsto' hL hle⟩

/-- Genuine-carrier counterexample showing that without uniform power-boundedness of `K`,
compactness and positive invariance of `M` do not yield a finite steady-state bound on
`koopmanPredError` (`Sections/global_phase_space.tex:26-45`, Assumption 3): on `M = [0, 1]`
under the smooth polynomial map `T(x) = x(2 - x)`, the one-snapshot DMD matrix
`K = dmdOperator ![1/2] (T ∘ ![1/2]) = [3/2]` satisfies `(3/2)^k - 1 ≤ koopmanPredError` for
all `k` and diverges to `+∞`. -/
theorem assumption3_unbounded_dmd_counterexample :
    ∃ (T : (Fin 1 → ℝ) → (Fin 1 → ℝ)) (M : Set (Fin 1 → ℝ))
      (xPr : Fin 1 → Fin 1 → ℝ),
      Continuous T ∧ M.Nonempty ∧ IsCompact (closure M) ∧ IsPositivelyInvariant T M ∧
      (∀ i, xPr i ∈ M) ∧
      dmdOperator xPr (T ∘ xPr) = Matrix.of ![![(3 / 2 : ℝ)]] ∧
      (∀ k : ℕ, (3 / 2 : ℝ) ^ k - 1 ≤
        koopmanPredError T M id (dmdOperator xPr (T ∘ xPr)) k) ∧
      Tendsto (koopmanPredError T M id (dmdOperator xPr (T ∘ xPr))) atTop atTop ∧
      ¬ ∃ ε : ℝ, ∃ L : ℝ,
        Tendsto (koopmanPredError T M id (dmdOperator xPr (T ∘ xPr))) atTop (𝓝 L) ∧ L ≤ ε := by
  let T : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x ↦ ![x 0 * (2 - x 0)]
  let M : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  let xPr : Fin 1 → Fin 1 → ℝ := fun _ ↦ ![1 / 2]
  let YPr := snapshotMatrix xPr id
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
  have hDY : D * YPr = 1 := by
    ext i j; fin_cases i; fin_cases j
    norm_num [D, YPr, xPr, snapshotMatrix_apply, Matrix.mul_apply]
  have hD : D = matrixMoorePenrose YPr := eq_matrixMoorePenrose_iff.mpr
    ⟨by rw [Matrix.mul_assoc, hDY, Matrix.mul_one], by rw [hDY, Matrix.one_mul],
      by ext i j; fin_cases i; fin_cases j
         norm_num [D, YPr, xPr, snapshotMatrix_apply, Matrix.mul_apply],
      hDY ▸ Matrix.isHermitian_one⟩
  have hK : dmdOperator xPr (T ∘ xPr) = Matrix.of ![![(3 / 2 : ℝ)]] := by
    rw [dmdOperator_def, edmdSnapshotOperator_def, edmdOperator_def, ← hD]
    ext i j; fin_cases i; fin_cases j
    norm_num [D, T, xPr, snapshotMatrix_apply, Matrix.mul_apply]
  have hT_cont : Continuous T := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    exact (continuous_apply 0).mul (continuous_const.sub (continuous_apply 0))
  have hM_comp : IsCompact M := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hM_cl : IsCompact (closure M) := by rwa [hM_comp.isClosed.closure_eq]
  have hM_inv : IsPositivelyInvariant T M := by
    rw [isPositivelyInvariant_iff_mapsTo]
    intro x hx i _
    have hxi := hx 0 trivial
    fin_cases i
    simp only [Set.mem_Icc] at hxi
    exact ⟨by dsimp [T]; nlinarith [hxi.1, hxi.2],
      by dsimp [T]; nlinarith [sq_nonneg (x 0 - 1)]⟩
  let x₁ : Fin 1 → ℝ := ![1]
  have hx₁_mem : x₁ ∈ M := fun i _ ↦ by fin_cases i; norm_num [x₁]
  have hx₁_iter : ∀ k : ℕ, T^[k] x₁ = x₁ := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]; ext i; fin_cases i; norm_num [T, x₁]
  have hK_pow : ∀ k : ℕ,
      ((Matrix.of ![![(3 / 2 : ℝ)]]) ^ k) *ᵥ x₁ = ![(3 / 2 : ℝ) ^ k] := fun k ↦ by
    induction k with
    | zero => ext i; fin_cases i; simp [x₁]
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, ih]; ext i; fin_cases i
      simp [Matrix.mulVec, dotProduct, pow_succ']
  have hlow : ∀ k : ℕ, (3 / 2 : ℝ) ^ k - 1 ≤
      koopmanPredError T M id (dmdOperator xPr (T ∘ xPr)) k := fun k ↦ by
    have hbdd := bddAbove_koopmanPredError_image (dmdOperator xPr (T ∘ xPr)) k hM_cl
      (continuous_id.comp (hT_cont.iterate k)).continuousOn continuous_id.continuousOn
    have hmem := norm_le_koopmanPredError_of_mem hx₁_mem hbdd
    have hnorm : (3 / 2 : ℝ) ^ k - 1 ≤
        ‖WithLp.toLp 2 (id (T^[k] x₁) - ((dmdOperator xPr (T ∘ xPr)) ^ k) *ᵥ id x₁)‖ := by
      simp only [id_eq]
      rw [hx₁_iter k, hK, hK_pow k, PiLp.norm_eq_of_L2]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        Pi.sub_apply, x₁, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      rw [abs_sub_comm]
      exact le_abs_self ((3 / 2 : ℝ) ^ k - 1)
    exact hnorm.trans hmem
  have hatTop : Tendsto (koopmanPredError T M id (dmdOperator xPr (T ∘ xPr))) atTop atTop := by
    have hlin : Tendsto (fun k : ℕ ↦ (k : ℝ) * (1 / 2 : ℝ)) atTop atTop :=
      Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2) tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono (fun k ↦ ?_) hlin
    have hpow := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 2) k
    have h32 : (1 + 1 / 2 : ℝ) ^ k = (3 / 2 : ℝ) ^ k := by norm_num
    linarith [hlow k]
  refine ⟨T, M, xPr, hT_cont, ⟨x₁, hx₁_mem⟩, hM_cl, hM_inv,
    fun _ i _ ↦ by fin_cases i; norm_num [xPr], hK, hlow, hatTop, ?_⟩
  rintro ⟨ε, L, hL, _⟩
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hL 1 zero_lt_one
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp hatTop (L + 1))
  have hk1 := Real.dist_eq _ _ ▸ hN₁ (max N₁ N₂) (le_max_left _ _)
  have hk2 := hN₂ (max N₁ N₂) (le_max_right _ _)
  linarith [abs_lt.mp hk1]
end PredictionErrorBounds

/-! ### 2. Exact Koopman-Invariant Dictionaries (`Sections/global_phase_space.tex:51-56`) -/
section KoopmanInvariantSubspace
/-- On a Koopman-invariant subset `M`, `Ψ (T^[k] x) = (K ^ k) *ᵥ Ψ x` holds for all `k` and
`x ∈ M`. -/
theorem IsKoopmanInvariantOn.iterate_map_apply {X 𝕜 n : Type*} [Semiring 𝕜] [Fintype n]
    [DecidableEq n] {T : X → X} {M : Set X} {Ψ : X → n → 𝕜} {K : Matrix n n 𝕜}
    (h : IsKoopmanInvariantOn T M Ψ K) (k : ℕ) {x : X} (hx : x ∈ M) :
    Ψ (T^[k] x) = (K ^ k) *ᵥ Ψ x := by
  rcases isKoopmanInvariantOn_iff.mp h with ⟨hinv, hmap⟩
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (hinv.apply_mem hx), hmap x hx, mulVec_mulVec, pow_succ]

/-- Every `ℝ≥0∞`-valued multi-step prediction error vanishes on a Koopman-invariant subset. -/
theorem IsKoopmanInvariantOn.koopmanPredErrorENNReal_eq_zero {X 𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {T : X → X} {M : Set X} {Ψ : X → n → 𝕜} {K : Matrix n n 𝕜}
    (h : IsKoopmanInvariantOn T M Ψ K) (k : ℕ) : koopmanPredErrorENNReal T M Ψ K k = 0 := by
  rw [koopmanPredErrorENNReal_def]
  simp only [ENNReal.iSup_eq_zero, ENNReal.coe_eq_zero, nnNorm_eq_zero]
  intro x₀ hx₀; rw [h.iterate_map_apply k hx₀, sub_self, WithLp.toLp_zero]

/-- Every real-valued multi-step prediction error vanishes on a Koopman-invariant subset. -/
theorem IsKoopmanInvariantOn.koopmanPredError_eq_zero {X 𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {T : X → X} {M : Set X} {Ψ : X → n → 𝕜} {K : Matrix n n 𝕜}
    (h : IsKoopmanInvariantOn T M Ψ K) (k : ℕ) : koopmanPredError T M Ψ K k = 0 := by
  rw [koopmanPredError_def]; rcases M.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp
  · have himg : ((fun x₀ : X ↦
        ‖WithLp.toLp 2 (Ψ (T^[k] x₀) - (K ^ k) *ᵥ Ψ x₀)‖) '' M) = {0} := by
      ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨x₀, hx₀, rfl⟩; rw [h.iterate_map_apply k hx₀, sub_self]; simp,
        by rintro rfl; exact ⟨y₀, hy₀, by rw [h.iterate_map_apply k hy₀, sub_self]; simp⟩⟩
    rw [himg, csSup_singleton]

/-- Asymptotic prediction error converges to `0` on a Koopman-invariant subset. -/
theorem IsKoopmanInvariantOn.tendsto_koopmanPredError_zero {X 𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {T : X → X} {M : Set X} {Ψ : X → n → 𝕜} {K : Matrix n n 𝕜}
    (h : IsKoopmanInvariantOn T M Ψ K) : Tendsto (koopmanPredError T M Ψ K) atTop (𝓝 0) :=
  (tendsto_const_nhds (x := (0 : ℝ))).congr fun k ↦ (h.koopmanPredError_eq_zero k).symm
end KoopmanInvariantSubspace

/-! ### 3. Spatial Koopman Update Criterion (`Sections/global_phase_space.tex:66-108`) -/
section SpatialUpdateCriterion
/-- Extended-nonnegative-real prediction error on `Mq` dominates that on Koopman-invariant `Mp`. -/
theorem koopmanPredErrorENNReal_le_of_isKoopmanInvariantOn {X 𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {T : X → X} {Mp : Set X} {Ψp : X → n → 𝕜} {Kp : Matrix n n 𝕜}
    (hMp : IsKoopmanInvariantOn T Mp Ψp Kp) (Mq : Set X) (k : ℕ) :
    koopmanPredErrorENNReal T Mp Ψp Kp k ≤ koopmanPredErrorENNReal T Mq Ψp Kp k := by
  rw [hMp.koopmanPredErrorENNReal_eq_zero]; exact bot_le

/-- Real-valued prediction error on nonempty `Mq` with bounded error image dominates that on
Koopman-invariant `Mp`. -/
theorem koopmanPredError_le_of_isKoopmanInvariantOn {X 𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {T : X → X} {Mp Mq : Set X} {Ψp : X → n → 𝕜} {Kp : Matrix n n 𝕜} {k : ℕ}
    (hMp : IsKoopmanInvariantOn T Mp Ψp Kp) (hMq_ne : Mq.Nonempty)
    (hbdd : BddAbove ((fun x₀ : X ↦
      ‖WithLp.toLp 2 (Ψp (T^[k] x₀) - (Kp ^ k) *ᵥ Ψp x₀)‖) '' Mq)) :
    koopmanPredError T Mp Ψp Kp k ≤ koopmanPredError T Mq Ψp Kp k := by
  rw [hMp.koopmanPredError_eq_zero]; obtain ⟨x₀, hx₀⟩ := hMq_ne
  exact (norm_nonneg _).trans (norm_le_koopmanPredError_of_mem hx₀ hbdd)

/-- Compact-closure specialization of spatial prediction-error monotonicity on `Mq`. -/
theorem koopmanPredError_le_of_isKoopmanInvariantOn_of_isCompact_closure {X 𝕜 n : Type*}
    [TopologicalSpace X] [RCLike 𝕜] [Fintype n] [DecidableEq n] {T : X → X} {Mp Mq : Set X}
    {Ψp : X → n → 𝕜} {Kp : Matrix n n 𝕜} {k : ℕ} (hMp : IsKoopmanInvariantOn T Mp Ψp Kp)
    (hMq_ne : Mq.Nonempty) (hcomp : IsCompact (closure Mq))
    (hΨk : ContinuousOn (fun x₀ : X ↦ Ψp (T^[k] x₀)) (closure Mq))
    (hΨ : ContinuousOn Ψp (closure Mq)) :
    koopmanPredError T Mp Ψp Kp k ≤ koopmanPredError T Mq Ψp Kp k :=
  koopmanPredError_le_of_isKoopmanInvariantOn hMp hMq_ne
    (bddAbove_koopmanPredError_image Kp k hcomp hΨk hΨ)

/-- Restriction of a Koopman-invariant dictionary to a positively invariant subset `Mq ⊆ Mp`. -/
theorem IsKoopmanInvariantOn.mono {X 𝕜 n : Type*} [Semiring 𝕜] [Fintype n] {T : X → X}
    {Mp Mq : Set X} {Ψp : X → n → 𝕜} {Kp : Matrix n n 𝕜} (hMp : IsKoopmanInvariantOn T Mp Ψp Kp)
    (hMq_inv : IsPositivelyInvariant T Mq) (hsub : Mq ⊆ Mp) : IsKoopmanInvariantOn T Mq Ψp Kp :=
  isKoopmanInvariantOn_iff.mpr ⟨hMq_inv, fun x hx ↦ (isKoopmanInvariantOn_iff.mp hMp).2 x (hsub hx)⟩

/-- When `Mq ⊆ Mp` and `Mp` is Koopman-invariant, the `k`-step error on `Mq` equals that on `Mp`. -/
theorem koopmanPredError_eq_of_subset_of_isKoopmanInvariantOn {X 𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {T : X → X} {Mp Mq : Set X} {Ψp : X → n → 𝕜} {Kp : Matrix n n 𝕜}
    (hMp : IsKoopmanInvariantOn T Mp Ψp Kp) (hsub : Mq ⊆ Mp) (k : ℕ) :
    koopmanPredError T Mq Ψp Kp k = koopmanPredError T Mp Ψp Kp k := by
  rw [hMp.koopmanPredError_eq_zero, koopmanPredError_def]
  rcases Mq.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp
  · have himg : ((fun x₀ : X ↦
        ‖WithLp.toLp 2 (Ψp (T^[k] x₀) - (Kp ^ k) *ᵥ Ψp x₀)‖) '' Mq) = {0} := by
      ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨x₀, hx₀, rfl⟩; rw [hMp.iterate_map_apply k (hsub hx₀), sub_self]; simp,
        by rintro rfl; exact ⟨y₀, hy₀, by rw [hMp.iterate_map_apply k (hsub hy₀), sub_self]; simp⟩⟩
    rw [himg, csSup_singleton]

/-- Spatial update dichotomy on a nonempty test set `Mq` with bounded error image: either the
`k`-step prediction error vanishes across `Mq`, or it strictly exceeds the error on `Mp`. -/
theorem koopmanPredError_eq_zero_or_lt_of_isKoopmanInvariantOn {X 𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {T : X → X} {Mp Mq : Set X} {Ψp : X → n → 𝕜} {Kp : Matrix n n 𝕜}
    {k : ℕ} (hMp : IsKoopmanInvariantOn T Mp Ψp Kp) (hMq_ne : Mq.Nonempty)
    (hbdd : BddAbove ((fun x₀ : X ↦
      ‖WithLp.toLp 2 (Ψp (T^[k] x₀) - (Kp ^ k) *ᵥ Ψp x₀)‖) '' Mq)) :
    (koopmanPredError T Mq Ψp Kp k = 0 ∧ ∀ x₀ ∈ Mq, Ψp (T^[k] x₀) = (Kp ^ k) *ᵥ Ψp x₀) ∨
      koopmanPredError T Mp Ψp Kp k < koopmanPredError T Mq Ψp Kp k := by
  rcases eq_or_lt_of_le (koopmanPredError_le_of_isKoopmanInvariantOn hMp hMq_ne hbdd) with heq | hlt
  · have hzero := heq.symm.trans (hMp.koopmanPredError_eq_zero k)
    refine Or.inl ⟨hzero, fun x₀ hx₀ ↦ ?_⟩
    have hle0 := (norm_le_koopmanPredError_of_mem hx₀ hbdd).trans hzero.le
    exact sub_eq_zero.mp (congrArg WithLp.ofLp (norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))))
  · exact Or.inr hlt

/-- Zero one-step prediction error on a positively invariant set `Mq` implies
`IsKoopmanInvariantOn T Mq Ψp Kp`. -/
theorem isKoopmanInvariantOn_of_koopmanPredError_one_eq_zero {X 𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {T : X → X} {Mq : Set X} {Ψp : X → n → 𝕜} {Kp : Matrix n n 𝕜}
    (hMq_inv : IsPositivelyInvariant T Mq)
    (hbdd : BddAbove ((fun x₀ : X ↦
      ‖WithLp.toLp 2 (Ψp (T^[1] x₀) - (Kp ^ 1) *ᵥ Ψp x₀)‖) '' Mq))
    (herr : koopmanPredError T Mq Ψp Kp 1 = 0) : IsKoopmanInvariantOn T Mq Ψp Kp := by
  rw [isKoopmanInvariantOn_iff]; refine ⟨hMq_inv, fun x₀ hx₀ ↦ ?_⟩
  have hle0 := (norm_le_koopmanPredError_of_mem hx₀ hbdd).trans herr.le
  have hlp0 := norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))
  simpa only [Function.iterate_one, pow_one] using sub_eq_zero.mp (congrArg WithLp.ofLp hlp0)
end SpatialUpdateCriterion

/-! ### 4. Invariant Subspace Discovery (`Sections/global_phase_space.tex:148-156`) -/
section InvariantSubspaceDiscovery

private lemma eigenspace_one_restrictMap_iterate {X 𝕜 : Type*} [CommRing 𝕜] {T : X → X} {M : Set X}
    (hM : IsPositivelyInvariant T M)
    {φ : Module.End.eigenspace (discreteKoopmanLinearMap 𝕜 (F := 𝕜) hM.restrictMap) 1}
    (k : ℕ) (y : M) :
    φ.1 (hM.restrictMap^[k] y) = φ.1 y := by
  have hφ : discreteKoopmanLinearMap 𝕜 (F := 𝕜) hM.restrictMap φ.1 = φ.1 := by
    simpa using Module.End.mem_eigenspace_iff.mp φ.2
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (hM.restrictMap y)]
    simpa only [discreteKoopmanLinearMap_apply] using congrFun hφ y

private lemma eigenspace_one_apply_of_iterate_mem {X 𝕜 : Type*} [CommRing 𝕜] {T : X → X} {M : Set X}
    (hM : IsPositivelyInvariant T M)
    (φ : Module.End.eigenspace (discreteKoopmanLinearMap 𝕜 (F := 𝕜) hM.restrictMap) 1)
    {z : X} {n m : ℕ} (hn : T^[n] z ∈ M) (hm : T^[m] z ∈ M) :
    φ.1 ⟨T^[n] z, hn⟩ = φ.1 ⟨T^[m] z, hm⟩ := by
  have hle : ∀ {a b : ℕ} (ha : T^[a] z ∈ M) (hb : T^[b] z ∈ M), a ≤ b →
      φ.1 ⟨T^[a] z, ha⟩ = φ.1 ⟨T^[b] z, hb⟩ := fun {a b} ha hb hab ↦ by
    have hsub : ⟨T^[b] z, hb⟩ = hM.restrictMap^[b - a] ⟨T^[a] z, ha⟩ := Subtype.ext
      (by rw [hM.coe_restrictMap_iterate, ← Function.iterate_add_apply, Nat.sub_add_cancel hab])
    rw [hsub, eigenspace_one_restrictMap_iterate hM (b - a) ⟨T^[a] z, ha⟩]
  rcases le_total n m with hnm | hmn
  · exact hle hn hm hnm
  · exact (hle hm hn hmn).symm

private lemma exists_iterate_apply_mem_iff {X : Type*} {T : X → X} {M : Set X}
    (hM : IsPositivelyInvariant T M) (z : X) :
    (∃ n : ℕ, T^[n] (T z) ∈ M) ↔ ∃ n : ℕ, T^[n] z ∈ M := by
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n + 1, by rwa [Function.iterate_succ_apply]⟩, fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩⟩
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']; exact hM.apply_mem hn

/-- Canonical `𝕜`-linear transfer of unit-eigenvalue Koopman eigenfunctions from `Mp` to `Mq`
via forward-orbit entry into `Mp` (and `0` outside the forward basin of `Mp`). -/
noncomputable def unitEigenspaceExtend (𝕜 : Type*) [CommRing 𝕜] {X : Type*} {T : X → X}
    {Mp Mq : Set X} (hMp : IsPositivelyInvariant T Mp) (hMq : IsPositivelyInvariant T Mq) :
    Module.End.eigenspace (discreteKoopmanLinearMap 𝕜 (F := 𝕜) hMp.restrictMap) 1 →ₗ[𝕜]
      Module.End.eigenspace (discreteKoopmanLinearMap 𝕜 (F := 𝕜) hMq.restrictMap) 1 where
  toFun φ :=
    ⟨fun x ↦ by
        classical exact if h : ∃ n : ℕ, T^[n] (x : X) ∈ Mp
          then φ.1 ⟨T^[Classical.choose h] (x : X), Classical.choose_spec h⟩ else 0,
      by
        classical
        rw [Module.End.mem_eigenspace_iff, one_smul]; ext x
        rw [discreteKoopmanLinearMap_apply]
        simp only [hMq.coe_restrictMap_apply]
        by_cases hx : ∃ n : ℕ, T^[n] (x : X) ∈ Mp
        · have hTx := (exists_iterate_apply_mem_iff hMp (x : X)).mpr hx
          simp only [hx, hTx, ↓reduceDIte]
          have hstep : T^[Classical.choose hTx + 1] (x : X) ∈ Mp := by
            rw [Function.iterate_succ_apply]; exact Classical.choose_spec hTx
          have hsub : (⟨T^[Classical.choose hTx] (T (x : X)), Classical.choose_spec hTx⟩ : Mp) =
              ⟨T^[Classical.choose hTx + 1] (x : X), hstep⟩ :=
            Subtype.ext (Function.iterate_succ_apply T (Classical.choose hTx) (x : X)).symm
          exact (congrArg φ.1 hsub).trans
            (eigenspace_one_apply_of_iterate_mem hMp φ hstep (Classical.choose_spec hx))
        · simp only [hx, mt (exists_iterate_apply_mem_iff hMp (x : X)).mp hx, ↓reduceDIte]⟩
  map_add' φ ψ := by classical ext x; by_cases hx : ∃ n : ℕ, T^[n] (x : X) ∈ Mp <;> simp [hx]
  map_smul' c φ := by classical ext x; by_cases hx : ∃ n : ℕ, T^[n] (x : X) ∈ Mp <;> simp [hx]

/-- On points of `Mp ⊆ Mq`, `unitEigenspaceExtend` agrees with the original eigenfunction. -/
@[simp]
theorem unitEigenspaceExtend_apply_of_mem {𝕜 X : Type*} [CommRing 𝕜] {T : X → X} {Mp Mq : Set X}
    (hMp : IsPositivelyInvariant T Mp) (hMq : IsPositivelyInvariant T Mq) (hpq : Mp ⊆ Mq)
    (φ : Module.End.eigenspace (discreteKoopmanLinearMap 𝕜 (F := 𝕜) hMp.restrictMap) 1)
    {x : X} (hx : x ∈ Mp) :
    (unitEigenspaceExtend 𝕜 hMp hMq φ).1 ⟨x, hpq hx⟩ = φ.1 ⟨x, hx⟩ := by
  classical
  have hex : ∃ n : ℕ, T^[n] x ∈ Mp := ⟨0, hx⟩
  change (if h : ∃ n : ℕ, T^[n] x ∈ Mp
    then φ.1 ⟨T^[Classical.choose h] x, Classical.choose_spec h⟩ else 0) = φ.1 ⟨x, hx⟩
  simp only [hex, ↓reduceDIte]
  exact eigenspace_one_apply_of_iterate_mem hMp φ (Classical.choose_spec hex) (m := 0) hx

/-- When `Mp ⊆ Mq`, the unit-eigenspace extension map from `Mp` to `Mq` is injective. -/
theorem unitEigenspaceExtend_injective (𝕜 : Type*) [CommRing 𝕜] {X : Type*} {T : X → X}
    {Mp Mq : Set X} (hMp : IsPositivelyInvariant T Mp) (hMq : IsPositivelyInvariant T Mq)
    (hpq : Mp ⊆ Mq) : Function.Injective (unitEigenspaceExtend 𝕜 hMp hMq) := by
  intro φ ψ hφψ; ext ⟨x, hx⟩
  have hval := congrFun (congrArg Subtype.val hφψ) ⟨x, hpq hx⟩
  rwa [unitEigenspaceExtend_apply_of_mem hMp hMq hpq φ hx,
    unitEigenspaceExtend_apply_of_mem hMp hMq hpq ψ hx] at hval

/-- Cardinal rank monotonicity of the unit-eigenvalue Koopman eigenspace across `Mp ⊆ Mq`. -/
theorem discreteKoopmanLinearMap_unitEigenspace_rank_le (𝕜 : Type*) [Field 𝕜] {X : Type*}
    {T : X → X} {Mp Mq : Set X} (hMp : IsPositivelyInvariant T Mp)
    (hMq : IsPositivelyInvariant T Mq) (hpq : Mp ⊆ Mq) :
    Module.rank 𝕜
        (Module.End.eigenspace (discreteKoopmanLinearMap 𝕜 (F := 𝕜) hMp.restrictMap) 1) ≤
      Module.rank 𝕜
        (Module.End.eigenspace (discreteKoopmanLinearMap 𝕜 (F := 𝕜) hMq.restrictMap) 1) :=
  (unitEigenspaceExtend 𝕜 hMp hMq).rank_le_of_injective
    (unitEigenspaceExtend_injective 𝕜 hMp hMq hpq)

/-- Finite-dimensional geometric multiplicity monotonicity of `λ = 1` across `Mp ⊆ Mq`. -/
theorem discreteKoopmanLinearMap_unitEigenspace_finrank_le (𝕜 : Type*) [Field 𝕜] {X : Type*}
    {T : X → X} {Mp Mq : Set X} (hMp : IsPositivelyInvariant T Mp)
    (hMq : IsPositivelyInvariant T Mq) (hpq : Mp ⊆ Mq)
    [Module.Finite 𝕜
      (Module.End.eigenspace (discreteKoopmanLinearMap 𝕜 (F := 𝕜) hMq.restrictMap) 1)] :
    Module.finrank 𝕜
        (Module.End.eigenspace (discreteKoopmanLinearMap 𝕜 (F := 𝕜) hMp.restrictMap) 1) ≤
      Module.finrank 𝕜
        (Module.End.eigenspace (discreteKoopmanLinearMap 𝕜 (F := 𝕜) hMq.restrictMap) 1) :=
  LinearMap.finrank_le_finrank_of_injective (unitEigenspaceExtend_injective 𝕜 hMp hMq hpq)

/-- Strict unit-eigenvalue geometric multiplicity growth upon discovering a nonempty positively
invariant set `N ⊆ Mq` disjoint from `Mp`. -/
theorem discreteKoopmanLinearMap_unitEigenspace_finrank_succ_le_of_disjoint_invariant
    (𝕜 : Type*) [Field 𝕜] {X : Type*} {T : X → X} {Mp Mq N : Set X}
    (hMp : IsPositivelyInvariant T Mp) (hMq : IsPositivelyInvariant T Mq) (hpq : Mp ⊆ Mq)
    (hNq : N ⊆ Mq) (hN_ne : N.Nonempty) (hN_inv : IsPositivelyInvariant T N)
    (hdisj : Disjoint N Mp)
    [Module.Finite 𝕜
      (Module.End.eigenspace (discreteKoopmanLinearMap 𝕜 (F := 𝕜) hMq.restrictMap) 1)] :
    Module.finrank 𝕜
        (Module.End.eigenspace (discreteKoopmanLinearMap 𝕜 (F := 𝕜) hMp.restrictMap) 1) + 1 ≤
      Module.finrank 𝕜
        (Module.End.eigenspace (discreteKoopmanLinearMap 𝕜 (F := 𝕜) hMq.restrictMap) 1) := by
  classical
  let ψ_fun : Mq → 𝕜 := fun x ↦ if ∃ n : ℕ, T^[n] (x : X) ∈ N then 1 else 0
  have hψ_mem :
      ψ_fun ∈ Module.End.eigenspace (discreteKoopmanLinearMap 𝕜 (F := 𝕜) hMq.restrictMap) 1 := by
    rw [Module.End.mem_eigenspace_iff, one_smul]; ext x; rw [discreteKoopmanLinearMap_apply]
    simp only [ψ_fun, hMq.coe_restrictMap_apply, exists_iterate_apply_mem_iff hN_inv (x : X)]
  let f := (unitEigenspaceExtend 𝕜 hMp hMq).coprod (LinearMap.toSpanSingleton 𝕜 _
    (⟨ψ_fun, hψ_mem⟩ :
      Module.End.eigenspace (discreteKoopmanLinearMap 𝕜 (F := 𝕜) hMq.restrictMap) 1))
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨φ, c⟩ hker; rw [LinearMap.mem_ker] at hker; obtain ⟨x₀, hx₀⟩ := hN_ne
    have hval := congrFun (congrArg Subtype.val hker) ⟨x₀, hNq hx₀⟩
    have hnot_Mp : ¬ ∃ n : ℕ, T^[n] x₀ ∈ Mp := fun ⟨n, hn⟩ ↦
      Set.disjoint_left.mp hdisj (hN_inv.iterate_mem hx₀ n) hn
    have hext_zero : (unitEigenspaceExtend 𝕜 hMp hMq φ).1 ⟨x₀, hNq hx₀⟩ = 0 := by
      change (if h : ∃ n : ℕ, T^[n] x₀ ∈ Mp
        then φ.1 ⟨T^[Classical.choose h] x₀, Classical.choose_spec h⟩ else 0) = 0
      simp [hnot_Mp]
    have hexN : ∃ n : ℕ, T^[n] x₀ ∈ N := ⟨0, hx₀⟩
    have hc0 : c = 0 := by simpa [f, ψ_fun, hext_zero, hexN] using hval
    subst hc0; have hφ0 : unitEigenspaceExtend 𝕜 hMp hMq φ = 0 := by simpa [f] using hker
    exact Prod.ext (unitEigenspaceExtend_injective 𝕜 hMp hMq hpq
      (hφ0.trans (map_zero _).symm)) rfl
  have hle := LinearMap.finrank_le_finrank_of_injective hf_inj
  have : Module.Finite 𝕜
      (Module.End.eigenspace (discreteKoopmanLinearMap 𝕜 (F := 𝕜) hMp.restrictMap) 1 × 𝕜) :=
    Module.Finite.of_injective f hf_inj
  have : Module.Finite 𝕜
      (Module.End.eigenspace (discreteKoopmanLinearMap 𝕜 (F := 𝕜) hMp.restrictMap) 1) :=
    Module.Finite.of_surjective (LinearMap.fst 𝕜 _ 𝕜) Prod.fst_surjective
  rwa [Module.finrank_prod, Module.finrank_self] at hle

/-- Geometric multiplicity monotonicity for finite-dimensional Koopman matrices intertwined by an
injective linear dictionary embedding `L : (np → 𝕜) →ₗ[𝕜] (nq → 𝕜)`. -/
theorem matrix_eigenspace_finrank_le_of_intertwine {𝕜 np nq : Type*} [Field 𝕜] [Fintype np]
    [DecidableEq np] [Fintype nq] [DecidableEq nq] {Kp : Matrix np np 𝕜} {Kq : Matrix nq nq 𝕜}
    {L : (np → 𝕜) →ₗ[𝕜] (nq → 𝕜)} (hL : Function.Injective L)
    (hintertwine : Kq.toLin'.comp L = L.comp Kp.toLin') (μ : 𝕜) :
    Module.finrank 𝕜 (Module.End.eigenspace Kp.toLin' μ) ≤
      Module.finrank 𝕜 (Module.End.eigenspace Kq.toLin' μ) ∧
      (0 : ℤ) ≤ (Module.finrank 𝕜 (Module.End.eigenspace Kq.toLin' μ) : ℤ) -
        (Module.finrank 𝕜 (Module.End.eigenspace Kp.toLin' μ) : ℤ) := by
  let g : Module.End.eigenspace Kp.toLin' μ →ₗ[𝕜] Module.End.eigenspace Kq.toLin' μ :=
    { toFun := fun v ↦ ⟨L v.1, by
        rw [Module.End.mem_eigenspace_iff]
        have hcomp := LinearMap.congr_fun hintertwine v.1
        simp only [LinearMap.comp_apply] at hcomp
        rw [hcomp, Module.End.mem_eigenspace_iff.mp v.2, map_smul]⟩
      map_add' := fun u v ↦ Subtype.ext (map_add L u.1 v.1)
      map_smul' := fun c v ↦ Subtype.ext (map_smul L c v.1) }
  have hle := LinearMap.finrank_le_finrank_of_injective (f := g) fun _ _ huv ↦
    Subtype.ext (hL (congrArg Subtype.val huv))
  exact ⟨hle, sub_nonneg.mpr (Int.ofNat_le.mpr hle)⟩

/-- Genuine-carrier counterexample demonstrating that uncoupled least-squares `dmdOperator` fits on
nested compact positively invariant sets `Mp ⊂ Mq` of a smooth cubic system on `ℝ²` can strictly
decrease the geometric multiplicity of `λ = 1` from `1` to `0`. -/
theorem prop_discovery_unconstrained_dmd_counterexample :
    ∃ (T : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (Mp Mq : Set (Fin 2 → ℝ))
      (xPrP : Fin 1 → Fin 2 → ℝ) (xPrQ : Fin 3 → Fin 2 → ℝ),
      Continuous T ∧ Mp.Nonempty ∧ IsCompact (closure Mp) ∧ IsPositivelyInvariant T Mp ∧
      (∀ S : Set (Fin 2 → ℝ), S.Nonempty → S ⊆ Mp → S = Mp) ∧
      IsCompact (closure Mq) ∧ IsPositivelyInvariant T Mq ∧ Mp ⊂ Mq ∧
      (∀ i, xPrP i ∈ Mp) ∧ (∀ j, xPrQ j ∈ Mq) ∧ xPrQ 0 = xPrP 0 ∧
      IsKoopmanInvariantOn T Mp id (dmdOperator xPrP (T ∘ xPrP)) ∧
      Module.finrank ℝ (Module.End.eigenspace (dmdOperator xPrP (T ∘ xPrP)).toLin' 1) = 1 ∧
      Module.finrank ℝ (Module.End.eigenspace (dmdOperator xPrQ (T ∘ xPrQ)).toLin' 1) = 0 := by
  let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![x 0 ^ 3, x 1 ^ 3]
  let p₀ : Fin 2 → ℝ := ![1, 0]
  let Mp : Set (Fin 2 → ℝ) := {p₀}
  let Mq : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  let xPrP : Fin 1 → Fin 2 → ℝ := fun _ ↦ p₀
  let xPrQ : Fin 3 → Fin 2 → ℝ := ![p₀, ![1 / 2, 0], ![0, 1 / 2]]
  let YPrP := snapshotMatrix xPrP id
  let Dp : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hDpY : YPrP * Dp = 1 := by
    ext i j; fin_cases i; fin_cases j
    norm_num [YPrP, Dp, xPrP, p₀, snapshotMatrix_apply, Matrix.mul_apply]
  have hDp : Dp = matrixMoorePenrose YPrP := eq_matrixMoorePenrose_iff.mpr
    ⟨by rw [hDpY, Matrix.one_mul], by rw [Matrix.mul_assoc, hDpY, Matrix.mul_one],
      hDpY ▸ Matrix.isHermitian_one, by ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [YPrP, Dp, xPrP, p₀, snapshotMatrix_apply, Matrix.mul_apply]⟩
  have hKp : dmdOperator xPrP (T ∘ xPrP) =
      Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0) := by
    rw [dmdOperator_def, edmdSnapshotOperator_def, edmdOperator_def, ← hDp]; ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Dp, T, xPrP, p₀, snapshotMatrix_apply, Matrix.mul_apply]
  have hMp_inv : IsPositivelyInvariant T Mp := by
    rw [isPositivelyInvariant_iff_mapsTo]; rintro x rfl; ext i; fin_cases i <;> norm_num [T, p₀]
  have hMq_cl : IsCompact (closure Mq) := by
    have hMq : IsCompact Mq := isCompact_univ_pi fun _ ↦ isCompact_Icc
    rwa [hMq.isClosed.closure_eq]
  refine ⟨T, Mp, Mq, xPrP, xPrQ,
    continuous_pi fun i ↦ by fin_cases i <;> exact (continuous_apply _).pow 3, ⟨p₀, rfl⟩,
    by rw [isClosed_singleton.closure_eq]; exact isCompact_singleton, hMp_inv,
    fun S ⟨s, hs⟩ hsub ↦ Subset.antisymm hsub fun x hx ↦ by
      rw [mem_singleton_iff.mp hx, ← hsub hs]; exact hs,
    hMq_cl, ?_, ?_, fun _ ↦ rfl,
    by intro j i _; fin_cases j <;> fin_cases i <;> norm_num [xPrQ, p₀], rfl, ?_, ?_, ?_⟩
  · rw [isPositivelyInvariant_iff_mapsTo]; intro x hx i _; have hxi := hx i trivial
    fin_cases i <;> exact ⟨pow_nonneg hxi.1 3, pow_le_one₀ hxi.1 hxi.2⟩
  · refine ⟨by rintro x rfl i _; fin_cases i <;> norm_num [p₀], fun hsub ↦ ?_⟩
    have h0p : ![(0 : ℝ), 0] = p₀ := hsub fun i _ ↦ by fin_cases i <;> norm_num
    have h10 := congrFun h0p 0; norm_num [p₀] at h10
  · refine isKoopmanInvariantOn_iff.mpr ⟨hMp_inv, ?_⟩; rintro x rfl; rw [hKp]; ext i
    fin_cases i <;> norm_num [T, p₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · have heig : Module.End.eigenspace (dmdOperator xPrP (T ∘ xPrP)).toLin' 1 =
        Submodule.span ℝ {p₀} := by
      ext v; rw [Module.End.mem_eigenspace_iff, one_smul, Matrix.toLin'_apply, hKp,
        Submodule.mem_span_singleton]
      refine ⟨fun hv ↦ ⟨v 0, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
      · have hv1 := congrFun hv 1; ext i; fin_cases i
        · simp [p₀]
        · simp [Matrix.mulVec, dotProduct] at hv1; simp [p₀, hv1.symm]
      · subst hc; ext i; fin_cases i <;> simp [p₀, Matrix.mulVec, dotProduct]
    rw [heig, finrank_span_singleton]; intro hp₀; have h10 := congrFun hp₀ 0; norm_num [p₀] at h10
  · let YPrQ := snapshotMatrix xPrQ id
    let Dq : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![4 / 5, 2 / 5, 0], ![0, 0, 2]]
    have hDqY : Dq * YPrQ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Dq, YPrQ, xPrQ, p₀, snapshotMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three]
    have hDq : Dq = matrixMoorePenrose YPrQ := eq_matrixMoorePenrose_iff.mpr
      ⟨by rw [Matrix.mul_assoc, hDqY, Matrix.mul_one], by rw [hDqY, Matrix.one_mul],
        by ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [Dq, YPrQ, xPrQ, p₀, snapshotMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three],
        hDqY ▸ Matrix.isHermitian_one⟩
    have hKq : dmdOperator xPrQ (T ∘ xPrQ) = Matrix.of ![![(17 / 20 : ℝ), 0], ![0, 1 / 4]] := by
      rw [dmdOperator_def, edmdSnapshotOperator_def, edmdOperator_def, ← hDq]; ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Dq, T, xPrQ, p₀, snapshotMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three]
    have heig_bot : Module.End.eigenspace (dmdOperator xPrQ (T ∘ xPrQ)).toLin' 1 = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro v hv
      rw [Module.End.mem_eigenspace_iff, one_smul, Matrix.toLin'_apply, hKq] at hv
      have hv0 := congrFun hv 0; have hv1 := congrFun hv 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hv0 hv1
      ext i; fin_cases i <;> [ (change v 0 = 0; linarith); (change v 1 = 0; linarith) ]
    rw [heig_bot, finrank_bot]

end InvariantSubspaceDiscovery

/-! ### 5. Ergodic Phase Space Decomposition (`Sections/global_phase_space.tex:182-202`) -/

section ErgodicDecomposition

private lemma exists_spanning_vector_of_ergodic {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {T : X → X} (hT : Ergodic T μ) (c : ℂ) :
    ∃ v₀ : Module.End.eigenspace
        (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T hT.toMeasurePreserving).toLinearMap c,
      ∀ w : Module.End.eigenspace
        (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T hT.toMeasurePreserving).toLinearMap c,
        ∃ a : ℂ, a • v₀ = w := by
  classical
  let U := (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T hT.toMeasurePreserving).toLinearMap
  by_cases hex : ∃ v₀ : Module.End.eigenspace U c, v₀ ≠ 0
  · obtain ⟨v₀, hv₀_ne⟩ := hex; refine ⟨v₀, fun w ↦ ?_⟩
    rcases eq_or_ne w 0 with rfl | hw_ne
    · exact ⟨0, zero_smul ℂ v₀⟩
    · have hv₀_eig := hT.toMeasurePreserving.isKoopmanEigenfunction_of_koopman_smul
        (fun h0 ↦ hv₀_ne (Subtype.ext h0)) (Module.End.mem_eigenspace_iff.mp v₀.2)
      have hw_eig := hT.toMeasurePreserving.isKoopmanEigenfunction_of_koopman_smul
        (fun h0 ↦ hw_ne (Subtype.ext h0)) (Module.End.mem_eigenspace_iff.mp w.2)
      obtain ⟨a, _, hae⟩ :=
        Ergodic.exists_smul_of_isKoopmanEigenfunction_of_isFiniteMeasure hT hv₀_eig hw_eig
      exact ⟨a, Subtype.ext (Lp.ext_iff.mpr ((Lp.coeFn_smul a v₀.1).trans hae.symm))⟩
  · push Not at hex; exact ⟨0, fun w ↦ ⟨0, (zero_smul ℂ _).trans (hex w).symm⟩⟩

/-- Cardinal rank simplicity (`≤ 1`) of every `L²` Koopman eigenspace of an ergodic transformation
on a finite measure space. -/
theorem ergodic_koopman_eigenspace_rank_le_one {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {T : X → X} (hT : Ergodic T μ) (c : ℂ) :
    Module.rank ℂ (Module.End.eigenspace
      (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T
        hT.toMeasurePreserving).toLinearMap c) ≤ 1 :=
  let ⟨v₀, hv₀⟩ := exists_spanning_vector_of_ergodic hT c; rank_le_one v₀ hv₀

/-- Every `L²` Koopman eigenspace of an ergodic transformation on a finite measure space is
finite-dimensional of `finrank` at most `1`. -/
theorem ergodic_koopman_eigenspace_finrank_le_one {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {T : X → X} (hT : Ergodic T μ) (c : ℂ) :
    FiniteDimensional ℂ (Module.End.eigenspace
      (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T hT.toMeasurePreserving).toLinearMap c) ∧
      Module.finrank ℂ (Module.End.eigenspace
        (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T
          hT.toMeasurePreserving).toLinearMap c) ≤ 1 := by
  obtain ⟨v₀, hv₀⟩ := exists_spanning_vector_of_ergodic hT c
  exact ⟨Module.Finite.of_surjective (LinearMap.toSpanSingleton ℂ _ v₀) fun w ↦ hv₀ w,
    finrank_le_one v₀ hv₀⟩

/-- Across `m` measurable ergodic components covering `X` up to a `μ`-null set, every `L²(μ; ℂ)`
Koopman eigenspace is finite-dimensional of `finrank` at most `m`. -/
theorem ergodic_partition_eigenspace_finrank_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ) {m : ℕ} {S : Fin m → Set X}
    (hS_meas : ∀ i, MeasurableSet (S i)) (hcov : (⋃ i, S i) =ᵐ[μ] Set.univ)
    (hS_erg : ∀ i, Ergodic T (μ.restrict (S i))) (c : ℂ) :
    FiniteDimensional ℂ (Module.End.eigenspace
      (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T hT).toLinearMap c) ∧
      Module.finrank ℂ (Module.End.eigenspace
        (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T hT).toLinearMap c) ≤ m := by
  let U := (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T hT).toLinearMap
  let Ui := fun i : Fin m ↦
    (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T (hS_erg i).toMeasurePreserving).toLinearMap
  have hmem_i : ∀ (v : Module.End.eigenspace U c) (i : Fin m),
      LpToLpRestrictCLM X ℂ ℂ μ 2 (S i) v.1 ∈ Module.End.eigenspace (Ui i) c := fun v i ↦ by
    rw [Module.End.mem_eigenspace_iff]; let ri := LpToLpRestrictCLM X ℂ ℂ μ 2 (S i) v.1
    have hri_coe := LpToLpRestrictCLM_coeFn ℂ (S i) v.1
    have hv_eq : ⇑(Lp.compMeasurePreserving T hT v.1) =ᵐ[μ] ⇑(c • v.1) := by
      have h1 : Lp.compMeasurePreservingₗᵢ ℂ T hT v.1 = c • v.1 :=
        Module.End.mem_eigenspace_iff.mp v.2
      rw [← Lp.compMeasurePreservingₗᵢ_apply ℂ hT v.1, h1]
    have hv_ae := (Lp.coeFn_compMeasurePreserving v.1 hT).symm.trans
      (hv_eq.trans (Lp.coeFn_smul c v.1))
    apply Lp.ext_iff.mpr
    have hsmul_r : (fun x ↦ c * (v.1 : X → ℂ) x) =ᵐ[μ.restrict (S i)] ⇑(c • ri) :=
      Filter.EventuallyEq.trans (hri_coe.symm.mono fun _ hx ↦ congrArg (c * ·) hx)
        (Lp.coeFn_smul c ri).symm
    exact (Lp.coeFn_compMeasurePreserving ri (hS_erg i).toMeasurePreserving).trans
      (((hS_erg i).quasiMeasurePreserving.ae_eq_comp hri_coe).trans
        (Filter.EventuallyEq.trans (ae_restrict_of_ae hv_ae) hsmul_r))
  let Φ : Module.End.eigenspace U c →ₗ[ℂ] ∀ i : Fin m, Module.End.eigenspace (Ui i) c :=
    { toFun := fun v i ↦ ⟨LpToLpRestrictCLM X ℂ ℂ μ 2 (S i) v.1, hmem_i v i⟩
      map_add' := fun u v ↦ funext fun i ↦ Subtype.ext (map_add _ u.1 v.1)
      map_smul' := fun a v ↦ funext fun i ↦ Subtype.ext (map_smul _ a v.1) }
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv; rw [LinearMap.mem_ker] at hv; apply Subtype.ext; apply Lp.ext_iff.mpr
    have hi_zero : ∀ i : Fin m, ∀ᵐ x ∂μ, x ∈ S i → (v.1 : X → ℂ) x = 0 := fun i ↦ by
      have hri0 : LpToLpRestrictCLM X ℂ ℂ μ 2 (S i) v.1 = 0 := congrArg Subtype.val (congrFun hv i)
      have hae_r := (LpToLpRestrictCLM_coeFn ℂ (S i) v.1).symm.trans
        ((Lp.ext_iff.mp hri0).trans (Lp.coeFn_zero _ _ _))
      exact (ae_restrict_iff' (hS_meas i)).mp (hae_r.mono fun _ hx ↦ hx)
    have hcov_ae : ∀ᵐ x ∂μ, x ∈ ⋃ i : Fin m, S i := hcov.mono fun _ hx ↦ hx.mpr trivial
    have hae0 : (⇑v.1 : X → ℂ) =ᵐ[μ] 0 :=
      ((ae_all_iff.mpr hi_zero).and hcov_ae).mono fun _ ⟨hx_all, hx_mem⟩ ↦
        let ⟨i, hxi⟩ := Set.mem_iUnion.mp hx_mem; hx_all i hxi
    exact hae0.trans (Lp.coeFn_zero ℂ 2 μ).symm
  have hfin_i : ∀ i : Fin m, FiniteDimensional ℂ (Module.End.eigenspace (Ui i) c) :=
    fun i ↦ (ergodic_koopman_eigenspace_finrank_le_one (hS_erg i) c).1
  have hle_i : ∀ i : Fin m, Module.finrank ℂ (Module.End.eigenspace (Ui i) c) ≤ 1 :=
    fun i ↦ (ergodic_koopman_eigenspace_finrank_le_one (hS_erg i) c).2
  exact ⟨Module.Finite.of_injective Φ hΦ_inj,
    (LinearMap.finrank_le_finrank_of_injective hΦ_inj).trans
      ((Module.finrank_pi_fintype ℂ).trans_le
        ((Finset.sum_le_sum fun i _ ↦ hle_i i).trans_eq (by simp)))⟩

/-- Exact unit-eigenvalue multiplicity (`= m`) and mutual `L²` orthogonality of indicator
eigenfunctions across `m` pairwise disjoint, positively invariant, positive-measure ergodic
components covering `(X, μ)` up to a null set. -/
theorem unit_eigenspace_finrank_eq_of_ergodic_partition {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ) {m : ℕ}
    {S : Fin m → Set X} (hS_meas : ∀ i, MeasurableSet (S i))
    (hS_inv : ∀ i, IsPositivelyInvariant T (S i)) (hdisj : Pairwise (Disjoint on S))
    (hcov : (⋃ i, S i) =ᵐ[μ] Set.univ) (hS_erg : ∀ i, Ergodic T (μ.restrict (S i)))
    (hpos : ∀ i : Fin m, μ (S i) ≠ 0) :
    (∀ i j : Fin m, i ≠ j →
      ⟪indicatorConstLp 2 (hS_meas i) (measure_ne_top μ (S i)) (1 : ℂ),
        indicatorConstLp 2 (hS_meas j) (measure_ne_top μ (S j)) (1 : ℂ)⟫_ℂ = 0) ∧
      Module.finrank ℂ (Module.End.eigenspace
        (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T hT).toLinearMap 1) = m := by
  let e : Fin m → Lp ℂ 2 μ := fun i ↦ indicatorConstLp 2 (hS_meas i) (measure_ne_top μ (S i)) 1
  have horth : ∀ i j : Fin m, i ≠ j → ⟪e i, e j⟫_ℂ = 0 := fun i j hij ↦ by
    rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one]; simp [(hdisj hij).eq_bot, Measure.real]
  have he_eig : ∀ i : Fin m, e i ∈ Module.End.eigenspace
      (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T hT).toLinearMap 1 := fun i ↦ by
    rw [Module.End.mem_eigenspace_iff, one_smul]
    have hsub : S i ⊆ T ⁻¹' S i := (hS_inv i).mapsTo
    have hdiff_zero : μ (T ⁻¹' S i \ S i) = 0 := by
      rw [measure_sdiff hsub (hS_meas i).nullMeasurableSet (measure_ne_top μ (S i)),
        hT.measure_preimage (hS_meas i).nullMeasurableSet, tsub_self]
    have hae_inv : ∀ᵐ x ∂μ, (T x ∈ S i ↔ x ∈ S i) := by
      filter_upwards [compl_mem_ae_iff.mpr hdiff_zero] with x hx
      exact ⟨fun hTx ↦ by_contra fun hxS ↦ hx ⟨hTx, hxS⟩, fun hxS ↦ hsub hxS⟩
    apply Lp.ext_iff.mpr
    have hcoe := indicatorConstLp_coeFn (p := 2) (μ := μ) (s := S i) (hs := hS_meas i)
      (hμs := measure_ne_top μ (S i)) (c := (1 : ℂ))
    refine (Lp.coeFn_compMeasurePreserving (e i) hT).trans
      ((hT.quasiMeasurePreserving.ae_eq_comp hcoe).trans ?_)
    filter_upwards [hae_inv, hcoe] with x hx_iff hx_coe
    rw [hx_coe]; by_cases hxS : x ∈ S i
    · simp [hxS, hx_iff.mpr hxS]
    · simp [hxS, mt hx_iff.mp hxS]
  let eSub : Fin m → Module.End.eigenspace
      (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T hT).toLinearMap 1 := fun i ↦ ⟨e i, he_eig i⟩
  have hli : LinearIndependent ℂ eSub := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hinner := congrArg (fun w ↦ ⟪e i, w⟫_ℂ) (by simpa [eSub] using congrArg Subtype.val hc :
      ∑ j : Fin m, c j • e j = 0)
    simp only [inner_zero_right, inner_sum, inner_smul_right] at hinner
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [horth i j hji.symm, mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hinner
    have hei_ne : e i ≠ 0 := fun hei0 ↦ hpos i <| by
      have hae0 := (indicatorConstLp_coeFn (p := 2) (μ := μ) (s := S i) (hs := hS_meas i)
        (hμs := measure_ne_top μ (S i)) (c := (1 : ℂ))).symm.trans
        ((Lp.ext_iff.mp hei0).trans (Lp.coeFn_zero _ _ _))
      have hnot : ∀ᵐ x ∂μ, x ∉ S i := hae0.mono fun x hx hxS ↦ by simp [hxS] at hx
      simpa using ae_iff.mp hnot
    exact (mul_eq_zero.mp hinner).resolve_right (mt inner_self_eq_zero.mp hei_ne)
  obtain ⟨_, hle⟩ := ergodic_partition_eigenspace_finrank_le hT hS_meas hcov hS_erg 1
  exact ⟨horth, le_antisymm hle (by simpa using hli.fintype_card_le_finrank)⟩

/-- Multi-component instantiation on `(Fin m, Measure.count)`: the `m` singleton ergodic components
witness exact unit-eigenvalue multiplicity `m`. -/
theorem ergodic_partition_singleton_count_finrank_eq (m : ℕ) :
    Module.finrank ℂ (Module.End.eigenspace
      (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ (id : Fin m → Fin m)
        (MeasurePreserving.id Measure.count)).toLinearMap 1) = m := by
  refine (unit_eigenspace_finrank_eq_of_ergodic_partition (MeasurePreserving.id Measure.count)
    (S := fun i : Fin m ↦ ({i} : Set (Fin m))) (fun i ↦ measurableSet_singleton i)
    (fun _ ↦ by simp [isPositivelyInvariant_iff_mapsTo])
    (fun _ _ hij ↦ Set.disjoint_singleton.mpr hij)
    (by rw [Set.iUnion_of_singleton]) (fun i ↦ ?_)
    (fun i ↦ by simp)).2
  refine ⟨MeasurePreserving.id _, ⟨fun B _ _ ↦ ?_⟩⟩
  rw [Filter.eventuallyEmptyOrUniv_iff]; by_cases hi : i ∈ B
  · exact Or.inl ((ae_restrict_iff' (measurableSet_singleton i)).mpr
      (Eventually.of_forall fun _ hx ↦ hx.symm ▸ hi))
  · exact Or.inr ((ae_restrict_iff' (measurableSet_singleton i)).mpr
      (Eventually.of_forall fun _ hx ↦ hx.symm ▸ hi))

/-! ### 6. Algebraic vs. Geometric Multiplicity and Invariant Supports (`\label{lemma:am_gm}`) -/

/-- If `K : Matrix n n 𝕜` has geometric multiplicity `v` at eigenvalue `μ`, there exist `v`
linearly independent nonzero eigenvectors of `K` for `μ`. -/
theorem exists_linearIndependent_eigenvectors_of_finrank_eigenspace_eq {𝕜 n : Type*} [Field 𝕜]
    [Fintype n] [DecidableEq n] {K : Matrix n n 𝕜} {μ : 𝕜} {v : ℕ}
    (hgm : Module.finrank 𝕜 (Module.End.eigenspace K.toLin' μ) = v) :
    ∃ φ : Fin v → (n → 𝕜),
      LinearIndependent 𝕜 φ ∧ (∀ i : Fin v, K *ᵥ φ i = μ • φ i) ∧ ∀ i : Fin v, φ i ≠ 0 := by
  let E := Module.End.eigenspace K.toLin' μ
  let b : Module.Basis (Fin v) 𝕜 E := Module.finBasisOfFinrankEq 𝕜 E hgm
  have hli := b.linearIndependent.map' E.subtype E.ker_subtype
  refine ⟨fun i ↦ (b i).1, hli, fun i ↦ ?_, fun i ↦ hli.ne_zero i⟩
  simpa only [Matrix.toLin'_apply] using Module.End.mem_eigenspace_iff.mp (b i).2

/-- When algebraic multiplicity equals geometric multiplicity and equals `v`, there exist `v`
linearly independent nonzero eigenvectors of `K` associated with `μ`. -/
theorem exists_linearIndependent_eigenvectors_of_am_eq_gm {𝕜 n : Type*} [Field 𝕜]
    [Fintype n] [DecidableEq n] {K : Matrix n n 𝕜} {μ : 𝕜} {v : ℕ}
    (ham_gm : K.charpoly.rootMultiplicity μ = Module.finrank 𝕜 (Module.End.eigenspace K.toLin' μ))
    (ham : K.charpoly.rootMultiplicity μ = v) :
    ∃ φ : Fin v → (n → 𝕜),
      LinearIndependent 𝕜 φ ∧ (∀ i : Fin v, K *ᵥ φ i = μ • φ i) ∧ ∀ i : Fin v, φ i ≠ 0 :=
  exists_linearIndependent_eigenvectors_of_finrank_eigenspace_eq (ham_gm.symm.trans ham)

/-- Every preimage `φ ⁻¹' B` of a unit-eigenvalue Koopman eigenfunction is positively invariant. -/
theorem isPositivelyInvariant_preimage_of_discreteKoopmanLinearMap_eq {X 𝕜 : Type*} [Semiring 𝕜]
    {T : X → X} {φ : X → 𝕜} (hφ : discreteKoopmanLinearMap 𝕜 T φ = φ) (B : Set 𝕜) :
    IsPositivelyInvariant T (φ ⁻¹' B) := by
  rw [isPositivelyInvariant_iff_mapsTo]; intro x hx
  have heq : φ (T x) = φ x := by
    simpa only [discreteKoopmanLinearMap_apply] using congrFun hφ x
  simpa only [Set.mem_preimage, heq] using hx

/-- The support of any Koopman eigenfunction with nonzero eigenvalue `μ ≠ 0` over a semiring
without zero divisors is positively invariant under `T` (`\label{lemma:am_gm}`). -/
theorem isPositivelyInvariant_support_of_discreteKoopmanLinearMap_smul {X 𝕜 : Type*} [Semiring 𝕜]
    [NoZeroDivisors 𝕜] {T : X → X} {φ : X → 𝕜} {μ : 𝕜} (hμ : μ ≠ 0)
    (hφ : discreteKoopmanLinearMap 𝕜 T φ = μ • φ) :
    IsPositivelyInvariant T (Function.support φ) := by
  rw [isPositivelyInvariant_iff_mapsTo]; intro x hx
  rw [Function.mem_support] at hx ⊢
  have heq : φ (T x) = μ * φ x := by
    simpa only [discreteKoopmanLinearMap_apply, Pi.smul_apply, smul_eq_mul] using congrFun hφ x
  rw [heq]; exact mul_ne_zero hμ hx

/-- Sharpness at `μ = 0`: a zero-eigenvalue Koopman eigenfunction need not have a positively
invariant support. -/
theorem not_isPositivelyInvariant_support_zero_eigenvalue :
    ∃ (T : Fin 2 → Fin 2) (φ : Fin 2 → ℝ),
      discreteKoopmanLinearMap ℝ T φ = (0 : ℝ) • φ ∧
        ¬ IsPositivelyInvariant T (Function.support φ) := by
  refine ⟨fun _ ↦ 1, ![1, 0], ?_, ?_⟩
  · ext i; fin_cases i <;> simp [discreteKoopmanLinearMap_apply]
  · rw [isPositivelyInvariant_iff_mapsTo]
    intro h
    have h0 : (0 : Fin 2) ∈ Function.support (![1, 0] : Fin 2 → ℝ) := by simp
    have h1 := h h0
    simp at h1

/-- Any `v` Koopman eigenfunctions with nonzero eigenvalues `μ i ≠ 0` induce at most `v` distinct
positively `T`-invariant support subsets of `X` (`\label{lemma:am_gm}`). -/
theorem exists_finset_invariant_supports_card_le {X 𝕜 : Type*} [Semiring 𝕜] [NoZeroDivisors 𝕜]
    {T : X → X} {v : ℕ} {μ : Fin v → 𝕜} (hμ : ∀ i : Fin v, μ i ≠ 0) {φ : Fin v → X → 𝕜}
    (hφ : ∀ i : Fin v, discreteKoopmanLinearMap 𝕜 T (φ i) = μ i • φ i) :
    ∃ F : Finset (Set X), F.card ≤ v ∧ (∀ M ∈ F, IsPositivelyInvariant T M) ∧
      ∀ i : Fin v, Function.support (φ i) ∈ F := by
  classical
  refine ⟨Finset.univ.image fun i : Fin v ↦ Function.support (φ i),
    Finset.card_image_le.trans (by simp), fun M hM ↦ ?_,
    fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  rcases Finset.mem_image.mp hM with ⟨i, _, rfl⟩
  exact isPositivelyInvariant_support_of_discreteKoopmanLinearMap_smul (hμ i) (hφ i)

/-- If `v` Koopman eigenfunctions with nonzero eigenvalues `μ i ≠ 0` have pairwise disjoint
nonempty supports, they are linearly independent and determine `v` distinct nonempty positively
`T`-invariant supports (`\label{lemma:am_gm}`). -/
theorem linearIndependent_and_card_supports_eq_of_pairwise_disjoint {X 𝕜 : Type*} [Field 𝕜]
    {T : X → X} {v : ℕ} {μ : Fin v → 𝕜} (hμ : ∀ i : Fin v, μ i ≠ 0) {φ : Fin v → X → 𝕜}
    (hφ : ∀ i : Fin v, discreteKoopmanLinearMap 𝕜 T (φ i) = μ i • φ i)
    (hne : ∀ i : Fin v, (Function.support (φ i)).Nonempty)
    (hdisj : Pairwise (Disjoint on fun i : Fin v ↦ Function.support (φ i))) :
    LinearIndependent 𝕜 φ ∧ Function.Injective (fun i : Fin v ↦ Function.support (φ i)) ∧
      ∃ F : Finset (Set X), F.card = v ∧ (∀ M ∈ F, M.Nonempty ∧ IsPositivelyInvariant T M) ∧
        ∀ i : Fin v, Function.support (φ i) ∈ F := by
  have hli : LinearIndependent 𝕜 φ := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; obtain ⟨x₀, hx₀⟩ := hne i
    have hval : (∑ j : Fin v, c j • φ j) x₀ = 0 := congrFun hc x₀
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [Function.notMem_support.mp (Set.disjoint_right.mp (hdisj hji) hx₀), mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hval
    exact (mul_eq_zero.mp hval).resolve_right hx₀
  have hinj : Function.Injective (fun i : Fin v ↦ Function.support (φ i)) := fun i j hij ↦ by
    by_contra hne_ij; obtain ⟨x₀, hx₀⟩ := hne i
    exact Set.disjoint_left.mp (hdisj hne_ij) hx₀ (hij ▸ hx₀)
  refine ⟨hli, hinj, ?_⟩; classical
  refine ⟨Finset.univ.image fun i : Fin v ↦ Function.support (φ i),
    by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin],
    fun M hM ↦ ?_, fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  rcases Finset.mem_image.mp hM with ⟨i, _, rfl⟩
  exact ⟨hne i, isPositivelyInvariant_support_of_discreteKoopmanLinearMap_smul (hμ i) (hφ i)⟩

end ErgodicDecomposition

end Papers.arxiv_2106_15678
