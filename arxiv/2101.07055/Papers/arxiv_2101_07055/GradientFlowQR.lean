module
/-
Source paper attribution (adapted work):
Title: "Explicit continuation methods with L-BFGS updating formulas for linearly constrained
optimization problems"
Authors: Xin-long Luo, Jia-hui Lv, Hang Xiao
Source: arXiv:2101.07055 (arXiv:2101.07055v1), https://arxiv.org/abs/2101.07055
Copyright (c) 2021 Xin-long Luo, Jia-hui Lv, Hang Xiao.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranties; see Section 5 (Disclaimer of Warranties and Limitation of Liability)
of CC BY 4.0.
Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified from
the source preprint above. No endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_2101_07055.ProjectedFlow
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Generalized Projected Gradient Flow, Explicit Continuation Step, and QR Formulas

Formalizes constraint preservation, Lyapunov monotonicity, asymptotic convergence to a first-order
KKT point (`isLinearKKT_of_genProjGradFlow_tendsto`, Remark 2), and an unconditional
non-degenerate `Fin 1 × Fin 2` trajectory witness (`genProjGradFlow_nondegenerate_witness`) of the
generalized projected gradient flow, feasibility preservation of the explicit continuation method,
minimum-distance properties of the affine closest-point projection `feasibleInit`, partitioned QR
factorization of `Aᵀ`, and computational QR projection and initialization formulas from Sections
2.1, 2.2, and 2.4 of Xin-long Luo, Jia-hui Lv, and Hang Xiao, *"Explicit continuation methods with
L-BFGS updating formulas for linearly constrained optimization problems"* (`arXiv:2101.07055v1`).
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2101_07055

/-! ### Internal Euclidean Linear-Algebra Helpers -/

section PrivateHelpers

private lemma toEuclideanLin_mul_apply {p q r : Type*} [Fintype q] [DecidableEq q]
    [Fintype r] [DecidableEq r] (M : Matrix p q ℝ) (N : Matrix q r ℝ) (v : EuclideanSpace ℝ r) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) :=
  WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec v.ofLp M N).symm

private lemma toEuclideanLin_one_apply {p : Type*} [Fintype p] [DecidableEq p]
    (v : EuclideanSpace ℝ p) : (1 : Matrix p p ℝ).toEuclideanLin v = v :=
  WithLp.ofLp_injective 2 (Matrix.one_mulVec v.ofLp)

private lemma inner_toEuclideanLin_eq_dotProduct {p : Type*} [Fintype p] [DecidableEq p]
    (M : Matrix p p ℝ) (u v : EuclideanSpace ℝ p) :
    ⟪u, M.toEuclideanLin v⟫_ℝ = u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl

end PrivateHelpers

/-! ### Section 2.1: Generalized Projected Gradient Flow and Monotonicity -/

section GeneralizedProjectedGradientFlow
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Under full row rank, `genProjGradVec f A H x =
-((projMatrix A * H x * projMatrix A).toEuclideanLin (gradient f x))`. -/
theorem genProjGradVec_eq {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    (H : EuclideanSpace ℝ n → Matrix n n ℝ) (x : EuclideanSpace ℝ n)
    (hA : A.rank = Fintype.card m) :
    genProjGradVec f A H x =
      -((projMatrix A * H x * projMatrix A).toEuclideanLin (gradient f x)) := by
  rw [genProjGradVec_def, ← toEuclideanLin_mul_apply, Matrix.mul_assoc (projMatrix A * H x),
    projMatrix_mul_self hA]

/-- Under full row rank, `(projMatrix A).toEuclideanLin (genProjGradVec f A H x) =
genProjGradVec f A H x`. -/
theorem toEuclideanLin_projMatrix_genProjGradVec {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    (H : EuclideanSpace ℝ n → Matrix n n ℝ) (x : EuclideanSpace ℝ n)
    (hA : A.rank = Fintype.card m) :
    (projMatrix A).toEuclideanLin (genProjGradVec f A H x) = genProjGradVec f A H x := by
  rw [genProjGradVec_def, map_neg, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, projMatrix_mul_self hA]

/-- Under full row rank, `A.toEuclideanLin (genProjGradVec f A H x) = 0`. -/
theorem toEuclideanLin_mul_genProjGradVec_eq_zero {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    (H : EuclideanSpace ℝ n → Matrix n n ℝ) (x : EuclideanSpace ℝ n)
    (hA : A.rank = Fintype.card m) :
    A.toEuclideanLin (genProjGradVec f A H x) = 0 := by
  rw [← toEuclideanLin_projMatrix_genProjGradVec H x hA, toEuclideanLin_mul_projMatrix_eq_zero hA]

/-- Under full row rank, along any generalized projected gradient flow trajectory `x`,
`s ↦ A.toEuclideanLin (x s)` has zero derivative for all `t ≥ 0`. -/
theorem genProjGradFlow_deriv_constraint_eq_zero {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {H : EuclideanSpace ℝ n → Matrix n n ℝ} {x₀ : EuclideanSpace ℝ n}
    {x : ℝ → EuclideanSpace ℝ n} (hA : A.rank = Fintype.card m)
    (hsol : IsGenProjGradFlowSol f A H x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ A.toEuclideanLin (x s)) 0 t := by
  let L : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m := A.toEuclideanLin.toContinuousLinearMap
  have hcomp : HasDerivAt (fun s ↦ L (x s)) (L (genProjGradVec f A H (x t))) t :=
    L.hasFDerivAt.comp_hasDerivAt t (hsol.2 t ht)
  have h0 : L (genProjGradVec f A H (x t)) = 0 :=
    toEuclideanLin_mul_genProjGradVec_eq_zero H (x t) hA
  rwa [h0] at hcomp

/-- **Structure preservation of the generalized projected gradient flow**: under full row rank,
if `x₀ ∈ linearFeasibleSet A b`, then `x t ∈ linearFeasibleSet A b` for all `t ≥ 0`. -/
theorem genProjGradFlow_preserves_constraint {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {H : EuclideanSpace ℝ n → Matrix n n ℝ} {x₀ : EuclideanSpace ℝ n}
    {x : ℝ → EuclideanSpace ℝ n} (hA : A.rank = Fintype.card m)
    (hsol : IsGenProjGradFlowSol f A H x₀ x) (hx₀ : x₀ ∈ linearFeasibleSet A b)
    {t : ℝ} (ht : 0 ≤ t) : x t ∈ linearFeasibleSet A b := by
  let g : ℝ → EuclideanSpace ℝ m := fun s ↦ A.toEuclideanLin (x s)
  have hg_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g 0 (Set.Ici 0) s := fun s hs ↦
    (genProjGradFlow_deriv_constraint_eq_zero hA hsol hs).hasDerivWithinAt
  have hnorm : ‖g t - g 0‖ ≤ 0 * ‖t - 0‖ :=
    (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv
      (fun _ _ ↦ by simp) (Set.mem_Ici.mpr le_rfl) ht
  have heq : g t = g 0 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hnorm))
  rw [mem_linearFeasibleSet_iff]; change g t = b; rw [heq]
  change A.toEuclideanLin (x 0) = b; rw [hsol.1]; exact mem_linearFeasibleSet_iff.mp hx₀

/-- Time derivative of `f ∘ x` along the generalized projected gradient flow under full row rank. -/
theorem genProjGradFlow_hasDerivAt_obj {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {H : EuclideanSpace ℝ n → Matrix n n ℝ} {x₀ : EuclideanSpace ℝ n}
    {x : ℝ → EuclideanSpace ℝ n} (hA : A.rank = Fintype.card m) (hf : Differentiable ℝ f)
    (hsol : IsGenProjGradFlowSol f A H x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (f ∘ x)
      (-⟪(projMatrix A).toEuclideanLin (gradient f (x t)),
        (H (x t)).toEuclideanLin ((projMatrix A).toEuclideanLin (gradient f (x t)))⟫_ℝ) t := by
  have hf_at : HasFDerivAt f
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n) (gradient f (x t))) (x t) :=
    hasGradientAt_iff_hasFDerivAt.mp (hf (x t)).hasGradientAt
  have hcomp : HasDerivAt (f ∘ x) ⟪gradient f (x t), genProjGradVec f A H (x t)⟫_ℝ t := by
    simpa only [InnerProductSpace.toDual_apply_apply] using hf_at.comp_hasDerivAt t (hsol.2 t ht)
  have hinner : ⟪gradient f (x t), genProjGradVec f A H (x t)⟫_ℝ =
      -⟪(projMatrix A).toEuclideanLin (gradient f (x t)),
        (H (x t)).toEuclideanLin ((projMatrix A).toEuclideanLin (gradient f (x t)))⟫_ℝ := by
    rw [genProjGradVec_eq H (x t) hA, inner_neg_right, toEuclideanLin_mul_apply,
      toEuclideanLin_mul_apply, ← inner_projMatrix_toEuclideanLin_left hA]
  rwa [hinner] at hcomp

/-- Nonpositivity of the objective time derivative whenever `(H (x t)).PosDef`. -/
theorem genProjGradFlow_deriv_obj_nonpos {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {H : EuclideanSpace ℝ n → Matrix n n ℝ} {x : ℝ → EuclideanSpace ℝ n} {t : ℝ}
    (hH : (H (x t)).PosDef) :
    -⟪(projMatrix A).toEuclideanLin (gradient f (x t)),
      (H (x t)).toEuclideanLin ((projMatrix A).toEuclideanLin (gradient f (x t)))⟫_ℝ ≤ 0 := by
  rw [neg_nonpos, inner_toEuclideanLin_eq_dotProduct]
  simpa only [star_trivial] using
    hH.posSemidef.dotProduct_mulVec_nonneg ((projMatrix A).toEuclideanLin (gradient f (x t))).ofLp

/-- Strict negativity of the objective time derivative when `(H (x t)).PosDef` and
`(projMatrix A).toEuclideanLin (gradient f (x t)) ≠ 0`. -/
theorem genProjGradFlow_deriv_obj_neg_of_ne_zero {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {H : EuclideanSpace ℝ n → Matrix n n ℝ} {x : ℝ → EuclideanSpace ℝ n} {t : ℝ}
    (hH : (H (x t)).PosDef) (hne : (projMatrix A).toEuclideanLin (gradient f (x t)) ≠ 0) :
    -⟪(projMatrix A).toEuclideanLin (gradient f (x t)),
      (H (x t)).toEuclideanLin ((projMatrix A).toEuclideanLin (gradient f (x t)))⟫_ℝ < 0 := by
  rw [neg_lt_zero, inner_toEuclideanLin_eq_dotProduct]
  have hofLp : ((projMatrix A).toEuclideanLin (gradient f (x t))).ofLp ≠ 0 :=
    fun h0 ↦ hne (WithLp.ofLp_injective 2 h0)
  simpa only [star_trivial] using hH.dotProduct_mulVec_pos hofLp

/-- **Lyapunov monotonicity of the generalized projected gradient flow**: under full row rank,
differentiability of `f`, and `∀ z, (H z).PosDef`, `f ∘ x` is `AntitoneOn` on `[0, ∞)`. -/
theorem genProjGradFlow_antitoneOn_obj {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {H : EuclideanSpace ℝ n → Matrix n n ℝ} {x₀ : EuclideanSpace ℝ n}
    {x : ℝ → EuclideanSpace ℝ n} (hA : A.rank = Fintype.card m) (hf : Differentiable ℝ f)
    (hH : ∀ z : EuclideanSpace ℝ n, (H z).PosDef) (hsol : IsGenProjGradFlowSol f A H x₀ x) :
    AntitoneOn (f ∘ x) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ _ ht₁₂
  let g : ℝ → ℝ := f ∘ x
  let g' : ℝ → ℝ := fun s ↦
    -⟪(projMatrix A).toEuclideanLin (gradient f (x s)),
      (H (x s)).toEuclideanLin ((projMatrix A).toEuclideanLin (gradient f (x s)))⟫_ℝ
  have hg_has : ∀ s ∈ Set.Icc t₁ t₂, HasDerivAt g (g' s) s := fun s hs ↦
    genProjGradFlow_hasDerivAt_obj hA hf hsol (le_trans ht₁ hs.1)
  have hg_cont : ContinuousOn g (Set.Icc t₁ t₂) :=
    fun s hs ↦ (hg_has s hs).continuousAt.continuousWithinAt
  have hg_right : ∀ s ∈ Set.Ico t₁ t₂, HasDerivWithinAt g (g' s) (Set.Ici s) s :=
    fun s hs ↦ (hg_has s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt
  have hbound : ∀ s ∈ Set.Ico t₁ t₂, g' s ≤ 0 :=
    fun s _ ↦ genProjGradFlow_deriv_obj_nonpos (hH (x s))
  exact image_le_of_deriv_right_le_deriv_boundary (B := fun _ ↦ g t₁) (B' := fun _ ↦ 0)
    hg_cont hg_right le_rfl continuousOn_const
    (fun s _ ↦ hasDerivWithinAt_const s (Set.Ici s) (g t₁)) hbound (Set.right_mem_Icc.mpr ht₁₂)

/-- Under full row rank and `(H xStar).PosDef`, `genProjGradVec f A H xStar = 0` iff
`(projMatrix A).toEuclideanLin (gradient f xStar) = 0`. -/
theorem genProjGradVec_eq_zero_iff {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {H : EuclideanSpace ℝ n → Matrix n n ℝ} {xStar : EuclideanSpace ℝ n}
    (hA : A.rank = Fintype.card m) (hH : (H xStar).PosDef) :
    genProjGradVec f A H xStar = 0 ↔ (projMatrix A).toEuclideanLin (gradient f xStar) = 0 := by
  refine ⟨fun heq ↦ ?_, fun h0 ↦ by rw [genProjGradVec_def, h0, map_zero, neg_zero]⟩
  by_contra hne
  have h0 : ⟪gradient f xStar, genProjGradVec f A H xStar⟫_ℝ = 0 := by rw [heq, inner_zero_right]
  rw [genProjGradVec_eq H xStar hA, inner_neg_right, toEuclideanLin_mul_apply,
    toEuclideanLin_mul_apply, ← inner_projMatrix_toEuclideanLin_left hA,
    inner_toEuclideanLin_eq_dotProduct] at h0
  have hofLp : ((projMatrix A).toEuclideanLin (gradient f xStar)).ofLp ≠ 0 :=
    fun hz ↦ hne (WithLp.ofLp_injective 2 hz)
  have hpos : 0 < ((projMatrix A).toEuclideanLin (gradient f xStar)).ofLp ⬝ᵥ
      (H xStar *ᵥ ((projMatrix A).toEuclideanLin (gradient f xStar)).ofLp) := by
    simpa only [star_trivial] using hH.dotProduct_mulVec_pos hofLp
  linarith

/-- Under full row rank and `(H xStar).PosDef`, any feasible equilibrium `xStar` of
`genProjGradVec` satisfies `IsLinearKKT f A b xStar (kktMultiplier f A xStar)`. -/
theorem isLinearKKT_of_genProjGradVec_eq_zero {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {H : EuclideanSpace ℝ n → Matrix n n ℝ} {xStar : EuclideanSpace ℝ n}
    (hA : A.rank = Fintype.card m) (hH : (H xStar).PosDef)
    (hfeas : xStar ∈ linearFeasibleSet A b) (heq : genProjGradVec f A H xStar = 0) :
    IsLinearKKT f A b xStar (kktMultiplier f A xStar) :=
  (toEuclideanLin_projMatrix_grad_eq_zero_iff_isLinearKKT hfeas).mp
    ((genProjGradVec_eq_zero_iff hA hH).mp heq)

/-- **Asymptotic KKT convergence of the generalized projected gradient flow**: under full row
rank, `ContDiff ℝ 1 f`, continuous positive-definite `H`, and initial feasibility
`x₀ ∈ linearFeasibleSet A b`, if a trajectory `x` of `IsGenProjGradFlowSol f A H x₀` converges to
`xStar` as `t → ∞`, then `xStar` satisfies `IsLinearKKT f A b xStar (kktMultiplier f A xStar)`.
-/
theorem isLinearKKT_of_genProjGradFlow_tendsto {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {H : EuclideanSpace ℝ n → Matrix n n ℝ} {x₀ xStar : EuclideanSpace ℝ n}
    {x : ℝ → EuclideanSpace ℝ n} (hA : A.rank = Fintype.card m) (hf : ContDiff ℝ 1 f)
    (hH_cont : Continuous H) (hH_pd : ∀ z : EuclideanSpace ℝ n, (H z).PosDef)
    (hsol : IsGenProjGradFlowSol f A H x₀ x) (hx₀ : x₀ ∈ linearFeasibleSet A b)
    (htend : Filter.Tendsto x Filter.atTop (𝓝 xStar)) :
    IsLinearKKT f A b xStar (kktMultiplier f A xStar) := by
  have hxStar_feas : xStar ∈ linearFeasibleSet A b :=
    (isClosed_linearFeasibleSet A b).mem_of_tendsto htend
      (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦
        genProjGradFlow_preserves_constraint hA hsol hx₀ ht⟩)
  refine (toEuclideanLin_projMatrix_grad_eq_zero_iff_isLinearKKT hxStar_feas).mp ?_
  by_contra hne
  let φ : EuclideanSpace ℝ n → ℝ := fun z ↦
    ⟪(projMatrix A).toEuclideanLin (gradient f z),
      (H z).toEuclideanLin ((projMatrix A).toEuclideanLin (gradient f z))⟫_ℝ
  have hφ_pos : 0 < φ xStar := by
    dsimp only [φ]
    rw [inner_toEuclideanLin_eq_dotProduct]
    have hofLp : ((projMatrix A).toEuclideanLin (gradient f xStar)).ofLp ≠ 0 :=
      fun h0 ↦ hne (WithLp.ofLp_injective 2 h0)
    simpa only [star_trivial] using (hH_pd xStar).dotProduct_mulVec_pos hofLp
  have hgrad_cont : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n)).symm.continuous.comp
      (hf.continuous_fderiv one_ne_zero)
  have hpg_cont : Continuous (fun z ↦ (projMatrix A).toEuclideanLin (gradient f z)) :=
    (projMatrix A).toEuclideanLin.toContinuousLinearMap.continuous.comp hgrad_cont
  have hpg_ofLp : Continuous (fun z ↦ ((projMatrix A).toEuclideanLin (gradient f z)).ofLp) :=
    (PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ)).comp hpg_cont
  have hφ_cont : Continuous φ := by
    have heq : φ = fun z ↦
        ((projMatrix A).toEuclideanLin (gradient f z)).ofLp ⬝ᵥ
          (H z *ᵥ ((projMatrix A).toEuclideanLin (gradient f z)).ofLp) :=
      funext fun z ↦ inner_toEuclideanLin_eq_dotProduct (H z) _ _
    rw [heq]
    exact hpg_ofLp.dotProduct (hH_cont.matrix_mulVec hpg_ofLp)
  set c : ℝ := φ xStar / 2
  have hc_pos : 0 < c := by positivity
  have hφ_tend : Filter.Tendsto (fun t ↦ φ (x t)) Filter.atTop (𝓝 (φ xStar)) :=
    (hφ_cont.tendsto xStar).comp htend
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
    (hφ_tend.eventually (Ioi_mem_nhds (half_lt_self hφ_pos)))
  set T : ℝ := max T₀ 0
  have hT_nn : 0 ≤ T := le_max_right T₀ 0
  have hT_ge : ∀ t ≥ T, c ≤ φ (x t) :=
    fun t ht ↦ (hT₀ t ((le_max_left T₀ 0).trans ht)).le
  have hdf : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hdec : ∀ t ≥ T, f (x t) ≤ f (x T) - c * (t - T) := fun t ht ↦ by
    let g : ℝ → ℝ := f ∘ x
    let B : ℝ → ℝ := fun s ↦ f (x T) - c * (s - T)
    have hg_has : ∀ s ∈ Set.Icc T t, HasDerivAt g (-φ (x s)) s := fun s hs ↦
      genProjGradFlow_hasDerivAt_obj hA hdf hsol (hT_nn.trans hs.1)
    have hg_cont : ContinuousOn g (Set.Icc T t) :=
      fun s hs ↦ (hg_has s hs).continuousAt.continuousWithinAt
    have hg_right : ∀ s ∈ Set.Ico T t, HasDerivWithinAt g (-φ (x s)) (Set.Ici s) s :=
      fun s hs ↦ (hg_has s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt
    have hB_has : ∀ s : ℝ, HasDerivAt B (-c) s := fun s ↦
      (HasDerivAt.const_sub (f (x T))
        (HasDerivAt.const_mul c ((hasDerivAt_id' s).sub_const T))).congr_deriv (by ring)
    have hB_cont : ContinuousOn B (Set.Icc T t) :=
      fun s _ ↦ (hB_has s).continuousAt.continuousWithinAt
    have hB_right : ∀ s ∈ Set.Ico T t, HasDerivWithinAt B (-c) (Set.Ici s) s :=
      fun s _ ↦ (hB_has s).hasDerivWithinAt
    have hbound : ∀ s ∈ Set.Ico T t, -φ (x s) ≤ -c :=
      fun s hs ↦ neg_le_neg (hT_ge s hs.1)
    exact image_le_of_deriv_right_le_deriv_boundary (B := B) (B' := fun _ ↦ -c) hg_cont
      hg_right (by simp [g, B]) hB_cont hB_right hbound (Set.right_mem_Icc.mpr ht)
  have hf_tend : Filter.Tendsto (f ∘ x) Filter.atTop (𝓝 (f xStar)) :=
    (hdf.continuous.tendsto xStar).comp htend
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (hf_tend.eventually (Ioi_mem_nhds (sub_one_lt (f xStar))))
  set t : ℝ := max M (T + max 0 ((f (x T) - (f xStar - 1) + 1) / c))
  have ht_ge_M : M ≤ t := le_max_left _ _
  have ht_ge_T : T ≤ t := by
    have hmax0 : (0 : ℝ) ≤ max 0 ((f (x T) - (f xStar - 1) + 1) / c) := le_max_left _ _
    linarith [le_max_right M (T + max 0 ((f (x T) - (f xStar - 1) + 1) / c))]
  have ht_bound : (f (x T) - (f xStar - 1) + 1) / c ≤ t - T := by
    have hmax1 : (f (x T) - (f xStar - 1) + 1) / c ≤
        max 0 ((f (x T) - (f xStar - 1) + 1) / c) := le_max_right _ _
    linarith [le_max_right M (T + max 0 ((f (x T) - (f xStar - 1) + 1) / c))]
  have hc_mul : f (x T) - (f xStar - 1) + 1 ≤ c * (t - T) := by
    have hmul := mul_le_mul_of_nonneg_left ht_bound hc_pos.le
    rwa [mul_div_cancel₀ _ hc_pos.ne'] at hmul
  have hMt : f xStar - 1 < f (x t) := hM t ht_ge_M
  have hdt : f (x t) ≤ f (x T) - c * (t - T) := hdec t ht_ge_T
  linarith

end GeneralizedProjectedGradientFlow

section GeneralizedFlowWitness

/-- Concrete non-degenerate `Fin 1 × Fin 2` witness certifying that `IsGenProjGradFlowSol` and
`isLinearKKT_of_genProjGradFlow_tendsto` are jointly non-vacuous and non-trivial: for `A = [1, 0]`,
`b = [1]`, `f(z) = (z₀² + z₁²) / 2`, `H ≡ I`, and `x₀ = (1, 1)`, the trajectory
`x(t) = (1, exp (-t))` is a feasible solution with nonzero initial projected gradient, strictly
decreasing objective `f(x(1)) < f(x(0))`, and limit `(1, 0)` satisfying `IsLinearKKT`. -/
theorem genProjGradFlow_nondegenerate_witness :
    let A : Matrix (Fin 1) (Fin 2) ℝ :=
      Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * (z 0 ^ 2 + z 1 ^ 2)
    let H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![1, Real.exp (-t)]
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    A.rank = Fintype.card (Fin 1) ∧ Fintype.card (Fin 1) < Fintype.card (Fin 2) ∧
      x₀ ∈ linearFeasibleSet A b ∧ (projMatrix A).toEuclideanLin (gradient f x₀) ≠ 0 ∧
      IsGenProjGradFlowSol f A H x₀ x ∧ (∀ t ≥ 0, x t ∈ linearFeasibleSet A b) ∧
      f (x 1) < f (x 0) ∧ Filter.Tendsto x Filter.atTop (𝓝 xStar) ∧
      IsLinearKKT f A b xStar (kktMultiplier f A xStar) := by
  dsimp only
  set A : Matrix (Fin 1) (Fin 2) ℝ :=
    Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0
  set b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * (z 0 ^ 2 + z 1 ^ 2)
  set H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  set x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![1, Real.exp (-t)]
  set xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hAAt : A * Aᵀ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [A, Matrix.mul_apply]
  have hA_rank : A.rank = Fintype.card (Fin 1) :=
    (rank_eq_card_iff_isUnit_mul_transpose A).mpr (hAAt ▸ isUnit_one)
  have hcard : Fintype.card (Fin 1) < Fintype.card (Fin 2) := by decide
  have hP_explicit :
      projMatrix A = Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then 1 else 0 := by
    rw [projMatrix_def, hAAt, inv_one, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
  have hP_apply : ∀ v : EuclideanSpace ℝ (Fin 2),
      (projMatrix A).toEuclideanLin v = WithLp.toLp 2 ![0, v 1] := fun v ↦ by
    ext i
    change (projMatrix A *ᵥ v.ofLp) i = (WithLp.toLp 2 ![0, v 1]) i
    rw [hP_explicit, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i <;> simp
  have hf_deriv : ∀ z : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) z) z := fun z ↦ by
    let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
    have hp0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0 ^ 2)
        ((z 0 + z 0) • p₀) z := by
      have hm : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ p₀ w * p₀ w)
          (p₀ z • p₀ + p₀ z • p₀) z := p₀.hasFDerivAt.fun_mul p₀.hasFDerivAt
      convert hm using 1
      · funext w; exact sq (w 0)
      · rw [add_smul]; rfl
    have hp1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1 ^ 2)
        ((z 1 + z 1) • p₁) z := by
      have hm : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ p₁ w * p₁ w)
          (p₁ z • p₁ + p₁ z • p₁) z := p₁.hasFDerivAt.fun_mul p₁.hasFDerivAt
      convert hm using 1
      · funext w; exact sq (w 1)
      · rw [add_smul]; rfl
    have hsum : HasFDerivAt f
        ((1 / 2 : ℝ) • (((z 0 + z 0) • p₀) + ((z 1 + z 1) • p₁))) z :=
      (hp0.add hp1).const_mul (1 / 2 : ℝ)
    have heq : (1 / 2 : ℝ) • (((z 0 + z 0) • p₀) + ((z 1 + z 1) • p₁)) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) z := by
      ext y
      have hp0y : p₀ y = y 0 := rfl
      have hp1y : p₁ y = y 1 := rfl
      simp only [smul_apply, add_apply, smul_eq_mul, hp0y, hp1y,
        InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct, Fin.sum_univ_two]
      change (1 / 2 : ℝ) * ((z 0 + z 0) * y 0 + (z 1 + z 1) * y 1) = y 0 * z 0 + y 1 * z 1
      ring
    rwa [heq] at hsum
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin 2), gradient f z = z := fun z ↦
    (hasGradientAt_iff_hasFDerivAt.mpr (hf_deriv z)).gradient
  have hfeas_all : ∀ t : ℝ, x t ∈ linearFeasibleSet A b := fun t ↦ by
    rw [mem_linearFeasibleSet_iff]; ext i; fin_cases i
    change (A *ᵥ (x t).ofLp) 0 = b 0
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hA00 : A 0 0 = 1 := by simp [A]
    have hA01 : A 0 1 = 0 := by simp [A]
    have hx0' : (x t).ofLp 0 = 1 := rfl
    have hx1' : (x t).ofLp 1 = Real.exp (-t) := rfl
    have hb0 : b 0 = 1 := rfl
    rw [hA00, hA01, hx0', hx1', hb0]
    ring
  have hx_init : x 0 = x₀ := by
    ext i; fin_cases i
    · rfl
    · change Real.exp (-0) = (1 : ℝ)
      rw [neg_zero, Real.exp_zero]
  have hx₀_feas : x₀ ∈ linearFeasibleSet A b := hx_init ▸ hfeas_all 0
  have hpg_ne : (projMatrix A).toEuclideanLin (gradient f x₀) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    rw [hgrad x₀, hP_apply x₀] at h1
    change (![0, x₀ 1] : Fin 2 → ℝ) 1 = 0 at h1
    have hx₀1 : x₀ 1 = 1 := rfl
    rw [hx₀1] at h1
    norm_num at h1
  have hvec : ∀ t : ℝ, genProjGradVec f A H (x t) = WithLp.toLp 2 ![0, -Real.exp (-t)] :=
    fun t ↦ by
      rw [genProjGradVec_eq H (x t) hA_rank]
      have hH1 : H (x t) = 1 := rfl
      rw [hH1, Matrix.mul_one, projMatrix_mul_self hA_rank, hgrad (x t), hP_apply (x t)]
      ext i; fin_cases i
      · change -(0 : ℝ) = 0; exact neg_zero
      · rfl
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (WithLp.toLp 2 ![0, -Real.exp (-t)]) t := fun t ↦ by
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have hx_eq : x = fun s : ℝ ↦ WithLp.toLp 2 ![1, 0] + Real.exp (-s) • e₁ := by
      funext s; ext i; fin_cases i <;> simp [x, e₁]
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg' t)).congr_deriv (by ring)
    have hsmul : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 ![1, 0] + Real.exp (-s) • e₁)
        ((-Real.exp (-t)) • e₁) t :=
      (hexp.smul_const e₁).const_add (WithLp.toLp 2 ![1, 0])
    have he₁_eq : (-Real.exp (-t)) • e₁ = WithLp.toLp 2 ![0, -Real.exp (-t)] := by
      ext i; fin_cases i <;> simp [e₁]
    rw [hx_eq, ← he₁_eq]
    exact hsmul
  have hsol : IsGenProjGradFlowSol f A H x₀ x := by
    rw [isGenProjGradFlowSol_iff]
    refine ⟨hx_init, fun t _ ↦ ?_⟩
    rw [hvec t]
    exact hx_deriv t
  have hobj_lt : f (x 1) < f (x 0) := by
    have hx0_val : f (x 0) = 1 := by
      have h0 : (x 0) 0 = 1 := rfl
      have h1 : (x 0) 1 = Real.exp (-0) := rfl
      dsimp only [f]
      rw [h0, h1, neg_zero, Real.exp_zero]
      norm_num
    have hx1_val : f (x 1) = (1 / 2 : ℝ) * (1 + Real.exp (-1) ^ 2) := by
      have h0 : (x 1) 0 = 1 := rfl
      have h1 : (x 1) 1 = Real.exp (-1) := rfl
      dsimp only [f]
      rw [h0, h1, one_pow]
    have hexp_lt : Real.exp (-1) < 1 := by
      rw [← Real.exp_zero, Real.exp_lt_exp]; norm_num
    have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    have hsq : Real.exp (-1) ^ 2 < 1 := by rw [sq]; nlinarith
    rw [hx0_val, hx1_val]
    linarith
  have hpi_tend : Filter.Tendsto (fun t : ℝ ↦ ![1, Real.exp (-t)]) Filter.atTop (𝓝 ![1, 0]) := by
    rw [tendsto_pi_nhds]; intro i; fin_cases i
    · change Filter.Tendsto (fun _ : ℝ ↦ (1 : ℝ)) Filter.atTop (𝓝 1)
      exact tendsto_const_nhds
    · change Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t)) Filter.atTop (𝓝 0)
      exact Real.tendsto_exp_neg_atTop_nhds_zero
  have hx_tend : Filter.Tendsto x Filter.atTop (𝓝 xStar) :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).tendsto ![1, 0]).comp hpi_tend
  have hf_contDiff : ContDiff ℝ 1 f := by
    have hc0 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).contDiff
    have hc1 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).contDiff
    exact contDiff_const.mul ((hc0.pow 2).add (hc1.pow 2))
  have hkkt : IsLinearKKT f A b xStar (kktMultiplier f A xStar) :=
    isLinearKKT_of_genProjGradFlow_tendsto hA_rank hf_contDiff continuous_const
      (fun _ ↦ Matrix.PosDef.one) hsol hx₀_feas hx_tend
  exact ⟨hA_rank, hcard, hx₀_feas, hpg_ne, hsol, fun t _ ↦ hfeas_all t, hobj_lt, hx_tend, hkkt⟩

end GeneralizedFlowWitness

/-! ### Section 2.2: Explicit Continuation Method and Feasibility Preservation -/

section ExplicitContinuationMethod
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Under full row rank, `(projMatrix A).toEuclideanLin` fixes `explicitContStep`. -/
theorem toEuclideanLin_projMatrix_explicitContStep {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    (Hk : Matrix n n ℝ) (dt : ℝ) (xk : EuclideanSpace ℝ n) (hA : A.rank = Fintype.card m) :
    (projMatrix A).toEuclideanLin (explicitContStep f A Hk dt xk) =
      explicitContStep f A Hk dt xk := by
  rw [explicitContStep_def, map_smul, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc,
    projMatrix_mul_self hA]

/-- Under full row rank, `A.toEuclideanLin (explicitContStep f A Hk dt xk) = 0`. -/
theorem toEuclideanLin_mul_explicitContStep_eq_zero {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    (Hk : Matrix n n ℝ) (dt : ℝ) (xk : EuclideanSpace ℝ n) (hA : A.rank = Fintype.card m) :
    A.toEuclideanLin (explicitContStep f A Hk dt xk) = 0 := by
  rw [← toEuclideanLin_projMatrix_explicitContStep Hk dt xk hA,
    toEuclideanLin_mul_projMatrix_eq_zero hA]

/-- **Single-step feasibility preservation**: under full row rank, if `xk ∈ linearFeasibleSet A b`,
then `explicitContNext f A Hk dt xk ∈ linearFeasibleSet A b`. -/
theorem explicitContNext_mem_linearFeasibleSet {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} (Hk : Matrix n n ℝ) (dt : ℝ) {xk : EuclideanSpace ℝ n}
    (hA : A.rank = Fintype.card m) (hxk : xk ∈ linearFeasibleSet A b) :
    explicitContNext f A Hk dt xk ∈ linearFeasibleSet A b := by
  rw [mem_linearFeasibleSet_iff, explicitContNext_def, map_add,
    mem_linearFeasibleSet_iff.mp hxk, toEuclideanLin_mul_explicitContStep_eq_zero Hk dt xk hA,
    add_zero]

/-- **Multi-step feasibility preservation**: under full row rank, any sequence with
`x 0 ∈ linearFeasibleSet A b` and `x (k + 1) = explicitContNext f A (H k) (dt k) (x k)` stays in
`linearFeasibleSet A b` for all `k : ℕ`. -/
theorem explicitCont_iter_mem_linearFeasibleSet {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {H : ℕ → Matrix n n ℝ} {dt : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ n}
    (hA : A.rank = Fintype.card m) (hx₀ : x 0 ∈ linearFeasibleSet A b)
    (hstep : ∀ k : ℕ, x (k + 1) = explicitContNext f A (H k) (dt k) (x k)) (k : ℕ) :
    x k ∈ linearFeasibleSet A b := by
  induction k with
  | zero => exact hx₀
  | succ k ih => rw [hstep k]; exact explicitContNext_mem_linearFeasibleSet (H k) (dt k) hA ih

/-- **Adaptive-step feasibility preservation**: under full row rank, any sequence with
`x 0 ∈ linearFeasibleSet A b` whose steps either stay put or apply `explicitContNext` stays in
`linearFeasibleSet A b` for all `k : ℕ`. -/
theorem explicitCont_seq_mem_linearFeasibleSet {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {H : ℕ → Matrix n n ℝ} {dt : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ n}
    (hA : A.rank = Fintype.card m) (hx₀ : x 0 ∈ linearFeasibleSet A b)
    (hstep : ∀ k : ℕ, x (k + 1) = x k ∨ x (k + 1) = explicitContNext f A (H k) (dt k) (x k))
    (k : ℕ) : x k ∈ linearFeasibleSet A b := by
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    rcases hstep k with hstay | hgo
    · rwa [hstay]
    · rw [hgo]; exact explicitContNext_mem_linearFeasibleSet (H k) (dt k) hA ih

end ExplicitContinuationMethod

/-! ### Section 2.4: Affine Closest-Point Projection for Infeasible Initial Points -/

section FeasibleInitProjection
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma feasibleInit_eq_sub_pinv {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m)
    (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n) :
    feasibleInit A b x₀ = x₀ - A.pinv.toEuclideanLin (A.toEuclideanLin x₀ - b) := by
  have hvec : Function.Injective A.vecMul := by
    have hfun : A.vecMul = Aᵀ.mulVec := funext fun v ↦ (Matrix.mulVec_transpose A v).symm
    rw [hfun]; exact (rank_eq_card_iff_injective_transpose_mulVec A).mp hA
  have hpinv : A.pinv = Aᵀ * (A * Aᵀ)⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_vecMul_injective hvec
  rw [feasibleInit_def, hpinv]

/-- Under full row rank, `feasibleInit A b x₀ ∈ linearFeasibleSet A b`. -/
theorem feasibleInit_mem_linearFeasibleSet {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m)
    (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n) :
    feasibleInit A b x₀ ∈ linearFeasibleSet A b := by
  have hinj : Function.Injective Aᵀ.mulVec :=
    (rank_eq_card_iff_injective_transpose_mulVec A).mp hA
  rw [mem_linearFeasibleSet_iff, feasibleInit_def, map_sub, ← toEuclideanLin_mul_apply,
    Optimization.mul_rightInverse_eq_one hinj, toEuclideanLin_one_apply, sub_sub_cancel]

/-- Under full row rank, `feasibleInit A b x₀ = x₀` iff `x₀ ∈ linearFeasibleSet A b`. -/
theorem feasibleInit_eq_self_iff {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m)
    (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n) :
    feasibleInit A b x₀ = x₀ ↔ x₀ ∈ linearFeasibleSet A b := by
  refine ⟨fun h ↦ h ▸ feasibleInit_mem_linearFeasibleSet hA b x₀, fun hx₀ ↦ ?_⟩
  rw [feasibleInit_def, mem_linearFeasibleSet_iff.mp hx₀, sub_self, map_zero, sub_zero]

/-- Under full row rank, for `x ∈ linearFeasibleSet A b`, `(projMatrix A).toEuclideanLin` fixes
`x - feasibleInit A b x₀`. -/
theorem projMatrix_sub_feasibleInit {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m)
    {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n} (hx : x ∈ linearFeasibleSet A b)
    (x₀ : EuclideanSpace ℝ n) :
    (projMatrix A).toEuclideanLin (x - feasibleInit A b x₀) = x - feasibleInit A b x₀ := by
  rw [toEuclideanLin_projMatrix_eq_self_iff hA, map_sub, mem_linearFeasibleSet_iff.mp hx,
    mem_linearFeasibleSet_iff.mp (feasibleInit_mem_linearFeasibleSet hA b x₀), sub_self]

/-- **Pythagorean decomposition for `feasibleInit`**: under full row rank, every
`x ∈ linearFeasibleSet A b` satisfies
`‖x - x₀‖ ^ 2 = ‖x - feasibleInit A b x₀‖ ^ 2 + ‖feasibleInit A b x₀ - x₀‖ ^ 2`. -/
theorem norm_sub_sq_eq_feasibleInit {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m)
    {b : EuclideanSpace ℝ m} (x₀ : EuclideanSpace ℝ n) :
    ∀ x ∈ linearFeasibleSet A b,
      ‖x - x₀‖ ^ 2 = ‖x - feasibleInit A b x₀‖ ^ 2 + ‖feasibleInit A b x₀ - x₀‖ ^ 2 := by
  intro x hx
  have hpyth := Matrix.norm_sub_sq_eq_affine_proj A x₀ (mem_linearFeasibleSet_iff.mp hx)
  dsimp only at hpyth
  rw [← feasibleInit_eq_sub_pinv hA b x₀] at hpyth
  rw [norm_sub_rev x x₀, norm_sub_rev x (feasibleInit A b x₀),
    norm_sub_rev (feasibleInit A b x₀) x₀, add_comm]
  exact hpyth

/-- **Minimum-distance optimality of `feasibleInit`** over `linearFeasibleSet A b`. -/
theorem isLeast_norm_sub_sq_feasibleInit {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m)
    (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n) :
    IsLeast ((fun x ↦ ‖x - x₀‖ ^ 2) '' linearFeasibleSet A b)
      (‖feasibleInit A b x₀ - x₀‖ ^ 2) := by
  refine ⟨⟨feasibleInit A b x₀, feasibleInit_mem_linearFeasibleSet hA b x₀, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩; dsimp only
  rw [norm_sub_sq_eq_feasibleInit hA x₀ x hx]; exact le_add_of_nonneg_left (sq_nonneg _)

/-- **Unique closest-point characterization of `feasibleInit`** on `linearFeasibleSet A b`. -/
theorem eq_feasibleInit_iff_forall_norm_le {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m)
    (b : EuclideanSpace ℝ m) (x₀ p : EuclideanSpace ℝ n) :
    p = feasibleInit A b x₀ ↔
      p ∈ linearFeasibleSet A b ∧ ∀ x ∈ linearFeasibleSet A b, ‖p - x₀‖ ≤ ‖x - x₀‖ := by
  refine ⟨?_, fun ⟨hp, hmin⟩ ↦ ?_⟩
  · rintro rfl
    refine ⟨feasibleInit_mem_linearFeasibleSet hA b x₀, fun x hx ↦ ?_⟩
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sub_sq_eq_feasibleInit hA x₀ x hx]; exact le_add_of_nonneg_left (sq_nonneg _)
  · have hle_sq : ‖p - x₀‖ ^ 2 ≤ ‖feasibleInit A b x₀ - x₀‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        (hmin (feasibleInit A b x₀) (feasibleInit_mem_linearFeasibleSet hA b x₀)) 2
    have hpyth := norm_sub_sq_eq_feasibleInit hA x₀ p hp
    have hzero : ‖p - feasibleInit A b x₀‖ ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hzero (sq_nonneg _))))

end FeasibleInitProjection

/-! ### Section 2.4: Partitioned QR Factorization and Computational Projection Formulas -/

section QRProjectionFormulas

/-- **Partitioned QR factorization of `Aᵀ`**: when `m ≤ n` and `A : Matrix (Fin m) (Fin n) ℝ` has
full row rank `A.rank = m`, there exist `Q ∈ unitaryGroup (Fin n) ℝ` and nonsingular
upper-triangular `R₁ : Matrix (Fin m) (Fin m) ℝ` whose column-block partition `(Q₁, Q₂)` satisfies
`Aᵀ = Q₁ * R₁`, `Q₁.IsUnitaryCols`, `Q₂.IsUnitaryCols`, `Q₁ᵀ * Q₂ = 0`, and
`Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ = 1`. -/
theorem exists_partitioned_qr_transpose {m n : ℕ} (hmn : m ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.rank = m) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (R₁ : Matrix (Fin m) (Fin m) ℝ),
      Q ∈ unitaryGroup (Fin n) ℝ ∧ R₁.IsUpperTriangular ∧ IsUnit R₁ ∧
      let Q₁ : Matrix (Fin n) (Fin m) ℝ := Q.submatrix id (Fin.castLE hmn)
      let Q₂ : Matrix (Fin n) (Fin (n - m)) ℝ :=
        Q.submatrix id (fun j : Fin (n - m) ↦ ⟨m + j.1, by omega⟩)
      Aᵀ = Q₁ * R₁ ∧ Q₁.IsUnitaryCols ∧ Q₂.IsUnitaryCols ∧
      Q₁ᵀ * Q₂ = 0 ∧ Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ = 1 := by
  obtain ⟨Q, hQ, R, hR_trap, _, hAT⟩ := Matrix.exists_qr_factorization Aᵀ
  have hR_zero := Matrix.isUpperTrapezoidal_iff.mp hR_trap
  let emb₁ : Fin m → Fin n := Fin.castLE hmn
  let emb₂ : Fin (n - m) → Fin n := fun j ↦ ⟨m + j.1, by omega⟩
  let Q₁ : Matrix (Fin n) (Fin m) ℝ := Q.submatrix id emb₁
  let Q₂ : Matrix (Fin n) (Fin (n - m)) ℝ := Q.submatrix id emb₂
  let R₁ : Matrix (Fin m) (Fin m) ℝ := R.submatrix emb₁ id
  have hQtQ : Qᵀ * Q = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hQ
  have hQQt : Q * Qᵀ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hQ
  have hR₁_tri : R₁.IsUpperTriangular := fun i j hji ↦
    hR_zero (emb₁ i) j (by simpa [emb₁] using hji)
  have hAT_eq : Aᵀ = Q₁ * R₁ := by
    rw [hAT]; ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
    have hsub : Finset.univ.image emb₁ ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hmn hab]; rfl
    · intro k _ hk
      have hmk : m ≤ (k : ℕ) := by
        by_contra hlt
        exact hk (Finset.mem_image.mpr ⟨⟨k, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
      rw [hR_zero k j (lt_of_lt_of_le j.isLt hmk), mul_zero]
  have hR₁_unit : IsUnit R₁ := by
    have hle1 : m ≤ R₁.rank := calc
      m = Aᵀ.rank := by rw [Matrix.rank_transpose, hA]
      _ = (Q₁ * R₁).rank := by rw [hAT_eq]
      _ ≤ R₁.rank := Matrix.rank_mul_le_right Q₁ R₁
    have hle2 : R₁.rank ≤ m := by simpa using R₁.rank_le_card_width
    have hcard : R₁.rank = Fintype.card (Fin m) :=
      (le_antisymm hle2 hle1).trans (Fintype.card_fin m).symm
    exact Matrix.mulVec_surjective_iff_isUnit.mp
      (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hcard)
  have hQ₁_unit : Q₁.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]; ext a b
    simpa only [Q₁, emb₁, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, Fin.castLE_inj] using congrFun (congrFun hQtQ (emb₁ a)) (emb₁ b)
  have hemb₂_inj : Function.Injective emb₂ := fun a b hab ↦ by
    have hv := congrArg Fin.val hab; dsimp [emb₂] at hv; exact Fin.ext (by omega)
  have hQ₂_unit : Q₂.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]; ext a b
    simpa only [Q₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, hemb₂_inj.eq_iff] using congrFun (congrFun hQtQ (emb₂ a)) (emb₂ b)
  have hQ₁₂_orth : Q₁ᵀ * Q₂ = 0 := by
    ext a b
    have hne : emb₁ a ≠ emb₂ b := fun heq ↦ by
      have hv := congrArg Fin.val heq; dsimp [emb₁, emb₂] at hv; omega
    simpa only [Q₁, Q₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, hne, ↓reduceIte, Matrix.zero_apply] using
      congrFun (congrFun hQtQ (emb₁ a)) (emb₂ b)
  have hpart : Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ = 1 := by
    ext i j
    have h := congrFun (congrFun hQQt i) j; rw [Matrix.mul_apply] at h
    have hs₁ : (Q₁ * Q₁ᵀ) i j =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < m), Q i k * Qᵀ k j := by
      rw [Matrix.mul_apply]
      refine Finset.sum_bij (fun a _ ↦ emb₁ a)
        (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩)
        (fun a _ b _ hab ↦ Fin.castLE_injective hmn hab)
        (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have hs₂ : (Q₂ * Q₂ᵀ) i j =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ (k : ℕ) < m), Q i k * Qᵀ k j := by
      rw [Matrix.mul_apply]
      refine Finset.sum_bij (fun b _ ↦ emb₂ b)
        (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [emb₂]; omega⟩)
        (fun a _ b _ hab ↦ hemb₂_inj hab) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
      have hge : m ≤ (k : ℕ) := Nat.le_of_not_lt (Finset.mem_filter.mp hk).2
      exact ⟨⟨k.1 - m, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [emb₂]; omega)⟩
    rw [Matrix.add_apply, hs₁, hs₂, Finset.sum_filter_add_sum_filter_not, h]
  exact ⟨Q, R₁, hQ, hR₁_tri, hR₁_unit, hAT_eq, hQ₁_unit, hQ₂_unit, hQ₁₂_orth, hpart⟩

private lemma qr_gram_inv_eq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {A : Matrix m n ℝ} {Q₁ : Matrix n m ℝ} {R₁ : Matrix m m ℝ}
    (hQ₁ : Q₁.IsUnitaryCols) (hR₁ : IsUnit R₁) (hAT : Aᵀ = Q₁ * R₁) :
    A = R₁ᵀ * Q₁ᵀ ∧ (A * Aᵀ)⁻¹ = R₁⁻¹ * (R₁ᵀ)⁻¹ := by
  have hA_eq : A = R₁ᵀ * Q₁ᵀ := by
    calc A = (Aᵀ)ᵀ := (Matrix.transpose_transpose A).symm
      _ = (Q₁ * R₁)ᵀ := congrArg Matrix.transpose hAT
      _ = R₁ᵀ * Q₁ᵀ := Matrix.transpose_mul Q₁ R₁
  have hQ₁t : Q₁ᵀ * Q₁ = 1 := by
    simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ₁
  have hAAt : A * Aᵀ = R₁ᵀ * R₁ := by
    calc A * Aᵀ = A * (Q₁ * R₁) := congrArg (A * ·) hAT
      _ = (R₁ᵀ * Q₁ᵀ) * (Q₁ * R₁) := congrArg (· * (Q₁ * R₁)) hA_eq
      _ = R₁ᵀ * (Q₁ᵀ * Q₁) * R₁ := by simp only [Matrix.mul_assoc]
      _ = R₁ᵀ * R₁ := by rw [hQ₁t, Matrix.mul_one]
  have hdet : IsUnit R₁.det := (Matrix.isUnit_iff_isUnit_det R₁).mp hR₁
  have hdet_t : IsUnit R₁ᵀ.det := by rwa [Matrix.det_transpose]
  refine ⟨hA_eq, ?_⟩; rw [hAAt]; apply Matrix.inv_eq_right_inv
  calc (R₁ᵀ * R₁) * (R₁⁻¹ * (R₁ᵀ)⁻¹)
      = R₁ᵀ * (R₁ * R₁⁻¹) * (R₁ᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [R₁.mul_nonsing_inv hdet, Matrix.mul_one, R₁ᵀ.mul_nonsing_inv hdet_t]

/-- **QR projection simplification (`1 - Q₁ * Q₁ᵀ`)** when `Q₁.IsUnitaryCols`, `IsUnit R₁`, and
`Aᵀ = Q₁ * R₁`. -/
theorem projMatrix_eq_one_sub_mul_transpose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} {Q₁ : Matrix n m ℝ} {R₁ : Matrix m m ℝ}
    (hQ₁ : Q₁.IsUnitaryCols) (hR₁ : IsUnit R₁) (hAT : Aᵀ = Q₁ * R₁) :
    projMatrix A = 1 - Q₁ * Q₁ᵀ := by
  obtain ⟨hA_eq, hinv⟩ := qr_gram_inv_eq hQ₁ hR₁ hAT
  have hdet : IsUnit R₁.det := (Matrix.isUnit_iff_isUnit_det R₁).mp hR₁
  have hdet_t : IsUnit R₁ᵀ.det := by rwa [Matrix.det_transpose]
  rw [projMatrix_def, hinv, hAT, hA_eq]; congr 1
  calc (Q₁ * R₁) * (R₁⁻¹ * (R₁ᵀ)⁻¹) * (R₁ᵀ * Q₁ᵀ)
      = Q₁ * (R₁ * R₁⁻¹) * ((R₁ᵀ)⁻¹ * R₁ᵀ) * Q₁ᵀ := by simp only [Matrix.mul_assoc]
    _ = Q₁ * Q₁ᵀ := by
        rw [R₁.mul_nonsing_inv hdet, R₁ᵀ.nonsing_inv_mul hdet_t, Matrix.mul_one, Matrix.mul_one]

/-- **Complementary QR projection simplification (`Q₂ * Q₂ᵀ`)** when `Q₁.IsUnitaryCols`,
`Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ = 1`, `IsUnit R₁`, and `Aᵀ = Q₁ * R₁`. -/
theorem projMatrix_eq_complement_mul_transpose {m k n : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} {Q₁ : Matrix n m ℝ}
    {Q₂ : Matrix n k ℝ} {R₁ : Matrix m m ℝ}
    (hQ₁ : Q₁.IsUnitaryCols) (hpart : Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ = 1) (hR₁ : IsUnit R₁)
    (hAT : Aᵀ = Q₁ * R₁) : projMatrix A = Q₂ * Q₂ᵀ := by
  rw [projMatrix_eq_one_sub_mul_transpose hQ₁ hR₁ hAT, eq_sub_of_add_eq' hpart]

/-- Exact agreement `qrProjGrad m n Q₁ Q₂ g = (projMatrix A).toEuclideanLin g`. -/
theorem qrProjGrad_eq_projMatrix_toEuclideanLin {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Q₁ : Matrix (Fin n) (Fin m) ℝ} {Q₂ : Matrix (Fin n) (Fin (n - m)) ℝ}
    {R₁ : Matrix (Fin m) (Fin m) ℝ}
    (hQ₁ : Q₁.IsUnitaryCols) (hpart : Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ = 1) (hR₁ : IsUnit R₁)
    (hAT : Aᵀ = Q₁ * R₁) (g : EuclideanSpace ℝ (Fin n)) :
    qrProjGrad m n Q₁ Q₂ g = (projMatrix A).toEuclideanLin g := by
  rw [qrProjGrad_def]; split_ifs
  · rw [projMatrix_eq_one_sub_mul_transpose hQ₁ hR₁ hAT, map_sub, LinearMap.sub_apply,
      toEuclideanLin_one_apply, toEuclideanLin_mul_apply]
  · rw [projMatrix_eq_complement_mul_transpose hQ₁ hpart hR₁ hAT, toEuclideanLin_mul_apply]

private lemma qrReducedRhs_eq_transpose_inv {m : Type*} [Fintype m] [DecidableEq m]
    {R₁ : Matrix m m ℝ} (hR₁ : IsUnit R₁) (b : EuclideanSpace ℝ m) :
    qrReducedRhs R₁ b = (R₁ᵀ)⁻¹.toEuclideanLin b := by
  have hdet : IsUnit R₁.det := (Matrix.isUnit_iff_isUnit_det R₁).mp hR₁
  have hdet_t : IsUnit R₁ᵀ.det := by rwa [Matrix.det_transpose]
  have hinv : (R₁ * R₁ᵀ)⁻¹ = (R₁ᵀ)⁻¹ * R₁⁻¹ := by
    apply Matrix.inv_eq_right_inv
    calc (R₁ * R₁ᵀ) * ((R₁ᵀ)⁻¹ * R₁⁻¹)
        = R₁ * (R₁ᵀ * (R₁ᵀ)⁻¹) * R₁⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [R₁ᵀ.mul_nonsing_inv hdet_t, Matrix.mul_one, R₁.mul_nonsing_inv hdet]
  rw [qrReducedRhs_def, ← toEuclideanLin_mul_apply, hinv, Matrix.mul_assoc,
    R₁.nonsing_inv_mul hdet, Matrix.mul_one]

/-- **QR reduced-constraint equivalence**: when `IsUnit R₁` and `Aᵀ = Q₁ * R₁`,
`Q₁ᵀ.toEuclideanLin x = qrReducedRhs R₁ b` iff `x ∈ linearFeasibleSet A b`. -/
theorem qr_reduced_constraint_iff_mem_linearFeasibleSet {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} {Q₁ : Matrix n m ℝ} {R₁ : Matrix m m ℝ}
    (hR₁ : IsUnit R₁) (hAT : Aᵀ = Q₁ * R₁) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    Q₁ᵀ.toEuclideanLin x = qrReducedRhs R₁ b ↔ x ∈ linearFeasibleSet A b := by
  have hA_eq : A = R₁ᵀ * Q₁ᵀ := by
    calc A = (Aᵀ)ᵀ := (Matrix.transpose_transpose A).symm
      _ = (Q₁ * R₁)ᵀ := congrArg Matrix.transpose hAT
      _ = R₁ᵀ * Q₁ᵀ := Matrix.transpose_mul Q₁ R₁
  have hdet_t : IsUnit R₁ᵀ.det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det R₁).mp hR₁
  rw [qrReducedRhs_eq_transpose_inv hR₁ b, mem_linearFeasibleSet_iff, hA_eq,
    toEuclideanLin_mul_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, ← toEuclideanLin_mul_apply, R₁ᵀ.mul_nonsing_inv hdet_t, toEuclideanLin_one_apply]
  · calc Q₁ᵀ.toEuclideanLin x
        = (1 : Matrix m m ℝ).toEuclideanLin (Q₁ᵀ.toEuclideanLin x) :=
            (toEuclideanLin_one_apply _).symm
      _ = ((R₁ᵀ)⁻¹ * R₁ᵀ).toEuclideanLin (Q₁ᵀ.toEuclideanLin x) := by
            rw [R₁ᵀ.nonsing_inv_mul hdet_t]
      _ = (R₁ᵀ)⁻¹.toEuclideanLin (R₁ᵀ.toEuclideanLin (Q₁ᵀ.toEuclideanLin x)) :=
            toEuclideanLin_mul_apply _ _ _
      _ = (R₁ᵀ)⁻¹.toEuclideanLin b := by rw [h]

/-- **Equivalence of QR initial projection and `feasibleInit`**: when `Q₁.IsUnitaryCols`,
`IsUnit R₁`, and `Aᵀ = Q₁ * R₁`, `qrFeasibleInit Q₁ R₁ b x₀ = feasibleInit A b x₀`. -/
theorem qrFeasibleInit_eq_feasibleInit {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} {Q₁ : Matrix n m ℝ} {R₁ : Matrix m m ℝ}
    (hQ₁ : Q₁.IsUnitaryCols) (hR₁ : IsUnit R₁) (hAT : Aᵀ = Q₁ * R₁)
    (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n) :
    qrFeasibleInit Q₁ R₁ b x₀ = feasibleInit A b x₀ := by
  obtain ⟨hA_eq, hinv⟩ := qr_gram_inv_eq hQ₁ hR₁ hAT
  have hdet : IsUnit R₁.det := (Matrix.isUnit_iff_isUnit_det R₁).mp hR₁
  have hdet_t : IsUnit R₁ᵀ.det := by rwa [Matrix.det_transpose]
  have hright : Aᵀ * (A * Aᵀ)⁻¹ = Q₁ * (R₁ᵀ)⁻¹ := by
    calc Aᵀ * (A * Aᵀ)⁻¹ = Aᵀ * (R₁⁻¹ * (R₁ᵀ)⁻¹) := congrArg (Aᵀ * ·) hinv
      _ = (Q₁ * R₁) * (R₁⁻¹ * (R₁ᵀ)⁻¹) := congrArg (· * (R₁⁻¹ * (R₁ᵀ)⁻¹)) hAT
      _ = Q₁ * (R₁ * R₁⁻¹) * (R₁ᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Q₁ * (R₁ᵀ)⁻¹ := by rw [R₁.mul_nonsing_inv hdet, Matrix.mul_one]
  rw [qrFeasibleInit_def, qrReducedRhs_eq_transpose_inv hR₁ b, feasibleInit_def, hright, hA_eq,
    map_sub, map_sub, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
    toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply (R₁ᵀ)⁻¹ R₁ᵀ,
    R₁ᵀ.nonsing_inv_mul hdet_t, toEuclideanLin_one_apply]

end QRProjectionFormulas

end Papers.arxiv_2101_07055
