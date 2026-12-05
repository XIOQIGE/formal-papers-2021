module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Diffenderfer, William W. Hager,
   "NPASA: An algorithm for nonlinear programming -- Motivation and Global Convergence",
   arXiv:2107.07479, https://arxiv.org/abs/2107.07479. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07479.Defs
public import PaperLib.Optimization.Convex.PolyhedralErrorBound
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# KKT Multiplier Projection, Hoffman Bound, and Dual-Domain Counterexamples

Projection onto the KKT multiplier polyhedron, local Hoffman multiplier-distance bounds, and
active-set and unrestricted-multiplier counterexamples for the nonlinear programming problem of
Diffenderfer and Hager (`arXiv:2107.07479v1`), proved under standard Lean axioms.

## Main declarations

- **Active-set zero-RHS notation counterexample** (`activeSet_zero_rhs_typo_counterexample`):
  explicit witness showing that replacing the affine active set `{i | P.r x i = 0}` with the
  zero-RHS slice `{i | ⟪P.row i, x⟫_ℝ = 0}` violates KKT existence under LICQ when `P.b ≠ 0`.
- **KKT multiplier projection** (`multPairEquiv`, `NLProblem.projKKTMultipliers`,
  `NLProblem.projKKTMultipliers_def`, `NLProblem.projKKTMultipliers_mem`,
  `NLProblem.norm_sub_projKKTMultipliers_sq_le`, `NLProblem.norm_sub_projKKTMultipliers_le`):
  Euclidean projection of `(λ, μ)` onto `P.kktMultipliers xStar`.
- **Unrestricted dual-domain counterexamples** (`not_error1_bound_unbounded_multipliers`,
  `not_error0_bound_unbounded_multipliers`): concrete compact-polyhedral $C^\infty$ NLP in
  $\mathbb{R}^2$ satisfying LICQ, strict complementarity, and SOSC at `x* = 0`, where the error
  bounds for `E_1` and `E_0` fail if `(λ, μ)` is not restricted to a neighborhood of `(λ*, μ*)`.
- **Hoffman multiplier-distance bound** (`NLProblem.hoffman_kktMultipliers_bound`): on a
  primal-dual neighborhood of a $C^2$ KKT point `(x*, λ*, μ*)`, the distance from `(λ, μ)` to
  its KKT projection `(λ̂, μ̂)` is bounded linearly by `E_1(x, λ, μ) + ‖x - x*‖`.

## Source correspondence

- `\label{subsec:notation}` vs `\label{thm:kkt}`: `activeSet_zero_rhs_typo_counterexample`.
- `\label{thm:E1-error-bound}`, `\label{cor:E0-error-bound}`:
  `multPairEquiv`, `NLProblem.projKKTMultipliers`, `NLProblem.projKKTMultipliers_mem`,
  `NLProblem.norm_sub_projKKTMultipliers_sq_le`, `NLProblem.norm_sub_projKKTMultipliers_le`,
  `not_error1_bound_unbounded_multipliers`, `not_error0_bound_unbounded_multipliers`,
  `NLProblem.hoffman_kktMultipliers_bound`.

## Mathematical clarifications

- In `\label{thm:E1-error-bound}` and `\label{cor:E0-error-bound}`, the neighborhood $\mathcal{N}$
  must be a primal-dual neighborhood of $(x^*, \lambda^*, \mu^*)$ rather than a purely primal
  neighborhood of $x^*$ with unbounded multipliers $(\lambda, \mu)$, as witnessed by
  `not_error1_bound_unbounded_multipliers` and `not_error0_bound_unbounded_multipliers`.
-/

@[expose] public section

open Filter Matrix Metric Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

noncomputable section

namespace Papers.arxiv_2107_07479

/-! ### 1. Active-Set Notation Note -/

section ActiveSetNote

/-- Active-set notation discrepancy witness: if the active set were defined with a zero
right-hand side `{i | ⟪P.row i, x⟫_ℝ = 0}` instead of `{i | P.r x i = 0}` when `P.b ≠ 0`, then
a $C^\infty$ feasible local minimizer can satisfy the zero-RHS LICQ while both the true
`P.HasLICQ` and the existence of KKT multipliers fail. -/
theorem activeSet_zero_rhs_typo_counterexample :
    ∃ (P : NLProblem 2 1 1) (xStar : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ ⊤ P.f ∧ ContDiff ℝ ⊤ P.h ∧
      xStar ∈ P.feasibleSet ∧ IsLocalMinOn P.f P.feasibleSet xStar ∧
      LinearIndependent ℝ
        (Sum.elim (fun i : Fin 1 ↦ ∇ (P.hComp i) xStar)
          (fun j : {j : Fin 1 // ⟪P.row j, xStar⟫_ℝ = 0} ↦ P.row j.1)) ∧
      ¬ P.HasLICQ xStar ∧ ¬ ∃ lam μ, P.IsKKT xStar lam μ := by
  let P : NLProblem 2 1 1 :=
    { f := fun x ↦ x 0
      h := fun x ↦ WithLp.toLp 2 ![((x 1 - 1) - x 0 ^ 2 : ℝ)]
      A := Matrix.of ![![(0 : ℝ), (1 : ℝ)]]
      b := WithLp.toLp 2 ![(1 : ℝ)] }
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), (1 : ℝ)]
  have hf_cd : ContDiff ℝ ⊤ P.f := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hh_cd : ContDiff ℝ ⊤ P.h := by
    let e : (Fin 1 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearEquiv.symm
    have heq : P.h = fun x ↦ e (fun _ ↦ (x 1 - 1) - x 0 ^ 2) := by
      ext x i; fin_cases i; simp [P, e]
    rw [heq]
    exact e.contDiff.comp (contDiff_pi.2 fun _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2))
  have hr0 : P.r xStar 0 = 0 := by
    simp [NLProblem.r_apply, P, xStar, Matrix.mulVec, dotProduct]
  have hh0 : P.h xStar = 0 := by
    ext i; fin_cases i; simp [P, xStar]
  have hx_feas : xStar ∈ P.feasibleSet := by
    rw [NLProblem.mem_feasibleSet_iff, NLProblem.mem_omega_iff]
    refine ⟨fun i ↦ ?_, hh0⟩
    fin_cases i; exact hr0.le
  have hmin : IsLocalMinOn P.f P.feasibleSet xStar := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    refine Filter.Eventually.of_forall fun y hy ↦ ?_
    rw [NLProblem.mem_feasibleSet_iff, NLProblem.mem_omega_iff] at hy
    have hyh : P.h y 0 = 0 := by rw [hy.2]; rfl
    have hyr : P.r y 0 ≤ 0 := hy.1 0
    have hyh_eq : y 1 - 1 - y 0 ^ 2 = 0 := by
      simpa [P, WithLp.ofLp_toLp] using hyh
    have hyr_le : y 1 ≤ 1 := by
      simpa [P, NLProblem.r_apply, Matrix.mulVec, dotProduct] using hyr
    have hy0sq : y 0 ^ 2 ≤ 0 := by linarith
    have hy0 : y 0 = 0 := sq_eq_zero_iff.1 (le_antisymm hy0sq (sq_nonneg _))
    change xStar 0 ≤ y 0
    simp [xStar, hy0]
  have hgrad_f : ∇ P.f xStar = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    have hfd : HasFDerivAt P.f (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) xStar :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have hgr : HasGradientAt P.f (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) xStar := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hfd using 1
      ext v
      simp [EuclideanSpace.inner_single_left]
    exact hgr.gradient
  have hgrad_h : ∇ (P.hComp 0) xStar = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    have hcomp : P.hComp 0 = fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1 - 1) - x 0 ^ 2 := by
      ext x; simp [NLProblem.hComp_apply, P]
    have hfd1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 - 1)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) xStar :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.sub_const 1
    have hfd0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2)
        ((2 * xStar 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) xStar := by
      have hp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x) ^ 2)
          ((2 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) xStar ^ (2 - 1))) •
            EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) xStar :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := xStar)).pow 2
      simpa [nsmul_eq_mul, pow_one] using hp
    have hfd0' : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2)
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) xStar := by
      have hx0 : xStar 0 = 0 := rfl
      simpa [hx0] using hfd0
    have hfd : HasFDerivAt (P.hComp 0) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) xStar := by
      rw [hcomp]
      convert hfd1.sub hfd0' using 1
      simp only [sub_zero]
    have hgr : HasGradientAt (P.hComp 0) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) xStar := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hfd using 1
      ext v
      simp [EuclideanSpace.inner_single_left]
    exact hgr.gradient
  have hzero_rhs : ⟪P.row 0, xStar⟫_ℝ ≠ 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [P, xStar, NLProblem.row_def, dotProduct]
  have hli_zero_rhs : LinearIndependent ℝ
      (Sum.elim (fun i : Fin 1 ↦ ∇ (P.hComp i) xStar)
        (fun j : {j : Fin 1 // ⟪P.row j, xStar⟫_ℝ = 0} ↦ P.row j.1)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    rcases k with i | j
    · fin_cases i
      have hc0 : c (Sum.inl 0) • ∇ (P.hComp 0) xStar = 0 := by
        rw [Fintype.sum_sum_type] at hc
        have hempty : ∑ j : {j : Fin 1 // ⟪P.row j, xStar⟫_ℝ = 0},
            c (Sum.inr j) • P.row j.1 = 0 :=
          Finset.sum_eq_zero fun j _ ↦ False.elim (by
            have hj0 : j.1 = 0 := Fin.fin_one_eq_zero j.1
            exact hzero_rhs (hj0 ▸ j.2))
        simpa [hempty] using hc
      have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc0
      simp only [PiLp.smul_apply, smul_eq_mul, hgrad_h, PiLp.single_apply,
        PiLp.zero_apply] at h1
      simpa using h1
    · have hj0 : j.1 = 0 := Fin.fin_one_eq_zero j.1
      exact False.elim (hzero_rhs (hj0 ▸ j.2))
  have hnot_licq : ¬ P.HasLICQ xStar := by
    classical
    rw [NLProblem.hasLICQ_iff, Fintype.linearIndependent_iff]
    intro h
    have h0mem : (0 : Fin 1) ∈ P.activeSet xStar := (P.mem_activeSet_iff).2 hr0
    let c : Fin 1 ⊕ {j : Fin 1 // j ∈ P.activeSet xStar} → ℝ :=
      Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ))
    have hrow0 : P.row 0 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext idx; fin_cases idx <;> simp [P, NLProblem.row_apply]
    have hsum : ∑ k, c k • Sum.elim (fun i : Fin 1 ↦ ∇ (P.hComp i) xStar)
        (fun j : {j : Fin 1 // j ∈ P.activeSet xStar} ↦ P.row j.1) k = 0 := by
      rw [Fintype.sum_sum_type]
      have hact : ∀ j : {j : Fin 1 // j ∈ P.activeSet xStar}, j = ⟨0, h0mem⟩ := fun j ↦
        Subtype.ext (Fin.fin_one_eq_zero j.1)
      have hsum2 : ∑ j : {j : Fin 1 // j ∈ P.activeSet xStar},
          c (Sum.inr j) • P.row j.1 = c (Sum.inr ⟨0, h0mem⟩) • P.row 0 := by
        rw [Finset.sum_eq_single ⟨0, h0mem⟩ (fun b _ hb ↦ absurd (hact b) hb)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, c,
        Sum.elim_inl, Sum.elim_inr] at hsum2 ⊢
      rw [hsum2]
      ext idx
      fin_cases idx <;> simp [hgrad_h, hrow0]
    have hcz := h c hsum (Sum.inl 0)
    simp [c] at hcz
  have hnot_kkt : ¬ ∃ lam μ, P.IsKKT xStar lam μ := by
    rintro ⟨lam, μ, hkkt⟩
    have hgrad := (P.isKKT_iff xStar lam μ).1 hkkt |>.1
    have hgrad_eq := P.lagrangianGradX_eq lam μ
      (hf_cd.differentiable (by simp) xStar) (hh_cd.differentiable (by simp) xStar)
    rw [hgrad_eq] at hgrad
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hgrad
    have hjh0 : (P.jacobianHTranspose xStar lam) 0 = 0 := by
      simp [NLProblem.jacobianHTranspose_def, hgrad_h]
    have hA0 : (WithLp.toLp 2 (P.Aᵀ *ᵥ μ.ofLp)) 0 = 0 := by
      simp [P, Matrix.mulVec, dotProduct]
    have hsum0 : (∇ P.f xStar) 0 + (P.jacobianHTranspose xStar lam) 0 +
        (WithLp.toLp 2 (P.Aᵀ *ᵥ μ.ofLp)) 0 = 0 := by
      simpa only [PiLp.add_apply, PiLp.zero_apply] using h0
    have hgf0 : (∇ P.f xStar) 0 = 1 := by simp [hgrad_f]
    rw [hgf0, hjh0, hA0] at hsum0
    norm_num at hsum0
  exact ⟨P, xStar, hf_cd, hh_cd, hx_feas, hmin, hli_zero_rhs, hnot_licq, hnot_kkt⟩

end ActiveSetNote

/-! ### 2. Projection onto KKT Multipliers -/

section ProjKKTMultipliers

variable {n ℓ m : ℕ}

/-- `WithLp 2` product equivalence used to place a Hilbert space structure on `(λ, μ)`. -/
def multPairEquiv (ℓ m : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m)) :=
  WithLp.prodContinuousLinearEquiv 2 ℝ _ _

theorem multPair_preimage_nonempty (P : NLProblem n ℓ m)
    {xStar : EuclideanSpace ℝ (Fin n)} (hne : (P.kktMultipliers xStar).Nonempty) :
    ((multPairEquiv ℓ m) ⁻¹' P.kktMultipliers xStar).Nonempty := by
  obtain ⟨p, hp⟩ := hne
  exact ⟨(multPairEquiv ℓ m).symm p, by simpa [multPairEquiv] using hp⟩

theorem multPair_preimage_isComplete (P : NLProblem n ℓ m)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ P.f xStar) (hh : DifferentiableAt ℝ P.h xStar) :
    IsComplete ((multPairEquiv ℓ m) ⁻¹' P.kktMultipliers xStar) :=
  ((P.isClosed_kktMultipliers hf hh).preimage (multPairEquiv ℓ m).continuous).isComplete

theorem multPair_preimage_convex (P : NLProblem n ℓ m)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ P.f xStar) (hh : DifferentiableAt ℝ P.h xStar) :
    Convex ℝ ((multPairEquiv ℓ m) ⁻¹' P.kktMultipliers xStar) :=
  (P.convex_kktMultipliers hf hh).linear_preimage (multPairEquiv ℓ m).toLinearMap

/-- Euclidean projection `(λ̂, μ̂)` of `(λ, μ)` onto `P.kktMultipliers xStar`, formed in the
`L²` product inner product space `WithLp 2 (EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m))`.
-/
def NLProblem.projKKTMultipliers (P : NLProblem n ℓ m)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ P.f xStar) (hh : DifferentiableAt ℝ P.h xStar)
    (hne : (P.kktMultipliers xStar).Nonempty)
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m) :=
  multPairEquiv ℓ m (GameTheory.hilbertProjection
    ((multPairEquiv ℓ m) ⁻¹' P.kktMultipliers xStar)
    (multPair_preimage_nonempty P hne)
    (multPair_preimage_isComplete P hf hh)
    (multPair_preimage_convex P hf hh)
    (WithLp.toLp 2 (lam, μ)))

theorem NLProblem.projKKTMultipliers_def (P : NLProblem n ℓ m)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ P.f xStar) (hh : DifferentiableAt ℝ P.h xStar)
    (hne : (P.kktMultipliers xStar).Nonempty)
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m)) :
    P.projKKTMultipliers hf hh hne lam μ =
      multPairEquiv ℓ m (GameTheory.hilbertProjection
        ((multPairEquiv ℓ m) ⁻¹' P.kktMultipliers xStar)
        (multPair_preimage_nonempty P hne)
        (multPair_preimage_isComplete P hf hh)
        (multPair_preimage_convex P hf hh)
        (WithLp.toLp 2 (lam, μ))) := rfl

/-- The projected multiplier pair `P.projKKTMultipliers hf hh hne lam μ` lies in
`P.kktMultipliers xStar`. -/
theorem NLProblem.projKKTMultipliers_mem (P : NLProblem n ℓ m)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ P.f xStar) (hh : DifferentiableAt ℝ P.h xStar)
    (hne : (P.kktMultipliers xStar).Nonempty)
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m)) :
    P.projKKTMultipliers hf hh hne lam μ ∈ P.kktMultipliers xStar := by
  rw [NLProblem.projKKTMultipliers_def, ← Set.mem_preimage]
  exact GameTheory.hilbertProjection_mem
    ((multPairEquiv ℓ m) ⁻¹' P.kktMultipliers xStar)
    (multPair_preimage_nonempty P hne)
    (multPair_preimage_isComplete P hf hh)
    (multPair_preimage_convex P hf hh)
    (WithLp.toLp 2 (lam, μ))

/-- Projection optimality bound: for every `(λ', μ') ∈ P.kktMultipliers xStar`, the squared
Euclidean distance to `P.projKKTMultipliers hf hh hne lam μ` is bounded by the squared distance
to `(λ', μ')`. -/
theorem NLProblem.norm_sub_projKKTMultipliers_sq_le (P : NLProblem n ℓ m)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ P.f xStar) (hh : DifferentiableAt ℝ P.h xStar)
    (hne : (P.kktMultipliers xStar).Nonempty)
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m))
    {lam' : EuclideanSpace ℝ (Fin ℓ)} {μ' : EuclideanSpace ℝ (Fin m)}
    (hkkt' : (lam', μ') ∈ P.kktMultipliers xStar) :
    ‖lam - (P.projKKTMultipliers hf hh hne lam μ).1‖ ^ 2 +
        ‖μ - (P.projKKTMultipliers hf hh hne lam μ).2‖ ^ 2 ≤
      ‖lam - lam'‖ ^ 2 + ‖μ - μ'‖ ^ 2 := by
  let K : Set (WithLp 2 (EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m))) :=
    (multPairEquiv ℓ m) ⁻¹' P.kktMultipliers xStar
  let z : WithLp 2 (EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m)) :=
    WithLp.toLp 2 (lam, μ)
  let w : WithLp 2 (EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m)) :=
    WithLp.toLp 2 (lam', μ')
  let p := GameTheory.hilbertProjection K (multPair_preimage_nonempty P hne)
    (multPair_preimage_isComplete P hf hh) (multPair_preimage_convex P hf hh) z
  have hwK : w ∈ K := Set.mem_preimage.2 hkkt'
  have hnorm_inf : ‖z - p‖ = ⨅ u : ↥K, ‖z - u.1‖ :=
    GameTheory.norm_sub_hilbertProjection_eq_iInf K _ _ _ z
  have hle : ‖z - p‖ ≤ ‖z - w‖ := by
    rw [hnorm_inf]
    have hbdd : BddBelow (Set.range fun u : ↥K ↦ ‖z - u.1‖) :=
      ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩
    exact ciInf_le hbdd ⟨w, hwK⟩
  have hsq : ‖z - p‖ ^ 2 ≤ ‖z - w‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hle
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2] at hsq
  have hfst : (z - p).fst = lam - (P.projKKTMultipliers hf hh hne lam μ).1 := rfl
  have hsnd : (z - p).snd = μ - (P.projKKTMultipliers hf hh hne lam μ).2 := rfl
  have hwf : (z - w).fst = lam - lam' := rfl
  have hws : (z - w).snd = μ - μ' := rfl
  rwa [hfst, hsnd, hwf, hws] at hsq

/-- Consequently, `‖λ - λ̂‖ + ‖μ - μ̂‖ ≤ √2 * (‖λ - λ'‖ + ‖μ - μ'‖)` for every
`(λ', μ') ∈ P.kktMultipliers xStar`. -/
theorem NLProblem.norm_sub_projKKTMultipliers_le (P : NLProblem n ℓ m)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ P.f xStar) (hh : DifferentiableAt ℝ P.h xStar)
    (hne : (P.kktMultipliers xStar).Nonempty)
    (lam : EuclideanSpace ℝ (Fin ℓ)) (μ : EuclideanSpace ℝ (Fin m))
    {lam' : EuclideanSpace ℝ (Fin ℓ)} {μ' : EuclideanSpace ℝ (Fin m)}
    (hkkt' : (lam', μ') ∈ P.kktMultipliers xStar) :
    ‖lam - (P.projKKTMultipliers hf hh hne lam μ).1‖ +
        ‖μ - (P.projKKTMultipliers hf hh hne lam μ).2‖ ≤
      Real.sqrt 2 * (‖lam - lam'‖ + ‖μ - μ'‖) := by
  have hsq := P.norm_sub_projKKTMultipliers_sq_le hf hh hne lam μ hkkt'
  set a := ‖lam - (P.projKKTMultipliers hf hh hne lam μ).1‖
  set b := ‖μ - (P.projKKTMultipliers hf hh hne lam μ).2‖
  set c := ‖lam - lam'‖
  set d := ‖μ - μ'‖
  have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h2 : c ^ 2 + d ^ 2 ≤ (c + d) ^ 2 := by
    nlinarith [norm_nonneg (lam - lam'), norm_nonneg (μ - μ')]
  have h3 : (a + b) ^ 2 ≤ (Real.sqrt 2 * (c + d)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  exact (sq_le_sq₀ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))).1 h3

end ProjKKTMultipliers

/-! ### 3. Counterexamples to Unbounded-Multiplier Error Bounds -/

section ErrorBoundCounterexamples

private def errBoundCounterexampleNLP : NLProblem 2 1 4 where
  f := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  h := fun x ↦ WithLp.toLp 2 ![x 1]
  A := Matrix.of
    ![![(1 : ℝ), 0],
      ![(-1 : ℝ), 0],
      ![(0 : ℝ), 1],
      ![(0 : ℝ), -1]]
  b := WithLp.toLp 2 ![(1 : ℝ), 1, 1, 1]

private lemma errBoundCounterexampleNLP_f_contDiff :
    ContDiff ℝ ⊤ errBoundCounterexampleNLP.f :=
  contDiff_const.mul (contDiff_norm_sq ℝ)

private lemma errBoundCounterexampleNLP_h_contDiff :
    ContDiff ℝ ⊤ errBoundCounterexampleNLP.h := by
  let e : (Fin 1 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearEquiv.symm
  have heq : errBoundCounterexampleNLP.h =
      fun x ↦ e (fun _ ↦ x 1) := by
    ext x i; fin_cases i; rfl
  rw [heq]
  exact e.contDiff.comp (contDiff_pi.2 fun _ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

private lemma errBoundCounterexampleNLP_r_zero (i : Fin 4) :
    errBoundCounterexampleNLP.r 0 i = -1 := by
  fin_cases i <;>
    simp [errBoundCounterexampleNLP, NLProblem.r_apply, Matrix.mulVec, dotProduct]

private lemma errBoundCounterexampleNLP_grad_f (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ errBoundCounterexampleNLP.f x = x := by
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hfd : HasFDerivAt errBoundCounterexampleNLP.f
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x) x := by
    have hm := hnorm.const_mul (1 / 2 : ℝ)
    convert hm using 1
    · ext y; rfl
    · ext v
      have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x) v = ⟪x, v⟫_ℝ := rfl
      have hrhs : (((1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ x)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          v = ⟪x, v⟫_ℝ := by
        simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, innerSL_apply_apply]
        norm_num
        ring
      rw [hdual, hrhs]
  have hgr : HasGradientAt errBoundCounterexampleNLP.f x x := by
    rw [hasGradientAt_iff_hasFDerivAt]; exact hfd
  exact hgr.gradient

private lemma errBoundCounterexampleNLP_grad_h (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (errBoundCounterexampleNLP.hComp 0) x = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  have hcomp : errBoundCounterexampleNLP.hComp 0 =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 := by
    ext y; simp [NLProblem.hComp_apply, errBoundCounterexampleNLP]
  have hgr : HasGradientAt (errBoundCounterexampleNLP.hComp 0)
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) x := by
    rw [hasGradientAt_iff_hasFDerivAt, hcomp]
    have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
      ext v; simp [EuclideanSpace.inner_single_left]
    rw [hdual]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  exact hgr.gradient

private lemma errBoundCounterexampleNLP_kkt_zero :
    errBoundCounterexampleNLP.IsKKT 0 0 0 := by
  rw [NLProblem.isKKT_iff, NLProblem.mem_omega_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [errBoundCounterexampleNLP.lagrangianGradX_eq 0 0
      (errBoundCounterexampleNLP_f_contDiff.differentiable (by simp) 0)
      (errBoundCounterexampleNLP_h_contDiff.differentiable (by simp) 0)]
    simp [errBoundCounterexampleNLP_grad_f]
  · ext i; fin_cases i; rfl
  · intro i; rw [errBoundCounterexampleNLP_r_zero i]; norm_num
  · intro i; simp
  · intro i; simp

private lemma errBoundCounterexampleNLP_kktMultipliers_zero :
    errBoundCounterexampleNLP.kktMultipliers 0 = {(0, 0)} := by
  ext ⟨lam, μ⟩
  rw [NLProblem.mem_kktMultipliers_iff, Set.mem_singleton_iff]
  refine ⟨fun hkkt ↦ ?_, fun h0 ↦ by rcases h0; exact errBoundCounterexampleNLP_kkt_zero⟩
  rw [NLProblem.isKKT_iff] at hkkt
  have hμ0 : μ = 0 := by
    ext i
    have hcs : errBoundCounterexampleNLP.r 0 i * μ i = 0 := hkkt.2.2.2.2 i
    rw [errBoundCounterexampleNLP_r_zero i] at hcs
    have hmi : μ i = 0 := by linarith
    exact hmi
  have hgrad := hkkt.1
  rw [errBoundCounterexampleNLP.lagrangianGradX_eq lam μ
    (errBoundCounterexampleNLP_f_contDiff.differentiable (by simp) 0)
    (errBoundCounterexampleNLP_h_contDiff.differentiable (by simp) 0),
    errBoundCounterexampleNLP_grad_f, hμ0] at hgrad
  simp only [WithLp.ofLp_zero, Matrix.mulVec_zero, WithLp.toLp_zero, add_zero, zero_add] at hgrad
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hgrad
  have hlam0_val : lam 0 = 0 := by
    simpa [NLProblem.jacobianHTranspose_def, errBoundCounterexampleNLP_grad_h] using h1
  have hlam0 : lam = 0 := by ext i; fin_cases i; exact hlam0_val
  exact Prod.ext hlam0 hμ0

private lemma errBoundCounterexampleNLP_sosc_zero :
    errBoundCounterexampleNLP.HasSOSC 0 0 0 := by
  rw [NLProblem.hasSOSC_iff]
  have heq :
      (fun y ↦ errBoundCounterexampleNLP.lagrangian y 0 0) = errBoundCounterexampleNLP.f := by
    ext y; simp [NLProblem.lagrangian_apply]
  intro w _ hw
  have hfd : fderiv ℝ errBoundCounterexampleNLP.f =
      fun x ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x := by
    ext x v
    have hgr : HasGradientAt errBoundCounterexampleNLP.f x x := by
      have h1 := (errBoundCounterexampleNLP_f_contDiff.differentiable (by simp) x).hasGradientAt
      rwa [errBoundCounterexampleNLP_grad_f x] at h1
    rw [hasGradientAt_iff_hasFDerivAt] at hgr
    rw [hgr.fderiv]
  rw [heq, hfd]
  have hfd2 : fderiv ℝ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) 0 =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap.fderiv
  change 0 < (fderiv ℝ (fun x ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x) 0) w w
  rw [hfd2]
  change 0 < ⟪w, w⟫_ℝ
  rw [real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.2 hw)

private lemma errBoundCounterexampleNLP_licq_zero :
    errBoundCounterexampleNLP.HasLICQ 0 := by
  classical
  rw [NLProblem.hasLICQ_iff, Fintype.linearIndependent_iff]
  intro c hc k
  rcases k with i | j
  · fin_cases i
    have hact_empty : errBoundCounterexampleNLP.activeSet 0 = ∅ := by
      ext j
      rw [Set.mem_empty_iff_false, iff_false, NLProblem.mem_activeSet_iff,
        errBoundCounterexampleNLP_r_zero j]
      norm_num
    have hc0 : c (Sum.inl 0) • ∇ (errBoundCounterexampleNLP.hComp 0) 0 = 0 := by
      rw [Fintype.sum_sum_type] at hc
      have hempty : ∑ j : {j : Fin 4 // j ∈ errBoundCounterexampleNLP.activeSet 0},
          c (Sum.inr j) • errBoundCounterexampleNLP.row j.1 = 0 :=
        Finset.sum_eq_zero fun j _ ↦ False.elim (by simpa [hact_empty] using j.2)
      simpa [hempty] using hc
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc0
    simpa [errBoundCounterexampleNLP_grad_h] using h1
  · exact False.elim (by
      have hj : errBoundCounterexampleNLP.r 0 j.1 = 0 :=
        (errBoundCounterexampleNLP.mem_activeSet_iff).1 j.2
      rw [errBoundCounterexampleNLP_r_zero j.1] at hj
      norm_num at hj)

private lemma errBoundCounterexampleNLP_localMin_zero :
    IsLocalMinOn errBoundCounterexampleNLP.f errBoundCounterexampleNLP.feasibleSet 0 := by
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
  refine Filter.Eventually.of_forall fun y _ ↦ ?_
  change (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2
  rw [norm_zero, zero_pow two_ne_zero, mul_zero]
  positivity

private lemma errBoundCounterexampleNLP_scs_zero :
    errBoundCounterexampleNLP.HasStrictComplementarity 0 0 0 := by
  rw [errBoundCounterexampleNLP.hasStrictComplementarity_iff_lt_or_pos
    errBoundCounterexampleNLP_kkt_zero]
  intro i
  left
  rw [errBoundCounterexampleNLP_r_zero i]
  norm_num

/-- **Unbounded-multiplier counterexample for `E_1`**: for a compact-polyhedral $C^\infty$ NLP in
`ℝ²` satisfying local minimality, LICQ, strict complementarity, and SOSC at `x* = 0`, the error
bound `‖x - x*‖ + ‖λ - λ̂‖ + ‖μ - μ̂‖ ≤ c * E_1(x, λ, μ)` fails for every primal neighborhood
`N ∈ 𝓝 x*` and every constant `c` if `(λ, μ)` ranges unboundedly over dual space. -/
theorem not_error1_bound_unbounded_multipliers :
    ∃ (P : NLProblem 2 1 4) (xStar : EuclideanSpace ℝ (Fin 2))
      (lamStar : EuclideanSpace ℝ (Fin 1)) (μStar : EuclideanSpace ℝ (Fin 4)),
      ContDiff ℝ ⊤ P.f ∧ ContDiff ℝ ⊤ P.h ∧
      IsCompact P.omega ∧
      IsLocalMinOn P.f P.feasibleSet xStar ∧
      P.HasLICQ xStar ∧ P.HasStrictComplementarity xStar lamStar μStar ∧
      P.HasSOSC xStar lamStar μStar ∧
      (∀ (hf : DifferentiableAt ℝ P.f xStar) (hh : DifferentiableAt ℝ P.h xStar)
        (hne : (P.kktMultipliers xStar).Nonempty),
        ¬ ∃ N ∈ 𝓝 xStar, ∃ c : ℝ,
          ∀ x ∈ N, ∀ (lam : EuclideanSpace ℝ (Fin 1)) (μ : EuclideanSpace ℝ (Fin 4)),
            ‖x - xStar‖ +
              ‖lam - (P.projKKTMultipliers hf hh hne lam μ).1‖ +
              ‖μ - (P.projKKTMultipliers hf hh hne lam μ).2‖ ≤
              c * P.error1 x lam μ) := by
  refine ⟨errBoundCounterexampleNLP, 0, 0, 0,
    errBoundCounterexampleNLP_f_contDiff, errBoundCounterexampleNLP_h_contDiff, ?_,
    errBoundCounterexampleNLP_localMin_zero, errBoundCounterexampleNLP_licq_zero,
    errBoundCounterexampleNLP_scs_zero, errBoundCounterexampleNLP_sosc_zero, ?_⟩
  · have hsub : errBoundCounterexampleNLP.omega ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
      intro x hx
      rw [NLProblem.mem_omega_iff] at hx
      rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have hx0 : x 0 ≤ 1 := by
        simpa [errBoundCounterexampleNLP, NLProblem.r_apply, Matrix.mulVec, dotProduct] using hx 0
      have hx1 : -x 0 ≤ 1 := by
        simpa [errBoundCounterexampleNLP, NLProblem.r_apply, Matrix.mulVec, dotProduct] using hx 1
      have hx2 : x 1 ≤ 1 := by
        simpa [errBoundCounterexampleNLP, NLProblem.r_apply, Matrix.mulVec, dotProduct] using hx 2
      have hx3 : -x 1 ≤ 1 := by
        simpa [errBoundCounterexampleNLP, NLProblem.r_apply, Matrix.mulVec, dotProduct] using hx 3
      have ha0 : |x 0| ≤ 1 := abs_le.2 ⟨by linarith, hx0⟩
      have ha1 : |x 1| ≤ 1 := abs_le.2 ⟨by linarith, hx2⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      have h0sq : x 0 ^ 2 ≤ 1 := by nlinarith [ha0, abs_nonneg (x 0), sq_abs (x 0)]
      have h1sq : x 1 ^ 2 ≤ 1 := by nlinarith [ha1, abs_nonneg (x 1), sq_abs (x 1)]
      nlinarith
    exact Metric.isCompact_of_isClosed_isBounded errBoundCounterexampleNLP.isClosed_omega
      (isBounded_closedBall.subset hsub)
  · intro hf hh hne ⟨N, hN, c, hc⟩
    have h0N : (0 : EuclideanSpace ℝ (Fin 2)) ∈ N := mem_of_mem_nhds hN
    let t : ℝ := max 1 (|c| + 1)
    have ht1 : 1 ≤ t := le_max_left _ _
    let μt : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![t, t, 0, 0]
    have hbound := hc 0 h0N 0 μt
    have hproj : errBoundCounterexampleNLP.projKKTMultipliers hf hh hne 0 μt = (0, 0) := by
      have hmem := errBoundCounterexampleNLP.projKKTMultipliers_mem hf hh hne 0 μt
      rwa [errBoundCounterexampleNLP_kktMultipliers_zero, Set.mem_singleton_iff] at hmem
    have hnorm_μ : ‖μt‖ = Real.sqrt 2 * t := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
      have h0 : ‖μt 0‖ ^ 2 = t ^ 2 := by simp [μt]
      have h1 : ‖μt 1‖ ^ 2 = t ^ 2 := by simp [μt]
      have h2 : ‖μt 2‖ ^ 2 = 0 := by simp [μt]
      have h3 : ‖μt 3‖ ^ 2 = 0 := by simp [μt]
      rw [h0, h1, h2, h3, show t ^ 2 + t ^ 2 + 0 + 0 = 2 * t ^ 2 by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]
    have hgrad_μ : errBoundCounterexampleNLP.lagrangianGradX 0 0 μt = 0 := by
      rw [errBoundCounterexampleNLP.lagrangianGradX_eq 0 μt hf hh, errBoundCounterexampleNLP_grad_f]
      ext idx
      fin_cases idx <;>
        simp [NLProblem.jacobianHTranspose_def, errBoundCounterexampleNLP, μt]
    have herr1 : errBoundCounterexampleNLP.error1 0 0 μt = Real.sqrt 2 := by
      rw [NLProblem.error1_def, hgrad_μ, norm_zero, zero_pow two_ne_zero]
      have hh0 : errBoundCounterexampleNLP.h 0 = 0 := by
        ext i; fin_cases i; rfl
      rw [hh0, norm_zero, zero_pow two_ne_zero, zero_add, zero_add, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four]
      have hc0 : compMin (-errBoundCounterexampleNLP.r 0) μt 0 = 1 := by
        rw [compMin_apply, PiLp.neg_apply, errBoundCounterexampleNLP_r_zero 0]
        simp [μt, ht1]
      have hc1 : compMin (-errBoundCounterexampleNLP.r 0) μt 1 = 1 := by
        rw [compMin_apply, PiLp.neg_apply, errBoundCounterexampleNLP_r_zero 1]
        simp [μt, ht1]
      have hc2 : compMin (-errBoundCounterexampleNLP.r 0) μt 2 = 0 := by
        rw [compMin_apply, PiLp.neg_apply, errBoundCounterexampleNLP_r_zero 2]
        simp [μt]
      have hc3 : compMin (-errBoundCounterexampleNLP.r 0) μt 3 = 0 := by
        rw [compMin_apply, PiLp.neg_apply, errBoundCounterexampleNLP_r_zero 3]
        simp [μt]
      rw [hc0, hc1, hc2, hc3]
      norm_num
    rw [hproj, sub_zero, sub_zero, sub_zero, norm_zero, norm_zero, zero_add, zero_add,
      hnorm_μ, herr1] at hbound
    have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have ht_le : t ≤ c := by nlinarith [le_abs_self c]
    have : |c| + 1 ≤ t := le_max_right _ _
    linarith [le_abs_self c]

/-- **Unbounded-multiplier counterexample for `E_0`**: on the same compact-polyhedral $C^\infty$
NLP and `x* = 0`, even restricted to `(x, λ, μ) ∈ domainD0` with `x ∈ N`, the error bound
`‖x - x*‖ + ‖λ - λ̂‖ + ‖μ - μ̂‖ ≤ c * E_0(x, λ, μ)` fails for every primal neighborhood `N ∈ 𝓝 x*`
and every constant `c` when `μ` is unbounded. -/
theorem not_error0_bound_unbounded_multipliers :
    ∃ (P : NLProblem 2 1 4) (xStar : EuclideanSpace ℝ (Fin 2))
      (lamStar : EuclideanSpace ℝ (Fin 1)) (μStar : EuclideanSpace ℝ (Fin 4)),
      ContDiff ℝ ⊤ P.f ∧ ContDiff ℝ ⊤ P.h ∧
      IsCompact P.omega ∧
      IsLocalMinOn P.f P.feasibleSet xStar ∧
      P.HasLICQ xStar ∧ P.HasStrictComplementarity xStar lamStar μStar ∧
      P.HasSOSC xStar lamStar μStar ∧
      (∀ (hf : DifferentiableAt ℝ P.f xStar) (hh : DifferentiableAt ℝ P.h xStar)
        (hne : (P.kktMultipliers xStar).Nonempty),
        ¬ ∃ N ∈ 𝓝 xStar, ∃ c : ℝ,
          ∀ x ∈ N, ∀ (lam : EuclideanSpace ℝ (Fin 1)) (μ : EuclideanSpace ℝ (Fin 4)),
            (x, lam, μ) ∈ P.domainD0 →
            ‖x - xStar‖ +
              ‖lam - (P.projKKTMultipliers hf hh hne lam μ).1‖ +
              ‖μ - (P.projKKTMultipliers hf hh hne lam μ).2‖ ≤
              c * P.error0 x lam μ) := by
  refine ⟨errBoundCounterexampleNLP, 0, 0, 0,
    errBoundCounterexampleNLP_f_contDiff, errBoundCounterexampleNLP_h_contDiff, ?_,
    errBoundCounterexampleNLP_localMin_zero, errBoundCounterexampleNLP_licq_zero,
    errBoundCounterexampleNLP_scs_zero, errBoundCounterexampleNLP_sosc_zero, ?_⟩
  · have hsub : errBoundCounterexampleNLP.omega ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
      intro x hx
      rw [NLProblem.mem_omega_iff] at hx
      rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have hx0 : x 0 ≤ 1 := by
        simpa [errBoundCounterexampleNLP, NLProblem.r_apply, Matrix.mulVec, dotProduct] using hx 0
      have hx1 : -x 0 ≤ 1 := by
        simpa [errBoundCounterexampleNLP, NLProblem.r_apply, Matrix.mulVec, dotProduct] using hx 1
      have hx2 : x 1 ≤ 1 := by
        simpa [errBoundCounterexampleNLP, NLProblem.r_apply, Matrix.mulVec, dotProduct] using hx 2
      have hx3 : -x 1 ≤ 1 := by
        simpa [errBoundCounterexampleNLP, NLProblem.r_apply, Matrix.mulVec, dotProduct] using hx 3
      have ha0 : |x 0| ≤ 1 := abs_le.2 ⟨by linarith, hx0⟩
      have ha1 : |x 1| ≤ 1 := abs_le.2 ⟨by linarith, hx2⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      have h0sq : x 0 ^ 2 ≤ 1 := by nlinarith [ha0, abs_nonneg (x 0), sq_abs (x 0)]
      have h1sq : x 1 ^ 2 ≤ 1 := by nlinarith [ha1, abs_nonneg (x 1), sq_abs (x 1)]
      nlinarith
    exact Metric.isCompact_of_isClosed_isBounded errBoundCounterexampleNLP.isClosed_omega
      (isBounded_closedBall.subset hsub)
  · intro hf hh hne ⟨N, hN, c, hc⟩
    have h0N : (0 : EuclideanSpace ℝ (Fin 2)) ∈ N := mem_of_mem_nhds hN
    let t : ℝ := max 1 (2 * c ^ 2 + 1)
    have ht_pos : 0 < t := by positivity
    let μt : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![t, t, 0, 0]
    have hD : ((0 : EuclideanSpace ℝ (Fin 2)), (0 : EuclideanSpace ℝ (Fin 1)), μt) ∈
        errBoundCounterexampleNLP.domainD0 := by
      rw [NLProblem.mem_domainD0_iff, NLProblem.mem_omega_iff]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · rw [errBoundCounterexampleNLP_r_zero i]; norm_num
      · fin_cases i <;> simp [μt, ht_pos.le]
    have hbound := hc 0 h0N 0 μt hD
    have hproj : errBoundCounterexampleNLP.projKKTMultipliers hf hh hne 0 μt = (0, 0) := by
      have hmem := errBoundCounterexampleNLP.projKKTMultipliers_mem hf hh hne 0 μt
      rwa [errBoundCounterexampleNLP_kktMultipliers_zero, Set.mem_singleton_iff] at hmem
    have hnorm_μ : ‖μt‖ = Real.sqrt 2 * t := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
      have h0 : ‖μt 0‖ ^ 2 = t ^ 2 := by simp [μt]
      have h1 : ‖μt 1‖ ^ 2 = t ^ 2 := by simp [μt]
      have h2 : ‖μt 2‖ ^ 2 = 0 := by simp [μt]
      have h3 : ‖μt 3‖ ^ 2 = 0 := by simp [μt]
      rw [h0, h1, h2, h3, show t ^ 2 + t ^ 2 + 0 + 0 = 2 * t ^ 2 by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq ht_pos.le]
    have hgrad_μ : errBoundCounterexampleNLP.lagrangianGradX 0 0 μt = 0 := by
      rw [errBoundCounterexampleNLP.lagrangianGradX_eq 0 μt hf hh, errBoundCounterexampleNLP_grad_f]
      ext idx
      fin_cases idx <;>
        simp [NLProblem.jacobianHTranspose_def, errBoundCounterexampleNLP, μt]
    have herr0 : errBoundCounterexampleNLP.error0 0 0 μt = Real.sqrt (2 * t) := by
      rw [NLProblem.error0_def, hgrad_μ, norm_zero, zero_pow two_ne_zero]
      have hh0 : errBoundCounterexampleNLP.h 0 = 0 := by
        ext i; fin_cases i; rfl
      rw [hh0, norm_zero, zero_pow two_ne_zero, zero_add, zero_sub,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_four, errBoundCounterexampleNLP_r_zero]
      have hμ0 : μt 0 = t := rfl
      have hμ1 : μt 1 = t := rfl
      have hμ2 : μt 2 = 0 := rfl
      have hμ3 : μt 3 = 0 := rfl
      have hval : -(-1 * μt 0 + -1 * μt 1 + -1 * μt 2 + -1 * μt 3) = 2 * t := by
        rw [hμ0, hμ1, hμ2, hμ3]; ring
      rw [hval]
    rw [hproj, sub_zero, sub_zero, sub_zero, norm_zero, norm_zero, zero_add, zero_add,
      hnorm_μ, herr0] at hbound
    have hsq : (Real.sqrt 2 * t) ^ 2 ≤ (c * Real.sqrt (2 * t)) ^ 2 := by
      have hl : 0 ≤ Real.sqrt 2 * t := mul_nonneg (Real.sqrt_nonneg _) ht_pos.le
      have hr : 0 ≤ c * Real.sqrt (2 * t) := le_trans hl hbound
      exact (sq_le_sq₀ hl hr).2 hbound
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)] at hsq
    have ht_le : t ≤ c ^ 2 := by nlinarith
    have hge : 2 * c ^ 2 + 1 ≤ t := le_max_right _ _
    linarith [sq_nonneg c]

end ErrorBoundCounterexamples

/-! ### 4. Hoffman Multiplier-Distance Bound on Primal-Dual Neighborhoods -/

section HoffmanKKTBound

variable {n ℓ m : ℕ}

/-- **Local Hoffman bound on KKT multiplier distance**: around any $C^2$ KKT point
`(xStar, lamStar, μStar)`, there exist a primal-dual neighborhood `N ∈ 𝓝 (xStar, lamStar, μStar)`
and a constant `C₁ > 0` such that for all `p = (x, λ, μ) ∈ N`, the Euclidean distance from
`(λ, μ)` to its projection `(λ̂, μ̂)` onto `P.kktMultipliers xStar` satisfies
`‖λ - λ̂‖ + ‖μ - μ̂‖ ≤ C₁ * (P.error1 x λ μ + ‖x - xStar‖)`. -/
theorem NLProblem.hoffman_kktMultipliers_bound (P : NLProblem n ℓ m)
    {xStar : EuclideanSpace ℝ (Fin n)} {lamStar : EuclideanSpace ℝ (Fin ℓ)}
    {μStar : EuclideanSpace ℝ (Fin m)}
    (hf : ContDiffAt ℝ 2 P.f xStar) (hh : ContDiffAt ℝ 2 P.h xStar)
    (hkkt : P.IsKKT xStar lamStar μStar) :
    ∃ N ∈ 𝓝 (xStar, lamStar, μStar), ∃ C₁ > 0,
      ∀ p ∈ N,
        ‖p.2.1 - (P.projKKTMultipliers (hf.differentiableAt (by norm_num))
          (hh.differentiableAt (by norm_num)) ⟨(lamStar, μStar), hkkt⟩ p.2.1 p.2.2).1‖ +
          ‖p.2.2 - (P.projKKTMultipliers (hf.differentiableAt (by norm_num))
          (hh.differentiableAt (by norm_num)) ⟨(lamStar, μStar), hkkt⟩ p.2.1 p.2.2).2‖ ≤
          C₁ * (P.error1 p.1 p.2.1 p.2.2 + ‖p.1 - xStar‖) := by
  classical
  have hfd : DifferentiableAt ℝ P.f xStar := hf.differentiableAt (by norm_num)
  have hhd : DifferentiableAt ℝ P.h xStar := hh.differentiableAt (by norm_num)
  have hkkt_parts := (P.isKKT_iff xStar lamStar μStar).1 hkkt
  have hfeas_h : P.h xStar = 0 := hkkt_parts.2.1
  have hfeas_ω : xStar ∈ P.omega := hkkt_parts.2.2.1
  have hfeas_r : ∀ i, P.r xStar i ≤ 0 := (P.mem_omega_iff).1 hfeas_ω
  have hfeas_cs : ∀ i, P.r xStar i * μStar i = 0 := hkkt_parts.2.2.2.2
  let E := WithLp 2 (EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m))
  have : FiniteDimensional ℝ E := (multPairEquiv ℓ m).symm.toLinearEquiv.finiteDimensional
  let Lgrad : E →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun q ↦ P.jacobianHTranspose xStar q.fst + WithLp.toLp 2 (P.Aᵀ *ᵥ q.snd.ofLp)
        map_add' := fun q₁ q₂ ↦ by
          change P.jacobianHTranspose xStar (q₁.fst + q₂.fst) +
              WithLp.toLp 2 (P.Aᵀ *ᵥ (q₁.snd + q₂.snd).ofLp) = _
          rw [P.jacobianHTranspose_add, WithLp.ofLp_add, Matrix.mulVec_add, WithLp.toLp_add]
          abel
        map_smul' := fun c q ↦ by
          change P.jacobianHTranspose xStar (c • q.fst) +
              WithLp.toLp 2 (P.Aᵀ *ᵥ (c • q.snd).ofLp) = _
          rw [P.jacobianHTranspose_smul, WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul,
            smul_add, RingHom.id_apply] }
  let ek (k : Fin n) : E := Lgrad.adjoint (EuclideanSpace.single k (1 : ℝ))
  let em (i : Fin m) : E := WithLp.toLp 2 (0, EuclideanSpace.single i (1 : ℝ))
  let a : (Bool × Fin n) ⊕ (Fin 3 × Fin m) → E :=
    Sum.elim
      (fun bk ↦ if bk.1 then ek bk.2 else -ek bk.2)
      (fun ti ↦ match ti.1 with
        | 0 => -em ti.2
        | 1 => P.r xStar ti.2 • em ti.2
        | 2 => (-P.r xStar ti.2) • em ti.2)
  let b : (Bool × Fin n) ⊕ (Fin 3 × Fin m) → ℝ :=
    Sum.elim
      (fun bk ↦ if bk.1 then -(∇ P.f xStar) bk.2 else (∇ P.f xStar) bk.2)
      (fun _ ↦ 0)
  have hek_inner (k : Fin n) (q : E) : ⟪ek k, q⟫_ℝ = (Lgrad q) k := by
    rw [show ek k = Lgrad.adjoint (EuclideanSpace.single k (1 : ℝ)) from rfl,
      ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_single_left, map_one, one_mul]
  have hem_inner (i : Fin m) (q : E) : ⟪em i, q⟫_ℝ = q.snd i := by
    rw [WithLp.prod_inner_apply]
    simp [em, EuclideanSpace.inner_single_left]
  have hS_eq : {q : E | ∀ idx, ⟪a idx, q⟫_ℝ ≤ b idx} =
      (multPairEquiv ℓ m) ⁻¹' P.kktMultipliers xStar := by
    ext q
    rw [Set.mem_ofPred_eq, Set.mem_preimage, NLProblem.mem_kktMultipliers_iff, NLProblem.isKKT_iff]
    have hfst : (multPairEquiv ℓ m q).1 = q.fst := rfl
    have hsnd : (multPairEquiv ℓ m q).2 = q.snd := rfl
    rw [hfst, hsnd, P.lagrangianGradX_eq q.fst q.snd hfd hhd]
    have hgrad_iff : ∇ P.f xStar + P.jacobianHTranspose xStar q.fst +
        WithLp.toLp 2 (P.Aᵀ *ᵥ q.snd.ofLp) = 0 ↔
        (∀ k : Fin n, (Lgrad q) k ≤ -(∇ P.f xStar) k) ∧
        (∀ k : Fin n, -(Lgrad q) k ≤ (∇ P.f xStar) k) := by
      have hcomm : ∇ P.f xStar + P.jacobianHTranspose xStar q.fst +
          WithLp.toLp 2 (P.Aᵀ *ᵥ q.snd.ofLp) = Lgrad q + ∇ P.f xStar := by
        change ∇ P.f xStar + P.jacobianHTranspose xStar q.fst +
            WithLp.toLp 2 (P.Aᵀ *ᵥ q.snd.ofLp) =
          (P.jacobianHTranspose xStar q.fst + WithLp.toLp 2 (P.Aᵀ *ᵥ q.snd.ofLp)) +
            ∇ P.f xStar
        abel
      rw [hcomm]
      constructor
      · intro h
        refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;>
          have hk := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v k) h <;>
          simp only [PiLp.add_apply, PiLp.zero_apply] at hk <;> linarith
      · rintro ⟨h1, h2⟩
        ext k; simp only [PiLp.add_apply, PiLp.zero_apply]; linarith [h1 k, h2 k]
    have hcs_iff : ((∀ i : Fin m, P.r xStar i * q.snd i ≤ 0) ∧
        ∀ i : Fin m, -(P.r xStar i) * q.snd i ≤ 0) ↔
        ∀ i : Fin m, P.r xStar i * q.snd i = 0 := by
      refine ⟨fun ⟨h1, h2⟩ i ↦ le_antisymm (h1 i) (by linarith [h2 i]),
        fun h ↦ ⟨fun i ↦ (h i).le, fun i ↦ by rw [neg_mul, h i, neg_zero]⟩⟩
    rw [hgrad_iff]
    have hfor : (∀ idx, ⟪a idx, q⟫_ℝ ≤ b idx) ↔
        (∀ k : Fin n, (Lgrad q) k ≤ -(∇ P.f xStar) k) ∧
        (∀ k : Fin n, -(Lgrad q) k ≤ (∇ P.f xStar) k) ∧
        (∀ i : Fin m, -q.snd i ≤ 0) ∧
        (∀ i : Fin m, P.r xStar i * q.snd i ≤ 0) ∧
        (∀ i : Fin m, -(P.r xStar i) * q.snd i ≤ 0) := by
      constructor
      · intro h
        refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
        · simpa [a, b, hek_inner] using h (Sum.inl (true, k))
        · simpa [a, b, hek_inner] using h (Sum.inl (false, k))
        · simpa [a, b, hem_inner] using h (Sum.inr (0, i))
        · simpa [a, b, hem_inner, real_inner_smul_left] using h (Sum.inr (1, i))
        · simpa [a, b, hem_inner, real_inner_smul_left] using h (Sum.inr (2, i))
      · rintro ⟨h1, h2, h3, h4, h5⟩ (⟨_ | _, k⟩ | ⟨t, i⟩)
        · simpa [a, b, hek_inner] using h2 k
        · simpa [a, b, hek_inner] using h1 k
        · fin_cases t
          · simpa [a, b, hem_inner] using h3 i
          · simpa [a, b, hem_inner, real_inner_smul_left] using h4 i
          · simpa [a, b, hem_inner, real_inner_smul_left] using h5 i
    rw [hfor]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨⟨h1, h2⟩, hfeas_h, hfeas_ω, fun i ↦ by linarith [h3 i], hcs_iff.1 ⟨h4, h5⟩⟩
    · rintro ⟨⟨h1, h2⟩, _, _, hμ, hcs⟩
      have hcs' := hcs_iff.2 hcs
      exact ⟨h1, h2, fun i ↦ by linarith [hμ i], hcs'.1, hcs'.2⟩
  have hneS : ({q : E | ∀ idx, ⟪a idx, q⟫_ℝ ≤ b idx}).Nonempty :=
    ⟨(multPairEquiv ℓ m).symm (lamStar, μStar), by
      rw [hS_eq, Set.mem_preimage, (multPairEquiv ℓ m).apply_symm_apply, P.mem_kktMultipliers_iff]
      exact hkkt⟩
  obtain ⟨cH, hcH_pos, hcH⟩ := TauCeti.exists_hoffman_bound a b hneS
  have hL_f : ∃ Cf > 0, ∀ᶠ x in 𝓝 xStar, ‖∇ P.f x - ∇ P.f xStar‖ ≤ Cf * ‖x - xStar‖ := by
    have hdiff : DifferentiableAt ℝ (∇ P.f) xStar := by
      have hfd1 : DifferentiableAt ℝ (fderiv ℝ P.f) xStar :=
        (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
        ).differentiableAt.comp xStar hfd1
    obtain ⟨C0, hC0⟩ := hdiff.hasFDerivAt.isBigO_sub.bound
    refine ⟨max C0 1, by positivity, ?_⟩
    filter_upwards [hC0] with x hx
    exact hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hL_h : ∀ i : Fin ℓ,
      ∃ Chi > 0, ∀ᶠ x in 𝓝 xStar,
        ‖∇ (P.hComp i) x - ∇ (P.hComp i) xStar‖ ≤ Chi * ‖x - xStar‖ := fun i ↦ by
    have hdiff : DifferentiableAt ℝ (∇ (P.hComp i)) xStar := by
      have hfd1 : DifferentiableAt ℝ (fderiv ℝ (P.hComp i)) xStar :=
        ((P.contDiffAt_h_iff.1 hh i).fderiv_right (m := 1) (by norm_num)).differentiableAt
          one_ne_zero
      exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
        ).differentiableAt.comp xStar hfd1
    obtain ⟨C0, hC0⟩ := hdiff.hasFDerivAt.isBigO_sub.bound
    refine ⟨max C0 1, by positivity, ?_⟩
    filter_upwards [hC0] with x hx
    exact hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  choose Cf hCf_pos hCf using hL_f
  choose Chi hChi_pos hChi using hL_h
  have hh_ev : ∀ᶠ x in 𝓝 xStar, DifferentiableAt ℝ P.h x := by
    have h_ev := hh.eventually (by norm_num : (2 : WithTop ℕ∞) ≠ ∞)
    exact h_ev.mono fun _ hx ↦ hx.differentiableAt (by norm_num)
  have hf_ev : ∀ᶠ x in 𝓝 xStar, DifferentiableAt ℝ P.f x := by
    have h_ev := hf.eventually (by norm_num : (2 : WithTop ℕ∞) ≠ ∞)
    exact h_ev.mono fun _ hx ↦ hx.differentiableAt (by norm_num)
  have h_inact_ev : ∀ i : Fin m, P.r xStar i < 0 →
      ∀ᶠ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m)
        in 𝓝 (xStar, lamStar, μStar), p.2.2 i < -P.r p.1 i := by
    intro i hri
    have hμ0 : μStar i = 0 := (mul_eq_zero.1 (hfeas_cs i)).resolve_left hri.ne
    have hcont : ContinuousAt
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m) ↦
          p.2.2 i + P.r p.1 i) (xStar, lamStar, μStar) :=
      ((EuclideanSpace.proj i).continuous.comp
        (continuous_snd.comp continuous_snd)).continuousAt.add
        (((P.contDiff_r_comp i (k := 0)).continuous.comp continuous_fst).continuousAt)
    have hval : (xStar, lamStar, μStar).2.2 i + P.r (xStar, lamStar, μStar).1 i < 0 := by
      simpa [hμ0] using hri
    exact (hcont.eventually (Iio_mem_nhds hval)).mono fun p hp ↦ by linarith
  have h_lam_bd : ∀ᶠ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) ×
      EuclideanSpace ℝ (Fin m) in 𝓝 (xStar, lamStar, μStar),
      ‖p.2.1‖ ≤ ‖lamStar‖ + 1 := by
    have hcont : ContinuousAt
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m) ↦
          ‖p.2.1‖) (xStar, lamStar, μStar) :=
      (continuous_fst.comp continuous_snd).norm.continuousAt
    exact (hcont.eventually (Iio_mem_nhds (by linarith : ‖lamStar‖ < ‖lamStar‖ + 1))).mono
      fun _ h ↦ h.le
  let evSet : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) ×
      EuclideanSpace ℝ (Fin m)) :=
    {p | DifferentiableAt ℝ P.f p.1 ∧ DifferentiableAt ℝ P.h p.1 ∧
      ‖∇ P.f p.1 - ∇ P.f xStar‖ ≤ Cf * ‖p.1 - xStar‖ ∧
      (∀ i : Fin ℓ, ‖∇ (P.hComp i) p.1 - ∇ (P.hComp i) xStar‖ ≤ Chi i * ‖p.1 - xStar‖) ∧
      (∀ i : Fin m, P.r xStar i < 0 → p.2.2 i < -P.r p.1 i) ∧
      ‖p.2.1‖ ≤ ‖lamStar‖ + 1}
  have hev : evSet ∈ 𝓝 (xStar, lamStar, μStar) := by
    have hfst : ContinuousAt
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) ×
          EuclideanSpace ℝ (Fin m) ↦ p.1) (xStar, lamStar, μStar) := continuousAt_fst
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_
      (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ h_lam_bd))))
    · exact hfst.eventually hf_ev
    · exact hfst.eventually hh_ev
    · exact hfst.eventually hCf
    · refine Filter.eventually_all.2 fun i ↦ ?_
      exact hfst.eventually (hChi i)
    · refine Filter.eventually_all.2 fun i ↦ ?_
      by_cases hri : P.r xStar i < 0
      · exact (h_inact_ev i hri).mono fun _ hp _ ↦ hp
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hri
  let Klip : ℝ := Cf + (‖lamStar‖ + 1) * ∑ i : Fin ℓ, Chi i
  have hKlip_nn : 0 ≤ Klip := by
    have : 0 ≤ ∑ i : Fin ℓ, Chi i := Finset.sum_nonneg fun i _ ↦ (hChi_pos i).le
    positivity
  refine ⟨evSet, hev, 2 * cH *
    (Real.sqrt (2 * (1 + Klip) ^ 2 + 2 * ((m : ℝ) * (1 + ‖P.matCLM‖ ^ 2)) +
      ‖P.r xStar‖ ^ 2 + 1) + 1), by positivity, fun p hp ↦ ?_⟩
  rcases hp with ⟨hfp, hhp, hLfp, hLhp, hinactp, hlamp⟩
  let q : E := (multPairEquiv ℓ m).symm (p.2.1, p.2.2)
  let qProj : E := GameTheory.hilbertProjection {q : E | ∀ idx, ⟪a idx, q⟫_ℝ ≤ b idx} hneS
    (TauCeti.isConvexPolyhedron_halfspaceInter a b).isClosed.isComplete
    (TauCeti.isConvexPolyhedron_halfspaceInter a b).convex q
  have hqProj_mem : multPairEquiv ℓ m qProj ∈ P.kktMultipliers xStar := by
    have hm := GameTheory.hilbertProjection_mem {q : E | ∀ idx, ⟪a idx, q⟫_ℝ ≤ b idx} hneS
      (TauCeti.isConvexPolyhedron_halfspaceInter a b).isClosed.isComplete
      (TauCeti.isConvexPolyhedron_halfspaceInter a b).convex q
    rw [← Set.mem_preimage, ← hS_eq]
    exact hm
  have hproj_le := P.norm_sub_projKKTMultipliers_le hfd hhd
    ⟨(lamStar, μStar), (P.mem_kktMultipliers_iff).2 hkkt⟩ p.2.1 p.2.2 hqProj_mem
  have hq_dist : ‖p.2.1 - (multPairEquiv ℓ m qProj).1‖ +
      ‖p.2.2 - (multPairEquiv ℓ m qProj).2‖ ≤ Real.sqrt 2 * ‖q - qProj‖ := by
    have hsq : (‖p.2.1 - (multPairEquiv ℓ m qProj).1‖ +
        ‖p.2.2 - (multPairEquiv ℓ m qProj).2‖) ^ 2 ≤ (Real.sqrt 2 * ‖q - qProj‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), WithLp.prod_norm_sq_eq_of_L2]
      have hfst : (q - qProj).fst = p.2.1 - (multPairEquiv ℓ m qProj).1 := rfl
      have hsnd : (q - qProj).snd = p.2.2 - (multPairEquiv ℓ m qProj).2 := rfl
      rw [hfst, hsnd]
      set d₁ := ‖p.2.1 - (multPairEquiv ℓ m qProj).1‖
      set d₂ := ‖p.2.2 - (multPairEquiv ℓ m qProj).2‖
      have hnn : 0 ≤ (d₁ - d₂) ^ 2 := sq_nonneg _
      have hid : 2 * (d₁ ^ 2 + d₂ ^ 2) - (d₁ + d₂) ^ 2 = (d₁ - d₂) ^ 2 := by ring
      linarith only [hnn, hid]
    exact (sq_le_sq₀ (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1 hsq
  have hhoff := hcH q
  have hsum_err : ∑ idx, (max 0 (⟪a idx, q⟫_ℝ - b idx)) ^ 2 ≤
      (2 * (1 + Klip) ^ 2 + 2 * ((m : ℝ) * (1 + ‖P.matCLM‖ ^ 2)) + ‖P.r xStar‖ ^ 2 + 1) *
        (P.error1 p.1 p.2.1 p.2.2 + ‖p.1 - xStar‖) ^ 2 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_bool, Fin.sum_univ_three]
    have hgrad_diff : ‖Lgrad q + ∇ P.f xStar‖ ≤
        P.error1 p.1 p.2.1 p.2.2 + Klip * ‖p.1 - xStar‖ := by
      have hcomm : Lgrad q + ∇ P.f xStar =
          P.lagrangianGradX xStar p.2.1 p.2.2 := by
        rw [P.lagrangianGradX_eq p.2.1 p.2.2 hfd hhd]
        change (P.jacobianHTranspose xStar p.2.1 + WithLp.toLp 2 (P.Aᵀ *ᵥ p.2.2.ofLp)) +
            ∇ P.f xStar = _
        abel
      have hgrad_sub : ‖P.lagrangianGradX xStar p.2.1 p.2.2 - P.lagrangianGradX p.1 p.2.1 p.2.2‖ ≤
          Klip * ‖p.1 - xStar‖ := by
        rw [P.lagrangianGradX_eq p.2.1 p.2.2 hfd hhd, P.lagrangianGradX_eq p.2.1 p.2.2 hfp hhp]
        have hrew : (∇ P.f xStar + P.jacobianHTranspose xStar p.2.1 +
              WithLp.toLp 2 (P.Aᵀ *ᵥ p.2.2.ofLp)) -
            (∇ P.f p.1 + P.jacobianHTranspose p.1 p.2.1 +
              WithLp.toLp 2 (P.Aᵀ *ᵥ p.2.2.ofLp)) =
            (∇ P.f xStar - ∇ P.f p.1) +
              ∑ i : Fin ℓ, p.2.1 i • (∇ (P.hComp i) xStar - ∇ (P.hComp i) p.1) := by
          simp only [NLProblem.jacobianHTranspose_def, smul_sub, Finset.sum_sub_distrib]
          abel
        rw [hrew]
        refine (norm_add_le _ _).trans ?_
        have hf_bd : ‖∇ P.f xStar - ∇ P.f p.1‖ ≤ Cf * ‖p.1 - xStar‖ := by
          rwa [norm_sub_rev]
        have hh_bd : ‖∑ i : Fin ℓ, p.2.1 i • (∇ (P.hComp i) xStar - ∇ (P.hComp i) p.1)‖ ≤
            (‖lamStar‖ + 1) * ∑ i : Fin ℓ, Chi i * ‖p.1 - xStar‖ := by
          refine (norm_sum_le _ _).trans ?_
          calc ∑ i : Fin ℓ, ‖p.2.1 i • (∇ (P.hComp i) xStar - ∇ (P.hComp i) p.1)‖
              ≤ ∑ i : Fin ℓ, (‖lamStar‖ + 1) * (Chi i * ‖p.1 - xStar‖) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [norm_smul, Real.norm_eq_abs, norm_sub_rev]
                have hpi : |p.2.1 i| ≤ ‖lamStar‖ + 1 :=
                  (Real.norm_eq_abs (p.2.1 i) ▸ PiLp.norm_apply_le p.2.1 i).trans hlamp
                have hlam_nn := norm_nonneg lamStar
                exact mul_le_mul hpi (hLhp i) (norm_nonneg _) (by linarith only [hlam_nn])
            _ = (‖lamStar‖ + 1) * ∑ i : Fin ℓ, Chi i * ‖p.1 - xStar‖ := by
                rw [Finset.mul_sum]
        have hh_bd2 : (‖lamStar‖ + 1) * ∑ i : Fin ℓ, Chi i * ‖p.1 - xStar‖ =
            ((‖lamStar‖ + 1) * ∑ i : Fin ℓ, Chi i) * ‖p.1 - xStar‖ := by
          rw [← Finset.sum_mul]; ring
        rw [hh_bd2] at hh_bd
        have hsum_bd := add_le_add hf_bd hh_bd
        simpa only [Klip, add_mul] using hsum_bd
      have he1_grad : ‖P.lagrangianGradX p.1 p.2.1 p.2.2‖ ≤ P.error1 p.1 p.2.1 p.2.2 := by
        rw [NLProblem.error1_def]
        have hle : ‖P.lagrangianGradX p.1 p.2.1 p.2.2‖ ^ 2 ≤
            ‖P.lagrangianGradX p.1 p.2.1 p.2.2‖ ^ 2 + ‖P.h p.1‖ ^ 2 +
              ‖compMin (-P.r p.1) p.2.2‖ ^ 2 := by
          have hnn1 := sq_nonneg ‖P.h p.1‖
          have hnn2 := sq_nonneg ‖compMin (-P.r p.1) p.2.2‖
          linarith only [hnn1, hnn2]
        calc ‖P.lagrangianGradX p.1 p.2.1 p.2.2‖
            = Real.sqrt (‖P.lagrangianGradX p.1 p.2.1 p.2.2‖ ^ 2) :=
              (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ _ := Real.sqrt_le_sqrt hle
      rw [hcomm]
      calc ‖P.lagrangianGradX xStar p.2.1 p.2.2‖
          = ‖P.lagrangianGradX p.1 p.2.1 p.2.2 +
              (P.lagrangianGradX xStar p.2.1 p.2.2 - P.lagrangianGradX p.1 p.2.1 p.2.2)‖ := by
            congr 1; abel
        _ ≤ ‖P.lagrangianGradX p.1 p.2.1 p.2.2‖ +
              ‖P.lagrangianGradX xStar p.2.1 p.2.2 - P.lagrangianGradX p.1 p.2.1 p.2.2‖ :=
            norm_add_le _ _
        _ ≤ P.error1 p.1 p.2.1 p.2.2 + Klip * ‖p.1 - xStar‖ := add_le_add he1_grad hgrad_sub
    have hblock1 : (∑ k : Fin n, (max 0 (⟪ek k, q⟫_ℝ - -(∇ P.f xStar) k)) ^ 2) +
        (∑ k : Fin n, (max 0 (⟪-ek k, q⟫_ℝ - (∇ P.f xStar) k)) ^ 2) ≤
        ‖Lgrad q + ∇ P.f xStar‖ ^ 2 := by
      rw [← Finset.sum_add_distrib, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [hek_inner, inner_neg_left, hek_inner, PiLp.add_apply, Real.norm_eq_abs, sq_abs]
      set u : ℝ := (Lgrad q) k + (∇ P.f xStar) k
      have hsub1 : (Lgrad q) k - -(∇ P.f xStar) k = u := by ring
      have hsub2 : -(Lgrad q) k - (∇ P.f xStar) k = -u := by ring
      rw [hsub1, hsub2]
      rcases le_total 0 u with hu | hu
      · rw [max_eq_right hu, max_eq_left (neg_nonpos.2 hu)]; ring_nf; rfl
      · rw [max_eq_left hu, max_eq_right (neg_nonneg.2 hu)]; ring_nf; rfl
    have hgrad_sq : ‖Lgrad q + ∇ P.f xStar‖ ^ 2 ≤
        (1 + Klip) ^ 2 * (P.error1 p.1 p.2.1 p.2.2 + ‖p.1 - xStar‖) ^ 2 := by
      have h1 : ‖Lgrad q + ∇ P.f xStar‖ ≤
          (1 + Klip) * (P.error1 p.1 p.2.1 p.2.2 + ‖p.1 - xStar‖) := by
        have herr_nn : 0 ≤ P.error1 p.1 p.2.1 p.2.2 := P.error1_nonneg _ _ _
        have hdx_nn : 0 ≤ ‖p.1 - xStar‖ := norm_nonneg _
        have hke : 0 ≤ Klip * P.error1 p.1 p.2.1 p.2.2 := mul_nonneg hKlip_nn herr_nn
        have hid : (1 + Klip) * (P.error1 p.1 p.2.1 p.2.2 + ‖p.1 - xStar‖) =
            P.error1 p.1 p.2.1 p.2.2 + Klip * ‖p.1 - xStar‖ +
              (Klip * P.error1 p.1 p.2.1 p.2.2 + ‖p.1 - xStar‖) := by ring
        linarith only [hgrad_diff, hdx_nn, hke, hid]
      have hsq := (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (by linarith only [hKlip_nn])
          (add_nonneg (P.error1_nonneg _ _ _) (norm_nonneg _)))).2 h1
      rwa [mul_pow] at hsq
    have he1_cm (i : Fin m) : |min (-P.r p.1 i) (p.2.2 i)| ≤ P.error1 p.1 p.2.1 p.2.2 := by
      rw [NLProblem.error1_def]
      have h1 : |min (-P.r p.1 i) (p.2.2 i)| ^ 2 ≤ ‖compMin (-P.r p.1) p.2.2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hle := Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖compMin (-P.r p.1) p.2.2 j‖)
          (Finset.mem_univ i)
        simpa [compMin_apply, PiLp.neg_apply, Real.norm_eq_abs] using hle
      have h2 : ‖compMin (-P.r p.1) p.2.2‖ ^ 2 ≤
          ‖P.lagrangianGradX p.1 p.2.1 p.2.2‖ ^ 2 + ‖P.h p.1‖ ^ 2 +
            ‖compMin (-P.r p.1) p.2.2‖ ^ 2 := by
        have hnn1 := sq_nonneg ‖P.lagrangianGradX p.1 p.2.1 p.2.2‖
        have hnn2 := sq_nonneg ‖P.h p.1‖
        linarith only [hnn1, hnn2]
      calc |min (-P.r p.1 i) (p.2.2 i)| = Real.sqrt (|min (-P.r p.1 i) (p.2.2 i)| ^ 2) :=
            (Real.sqrt_sq (abs_nonneg _)).symm
        _ ≤ _ := Real.sqrt_le_sqrt (h1.trans h2)
    have hblock2 : ∑ i : Fin m, (max 0 (⟪-em i, q⟫_ℝ - 0)) ^ 2 ≤
        2 * ((m : ℝ) * (1 + ‖P.matCLM‖ ^ 2)) *
          (P.error1 p.1 p.2.1 p.2.2 + ‖p.1 - xStar‖) ^ 2 := by
      have hterm (i : Fin m) : (max 0 (⟪-em i, q⟫_ℝ - 0)) ^ 2 ≤
          2 * (1 + ‖P.matCLM‖ ^ 2) * (P.error1 p.1 p.2.1 p.2.2 + ‖p.1 - xStar‖) ^ 2 := by
        rw [inner_neg_left, hem_inner, sub_zero]
        have hqsnd : q.snd i = p.2.2 i := rfl
        rw [hqsnd]
        by_cases hneg : p.2.2 i < 0
        · have hmax : max 0 (-p.2.2 i) = -p.2.2 i := max_eq_right (by linarith only [hneg])
          rw [hmax]
          have hμ_bd : -p.2.2 i ≤ P.error1 p.1 p.2.1 p.2.2 + ‖P.matCLM‖ * ‖p.1 - xStar‖ := by
            by_cases hcmp : p.2.2 i ≤ -P.r p.1 i
            · have he1_i := he1_cm i
              rw [min_eq_right hcmp, abs_of_neg hneg] at he1_i
              have hmn := mul_nonneg (norm_nonneg P.matCLM) (norm_nonneg (p.1 - xStar))
              linarith only [he1_i, hmn]
            · push Not at hcmp
              have hr_le : P.r p.1 i ≤ ‖P.matCLM‖ * ‖p.1 - xStar‖ := by
                have hdiff : P.r p.1 i - P.r xStar i ≤ ‖P.r p.1 - P.r xStar‖ := by
                  calc P.r p.1 i - P.r xStar i ≤ |P.r p.1 i - P.r xStar i| := le_abs_self _
                    _ = ‖(P.r p.1 - P.r xStar) i‖ := by rw [PiLp.sub_apply, Real.norm_eq_abs]
                    _ ≤ ‖P.r p.1 - P.r xStar‖ := PiLp.norm_apply_le _ i
                have hrx : P.r xStar i ≤ 0 := hfeas_r i
                have hlip := P.lipschitzWith_r.dist_le_mul p.1 xStar
                simp only [dist_eq_norm, coe_nnNorm] at hlip
                linarith only [hdiff, hrx, hlip]
              have he1_nn := P.error1_nonneg p.1 p.2.1 p.2.2
              linarith only [hcmp, hr_le, he1_nn]
          have hsq1 : (-p.2.2 i) ^ 2 ≤
              (P.error1 p.1 p.2.1 p.2.2 + ‖P.matCLM‖ * ‖p.1 - xStar‖) ^ 2 :=
            (sq_le_sq₀ (by linarith only [hneg]) (add_nonneg (P.error1_nonneg _ _ _)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)))).2 hμ_bd
          have hcs : (P.error1 p.1 p.2.1 p.2.2 + ‖P.matCLM‖ * ‖p.1 - xStar‖) ^ 2 ≤
              2 * (1 + ‖P.matCLM‖ ^ 2) * (P.error1 p.1 p.2.1 p.2.2 + ‖p.1 - xStar‖) ^ 2 := by
            let he : ℝ := P.error1 p.1 p.2.1 p.2.2
            let hn : ℝ := ‖p.1 - xStar‖
            let hm : ℝ := ‖P.matCLM‖
            have he_nn : 0 ≤ he := P.error1_nonneg _ _ _
            have hn_nn : 0 ≤ hn := norm_nonneg _
            have hcs0 : (he + hm * hn) ^ 2 ≤ (1 + hm ^ 2) * (he ^ 2 + hn ^ 2) := by
              have hsq_nn : 0 ≤ (hm * he - hn) ^ 2 := sq_nonneg _
              have hid : (1 + hm ^ 2) * (he ^ 2 + hn ^ 2) - (he + hm * hn) ^ 2 =
                  (hm * he - hn) ^ 2 := by ring
              linarith only [hsq_nn, hid]
            have hsum_sq : he ^ 2 + hn ^ 2 ≤ (he + hn) ^ 2 := by
              have h2 : 0 ≤ 2 * he * hn := by positivity
              have hid : (he + hn) ^ 2 = he ^ 2 + hn ^ 2 + 2 * he * hn := by ring
              linarith only [h2, hid]
            have h1p : 0 ≤ 1 + hm ^ 2 := by positivity
            calc (he + hm * hn) ^ 2 ≤ (1 + hm ^ 2) * (he ^ 2 + hn ^ 2) := hcs0
              _ ≤ (1 + hm ^ 2) * (he + hn) ^ 2 := mul_le_mul_of_nonneg_left hsum_sq h1p
              _ ≤ 2 * (1 + hm ^ 2) * (he + hn) ^ 2 := by
                have h3 : 0 ≤ (1 + hm ^ 2) * (he + hn) ^ 2 := by positivity
                linarith only [h3]
          exact hsq1.trans hcs
        · push Not at hneg
          rw [max_eq_left (by linarith only [hneg]), zero_pow two_ne_zero]
          positivity
      calc ∑ i : Fin m, (max 0 (⟪-em i, q⟫_ℝ - 0)) ^ 2
          ≤ ∑ _i : Fin m, 2 * (1 + ‖P.matCLM‖ ^ 2) *
              (P.error1 p.1 p.2.1 p.2.2 + ‖p.1 - xStar‖) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = 2 * ((m : ℝ) * (1 + ‖P.matCLM‖ ^ 2)) *
              (P.error1 p.1 p.2.1 p.2.2 + ‖p.1 - xStar‖) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hblock3 : (∑ i : Fin m, (max 0 (⟪P.r xStar i • em i, q⟫_ℝ - 0)) ^ 2) +
        (∑ i : Fin m, (max 0 (⟪(-P.r xStar i) • em i, q⟫_ℝ - 0)) ^ 2) ≤
        ‖P.r xStar‖ ^ 2 * (P.error1 p.1 p.2.1 p.2.2 + ‖p.1 - xStar‖) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      have hsum_i : ∑ i : Fin m,
          ((max 0 (⟪P.r xStar i • em i, q⟫_ℝ - 0)) ^ 2 +
            (max 0 (⟪(-P.r xStar i) • em i, q⟫_ℝ - 0)) ^ 2) ≤
          ∑ i : Fin m, ‖P.r xStar i‖ ^ 2 * P.error1 p.1 p.2.1 p.2.2 ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [real_inner_smul_left, real_inner_smul_left, hem_inner, sub_zero, sub_zero]
        rcases (hfeas_r i).eq_or_lt with hri0 | hri_lt
        · rw [hri0]
          simp only [zero_mul, neg_zero, le_refl, max_eq_left, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, add_zero]
          positivity
        · have hlt : p.2.2 i < -P.r p.1 i := hinactp i hri_lt
          have hmin : min (-P.r p.1 i) (p.2.2 i) = p.2.2 i := min_eq_right hlt.le
          have hμ_le : p.2.2 i ^ 2 ≤ P.error1 p.1 p.2.1 p.2.2 ^ 2 := by
            have := he1_cm i
            rw [hmin] at this
            simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (P.error1_nonneg _ _ _)).2 this
          set u : ℝ := P.r xStar i * q.snd i
          have hpair : (max 0 u) ^ 2 + (max 0 (-u)) ^ 2 = u ^ 2 := by
            rcases le_total 0 u with hu | hu
            · rw [max_eq_right hu, max_eq_left (neg_nonpos.2 hu)]; ring
            · rw [max_eq_left hu, max_eq_right (neg_nonneg.2 hu)]; ring
          rw [show -P.r xStar i * q.snd i = -u by ring, hpair]
          change (P.r xStar i * p.2.2 i) ^ 2 ≤ ‖P.r xStar i‖ ^ 2 * P.error1 p.1 p.2.1 p.2.2 ^ 2
          rw [mul_pow, Real.norm_eq_abs, sq_abs]
          exact mul_le_mul_of_nonneg_left hμ_le (sq_nonneg _)
      refine hsum_i.trans ?_
      rw [← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq]
      have hsq_le : P.error1 p.1 p.2.1 p.2.2 ^ 2 ≤
          (P.error1 p.1 p.2.1 p.2.2 + ‖p.1 - xStar‖) ^ 2 :=
        (sq_le_sq₀ (P.error1_nonneg _ _ _)
          (add_nonneg (P.error1_nonneg _ _ _) (norm_nonneg _))).2
          (le_add_of_nonneg_right (norm_nonneg _))
      exact mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
    simp only [a, b, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte, Fin.isValue]
    have hgrad_le : ‖Lgrad q + ∇ P.f xStar‖ ^ 2 ≤
        2 * (1 + Klip) ^ 2 * (P.error1 p.1 p.2.1 p.2.2 + ‖p.1 - xStar‖) ^ 2 := by
      have hnn1 : 0 ≤ (1 + Klip) ^ 2 * (P.error1 p.1 p.2.1 p.2.2 + ‖p.1 - xStar‖) ^ 2 := by
        positivity
      have hid : 2 * (1 + Klip) ^ 2 * (P.error1 p.1 p.2.1 p.2.2 + ‖p.1 - xStar‖) ^ 2 =
          (1 + Klip) ^ 2 * (P.error1 p.1 p.2.1 p.2.2 + ‖p.1 - xStar‖) ^ 2 +
            (1 + Klip) ^ 2 * (P.error1 p.1 p.2.1 p.2.2 + ‖p.1 - xStar‖) ^ 2 := by ring
      linarith only [hgrad_sq, hnn1, hid]
    have hsum_step := add_le_add (add_le_add (hblock1.trans hgrad_le) hblock2) hblock3
    have hfin : (2 * (1 + Klip) ^ 2 * (P.error1 p.1 p.2.1 p.2.2 + ‖p.1 - xStar‖) ^ 2 +
        2 * ((m : ℝ) * (1 + ‖P.matCLM‖ ^ 2)) * (P.error1 p.1 p.2.1 p.2.2 + ‖p.1 - xStar‖) ^ 2) +
        ‖P.r xStar‖ ^ 2 * (P.error1 p.1 p.2.1 p.2.2 + ‖p.1 - xStar‖) ^ 2 ≤
        (2 * (1 + Klip) ^ 2 + 2 * ((m : ℝ) * (1 + ‖P.matCLM‖ ^ 2)) + ‖P.r xStar‖ ^ 2 + 1) *
          (P.error1 p.1 p.2.1 p.2.2 + ‖p.1 - xStar‖) ^ 2 := by
      rw [← add_mul, ← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only) (sq_nonneg _)
    calc ((∑ i : Fin n, max 0 (⟪ek i, q⟫_ℝ - -(∇ P.f xStar) i) ^ 2) +
            ∑ i : Fin n, max 0 (⟪-ek i, q⟫_ℝ - (∇ P.f xStar) i) ^ 2) +
          ((∑ i : Fin m, max 0 (⟪-em i, q⟫_ℝ - 0) ^ 2) +
            (∑ i : Fin m, max 0 (⟪P.r xStar i • em i, q⟫_ℝ - 0) ^ 2) +
            (∑ i : Fin m, max 0 (⟪(-P.r xStar i) • em i, q⟫_ℝ - 0) ^ 2))
        = ((∑ i : Fin n, max 0 (⟪ek i, q⟫_ℝ - -(∇ P.f xStar) i) ^ 2) +
            (∑ i : Fin n, max 0 (⟪-ek i, q⟫_ℝ - (∇ P.f xStar) i) ^ 2)) +
          (∑ i : Fin m, max 0 (⟪-em i, q⟫_ℝ - 0) ^ 2) +
          ((∑ i : Fin m, max 0 (⟪P.r xStar i • em i, q⟫_ℝ - 0) ^ 2) +
            (∑ i : Fin m, max 0 (⟪(-P.r xStar i) • em i, q⟫_ℝ - 0) ^ 2)) := by ring
      _ ≤ _ := hsum_step.trans hfin
  have hsqrt_le : Real.sqrt (∑ idx, (max 0 (⟪a idx, q⟫_ℝ - b idx)) ^ 2) ≤
      (Real.sqrt (2 * (1 + Klip) ^ 2 + 2 * ((m : ℝ) * (1 + ‖P.matCLM‖ ^ 2)) +
        ‖P.r xStar‖ ^ 2 + 1) + 1) * (P.error1 p.1 p.2.1 p.2.2 + ‖p.1 - xStar‖) := by
    let Ksq : ℝ :=
      2 * (1 + Klip) ^ 2 + 2 * ((m : ℝ) * (1 + ‖P.matCLM‖ ^ 2)) + ‖P.r xStar‖ ^ 2 + 1
    have hKsq_nn : 0 ≤ Ksq := by positivity
    calc Real.sqrt (∑ idx, (max 0 (⟪a idx, q⟫_ℝ - b idx)) ^ 2)
        ≤ Real.sqrt (Ksq * (P.error1 p.1 p.2.1 p.2.2 + ‖p.1 - xStar‖) ^ 2) :=
          Real.sqrt_le_sqrt hsum_err
      _ = Real.sqrt Ksq * (P.error1 p.1 p.2.1 p.2.2 + ‖p.1 - xStar‖) := by
          rw [Real.sqrt_mul hKsq_nn, Real.sqrt_sq
            (add_nonneg (P.error1_nonneg _ _ _) (norm_nonneg _))]
      _ ≤ (Real.sqrt Ksq + 1) * (P.error1 p.1 p.2.1 p.2.2 + ‖p.1 - xStar‖) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (add_nonneg (P.error1_nonneg _ _ _) (norm_nonneg _))
  refine hproj_le.trans ?_
  calc Real.sqrt 2 * (‖p.2.1 - (multPairEquiv ℓ m qProj).1‖ +
          ‖p.2.2 - (multPairEquiv ℓ m qProj).2‖)
      ≤ Real.sqrt 2 * (Real.sqrt 2 * ‖q - qProj‖) :=
        mul_le_mul_of_nonneg_left hq_dist (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt 2 * (Real.sqrt 2 *
          (cH * Real.sqrt (∑ idx, (max 0 (⟪a idx, q⟫_ℝ - b idx)) ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhoff (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt 2 * (Real.sqrt 2 * (cH * ((Real.sqrt (2 * (1 + Klip) ^ 2 +
          2 * ((m : ℝ) * (1 + ‖P.matCLM‖ ^ 2)) + ‖P.r xStar‖ ^ 2 + 1) + 1) *
          (P.error1 p.1 p.2.1 p.2.2 + ‖p.1 - xStar‖)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsqrt_le hcH_pos.le) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)
    _ = 2 * cH * (Real.sqrt (2 * (1 + Klip) ^ 2 +
          2 * ((m : ℝ) * (1 + ‖P.matCLM‖ ^ 2)) + ‖P.r xStar‖ ^ 2 + 1) + 1) *
          (P.error1 p.1 p.2.1 p.2.2 + ‖p.1 - xStar‖) := by
        rw [← mul_assoc, Real.mul_self_sqrt (by norm_num)]
        ring

end HoffmanKKTBound

end Papers.arxiv_2107_07479
end
