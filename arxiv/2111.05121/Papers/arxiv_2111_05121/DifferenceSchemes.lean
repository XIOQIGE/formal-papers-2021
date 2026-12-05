module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Petr N. Vabishchevich (P.N. Vabishchevich), "Approximate solution of the Cauchy problem for a
first-order integrodifferential equation with solution derivative memory", arXiv:2111.05121
(2021-11-09), https://arxiv.org/abs/2111.05121. Original paper copyright (c) 2021 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2111_05121.Defs

import Mathlib.Analysis.Calculus.Taylor

/-!
# Two-Level Operator-Difference Schemes for Solution Derivative Memory

Truncation accuracy, unconditional stability, componentwise equivalence, and explicit
decoupling with constructive unique solvability for the $\sigma$-weighted two-level
operator-difference scheme approximating the local transformed evolution system on a general real
Hilbert space $H$ (without finite-dimensionality assumptions).

## Main declarations

* `Papers.arxiv_2111_05121.norm_sigmaWeight_sub_eval_le`,
  `Papers.arxiv_2111_05121.norm_diffQuot_sub_derivWithin_le`,
  `Papers.arxiv_2111_05121.norm_diffQuot_sub_deriv_le`,
  `Papers.arxiv_2111_05121.norm_diffQuot_sub_deriv_Ioo_le`,
  `Papers.arxiv_2111_05121.norm_diffQuot_sub_deriv_crankNicolson_le`,
  `Papers.arxiv_2111_05121.norm_vectorSchemeResidual_backwardEuler_le`,
  `Papers.arxiv_2111_05121.norm_vectorSchemeResidual_backwardEuler_deriv_le`,
  `Papers.arxiv_2111_05121.norm_vectorSchemeResidual_order1_le`,
  `Papers.arxiv_2111_05121.norm_vectorSchemeResidual_order1_deriv_le`,
  `Papers.arxiv_2111_05121.norm_vectorSchemeResidual_linear_le`,
  `Papers.arxiv_2111_05121.norm_vectorSchemeResidual_crankNicolson_le`,
  `Papers.arxiv_2111_05121.norm_vectorSchemeResidual_sub_rhs_backwardEuler_le`,
  `Papers.arxiv_2111_05121.norm_vectorSchemeResidual_sub_rhs_order1_le`,
  `Papers.arxiv_2111_05121.norm_vectorSchemeResidual_sub_rhs_cn_le`:
  first-order $O(\tau)$ truncation bounds for $\sigma \in (0, 1]$ (including exact linear
  Backward Euler truncation for $\sigma = 1$) and second-order $O(\tau^2)$ Crank–Nicolson
  truncation bounds for $\sigma = 1/2$ via unit-vector dual pairing and Taylor remainders.
* `Papers.arxiv_2111_05121.two_mul_tau_inner_blockOpB_add_deformedNorm_sq_sub_le`,
  `Papers.arxiv_2111_05121.blockOpA_deformedNorm_sq_sub_le`,
  `Papers.arxiv_2111_05121.blockOpA_deformedNorm_sq_le_of_isVectorTwoLevelScheme`:
  energy inequality, one-step stability bound, and unconditional a priori stability estimate for
  $\sigma \ge 1/2$ in the $\mathbf{A}$-deformed norm.
* `Papers.arxiv_2111_05121.blockVec_add`,
  `Papers.arxiv_2111_05121.blockVec_sub`,
  `Papers.arxiv_2111_05121.blockVec_smul`,
  `Papers.arxiv_2111_05121.sigmaWeight_blockVec`,
  `Papers.arxiv_2111_05121.isVectorTwoLevelScheme_of_isComponentTwoLevelScheme`,
  `Papers.arxiv_2111_05121.isComponentTwoLevelScheme_iff_isVectorTwoLevelScheme`,
  `Papers.arxiv_2111_05121.isVectorTwoLevelScheme_iff_isComponentTwoLevelScheme`,
  `Papers.arxiv_2111_05121.deformedNorm_sq_add_sum_le_of_isComponentTwoLevelScheme`:
  componentwise-vector scheme equivalence and the decomposed stability estimate.
* `Papers.arxiv_2111_05121.auxStepEq_iff_eq_decoupleChiAux`,
  `Papers.arxiv_2111_05121.componentStepEq_iff_decoupledEq`,
  `Papers.arxiv_2111_05121.decoupleMu_nonneg`,
  `Papers.arxiv_2111_05121.isCoerciveSelfAdjoint_decoupledStepOp`,
  `Papers.arxiv_2111_05121.isUnit_decoupledStepOp`,
  `Papers.arxiv_2111_05121.decoupledComponentSol`,
  `Papers.arxiv_2111_05121.decoupledComponentSol_zero`,
  `Papers.arxiv_2111_05121.decoupledComponentSol_succ`,
  `Papers.arxiv_2111_05121.decoupledComponentSol_satisfies`,
  `Papers.arxiv_2111_05121.existsUnique_isComponentTwoLevelScheme`,
  `Papers.arxiv_2111_05121.existsUnique_isVectorTwoLevelScheme`:
  explicit auxiliary elimination, decoupled step-operator coercivity and invertibility, and
  constructive existence and uniqueness of both componentwise and vector discrete solutions for
  $\sigma \ge 0$ and $\tau > 0$.

## Source correspondence

Corresponds to Section 4 of `arXiv:2111.05121v1` (`atxiv.tex`, lines 346–458):
* Truncation accuracy of `(4.1)`–`(4.2)` (line 370):
  `norm_vectorSchemeResidual_backwardEuler_le`,
  `norm_vectorSchemeResidual_backwardEuler_deriv_le`,
  `norm_vectorSchemeResidual_order1_le`,
  `norm_vectorSchemeResidual_order1_deriv_le`, `norm_vectorSchemeResidual_linear_le`,
  `norm_vectorSchemeResidual_crankNicolson_le`,
  `norm_vectorSchemeResidual_sub_rhs_backwardEuler_le`,
  `norm_vectorSchemeResidual_sub_rhs_order1_le`,
  `norm_vectorSchemeResidual_sub_rhs_cn_le`.
* Theorem 3 (lines 373–411):
  `two_mul_tau_inner_blockOpB_add_deformedNorm_sq_sub_le` (eq. `4.4`),
  `blockOpA_deformedNorm_sq_sub_le` (one-step inequality, line 408),
  `blockOpA_deformedNorm_sq_le_of_isVectorTwoLevelScheme` (eq. `4.3`).
* Componentwise scheme `(4.5)`–`(4.7)` and stability estimate `(4.8)` (lines 413–437):
  `isVectorTwoLevelScheme_of_isComponentTwoLevelScheme`,
  `isComponentTwoLevelScheme_iff_isVectorTwoLevelScheme`,
  `isVectorTwoLevelScheme_iff_isComponentTwoLevelScheme`,
  `deformedNorm_sq_add_sum_le_of_isComponentTwoLevelScheme` (repaired eq. `4.8`).
* Explicit decoupling `(4.9)`–`(4.10)` and time-step solvability (lines 438–457):
  `auxStepEq_iff_eq_decoupleChiAux` (eq. `4.9`),
  `componentStepEq_iff_decoupledEq` (eq. `4.10`),
  `decoupleMu_nonneg`, `isCoerciveSelfAdjoint_decoupledStepOp`, `isUnit_decoupledStepOp`,
  `decoupledComponentSol`, `decoupledComponentSol_satisfies`,
  `existsUnique_isComponentTwoLevelScheme`, `existsUnique_isVectorTwoLevelScheme`.
-/

@[expose] public section
noncomputable section

open scoped InnerProductSpace Topology

namespace Papers.arxiv_2111_05121

/-! ### 1. Truncation Accuracy of the Two-Level Scheme -/

section TruncationAccuracy

section InnerProductSpaceBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_le_of_inner_unit_le {x : E} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u : E, ‖u‖ = 1 → |⟪x, u⟫_ℝ| ≤ C) : ‖x‖ ≤ C := by
  by_cases hx : x = 0
  · simp [hx, hC]
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set u : E := (‖x‖⁻¹) • x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_cancel₀ hxpos.ne']
    have hxu : ⟪x, u⟫_ℝ = ‖x‖ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div, sq,
        mul_div_cancel_left₀ _ hxpos.ne']
    have hle := h u hu
    rwa [hxu, abs_of_pos hxpos] at hle

private lemma innerSL_iteratedDeriv_eq (u : E) {V : ℝ → E} {a b s : ℝ} {n k : ℕ}
    (hV : ContDiffOn ℝ n V (Set.Icc a b)) (hk : k ≤ n) (hs : s ∈ Set.Ioo a b) :
    iteratedDeriv k (fun t ↦ ⟪u, V t⟫_ℝ) s = ⟪u, iteratedDeriv k V s⟫_ℝ := by
  have hca : ContDiffAt ℝ k V s :=
    ((hV s (Set.Ioo_subset_Icc_self hs)).contDiffAt (Icc_mem_nhds hs.1 hs.2)).of_le
      (by exact_mod_cast hk)
  have hcomp := (innerSL ℝ u).iteratedFDeriv_comp_left hca le_rfl
  rw [iteratedDeriv_eq_iteratedFDeriv,
    show (fun t ↦ ⟪u, V t⟫_ℝ) = (innerSL ℝ u) ∘ V from rfl, hcomp]
  rfl

private lemma abs_innerSL_iteratedDeriv_le {u : E} (hu : ‖u‖ = 1) {V : ℝ → E} {a b s M : ℝ}
    {n k : ℕ} (hV : ContDiffOn ℝ n V (Set.Icc a b)) (hk : k ≤ n) (hs : s ∈ Set.Ioo a b)
    (hM : ‖iteratedDeriv k V s‖ ≤ M) :
    |iteratedDeriv k (fun t ↦ ⟪u, V t⟫_ℝ) s| ≤ M := by
  rw [innerSL_iteratedDeriv_eq u hV hk hs]
  calc |⟪u, iteratedDeriv k V s⟫_ℝ|
      ≤ ‖u‖ * ‖iteratedDeriv k V s‖ := abs_real_inner_le_norm u _
    _ = ‖iteratedDeriv k V s‖ := by rw [hu, one_mul]
    _ ≤ M := hM

private lemma derivWithin_innerSL_eq (u : E) {V : ℝ → E} {a b c : ℝ} (hab : a < b)
    (hV : ContDiffOn ℝ 2 V (Set.Icc a b)) (hc : c ∈ Set.Icc a b) :
    derivWithin (fun t ↦ ⟪u, V t⟫_ℝ) (Set.Icc a b) c =
      ⟪u, derivWithin V (Set.Icc a b) c⟫_ℝ := by
  have hdV : DifferentiableWithinAt ℝ V (Set.Icc a b) c :=
    hV.differentiableOn (by norm_num) c hc
  exact ((innerSL ℝ u).hasFDerivAt.comp_hasDerivWithinAt c hdV.hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Icc hab c hc)

private lemma taylorWithinEval_one_scalar (f : ℝ → ℝ) (s : Set ℝ) (x₀ x : ℝ) :
    taylorWithinEval f 1 s x₀ x = f x₀ + (x - x₀) * derivWithin f s x₀ := by
  simp [taylorWithinEval_succ, iteratedDerivWithin_one]

private lemma abs_diffQuot_sub_derivWithin_Icc_le {f : ℝ → ℝ} {a τ σ M₂ : ℝ} (hτ : 0 < τ)
    (hσ : σ ∈ Set.Icc (0 : ℝ) 1) (hf : ContDiffOn ℝ 2 f (Set.Icc a (a + τ)))
    (hM₂ : ∀ s ∈ Set.Ioo a (a + τ), |iteratedDeriv 2 f s| ≤ M₂) :
    |(f (a + τ) - f a) / τ - derivWithin f (Set.Icc a (a + τ)) (a + σ * τ)| ≤
      (((1 - σ) ^ 2 + σ ^ 2) / 2) * M₂ * τ := by
  have hfact : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
  rcases hσ.1.eq_or_lt with rfl | hσ_pos
  · have hne : a ≠ a + τ := by linarith
    have hu : Set.uIcc a (a + τ) = Set.Icc a (a + τ) := Set.uIcc_of_le (by linarith)
    obtain ⟨ξ, hξ, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne (by rwa [hu])
    rw [hu, taylorWithinEval_one_scalar] at hlag
    simp only [Nat.reduceAdd, hfact] at hlag
    have hξ_mem : ξ ∈ Set.Ioo a (a + τ) := by rwa [Set.uIoo_of_le (by linarith)] at hξ
    have heq : (f (a + τ) - f a) / τ - derivWithin f (Set.Icc a (a + τ)) (a + 0 * τ) =
        iteratedDeriv 2 f ξ * τ / 2 := by
      have hval : f (a + τ) = f a + (a + τ - a) * derivWithin f (Set.Icc a (a + τ)) a +
          iteratedDeriv 2 f ξ * (a + τ - a) ^ 2 / 2 := by linarith
      rw [zero_mul, add_zero, hval]
      field_simp [hτ.ne']
      ring
    rw [heq, abs_div, abs_mul, abs_two, abs_of_pos hτ]
    have hcoeff : (((1 - (0 : ℝ)) ^ 2 + 0 ^ 2) / 2) * M₂ * τ = M₂ * τ / 2 := by ring
    rw [hcoeff]
    have hbound := hM₂ ξ hξ_mem
    nlinarith
  · rcases hσ.2.eq_or_lt with rfl | hσ_lt
    · have hne : a + τ ≠ a := by linarith
      have hu : Set.uIcc (a + τ) a = Set.Icc a (a + τ) := Set.uIcc_of_ge (by linarith)
      obtain ⟨ξ, hξ, hlag⟩ :=
        taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne (by rwa [hu])
      rw [hu, taylorWithinEval_one_scalar] at hlag
      simp only [Nat.reduceAdd, hfact] at hlag
      have hξ_mem : ξ ∈ Set.Ioo a (a + τ) := by rwa [Set.uIoo_of_ge (by linarith)] at hξ
      have heq : (f (a + τ) - f a) / τ - derivWithin f (Set.Icc a (a + τ)) (a + 1 * τ) =
          -(iteratedDeriv 2 f ξ * τ / 2) := by
        have hval : f a = f (a + τ) + (a - (a + τ)) * derivWithin f (Set.Icc a (a + τ)) (a + τ) +
            iteratedDeriv 2 f ξ * (a - (a + τ)) ^ 2 / 2 := by linarith
        rw [one_mul, hval]
        field_simp [hτ.ne']
        ring
      rw [heq, abs_neg, abs_div, abs_mul, abs_two, abs_of_pos hτ]
      have hcoeff : (((1 - (1 : ℝ)) ^ 2 + 1 ^ 2) / 2) * M₂ * τ = M₂ * τ / 2 := by ring
      rw [hcoeff]
      have hbound := hM₂ ξ hξ_mem
      nlinarith
    · set c : ℝ := a + σ * τ
      have hca : a < c := by dsimp [c]; nlinarith
      have hcb : c < a + τ := by dsimp [c]; nlinarith
      have hc_mem : c ∈ Set.Icc a (a + τ) := ⟨hca.le, hcb.le⟩
      have hca_ne : c ≠ a := hca.ne'
      have hcb_ne : c ≠ a + τ := hcb.ne
      have hsub1 : Set.uIcc c (a + τ) ⊆ Set.Icc a (a + τ) :=
        Set.uIcc_subset_Icc hc_mem (Set.right_mem_Icc.mpr (by linarith))
      have hsub2 : Set.uIcc c a ⊆ Set.Icc a (a + τ) :=
        Set.uIcc_subset_Icc hc_mem (Set.left_mem_Icc.mpr (by linarith))
      obtain ⟨ξ₁, hξ₁, hlag₁⟩ :=
        taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hcb_ne (hf.mono hsub1)
      obtain ⟨ξ₂, hξ₂, hlag₂⟩ :=
        taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hca_ne (hf.mono hsub2)
      rw [taylorWithinEval_one_scalar] at hlag₁ hlag₂
      simp only [Nat.reduceAdd, hfact] at hlag₁ hlag₂
      have hdw_eq : ∀ s : Set ℝ, UniqueDiffOn ℝ s → c ∈ s →
          derivWithin f s c = derivWithin f (Set.Icc a (a + τ)) c := by
        intro s hs hcs
        have hd_at : DifferentiableAt ℝ f c :=
          (hf.differentiableOn (by norm_num) c hc_mem).differentiableAt (Icc_mem_nhds hca hcb)
        rw [hd_at.derivWithin (hs c hcs),
          hd_at.derivWithin (uniqueDiffOn_Icc (by linarith) c hc_mem)]
      have hd1 := hdw_eq (Set.uIcc c (a + τ)) (uniqueDiffOn_uIcc hcb_ne) Set.left_mem_uIcc
      have hd2 := hdw_eq (Set.uIcc c a) (uniqueDiffOn_uIcc hca_ne) Set.left_mem_uIcc
      rw [hd1] at hlag₁
      rw [hd2] at hlag₂
      have hξ₁_mem : ξ₁ ∈ Set.Ioo a (a + τ) := by
        have h1 : ξ₁ ∈ Set.Ioo (min c (a + τ)) (max c (a + τ)) := by
          simpa [Set.uIoo] using hξ₁
        exact ⟨lt_of_lt_of_le (lt_min hca (by linarith)) h1.1.le,
          lt_of_lt_of_le h1.2 (max_le hcb.le le_rfl)⟩
      have hξ₂_mem : ξ₂ ∈ Set.Ioo a (a + τ) := by
        have h2 : ξ₂ ∈ Set.Ioo (min c a) (max c a) := by simpa [Set.uIoo] using hξ₂
        exact ⟨lt_of_le_of_lt (le_min hc_mem.1 le_rfl) h2.1,
          lt_of_lt_of_le h2.2 (max_le hcb.le (by linarith))⟩
      have heq : (f (a + τ) - f a) / τ - derivWithin f (Set.Icc a (a + τ)) c =
          (iteratedDeriv 2 f ξ₁ * (1 - σ) ^ 2 - iteratedDeriv 2 f ξ₂ * σ ^ 2) * τ / 2 := by
        have h1 : f (a + τ) = f c + (a + τ - c) * derivWithin f (Set.Icc a (a + τ)) c +
            iteratedDeriv 2 f ξ₁ * (a + τ - c) ^ 2 / 2 := by linarith
        have h2 : f a = f c + (a - c) * derivWithin f (Set.Icc a (a + τ)) c +
            iteratedDeriv 2 f ξ₂ * (a - c) ^ 2 / 2 := by linarith
        rw [h1, h2]
        dsimp [c]
        field_simp [hτ.ne']
        ring
      rw [heq, abs_div, abs_mul, abs_two, abs_of_pos hτ]
      have htri : |iteratedDeriv 2 f ξ₁ * (1 - σ) ^ 2 - iteratedDeriv 2 f ξ₂ * σ ^ 2| ≤
          ((1 - σ) ^ 2 + σ ^ 2) * M₂ := by
        calc |iteratedDeriv 2 f ξ₁ * (1 - σ) ^ 2 - iteratedDeriv 2 f ξ₂ * σ ^ 2|
            ≤ |iteratedDeriv 2 f ξ₁ * (1 - σ) ^ 2| + |iteratedDeriv 2 f ξ₂ * σ ^ 2| :=
              abs_sub _ _
          _ = |iteratedDeriv 2 f ξ₁| * (1 - σ) ^ 2 + |iteratedDeriv 2 f ξ₂| * σ ^ 2 := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (1 - σ)), abs_of_nonneg (sq_nonneg σ)]
          _ ≤ M₂ * (1 - σ) ^ 2 + M₂ * σ ^ 2 := by
              gcongr <;> [exact hM₂ ξ₁ hξ₁_mem; exact hM₂ ξ₂ hξ₂_mem]
          _ = ((1 - σ) ^ 2 + σ ^ 2) * M₂ := by ring
      calc |iteratedDeriv 2 f ξ₁ * (1 - σ) ^ 2 - iteratedDeriv 2 f ξ₂ * σ ^ 2| * τ / 2
          ≤ (((1 - σ) ^ 2 + σ ^ 2) * M₂) * τ / 2 := by gcongr
        _ = (((1 - σ) ^ 2 + σ ^ 2) / 2) * M₂ * τ := by ring

private lemma tendsto_comp_add_Ioo {φ : ℝ → ℝ} {a b τ : ℝ} (hb_eq : b = a + τ)
    (hτ : 0 < τ) (hφ_cont : ContinuousOn φ (Set.Icc a b)) :
    Filter.Tendsto (fun ε : ℝ ↦ φ (a + ε))
      (nhdsWithin 0 (Set.Ioo 0 (τ / 2))) (𝓝 (φ a)) := by
  refine (hφ_cont a (Set.left_mem_Icc.mpr (by rw [hb_eq]; linarith))).tendsto.comp ?_
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hcont : Continuous (fun ε : ℝ ↦ a + ε) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ⟨by linarith [hε.1], by rw [hb_eq]; linarith [hε.2]⟩

private lemma tendsto_comp_sub_Ioo {φ : ℝ → ℝ} {a b τ : ℝ} (hb_eq : b = a + τ)
    (hτ : 0 < τ) (hφ_cont : ContinuousOn φ (Set.Icc a b)) :
    Filter.Tendsto (fun ε : ℝ ↦ φ (b - ε))
      (nhdsWithin 0 (Set.Ioo 0 (τ / 2))) (𝓝 (φ b)) := by
  refine (hφ_cont b (Set.right_mem_Icc.mpr (by rw [hb_eq]; linarith))).tendsto.comp ?_
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hcont : Continuous (fun ε : ℝ ↦ b - ε) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ⟨by rw [hb_eq]; linarith [hε.2], by linarith [hε.1]⟩

/-- Second-order Taylor error bound for `sigmaWeight` in any real inner product space `E` for
`σ ∈ [0, 1]` and `0 ≤ τ`:
`‖sigmaWeight σ (V (n * τ)) (V ((n + 1) * τ)) - V (n * τ + σ * τ)‖ ≤`
`(σ * (1 - σ) / 2) * M₂ * τ ^ 2`. -/
theorem norm_sigmaWeight_sub_eval_le {V : ℝ → E} {σ τ M₂ : ℝ} {n : ℕ}
    (hσ : σ ∈ Set.Icc (0 : ℝ) 1) (hτ : 0 ≤ τ)
    (hV : ContDiffOn ℝ 2 V (Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ)))
    (hM₂ : ∀ s ∈ Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ), ‖iteratedDeriv 2 V s‖ ≤ M₂) :
    ‖sigmaWeight σ (V ((n : ℝ) * τ)) (V (((n + 1 : ℕ) : ℝ) * τ)) - V ((n : ℝ) * τ + σ * τ)‖ ≤
      (σ * (1 - σ) / 2) * M₂ * τ ^ 2 := by
  rcases hτ.eq_or_lt with rfl | hτ_pos
  · simp [sigmaWeight_def]
  have hM₂_nn : 0 ≤ M₂ :=
    (norm_nonneg _).trans (hM₂ ((n : ℝ) * τ) (Set.left_mem_Icc.mpr (by
      rw [Nat.cast_add, Nat.cast_one]; nlinarith)))
  have hσ0 : 0 ≤ σ := hσ.1
  have hσ1 : 0 ≤ 1 - σ := sub_nonneg.mpr hσ.2
  have hcoeff_nn : 0 ≤ (σ * (1 - σ) / 2) * M₂ * τ ^ 2 := by positivity
  refine norm_le_of_inner_unit_le hcoeff_nn fun u hu ↦ ?_
  set a : ℝ := (n : ℝ) * τ
  set b : ℝ := ((n + 1 : ℕ) : ℝ) * τ
  set c : ℝ := a + σ * τ
  have hb_eq : b = a + τ := by dsimp [a, b]; rw [Nat.cast_add, Nat.cast_one]; ring
  set φ : ℝ → ℝ := fun t ↦ ⟪u, V t⟫_ℝ
  have hφ : ContDiffOn ℝ 2 φ (Set.Icc a b) := hV.continuousLinearMap_comp (innerSL ℝ u)
  have hinner : |⟪sigmaWeight σ (V a) (V b) - V c, u⟫_ℝ| =
      |NumericalAnalysis.thetaWeight (2 * σ - 1) (φ a) (φ b) - φ c| := by
    rw [real_inner_comm, inner_sub_right, ← innerSL_apply_apply ℝ u,
      ← innerSL_apply_apply ℝ u, map_sigmaWeight, sigmaWeight_def]
    rfl
  rw [hinner]
  have hθ : (2 * σ - 1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hhalf : (1 - (2 * σ - 1) ^ 2) / 8 = σ * (1 - σ) / 2 := by ring
  have hF_tend : Filter.Tendsto
      (fun ε : ℝ ↦ |NumericalAnalysis.thetaWeight (2 * σ - 1) (φ (a + ε)) (φ (b - ε)) -
        φ (NumericalAnalysis.thetaTime (a + ε) (τ - 2 * ε) (2 * σ - 1) 0)|)
      (nhdsWithin 0 (Set.Ioo 0 (τ / 2)))
      (𝓝 |NumericalAnalysis.thetaWeight (2 * σ - 1) (φ a) (φ b) - φ c|) := by
    have hφ_cont : ContinuousOn φ (Set.Icc a b) := hφ.continuousOn
    have ha_tend := tendsto_comp_add_Ioo hb_eq hτ_pos hφ_cont
    have hb_tend := tendsto_comp_sub_Ioo hb_eq hτ_pos hφ_cont
    have hc_tend : Filter.Tendsto
        (fun ε : ℝ ↦ φ (NumericalAnalysis.thetaTime (a + ε) (τ - 2 * ε) (2 * σ - 1) 0))
        (nhdsWithin 0 (Set.Ioo 0 (τ / 2))) (𝓝 (φ c)) := by
      have hc_mem : c ∈ Set.Icc a b := by
        dsimp [c]; rw [hb_eq]; exact ⟨by nlinarith [hσ.1], by nlinarith [hσ.2]⟩
      refine (hφ_cont c hc_mem).tendsto.comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : Continuous (fun ε : ℝ ↦
            NumericalAnalysis.thetaTime (a + ε) (τ - 2 * ε) (2 * σ - 1) 0) := by
          simp_rw [NumericalAnalysis.thetaTime_def]
          fun_prop
        simpa [NumericalAnalysis.thetaTime_def, c, show (1 + (2 * σ - 1)) / 2 = σ by ring] using
          (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        rw [NumericalAnalysis.thetaTime_def, Nat.cast_zero, zero_mul, add_zero,
          show (1 + (2 * σ - 1)) / 2 = σ by ring, hb_eq]
        exact ⟨by nlinarith [hσ.1, hε.1, hε.2], by nlinarith [hσ.2, hε.1, hε.2]⟩
    have hw_tend : Filter.Tendsto
        (fun ε : ℝ ↦ NumericalAnalysis.thetaWeight (2 * σ - 1) (φ (a + ε)) (φ (b - ε)))
        (nhdsWithin 0 (Set.Ioo 0 (τ / 2)))
        (𝓝 (NumericalAnalysis.thetaWeight (2 * σ - 1) (φ a) (φ b))) := by
      simp_rw [NumericalAnalysis.thetaWeight_def, smul_eq_mul]
      exact (tendsto_const_nhds.mul hb_tend).add (tendsto_const_nhds.mul ha_tend)
    exact (hw_tend.sub hc_tend).abs
  have hG_tend : Filter.Tendsto (fun ε : ℝ ↦ (σ * (1 - σ) / 2) * M₂ * (τ - 2 * ε) ^ 2)
      (nhdsWithin 0 (Set.Ioo 0 (τ / 2))) (𝓝 ((σ * (1 - σ) / 2) * M₂ * τ ^ 2)) := by
    have hcont : Continuous (fun ε : ℝ ↦ (σ * (1 - σ) / 2) * M₂ * (τ - 2 * ε) ^ 2) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have h_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioo 0 (τ / 2)),
      |NumericalAnalysis.thetaWeight (2 * σ - 1) (φ (a + ε)) (φ (b - ε)) -
          φ (NumericalAnalysis.thetaTime (a + ε) (τ - 2 * ε) (2 * σ - 1) 0)| ≤
        (σ * (1 - σ) / 2) * M₂ * (τ - 2 * ε) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hdt_nn : 0 ≤ τ - 2 * ε := by linarith [hε.2]
    have hsub : Set.Icc (a + ε + (0 : ℕ) * (τ - 2 * ε))
        (a + ε + ((0 + 1 : ℕ) : ℝ) * (τ - 2 * ε)) ⊆ Set.Ioo a b := by
      intro s hs
      rw [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul] at hs
      exact ⟨by linarith [hs.1, hε.1], by rw [hb_eq]; linarith [hs.2, hε.1]⟩
    have hφ_sub : ContDiffOn ℝ 2 φ (Set.Icc (a + ε + (0 : ℕ) * (τ - 2 * ε))
        (a + ε + ((0 + 1 : ℕ) : ℝ) * (τ - 2 * ε))) :=
      hφ.mono (hsub.trans Set.Ioo_subset_Icc_self)
    have hM₂_sub : ∀ s ∈ Set.Icc (a + ε + (0 : ℕ) * (τ - 2 * ε))
        (a + ε + ((0 + 1 : ℕ) : ℝ) * (τ - 2 * ε)), |iteratedDeriv 2 φ s| ≤ M₂ := fun s hs ↦
      abs_innerSL_iteratedDeriv_le hu hV le_rfl (hsub hs)
        (hM₂ s (Set.Ioo_subset_Icc_self (hsub hs)))
    have hth := NumericalAnalysis.abs_thetaWeight_sub_eval_le (n := 0) hθ hdt_nn hφ_sub hM₂_sub
    rw [hhalf] at hth
    have hpt1 : a + ε + (0 : ℕ) * (τ - 2 * ε) = a + ε := by ring
    have hpt2 : a + ε + ((0 + 1 : ℕ) : ℝ) * (τ - 2 * ε) = b - ε := by rw [hb_eq]; ring
    rwa [hpt1, hpt2] at hth
  have hne : (nhdsWithin (0 : ℝ) (Set.Ioo 0 (τ / 2))).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo (by positivity : (0 : ℝ) ≠ τ / 2)]; exact ⟨le_rfl, by positivity⟩)
  exact le_of_tendsto_of_tendsto hF_tend hG_tend h_ev

/-- First-order difference-quotient Taylor bound on `[n * τ, (n + 1) * τ]` using `derivWithin`
for any `σ ∈ [0, 1]` and `0 < τ` in a real inner product space `E`. -/
theorem norm_diffQuot_sub_derivWithin_le {V : ℝ → E} {σ τ M₂ : ℝ} {n : ℕ}
    (hσ : σ ∈ Set.Icc (0 : ℝ) 1) (hτ : 0 < τ)
    (hV : ContDiffOn ℝ 2 V (Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ)))
    (hM₂ : ∀ s ∈ Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ), ‖iteratedDeriv 2 V s‖ ≤ M₂) :
    ‖(1 / τ) • (V (((n + 1 : ℕ) : ℝ) * τ) - V ((n : ℝ) * τ)) -
        derivWithin V (Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ)) ((n : ℝ) * τ + σ * τ)‖ ≤
      (((1 - σ) ^ 2 + σ ^ 2) / 2) * M₂ * τ := by
  set a : ℝ := (n : ℝ) * τ
  set b : ℝ := ((n + 1 : ℕ) : ℝ) * τ
  have hb_eq : b = a + τ := by dsimp [a, b]; rw [Nat.cast_add, Nat.cast_one]; ring
  have hM₂_nn : 0 ≤ M₂ :=
    (norm_nonneg _).trans (hM₂ a (Set.left_mem_Icc.mpr (by rw [hb_eq]; linarith)))
  have hcoeff_nn : 0 ≤ (((1 - σ) ^ 2 + σ ^ 2) / 2) * M₂ * τ := by positivity
  refine norm_le_of_inner_unit_le hcoeff_nn fun u hu ↦ ?_
  set φ : ℝ → ℝ := fun t ↦ ⟪u, V t⟫_ℝ
  have hφ : ContDiffOn ℝ 2 φ (Set.Icc a (a + τ)) := by
    rw [← hb_eq]; exact hV.continuousLinearMap_comp (innerSL ℝ u)
  have hc_mem : a + σ * τ ∈ Set.Icc a b := by
    rw [hb_eq]; exact ⟨by nlinarith [hσ.1], by nlinarith [hσ.2]⟩
  have hinner : |⟪(1 / τ) • (V b - V a) - derivWithin V (Set.Icc a b) (a + σ * τ), u⟫_ℝ| =
      |(φ (a + τ) - φ a) / τ - derivWithin φ (Set.Icc a (a + τ)) (a + σ * τ)| := by
    rw [real_inner_comm, inner_sub_right, inner_smul_right, inner_sub_right,
      ← derivWithin_innerSL_eq u (by rw [hb_eq]; linarith) hV hc_mem, hb_eq]
    simp only [φ, one_div, inv_mul_eq_div]
  rw [hinner]
  exact abs_diffQuot_sub_derivWithin_Icc_le hτ hσ hφ fun s hs ↦
    abs_innerSL_iteratedDeriv_le hu hV le_rfl (by rwa [hb_eq])
      (hM₂ s (Set.Ioo_subset_Icc_self (by rwa [hb_eq])))

/-- First-order difference-quotient Taylor bound for `deriv V (n * τ + σ * τ)`, guarded by
`DifferentiableAt ℝ V (n * τ + σ * τ)` at endpoints `σ = 0` or `σ = 1`. -/
theorem norm_diffQuot_sub_deriv_le {V : ℝ → E} {σ τ M₂ : ℝ} {n : ℕ}
    (hσ : σ ∈ Set.Icc (0 : ℝ) 1) (hτ : 0 < τ)
    (hV : ContDiffOn ℝ 2 V (Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ)))
    (hd : DifferentiableAt ℝ V ((n : ℝ) * τ + σ * τ))
    (hM₂ : ∀ s ∈ Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ), ‖iteratedDeriv 2 V s‖ ≤ M₂) :
    ‖(1 / τ) • (V (((n + 1 : ℕ) : ℝ) * τ) - V ((n : ℝ) * τ)) - deriv V ((n : ℝ) * τ + σ * τ)‖ ≤
      (((1 - σ) ^ 2 + σ ^ 2) / 2) * M₂ * τ := by
  have hab : (n : ℝ) * τ < ((n + 1 : ℕ) : ℝ) * τ := by
    rw [Nat.cast_add, Nat.cast_one]; nlinarith
  have hc_mem : (n : ℝ) * τ + σ * τ ∈ Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ) := by
    rw [Nat.cast_add, Nat.cast_one]; exact ⟨by nlinarith [hσ.1], by nlinarith [hσ.2]⟩
  rw [← hd.derivWithin (uniqueDiffOn_Icc hab _ hc_mem)]
  exact norm_diffQuot_sub_derivWithin_le hσ hτ hV hM₂

/-- Interior first-order difference-quotient Taylor bound for `deriv V (n * τ + σ * τ)` when
`σ ∈ (0, 1)`, requiring no separate `DifferentiableAt` guard. -/
theorem norm_diffQuot_sub_deriv_Ioo_le {V : ℝ → E} {σ τ M₂ : ℝ} {n : ℕ}
    (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hτ : 0 < τ)
    (hV : ContDiffOn ℝ 2 V (Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ)))
    (hM₂ : ∀ s ∈ Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ), ‖iteratedDeriv 2 V s‖ ≤ M₂) :
    ‖(1 / τ) • (V (((n + 1 : ℕ) : ℝ) * τ) - V ((n : ℝ) * τ)) - deriv V ((n : ℝ) * τ + σ * τ)‖ ≤
      (((1 - σ) ^ 2 + σ ^ 2) / 2) * M₂ * τ := by
  have hc_Ioo : (n : ℝ) * τ + σ * τ ∈ Set.Ioo ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ) := by
    rw [Nat.cast_add, Nat.cast_one]; exact ⟨by nlinarith [hσ.1], by nlinarith [hσ.2]⟩
  have hd : DifferentiableAt ℝ V ((n : ℝ) * τ + σ * τ) :=
    (hV.differentiableOn (by norm_num) _ (Set.Ioo_subset_Icc_self hc_Ioo)).differentiableAt
      (Icc_mem_nhds hc_Ioo.1 hc_Ioo.2)
  exact norm_diffQuot_sub_deriv_le (Set.Ioo_subset_Icc_self hσ) hτ hV hd hM₂

/-- Second-order Crank–Nicolson difference-quotient truncation bound in any real inner product
space `E` at the midpoint `n * τ + τ / 2`:
`‖(1 / τ) • (V ((n + 1) * τ) - V (n * τ)) - deriv V (n * τ + τ / 2)‖ ≤ (1 / 24) * M₃ * τ ^ 2`. -/
theorem norm_diffQuot_sub_deriv_crankNicolson_le {V : ℝ → E} {τ M₃ : ℝ} {n : ℕ} (hτ : 0 < τ)
    (hV : ContDiffOn ℝ 3 V (Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ)))
    (hM₃ : ∀ s ∈ Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ), ‖iteratedDeriv 3 V s‖ ≤ M₃) :
    ‖(1 / τ) • (V (((n + 1 : ℕ) : ℝ) * τ) - V ((n : ℝ) * τ)) - deriv V ((n : ℝ) * τ + τ / 2)‖ ≤
      (1 / 24 : ℝ) * M₃ * τ ^ 2 := by
  set a : ℝ := (n : ℝ) * τ
  set b : ℝ := ((n + 1 : ℕ) : ℝ) * τ
  set c : ℝ := a + τ / 2
  have hb_eq : b = a + τ := by dsimp [a, b]; rw [Nat.cast_add, Nat.cast_one]; ring
  have hc_Ioo : c ∈ Set.Ioo a b := by dsimp [c]; rw [hb_eq]; exact ⟨by linarith, by linarith⟩
  have hM₃_nn : 0 ≤ M₃ :=
    (norm_nonneg _).trans (hM₃ a (Set.left_mem_Icc.mpr (by rw [hb_eq]; linarith)))
  have hcoeff_nn : 0 ≤ (1 / 24 : ℝ) * M₃ * τ ^ 2 := by positivity
  refine norm_le_of_inner_unit_le hcoeff_nn fun u hu ↦ ?_
  set φ : ℝ → ℝ := fun t ↦ ⟪u, V t⟫_ℝ
  have hφ : ContDiffOn ℝ 3 φ (Set.Icc a b) := hV.continuousLinearMap_comp (innerSL ℝ u)
  have hd_at : DifferentiableAt ℝ V c :=
    (hV.differentiableOn (by norm_num) c (Set.Ioo_subset_Icc_self hc_Ioo)).differentiableAt
      (Icc_mem_nhds hc_Ioo.1 hc_Ioo.2)
  have hderiv_eq : deriv φ c = ⟪u, deriv V c⟫_ℝ :=
    ((innerSL ℝ u).hasFDerivAt.comp_hasDerivAt c hd_at.hasDerivAt).deriv
  have hinner : |⟪(1 / τ) • (V b - V a) - deriv V c, u⟫_ℝ| =
      |(φ b - φ a) / τ - deriv φ c| := by
    rw [real_inner_comm, inner_sub_right, inner_smul_right, inner_sub_right, hderiv_eq]
    simp only [φ, one_div, inv_mul_eq_div]
  rw [hinner]
  have hF_tend : Filter.Tendsto
      (fun ε : ℝ ↦ |(φ (b - ε) - φ (a + ε)) / (τ - 2 * ε) - deriv φ c|)
      (nhdsWithin 0 (Set.Ioo 0 (τ / 2))) (𝓝 |(φ b - φ a) / τ - deriv φ c|) := by
    have hφ_cont : ContinuousOn φ (Set.Icc a b) := hφ.continuousOn
    have ha_tend := tendsto_comp_add_Ioo hb_eq hτ hφ_cont
    have hb_tend := tendsto_comp_sub_Ioo hb_eq hτ hφ_cont
    have hden_tend : Filter.Tendsto (fun ε : ℝ ↦ τ - 2 * ε)
        (nhdsWithin 0 (Set.Ioo 0 (τ / 2))) (𝓝 τ) := by
      have hcont : Continuous (fun ε : ℝ ↦ τ - 2 * ε) := by fun_prop
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact (((hb_tend.sub ha_tend).div hden_tend hτ.ne').sub tendsto_const_nhds).abs
  have hG_tend : Filter.Tendsto (fun ε : ℝ ↦ (1 / 24 : ℝ) * M₃ * (τ - 2 * ε) ^ 2)
      (nhdsWithin 0 (Set.Ioo 0 (τ / 2))) (𝓝 ((1 / 24 : ℝ) * M₃ * τ ^ 2)) := by
    have hcont : Continuous (fun ε : ℝ ↦ (1 / 24 : ℝ) * M₃ * (τ - 2 * ε) ^ 2) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have h_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioo 0 (τ / 2)),
      |(φ (b - ε) - φ (a + ε)) / (τ - 2 * ε) - deriv φ c| ≤
        (1 / 24 : ℝ) * M₃ * (τ - 2 * ε) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hdt_pos : 0 < τ - 2 * ε := by linarith [hε.2]
    have hsub : Set.Icc (a + ε) ((a + ε) + (τ - 2 * ε)) ⊆ Set.Ioo a b := by
      intro s hs
      exact ⟨by linarith [hs.1, hε.1], by rw [hb_eq]; linarith [hs.2, hε.1]⟩
    have hφ_sub : ContDiffOn ℝ 3 φ (Set.Icc (a + ε) ((a + ε) + (τ - 2 * ε))) :=
      hφ.mono (hsub.trans Set.Ioo_subset_Icc_self)
    have hM₃_sub : ∀ s ∈ Set.Icc (a + ε) ((a + ε) + (τ - 2 * ε)), |iteratedDeriv 3 φ s| ≤ M₃ :=
      fun s hs ↦ abs_innerSL_iteratedDeriv_le hu hV le_rfl (hsub hs)
        (hM₃ s (Set.Ioo_subset_Icc_self (hsub hs)))
    have hcn := NumericalAnalysis.abs_diffQuot_sub_deriv_crankNicolson_le hdt_pos hφ_sub hM₃_sub
    have hpt_end : a + ε + (τ - 2 * ε) = b - ε := by rw [hb_eq]; ring
    have hpt_mid : a + ε + (τ - 2 * ε) / 2 = c := by dsimp [c]; ring
    rwa [hpt_end, hpt_mid] at hcn
  have hne : (nhdsWithin (0 : ℝ) (Set.Ioo 0 (τ / 2))).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo (by positivity : (0 : ℝ) ≠ τ / 2)]; exact ⟨le_rfl, by positivity⟩)
  exact le_of_tendsto_of_tendsto hF_tend hG_tend h_ev

end InnerProductSpaceBounds

section SchemeResiduals

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_vectorSchemeResidual_le_of_bounds {m : ℕ}
    (opB opA : DirectSumSpace H m →L[ℝ] DirectSumSpace H m)
    {dV V' wV Vc : DirectSumSpace H m} {e₁ e₂ : ℝ}
    (h1 : ‖dV - V'‖ ≤ e₁) (h2 : ‖wV - Vc‖ ≤ e₂) :
    ‖(opB dV + opA wV) - (opB V' + opA Vc)‖ ≤ ‖opB‖ * e₁ + ‖opA‖ * e₂ := by
  have hsplit : (opB dV + opA wV) - (opB V' + opA Vc) = opB (dV - V') + opA (wV - Vc) := by
    simp only [map_sub]; abel
  calc ‖(opB dV + opA wV) - (opB V' + opA Vc)‖
      = ‖opB (dV - V') + opA (wV - Vc)‖ := by rw [hsplit]
    _ ≤ ‖opB (dV - V')‖ + ‖opA (wV - Vc)‖ := norm_add_le _ _
    _ ≤ ‖opB‖ * ‖dV - V'‖ + ‖opA‖ * ‖wV - Vc‖ := add_le_add (opB.le_opNorm _) (opA.le_opNorm _)
    _ ≤ ‖opB‖ * e₁ + ‖opA‖ * e₂ := by gcongr

/-- Exact linear-in-`τ` Backward Euler (`σ = 1`) truncation residual for the vector two-level
scheme using `derivWithin` on `[n * τ, (n + 1) * τ]`, with zero `blockOpA` truncation error. -/
theorem norm_vectorSchemeResidual_backwardEuler_le (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ)
    {V : ℝ → DirectSumSpace H m} {τ M₂ : ℝ} {n : ℕ} (hτ : 0 < τ)
    (hV : ContDiffOn ℝ 2 V (Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ)))
    (hM₂ : ∀ s ∈ Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ), ‖iteratedDeriv 2 V s‖ ≤ M₂) :
    ‖blockOpB B C m a b ((1 / τ) • (V (((n + 1 : ℕ) : ℝ) * τ) - V ((n : ℝ) * τ))) +
        blockOpA A C m a (sigmaWeight 1 (V ((n : ℝ) * τ)) (V (((n + 1 : ℕ) : ℝ) * τ))) -
        (blockOpB B C m a b
          (derivWithin V (Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ))
            (((n + 1 : ℕ) : ℝ) * τ)) +
          blockOpA A C m a (V (((n + 1 : ℕ) : ℝ) * τ)))‖ ≤
      (1 / 2 : ℝ) * ‖blockOpB B C m a b‖ * M₂ * τ := by
  have hdq := norm_diffQuot_sub_derivWithin_le (σ := 1) ⟨zero_le_one, le_rfl⟩ hτ hV hM₂
  have hpt : (n : ℝ) * τ + 1 * τ = ((n + 1 : ℕ) : ℝ) * τ := by
    rw [Nat.cast_add, Nat.cast_one]; ring
  rw [hpt] at hdq
  have hcoeff : (((1 - (1 : ℝ)) ^ 2 + 1 ^ 2) / 2) * M₂ * τ = (1 / 2 : ℝ) * M₂ * τ := by ring
  rw [hcoeff] at hdq
  have hsw : ‖sigmaWeight 1 (V ((n : ℝ) * τ)) (V (((n + 1 : ℕ) : ℝ) * τ)) -
      V (((n + 1 : ℕ) : ℝ) * τ)‖ ≤ 0 := by rw [sigmaWeight_one, sub_self, norm_zero]
  have hres := norm_vectorSchemeResidual_le_of_bounds (blockOpB B C m a b) (blockOpA A C m a)
    hdq hsw
  linarith

/-- Exact linear-in-`τ` Backward Euler (`σ = 1`) truncation residual for `deriv` at
`((n + 1) * τ)`, guarded by `DifferentiableAt ℝ V (((n + 1 : ℕ) : ℝ) * τ)`. -/
theorem norm_vectorSchemeResidual_backwardEuler_deriv_le
    (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ)
    {V : ℝ → DirectSumSpace H m} {τ M₂ : ℝ} {n : ℕ} (hτ : 0 < τ)
    (hV : ContDiffOn ℝ 2 V (Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ)))
    (hd : DifferentiableAt ℝ V (((n + 1 : ℕ) : ℝ) * τ))
    (hM₂ : ∀ s ∈ Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ), ‖iteratedDeriv 2 V s‖ ≤ M₂) :
    ‖blockOpB B C m a b ((1 / τ) • (V (((n + 1 : ℕ) : ℝ) * τ) - V ((n : ℝ) * τ))) +
        blockOpA A C m a (sigmaWeight 1 (V ((n : ℝ) * τ)) (V (((n + 1 : ℕ) : ℝ) * τ))) -
        (blockOpB B C m a b (deriv V (((n + 1 : ℕ) : ℝ) * τ)) +
          blockOpA A C m a (V (((n + 1 : ℕ) : ℝ) * τ)))‖ ≤
      (1 / 2 : ℝ) * ‖blockOpB B C m a b‖ * M₂ * τ := by
  have hab : (n : ℝ) * τ < ((n + 1 : ℕ) : ℝ) * τ := by
    rw [Nat.cast_add, Nat.cast_one]; nlinarith
  have hmem : ((n + 1 : ℕ) : ℝ) * τ ∈ Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ) :=
    Set.right_mem_Icc.mpr hab.le
  rw [← hd.derivWithin (uniqueDiffOn_Icc hab _ hmem)]
  exact norm_vectorSchemeResidual_backwardEuler_le B C A m a b hτ hV hM₂

/-- First-order truncation residual bound for the vector two-level scheme with weight
`σ ∈ (0, 1]` using `derivWithin` on `[n * τ, (n + 1) * τ]`, valid for every `τ > 0`. -/
theorem norm_vectorSchemeResidual_order1_le (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ)
    {V : ℝ → DirectSumSpace H m} {σ τ M₂ : ℝ} {n : ℕ}
    (hσ : σ ∈ Set.Ioc (0 : ℝ) 1) (hτ : 0 < τ)
    (hV : ContDiffOn ℝ 2 V (Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ)))
    (hM₂ : ∀ s ∈ Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ), ‖iteratedDeriv 2 V s‖ ≤ M₂) :
    ‖blockOpB B C m a b ((1 / τ) • (V (((n + 1 : ℕ) : ℝ) * τ) - V ((n : ℝ) * τ))) +
        blockOpA A C m a (sigmaWeight σ (V ((n : ℝ) * τ)) (V (((n + 1 : ℕ) : ℝ) * τ))) -
        (blockOpB B C m a b
          (derivWithin V (Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ))
            ((n : ℝ) * τ + σ * τ)) +
          blockOpA A C m a (V ((n : ℝ) * τ + σ * τ)))‖ ≤
      (((1 - σ) ^ 2 + σ ^ 2) / 2 * ‖blockOpB B C m a b‖ * M₂) * τ +
        (σ * (1 - σ) / 2 * ‖blockOpA A C m a‖ * M₂) * τ ^ 2 := by
  have hσ_Icc : σ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hσ
  have hdq := norm_diffQuot_sub_derivWithin_le hσ_Icc hτ hV hM₂
  have hsw := norm_sigmaWeight_sub_eval_le hσ_Icc hτ.le hV hM₂
  have hres := norm_vectorSchemeResidual_le_of_bounds
    (blockOpB B C m a b) (blockOpA A C m a) hdq hsw
  linarith

/-- First-order truncation residual bound for the vector two-level scheme with weight
`σ ∈ (0, 1]` using `deriv V (n * τ + σ * τ)` (guarded by `DifferentiableAt` at the endpoint). -/
theorem norm_vectorSchemeResidual_order1_deriv_le (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ)
    {V : ℝ → DirectSumSpace H m} {σ τ M₂ : ℝ} {n : ℕ}
    (hσ : σ ∈ Set.Ioc (0 : ℝ) 1) (hτ : 0 < τ)
    (hV : ContDiffOn ℝ 2 V (Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ)))
    (hd : DifferentiableAt ℝ V ((n : ℝ) * τ + σ * τ))
    (hM₂ : ∀ s ∈ Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ), ‖iteratedDeriv 2 V s‖ ≤ M₂) :
    ‖blockOpB B C m a b ((1 / τ) • (V (((n + 1 : ℕ) : ℝ) * τ) - V ((n : ℝ) * τ))) +
        blockOpA A C m a (sigmaWeight σ (V ((n : ℝ) * τ)) (V (((n + 1 : ℕ) : ℝ) * τ))) -
        (blockOpB B C m a b (deriv V ((n : ℝ) * τ + σ * τ)) +
          blockOpA A C m a (V ((n : ℝ) * τ + σ * τ)))‖ ≤
      (((1 - σ) ^ 2 + σ ^ 2) / 2 * ‖blockOpB B C m a b‖ * M₂) * τ +
        (σ * (1 - σ) / 2 * ‖blockOpA A C m a‖ * M₂) * τ ^ 2 := by
  have hab : (n : ℝ) * τ < ((n + 1 : ℕ) : ℝ) * τ := by
    rw [Nat.cast_add, Nat.cast_one]; nlinarith
  have hc_mem : (n : ℝ) * τ + σ * τ ∈ Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ) := by
    rw [Nat.cast_add, Nat.cast_one]; exact ⟨by nlinarith [hσ.1], by nlinarith [hσ.2]⟩
  rw [← hd.derivWithin (uniqueDiffOn_Icc hab _ hc_mem)]
  exact norm_vectorSchemeResidual_order1_le B C A m a b hσ hτ hV hM₂

/-- Linear-in-`τ` first-order truncation residual bound for `σ ∈ (0, 1]` under a step-size
cap `τ ≤ τ₀`. -/
theorem norm_vectorSchemeResidual_linear_le (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ)
    {V : ℝ → DirectSumSpace H m} {σ τ τ₀ M₂ : ℝ} {n : ℕ}
    (hσ : σ ∈ Set.Ioc (0 : ℝ) 1) (hτ : 0 < τ) (hτ_le : τ ≤ τ₀)
    (hV : ContDiffOn ℝ 2 V (Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ)))
    (hd : DifferentiableAt ℝ V ((n : ℝ) * τ + σ * τ))
    (hM₂ : ∀ s ∈ Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ), ‖iteratedDeriv 2 V s‖ ≤ M₂) :
    ‖blockOpB B C m a b ((1 / τ) • (V (((n + 1 : ℕ) : ℝ) * τ) - V ((n : ℝ) * τ))) +
        blockOpA A C m a (sigmaWeight σ (V ((n : ℝ) * τ)) (V (((n + 1 : ℕ) : ℝ) * τ))) -
        (blockOpB B C m a b (deriv V ((n : ℝ) * τ + σ * τ)) +
          blockOpA A C m a (V ((n : ℝ) * τ + σ * τ)))‖ ≤
      ((1 / 2 : ℝ) * ‖blockOpB B C m a b‖ * M₂ +
        (1 / 8 : ℝ) * ‖blockOpA A C m a‖ * M₂ * τ₀) * τ := by
  have hord := norm_vectorSchemeResidual_order1_deriv_le B C A m a b hσ hτ hV hd hM₂
  have hM₂_nn : 0 ≤ M₂ :=
    (norm_nonneg _).trans (hM₂ ((n : ℝ) * τ) (Set.left_mem_Icc.mpr (by
      rw [Nat.cast_add, Nat.cast_one]; nlinarith)))
  have hB_coeff : ((1 - σ) ^ 2 + σ ^ 2) / 2 ≤ 1 / 2 := by
    nlinarith [hσ.1, hσ.2, mul_nonneg hσ.1.le (sub_nonneg.mpr hσ.2)]
  have hA_coeff : σ * (1 - σ) / 2 ≤ 1 / 8 := by nlinarith [sq_nonneg (σ - 1 / 2)]
  have hτ_sq : τ ^ 2 ≤ τ₀ * τ := by rw [sq]; exact mul_le_mul_of_nonneg_right hτ_le hτ.le
  have h1 : (((1 - σ) ^ 2 + σ ^ 2) / 2 * ‖blockOpB B C m a b‖ * M₂) * τ ≤
      ((1 / 2 : ℝ) * ‖blockOpB B C m a b‖ * M₂) * τ := by gcongr
  have h2 : (σ * (1 - σ) / 2 * ‖blockOpA A C m a‖ * M₂) * τ ^ 2 ≤
      ((1 / 8 : ℝ) * ‖blockOpA A C m a‖ * M₂) * (τ₀ * τ) := by
    refine mul_le_mul (by gcongr) hτ_sq (sq_nonneg τ) (by positivity)
  linarith

/-- Second-order Crank–Nicolson (`σ = 1 / 2`) truncation residual bound `O(τ ^ 2)` for the
vector two-level scheme at `t_{n + 1/2} = n * τ + τ / 2`. -/
theorem norm_vectorSchemeResidual_crankNicolson_le (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ)
    {V : ℝ → DirectSumSpace H m} {τ M₂ M₃ : ℝ} {n : ℕ} (hτ : 0 < τ)
    (hV : ContDiffOn ℝ 3 V (Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ)))
    (hM₂ : ∀ s ∈ Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ), ‖iteratedDeriv 2 V s‖ ≤ M₂)
    (hM₃ : ∀ s ∈ Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ), ‖iteratedDeriv 3 V s‖ ≤ M₃) :
    ‖blockOpB B C m a b ((1 / τ) • (V (((n + 1 : ℕ) : ℝ) * τ) - V ((n : ℝ) * τ))) +
        blockOpA A C m a (sigmaWeight (1 / 2 : ℝ) (V ((n : ℝ) * τ)) (V (((n + 1 : ℕ) : ℝ) * τ))) -
        (blockOpB B C m a b (deriv V ((n : ℝ) * τ + τ / 2)) +
          blockOpA A C m a (V ((n : ℝ) * τ + τ / 2)))‖ ≤
      ((1 / 24 : ℝ) * ‖blockOpB B C m a b‖ * M₃ + (1 / 8 : ℝ) * ‖blockOpA A C m a‖ * M₂) *
        τ ^ 2 := by
  have hdq := norm_diffQuot_sub_deriv_crankNicolson_le hτ hV hM₃
  have hsw := norm_sigmaWeight_sub_eval_le (σ := 1 / 2) ⟨by norm_num, by norm_num⟩ hτ.le
    (hV.of_le (by norm_num)) hM₂
  have hpt : (n : ℝ) * τ + (1 / 2 : ℝ) * τ = (n : ℝ) * τ + τ / 2 := by ring
  have hcoeff : (1 / 2 : ℝ) * (1 - 1 / 2) / 2 = (1 / 8 : ℝ) := by norm_num
  rw [hpt, hcoeff] at hsw
  have hres := norm_vectorSchemeResidual_le_of_bounds
    (blockOpB B C m a b) (blockOpA A C m a) hdq hsw
  linarith

/-- Exact linear-in-`τ` Backward Euler (`σ = 1`) scheme truncation residual relative to
`blockVec m (f ((n + 1) * τ)) 0` along a half-line solution `IsVectorCauchySol`, requiring no
step-size upper bound `τ ≤ τ₀`. -/
theorem norm_vectorSchemeResidual_sub_rhs_backwardEuler_le
    {B C A : H →L[ℝ] H} {m : ℕ} {a b : Fin m → ℝ} {f : ℝ → H} {u₀ : H}
    {V : ℝ → DirectSumSpace H m} (hsol : IsVectorCauchySol B C A m a b f u₀ V)
    {τ M₂ : ℝ} {n : ℕ} (hτ : 0 < τ)
    (hV : ContDiffOn ℝ 2 V (Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ)))
    (hM₂ : ∀ s ∈ Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ), ‖iteratedDeriv 2 V s‖ ≤ M₂) :
    ‖blockOpB B C m a b ((1 / τ) • (V (((n + 1 : ℕ) : ℝ) * τ) - V ((n : ℝ) * τ))) +
        blockOpA A C m a (sigmaWeight 1 (V ((n : ℝ) * τ)) (V (((n + 1 : ℕ) : ℝ) * τ))) -
        blockVec m (f (((n + 1 : ℕ) : ℝ) * τ)) 0‖ ≤
      (1 / 2 : ℝ) * ‖blockOpB B C m a b‖ * M₂ * τ := by
  rw [isVectorCauchySol_iff] at hsol
  have ht_pos : 0 < ((n + 1 : ℕ) : ℝ) * τ := by positivity
  have hd : DifferentiableAt ℝ V (((n + 1 : ℕ) : ℝ) * τ) :=
    (hsol.1 (((n + 1 : ℕ) : ℝ) * τ) ht_pos.le).differentiableAt (Ici_mem_nhds ht_pos)
  have heq : blockOpB B C m a b (deriv V (((n + 1 : ℕ) : ℝ) * τ)) +
      blockOpA A C m a (V (((n + 1 : ℕ) : ℝ) * τ)) = blockVec m (f (((n + 1 : ℕ) : ℝ) * τ)) 0 := by
    rw [← hd.derivWithin (uniqueDiffOn_Ici 0 _ ht_pos.le)]
    exact hsol.2.2.2 _ ht_pos
  rw [← heq]
  exact norm_vectorSchemeResidual_backwardEuler_deriv_le B C A m a b hτ hV hd hM₂

/-- First-order scheme truncation residual relative to `blockVec m (f (n * τ + σ * τ)) 0` along
a half-line solution `IsVectorCauchySol`. -/
theorem norm_vectorSchemeResidual_sub_rhs_order1_le {B C A : H →L[ℝ] H} {m : ℕ}
    {a b : Fin m → ℝ} {f : ℝ → H} {u₀ : H} {V : ℝ → DirectSumSpace H m}
    (hsol : IsVectorCauchySol B C A m a b f u₀ V) {σ τ τ₀ M₂ : ℝ} {n : ℕ}
    (hσ : σ ∈ Set.Ioc (0 : ℝ) 1) (hτ : 0 < τ) (hτ_le : τ ≤ τ₀)
    (hV : ContDiffOn ℝ 2 V (Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ)))
    (hM₂ : ∀ s ∈ Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ), ‖iteratedDeriv 2 V s‖ ≤ M₂) :
    ‖blockOpB B C m a b ((1 / τ) • (V (((n + 1 : ℕ) : ℝ) * τ) - V ((n : ℝ) * τ))) +
        blockOpA A C m a (sigmaWeight σ (V ((n : ℝ) * τ)) (V (((n + 1 : ℕ) : ℝ) * τ))) -
        blockVec m (f ((n : ℝ) * τ + σ * τ)) 0‖ ≤
      ((1 / 2 : ℝ) * ‖blockOpB B C m a b‖ * M₂ +
        (1 / 8 : ℝ) * ‖blockOpA A C m a‖ * M₂ * τ₀) * τ := by
  rw [isVectorCauchySol_iff] at hsol
  have hσ_pos : 0 < σ := hσ.1
  have ht_pos : 0 < (n : ℝ) * τ + σ * τ := by positivity
  have hd : DifferentiableAt ℝ V ((n : ℝ) * τ + σ * τ) :=
    (hsol.1 ((n : ℝ) * τ + σ * τ) ht_pos.le).differentiableAt (Ici_mem_nhds ht_pos)
  have heq : blockOpB B C m a b (deriv V ((n : ℝ) * τ + σ * τ)) +
      blockOpA A C m a (V ((n : ℝ) * τ + σ * τ)) = blockVec m (f ((n : ℝ) * τ + σ * τ)) 0 := by
    rw [← hd.derivWithin (uniqueDiffOn_Ici 0 _ ht_pos.le)]
    exact hsol.2.2.2 _ ht_pos
  rw [← heq]
  exact norm_vectorSchemeResidual_linear_le B C A m a b hσ hτ hτ_le hV hd hM₂

/-- Second-order Crank–Nicolson (`σ = 1 / 2`) scheme truncation residual relative to
`blockVec m (f (n * τ + τ / 2)) 0` along a half-line solution `IsVectorCauchySol`. -/
theorem norm_vectorSchemeResidual_sub_rhs_cn_le {B C A : H →L[ℝ] H} {m : ℕ}
    {a b : Fin m → ℝ} {f : ℝ → H} {u₀ : H} {V : ℝ → DirectSumSpace H m}
    (hsol : IsVectorCauchySol B C A m a b f u₀ V) {τ M₂ M₃ : ℝ} {n : ℕ} (hτ : 0 < τ)
    (hV : ContDiffOn ℝ 3 V (Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ)))
    (hM₂ : ∀ s ∈ Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ), ‖iteratedDeriv 2 V s‖ ≤ M₂)
    (hM₃ : ∀ s ∈ Set.Icc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ), ‖iteratedDeriv 3 V s‖ ≤ M₃) :
    ‖blockOpB B C m a b ((1 / τ) • (V (((n + 1 : ℕ) : ℝ) * τ) - V ((n : ℝ) * τ))) +
        blockOpA A C m a (sigmaWeight (1 / 2 : ℝ) (V ((n : ℝ) * τ)) (V (((n + 1 : ℕ) : ℝ) * τ))) -
        blockVec m (f ((n : ℝ) * τ + τ / 2)) 0‖ ≤
      ((1 / 24 : ℝ) * ‖blockOpB B C m a b‖ * M₃ + (1 / 8 : ℝ) * ‖blockOpA A C m a‖ * M₂) *
        τ ^ 2 := by
  rw [isVectorCauchySol_iff] at hsol
  have ht_pos : 0 < (n : ℝ) * τ + τ / 2 := by positivity
  have hd : DifferentiableAt ℝ V ((n : ℝ) * τ + τ / 2) :=
    (hsol.1 ((n : ℝ) * τ + τ / 2) ht_pos.le).differentiableAt (Ici_mem_nhds ht_pos)
  have heq : blockOpB B C m a b (deriv V ((n : ℝ) * τ + τ / 2)) +
      blockOpA A C m a (V ((n : ℝ) * τ + τ / 2)) = blockVec m (f ((n : ℝ) * τ + τ / 2)) 0 := by
    rw [← hd.derivWithin (uniqueDiffOn_Ici 0 _ ht_pos.le)]
    exact hsol.2.2.2 _ ht_pos
  rw [← heq]
  exact norm_vectorSchemeResidual_crankNicolson_le B C A m a b hτ hV hM₂ hM₃

end SchemeResiduals

end TruncationAccuracy

/-! ### 2. Unconditional Stability of the Vector Two-Level Scheme -/

section StabilityEstimates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma two_mul_tau_inner_add_deformedNorm_sq_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {opB opA : E →L[ℝ] E} {σ τ : ℝ}
    {yCur yNext rhs : E} (hσ : 1 / 2 ≤ σ) (hτ : 0 < τ) (hA : 0 ≤ opA)
    (heq : opB ((1 / τ) • (yNext - yCur)) + opA (sigmaWeight σ yCur yNext) = rhs) :
    2 * τ * ⟪opB ((1 / τ) • (yNext - yCur)), (1 / τ) • (yNext - yCur)⟫_ℝ +
        (opA.deformedNorm yNext ^ 2 - opA.deformedNorm yCur ^ 2) ≤
      2 * τ * ⟪rhs, (1 / τ) • (yNext - yCur)⟫_ℝ := by
  set W : E := yNext - yCur
  set dY : E := (1 / τ) • W
  have hW_eq : (2 : ℝ) • W = (2 * τ) • dY := by
    dsimp only [dY]
    rw [smul_smul]
    have hcoeff : (2 * τ) * (1 / τ) = 2 := by field_simp [hτ.ne']
    rw [hcoeff]
  have hpair := congrArg (fun v ↦ ⟪v, (2 : ℝ) • W⟫_ℝ) heq
  rw [inner_add_left] at hpair
  have hB_term : ⟪opB dY, (2 : ℝ) • W⟫_ℝ = 2 * τ * ⟪opB dY, dY⟫_ℝ := by
    rw [hW_eq, real_inner_smul_right]
  have hR_term : ⟪rhs, (2 : ℝ) • W⟫_ℝ = 2 * τ * ⟪rhs, dY⟫_ℝ := by
    rw [hW_eq, real_inner_smul_right]
  have hnorm_eq : ∀ z : E, ‖CFC.sqrt opA z‖ ^ 2 = opA.deformedNorm z ^ 2 := by
    intro z
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.inner_apply_eq_inner_cfcSqrt hA,
      real_inner_comm, deformedNorm_sq_eq_inner hA]
  have hA_term : ⟪opA (sigmaWeight σ yCur yNext), (2 : ℝ) • W⟫_ℝ =
      (opA.deformedNorm yNext ^ 2 - opA.deformedNorm yCur ^ 2) +
        2 * (σ - 1 / 2) * ‖CFC.sqrt opA yNext - CFC.sqrt opA yCur‖ ^ 2 := by
    rw [real_inner_smul_right, real_inner_comm, ContinuousLinearMap.inner_apply_eq_inner_cfcSqrt hA]
    change 2 * ⟪CFC.sqrt opA (yNext - yCur), CFC.sqrt opA (sigmaWeight σ yCur yNext)⟫_ℝ = _
    rw [map_sub, map_sigmaWeight, inner_sub_sigmaWeight, hnorm_eq yNext, hnorm_eq yCur]
    ring
  rw [hB_term, hA_term, hR_term] at hpair
  have hdiss : 0 ≤ 2 * (σ - 1 / 2) * ‖CFC.sqrt opA yNext - CFC.sqrt opA yCur‖ ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hσ)) (sq_nonneg _)
  linarith

/-- Discrete energy inequality for the vector two-level scheme when `1 / 2 ≤ σ` and `0 < τ`. -/
theorem two_mul_tau_inner_blockOpB_add_deformedNorm_sq_sub_le
    {B C A : H →L[ℝ] H} {νA νC : ℝ} {m : ℕ} {a b : Fin m → ℝ} {σ τ : ℝ}
    {fσ : ℕ → H} {u₀ : H} {Y : ℕ → DirectSumSpace H m}
    (hsch : IsVectorTwoLevelScheme B C A m a b σ τ fσ u₀ Y) (hσ : 1 / 2 ≤ σ) (hτ : 0 < τ)
    (hA : IsCoerciveSelfAdjoint A νA) (hC : IsCoerciveSelfAdjoint C νC) (ha : ∀ i, 0 < a i)
    (n : ℕ) :
    2 * τ * ⟪blockOpB B C m a b ((1 / τ) • (Y (n + 1) - Y n)), (1 / τ) • (Y (n + 1) - Y n)⟫_ℝ +
        ((blockOpA A C m a).deformedNorm (Y (n + 1)) ^ 2 -
          (blockOpA A C m a).deformedNorm (Y n) ^ 2) ≤
      2 * τ * ⟪blockVec m (fσ n) 0, (1 / τ) • (Y (n + 1) - Y n)⟫_ℝ := by
  obtain ⟨ν, _, hAblk_coer⟩ := isCoerciveSelfAdjoint_blockOpA hA hC ha
  rw [isVectorTwoLevelScheme_iff] at hsch
  exact two_mul_tau_inner_add_deformedNorm_sq_sub_le hσ hτ hAblk_coer.nonneg (hsch.2 n)

/-- One-step energy stability inequality for the vector two-level scheme when `1 / 2 ≤ σ` and
`0 < τ`. -/
theorem blockOpA_deformedNorm_sq_sub_le
    {B C A : H →L[ℝ] H} {νA νB νC : ℝ} {m : ℕ} {a b : Fin m → ℝ} {σ τ : ℝ}
    {fσ : ℕ → H} {u₀ : H} {Y : ℕ → DirectSumSpace H m}
    (hsch : IsVectorTwoLevelScheme B C A m a b σ τ fσ u₀ Y) (hσ : 1 / 2 ≤ σ) (hτ : 0 < τ)
    (hA : IsCoerciveSelfAdjoint A νA) (hB : IsCoerciveSelfAdjoint B νB)
    (hC : IsCoerciveSelfAdjoint C νC) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (n : ℕ) :
    (blockOpA A C m a).deformedNorm (Y (n + 1)) ^ 2 - (blockOpA A C m a).deformedNorm (Y n) ^ 2 ≤
      (1 / 2 : ℝ) * τ * (Ring.inverse B).deformedNorm (fσ n) ^ 2 := by
  have henergy := two_mul_tau_inner_blockOpB_add_deformedNorm_sq_sub_le hsch hσ hτ hA hC ha n
  set dY : DirectSumSpace H m := (1 / τ) • (Y (n + 1) - Y n)
  have hB_ge : ⟪B dY.fst, dY.fst⟫_ℝ ≤ ⟪blockOpB B C m a b dY, dY⟫_ℝ :=
    inner_blockOpB_ge_inner_B hC.nonneg (fun i ↦ div_nonneg (ha i).le (hb i).le) dY
  have hpair : ⟪blockVec m (fσ n) 0, dY⟫_ℝ = ⟪fσ n, dY.fst⟫_ℝ := by
    have hdY : dY = blockVec m dY.fst (fun i ↦ dY.snd i) := by
      rw [blockVec_def]
      exact WithLp.ofLp_injective 2 <| Prod.ext rfl (WithLp.ofLp_injective 2 rfl)
    conv_lhs => rw [hdY, inner_blockVec]
    simp
  have hyoung := inner_le_inner_add_quarter_deformedNorm_inv hB (fσ n) dY.fst
  rw [hpair] at henergy
  nlinarith

/-- Unconditional a priori stability estimate for the vector two-level scheme when `1 / 2 ≤ σ` and
`0 < τ`. -/
theorem blockOpA_deformedNorm_sq_le_of_isVectorTwoLevelScheme
    {B C A : H →L[ℝ] H} {νA νB νC : ℝ} {m : ℕ} {a b : Fin m → ℝ} {σ τ : ℝ}
    {fσ : ℕ → H} {u₀ : H} {Y : ℕ → DirectSumSpace H m}
    (hsch : IsVectorTwoLevelScheme B C A m a b σ τ fσ u₀ Y) (hσ : 1 / 2 ≤ σ) (hτ : 0 < τ)
    (hA : IsCoerciveSelfAdjoint A νA) (hB : IsCoerciveSelfAdjoint B νB)
    (hC : IsCoerciveSelfAdjoint C νC) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (n : ℕ) :
    (blockOpA A C m a).deformedNorm (Y (n + 1)) ^ 2 ≤
      A.deformedNorm u₀ ^ 2 +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range (n + 1), τ * (Ring.inverse B).deformedNorm (fσ k) ^ 2 := by
  have hsum : ∑ k ∈ Finset.range (n + 1),
      ((blockOpA A C m a).deformedNorm (Y (k + 1)) ^ 2 -
        (blockOpA A C m a).deformedNorm (Y k) ^ 2) ≤
      ∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) * τ * (Ring.inverse B).deformedNorm (fσ k) ^ 2 :=
    Finset.sum_le_sum fun k _ ↦
      blockOpA_deformedNorm_sq_sub_le hsch hσ hτ hA hB hC ha hb k
  rw [Finset.sum_range_sub (fun k ↦ (blockOpA A C m a).deformedNorm (Y k) ^ 2)] at hsum
  have hY0 : (blockOpA A C m a).deformedNorm (Y 0) ^ 2 = A.deformedNorm u₀ ^ 2 := by
    rw [isVectorTwoLevelScheme_iff] at hsch
    rw [hsch.1, blockOpA_deformedNorm_sq_eq hA.nonneg hC.nonneg (fun i ↦ (ha i).le)]
    simp [ContinuousLinearMap.deformedNorm_zero]
  have hrhs : ∑ k ∈ Finset.range (n + 1),
      (1 / 2 : ℝ) * τ * (Ring.inverse B).deformedNorm (fσ k) ^ 2 =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range (n + 1), τ * (Ring.inverse B).deformedNorm (fσ k) ^ 2 := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hY0, hrhs] at hsum
  linarith

end StabilityEstimates

/-! ### 3. Componentwise Equivalence and Stability Estimate -/

section ComponentwiseEquivalence

section BlockVecAlgebra

variable {H : Type*} [NormedAddCommGroup H]

/-- Addition on `DirectSumSpace H m` acts componentwise on `blockVec`. -/
theorem blockVec_add (m : ℕ) (v₁ v₂ : H) (vAux₁ vAux₂ : Fin m → H) :
    blockVec m v₁ vAux₁ + blockVec m v₂ vAux₂ = blockVec m (v₁ + v₂) (vAux₁ + vAux₂) := by
  rw [blockVec_def, blockVec_def, blockVec_def]
  exact WithLp.ofLp_injective 2 <| Prod.ext rfl rfl

/-- Subtraction on `DirectSumSpace H m` acts componentwise on `blockVec`. -/
theorem blockVec_sub (m : ℕ) (v₁ v₂ : H) (vAux₁ vAux₂ : Fin m → H) :
    blockVec m v₁ vAux₁ - blockVec m v₂ vAux₂ = blockVec m (v₁ - v₂) (vAux₁ - vAux₂) := by
  rw [blockVec_def, blockVec_def, blockVec_def]
  exact WithLp.ofLp_injective 2 <| Prod.ext rfl rfl

/-- Scalar multiplication on `DirectSumSpace H m` acts componentwise on `blockVec`. -/
theorem blockVec_smul [NormedSpace ℝ H] (m : ℕ) (c : ℝ) (v : H) (vAux : Fin m → H) :
    c • blockVec m v vAux = blockVec m (c • v) (c • vAux) := by
  rw [blockVec_def, blockVec_def]
  exact WithLp.ofLp_injective 2 <| Prod.ext rfl rfl

/-- `sigmaWeight` commutes componentwise with `blockVec`. -/
theorem sigmaWeight_blockVec [NormedSpace ℝ H] (m : ℕ) (σ : ℝ) (v₁ v₂ : H)
    (vAux₁ vAux₂ : Fin m → H) :
    sigmaWeight σ (blockVec m v₁ vAux₁) (blockVec m v₂ vAux₂) =
      blockVec m (sigmaWeight σ v₁ v₂) (fun i ↦ sigmaWeight σ (vAux₁ i) (vAux₂ i)) := by
  rw [sigmaWeight_eq, blockVec_smul, blockVec_smul, blockVec_add]
  congr 1
  · exact (sigmaWeight_eq σ v₁ v₂).symm
  · ext i; exact (sigmaWeight_eq σ (vAux₁ i) (vAux₂ i)).symm

end BlockVecAlgebra

section EquivalenceAndStability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma blockOp_step_fst (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ) (σ τ : ℝ)
    (y_cur y_next : H) (yAux_cur yAux_next : Fin m → H) :
    (blockOpB B C m a b ((1 / τ) • (blockVec m y_next yAux_next - blockVec m y_cur yAux_cur)) +
        blockOpA A C m a
          (sigmaWeight σ (blockVec m y_cur yAux_cur) (blockVec m y_next yAux_next))).fst =
      (B + ∑ i : Fin m, (a i / b i) • C) ((1 / τ) • (y_next - y_cur)) -
        (∑ i : Fin m, (a i / b i) • C ((1 / τ) • (yAux_next i - yAux_cur i))) +
        A (sigmaWeight σ y_cur y_next) := by
  rw [blockVec_sub, blockVec_smul, sigmaWeight_blockVec, WithLp.add_fst,
    blockOpB_fst_eq, blockOpA_fst, blockVec_fst, blockVec_fst]
  simp only [blockVec_snd_apply, Pi.smul_apply, Pi.sub_apply]

private lemma blockOp_step_snd (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ) (σ τ : ℝ)
    (y_cur y_next : H) (yAux_cur yAux_next : Fin m → H) {i : Fin m} (hb : b i ≠ 0) :
    (blockOpB B C m a b ((1 / τ) • (blockVec m y_next yAux_next - blockVec m y_cur yAux_cur)) +
        blockOpA A C m a
          (sigmaWeight σ (blockVec m y_cur yAux_cur) (blockVec m y_next yAux_next))).snd i =
      (a i / b i) • C ((1 / τ) • (yAux_next i - yAux_cur i) +
        b i • sigmaWeight σ (yAux_cur i) (yAux_next i) - (1 / τ) • (y_next - y_cur)) := by
  rw [blockVec_sub, blockVec_smul, sigmaWeight_blockVec, WithLp.add_snd, PiLp.add_apply,
    blockOpB_snd_eq, blockOpA_snd_apply, blockVec_fst, blockVec_snd_apply, blockVec_snd_apply]
  simp only [Pi.smul_apply, Pi.sub_apply, map_sub, map_add, map_smul, smul_sub, smul_add,
    smul_smul, neg_mul, neg_smul]
  have hab : (a i / b i) * b i = a i := div_mul_cancel₀ _ hb
  rw [hab]
  abel

/-- Every componentwise two-level scheme solution `(y, yAux)` lifts to a vector two-level
scheme solution `n ↦ blockVec m (y n) (fun i ↦ yAux i n)` whenever `∀ i, b i ≠ 0`. -/
theorem isVectorTwoLevelScheme_of_isComponentTwoLevelScheme
    {B C A : H →L[ℝ] H} {m : ℕ} {a b : Fin m → ℝ} {σ τ : ℝ} {fσ : ℕ → H} {u₀ : H}
    {y : ℕ → H} {yAux : Fin m → ℕ → H} (hb : ∀ i, b i ≠ 0)
    (hsch : IsComponentTwoLevelScheme B C A m a b σ τ fσ u₀ y yAux) :
    IsVectorTwoLevelScheme B C A m a b σ τ fσ u₀
      (fun n ↦ blockVec m (y n) (fun i ↦ yAux i n)) := by
  rw [isComponentTwoLevelScheme_iff] at hsch
  rw [isVectorTwoLevelScheme_iff]
  rcases hsch with ⟨hy0, hyAux0, hmain, haux⟩
  refine ⟨?_, fun n ↦ ?_⟩
  · refine WithLp.ofLp_injective 2 <| Prod.ext ?_ (WithLp.ofLp_injective 2 <| funext fun i ↦ ?_)
    · simpa [blockVec_fst] using hy0
    · simpa [blockVec_snd_apply] using hyAux0 i
  · refine WithLp.ofLp_injective 2 <| Prod.ext ?_ (WithLp.ofLp_injective 2 <| funext fun i ↦ ?_)
    · change (blockOpB B C m a b
          ((1 / τ) • (blockVec m (y (n + 1)) (fun i ↦ yAux i (n + 1)) -
            blockVec m (y n) (fun i ↦ yAux i n))) +
          blockOpA A C m a (sigmaWeight σ (blockVec m (y n) (fun i ↦ yAux i n))
            (blockVec m (y (n + 1)) (fun i ↦ yAux i (n + 1))))).fst =
        (blockVec m (fσ n) 0).fst
      rw [blockOp_step_fst, blockVec_fst]
      exact hmain n
    · change (blockOpB B C m a b
          ((1 / τ) • (blockVec m (y (n + 1)) (fun i ↦ yAux i (n + 1)) -
            blockVec m (y n) (fun i ↦ yAux i n))) +
          blockOpA A C m a (sigmaWeight σ (blockVec m (y n) (fun i ↦ yAux i n))
            (blockVec m (y (n + 1)) (fun i ↦ yAux i (n + 1))))).snd i =
        (blockVec m (fσ n) 0).snd i
      rw [blockOp_step_snd B C A m a b σ τ _ _ _ _ (hb i), haux i n, map_zero, smul_zero,
        blockVec_snd_apply, Pi.zero_apply]

/-- Full equivalence between componentwise and vector two-level schemes under `C` coercivity and
positive parameters `a i > 0`, `b i > 0`. -/
theorem isComponentTwoLevelScheme_iff_isVectorTwoLevelScheme [CompleteSpace H]
    {B C A : H →L[ℝ] H} {νC : ℝ} {m : ℕ} {a b : Fin m → ℝ} {σ τ : ℝ} {fσ : ℕ → H} {u₀ : H}
    {y : ℕ → H} {yAux : Fin m → ℕ → H}
    (hC : IsCoerciveSelfAdjoint C νC) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    IsComponentTwoLevelScheme B C A m a b σ τ fσ u₀ y yAux ↔
      IsVectorTwoLevelScheme B C A m a b σ τ fσ u₀
        (fun n ↦ blockVec m (y n) (fun i ↦ yAux i n)) := by
  refine ⟨isVectorTwoLevelScheme_of_isComponentTwoLevelScheme (fun i ↦ (hb i).ne'), fun hvec ↦ ?_⟩
  rw [isVectorTwoLevelScheme_iff] at hvec
  rw [isComponentTwoLevelScheme_iff]
  rcases hvec with ⟨hY0, hstep⟩
  refine ⟨?_, fun i ↦ ?_, fun n ↦ ?_, fun i n ↦ ?_⟩
  · have hfst := congrArg (fun z : DirectSumSpace H m ↦ z.fst) hY0
    simpa [blockVec_fst] using hfst
  · have hsnd := congrArg (fun z : DirectSumSpace H m ↦ z.snd i) hY0
    simpa [blockVec_snd_apply] using hsnd
  · have hfst := congrArg (fun z : DirectSumSpace H m ↦ z.fst) (hstep n)
    rwa [blockOp_step_fst, blockVec_fst] at hfst
  · have hsnd := congrArg (fun z : DirectSumSpace H m ↦ z.snd i) (hstep n)
    rw [blockOp_step_snd B C A m a b σ τ _ _ _ _ (hb i).ne', blockVec_snd_apply,
      Pi.zero_apply] at hsnd
    have hab_ne : a i / b i ≠ 0 := div_ne_zero (ha i).ne' (hb i).ne'
    have hCz : C ((1 / τ) • (yAux i (n + 1) - yAux i n) +
        b i • sigmaWeight σ (yAux i n) (yAux i (n + 1)) - (1 / τ) • (y (n + 1) - y n)) = 0 :=
      (smul_eq_zero_iff_right hab_ne).mp hsnd
    have hinv := DFunLike.congr_fun (Ring.inverse_mul_cancel C hC.isUnit)
      ((1 / τ) • (yAux i (n + 1) - yAux i n) +
        b i • sigmaWeight σ (yAux i n) (yAux i (n + 1)) - (1 / τ) • (y (n + 1) - y n))
    change Ring.inverse C (C ((1 / τ) • (yAux i (n + 1) - yAux i n) +
        b i • sigmaWeight σ (yAux i n) (yAux i (n + 1)) - (1 / τ) • (y (n + 1) - y n))) =
        (1 : H →L[ℝ] H) _ at hinv
    rw [one_apply_eq_self] at hinv
    rw [← hinv, hCz, map_zero]

/-- Coordinatewise equivalence between a vector scheme solution `Y` and its component functions
`(fun n ↦ (Y n).fst, fun i n ↦ (Y n).snd i)`. -/
theorem isVectorTwoLevelScheme_iff_isComponentTwoLevelScheme [CompleteSpace H]
    {B C A : H →L[ℝ] H} {νC : ℝ} {m : ℕ} {a b : Fin m → ℝ} {σ τ : ℝ} {fσ : ℕ → H} {u₀ : H}
    {Y : ℕ → DirectSumSpace H m}
    (hC : IsCoerciveSelfAdjoint C νC) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    IsVectorTwoLevelScheme B C A m a b σ τ fσ u₀ Y ↔
      IsComponentTwoLevelScheme B C A m a b σ τ fσ u₀
        (fun n ↦ (Y n).fst) (fun i n ↦ (Y n).snd i) := by
  have hY_eq : (fun n ↦ blockVec m (Y n).fst (fun i ↦ (Y n).snd i)) = Y := by
    funext n
    rw [blockVec_def]
    exact WithLp.ofLp_injective 2 <| Prod.ext rfl (WithLp.ofLp_injective 2 rfl)
  have heq := isComponentTwoLevelScheme_iff_isVectorTwoLevelScheme (B := B) (C := C) (A := A)
    (m := m) (a := a) (b := b) (σ := σ) (τ := τ) (fσ := fσ) (u₀ := u₀)
    (y := fun n ↦ (Y n).fst) (yAux := fun i n ↦ (Y n).snd i) hC ha hb
  rw [hY_eq] at heq
  exact heq.symm

/-- Repaired a priori stability estimate for the componentwise two-level scheme when `1 / 2 ≤ σ`
and `0 < τ`. -/
theorem deformedNorm_sq_add_sum_le_of_isComponentTwoLevelScheme [CompleteSpace H]
    {B C A : H →L[ℝ] H} {νA νB νC : ℝ} {m : ℕ} {a b : Fin m → ℝ} {σ τ : ℝ}
    {fσ : ℕ → H} {u₀ : H} {y : ℕ → H} {yAux : Fin m → ℕ → H}
    (hsch : IsComponentTwoLevelScheme B C A m a b σ τ fσ u₀ y yAux)
    (hσ : 1 / 2 ≤ σ) (hτ : 0 < τ)
    (hA : IsCoerciveSelfAdjoint A νA) (hB : IsCoerciveSelfAdjoint B νB)
    (hC : IsCoerciveSelfAdjoint C νC) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (n : ℕ) :
    A.deformedNorm (y (n + 1)) ^ 2 + ∑ i : Fin m, a i * C.deformedNorm (yAux i (n + 1)) ^ 2 ≤
      A.deformedNorm u₀ ^ 2 +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range (n + 1), τ * (Ring.inverse B).deformedNorm (fσ k) ^ 2 := by
  have hvec := isVectorTwoLevelScheme_of_isComponentTwoLevelScheme (fun i ↦ (hb i).ne') hsch
  have hstab := blockOpA_deformedNorm_sq_le_of_isVectorTwoLevelScheme hvec hσ hτ hA hB hC ha hb n
  rwa [blockOpA_deformedNorm_sq_eq hA.nonneg hC.nonneg (fun i ↦ (ha i).le)] at hstab

end EquivalenceAndStability

end ComponentwiseEquivalence

/-! ### 4. Explicit Decoupling and Constructive Unique Solvability -/

section ExplicitDecouplingAndSolvability

section AlgebraicDecoupling

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Explicit auxiliary elimination equivalence at a single time step and mode index `i`:
the auxiliary scheme equation holds iff
`yAux_next = (1 / (1 + σ * b_i * τ)) • y_next + decoupleChiAux b_i σ τ yAux_cur y_cur`. -/
theorem auxStepEq_iff_eq_decoupleChiAux {b_i σ τ : ℝ} (hτ : τ ≠ 0)
    (hd : 1 + σ * b_i * τ ≠ 0) (y_cur y_next yAux_cur yAux_next : H) :
    (1 / τ) • (yAux_next - yAux_cur) + b_i • sigmaWeight σ yAux_cur yAux_next -
        (1 / τ) • (y_next - y_cur) = 0 ↔
      yAux_next = (1 / (1 + σ * b_i * τ)) • y_next +
        decoupleChiAux b_i σ τ yAux_cur y_cur := by
  set rhs : H := (1 / (1 + σ * b_i * τ)) • y_next + decoupleChiAux b_i σ τ yAux_cur y_cur
  have h_ident :
      τ • ((1 / τ) • (yAux_next - yAux_cur) + b_i • sigmaWeight σ yAux_cur yAux_next -
        (1 / τ) • (y_next - y_cur)) =
      (1 + σ * b_i * τ) • (yAux_next - rhs) := by
    dsimp only [rhs]
    rw [sigmaWeight_eq, decoupleChiAux_apply]
    have hτ1 : τ * (1 / τ) = 1 := mul_one_div_cancel hτ
    have hd1 : (1 + σ * b_i * τ) * (1 / (1 + σ * b_i * τ)) = 1 := mul_one_div_cancel hd
    have h_lhs :
        τ • ((1 / τ) • (yAux_next - yAux_cur) + b_i • (σ • yAux_next + (1 - σ) • yAux_cur) -
          (1 / τ) • (y_next - y_cur)) =
        (1 + σ * b_i * τ) • yAux_next + (-(1 - (1 - σ) * b_i * τ)) • yAux_cur -
          y_next + y_cur := by
      simp only [smul_add, smul_sub, smul_smul, hτ1, one_smul]
      have hc1 : (1 : ℝ) + τ * (b_i * σ) = 1 + σ * b_i * τ := by ring
      have hc2 : τ * (b_i * (1 - σ)) - 1 = -(1 - (1 - σ) * b_i * τ) := by ring
      rw [← hc1, ← hc2]
      simp only [add_smul, sub_smul, one_smul]
      abel
    have h_rhs :
        (1 + σ * b_i * τ) • (yAux_next - ((1 / (1 + σ * b_i * τ)) • y_next +
          (1 / (1 + σ * b_i * τ)) • ((1 - (1 - σ) * b_i * τ) • yAux_cur - y_cur))) =
        (1 + σ * b_i * τ) • yAux_next + (-(1 - (1 - σ) * b_i * τ)) • yAux_cur -
          y_next + y_cur := by
      simp only [smul_add, smul_sub, ← mul_assoc, smul_smul, hd1, one_mul, one_smul, neg_smul]
      abel
    exact h_lhs.trans h_rhs.symm
  constructor
  · intro h
    have h1 : (1 + σ * b_i * τ) • (yAux_next - rhs) = 0 := by rw [← h_ident, h, smul_zero]
    exact sub_eq_zero.mp ((smul_eq_zero_iff_right hd).mp h1)
  · intro h
    have h1 : τ • ((1 / τ) • (yAux_next - yAux_cur) +
        b_i • sigmaWeight σ yAux_cur yAux_next - (1 / τ) • (y_next - y_cur)) = 0 := by
      rw [h_ident, h, sub_self, smul_zero]
    exact (smul_eq_zero_iff_right hτ).mp h1

/-- Equivalence between one time step of the coupled componentwise scheme and the decoupled
equation for `y_next` paired with the explicit auxiliary updates. -/
theorem componentStepEq_iff_decoupledEq (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ)
    {σ τ : ℝ} (hτ : τ ≠ 0) (hb : ∀ i, b i ≠ 0) (hd : ∀ i, 1 + σ * b i * τ ≠ 0)
    (fσ y_cur y_next : H) (yAux_cur yAux_next : Fin m → H) :
    ((B + ∑ i : Fin m, (a i / b i) • C) ((1 / τ) • (y_next - y_cur)) -
        (∑ i : Fin m, (a i / b i) • C ((1 / τ) • (yAux_next i - yAux_cur i))) +
        A (sigmaWeight σ y_cur y_next) = fσ ∧
      ∀ i : Fin m, (1 / τ) • (yAux_next i - yAux_cur i) +
        b i • sigmaWeight σ (yAux_cur i) (yAux_next i) - (1 / τ) • (y_next - y_cur) = 0) ↔
    ((B + (σ * τ) • (decoupleMu m a b σ τ • C + A)) y_next =
        decoupleChi B C A m a b σ τ fσ y_cur yAux_cur ∧
      ∀ i : Fin m, yAux_next i =
        (1 / (1 + σ * b i * τ)) • y_next + decoupleChiAux (b i) σ τ (yAux_cur i) y_cur) := by
  have haux_iff : (∀ i : Fin m, (1 / τ) • (yAux_next i - yAux_cur i) +
        b i • sigmaWeight σ (yAux_cur i) (yAux_next i) - (1 / τ) • (y_next - y_cur) = 0) ↔
      (∀ i : Fin m, yAux_next i =
        (1 / (1 + σ * b i * τ)) • y_next + decoupleChiAux (b i) σ τ (yAux_cur i) y_cur) :=
    forall_congr' fun i ↦ auxStepEq_iff_eq_decoupleChiAux hτ (hd i) _ _ _ _
  have hstep_ident :
      (∀ i : Fin m, yAux_next i =
        (1 / (1 + σ * b i * τ)) • y_next + decoupleChiAux (b i) σ τ (yAux_cur i) y_cur) →
      τ • ((B + ∑ i : Fin m, (a i / b i) • C) ((1 / τ) • (y_next - y_cur)) -
        (∑ i : Fin m, (a i / b i) • C ((1 / τ) • (yAux_next i - yAux_cur i))) +
        A (sigmaWeight σ y_cur y_next) - fσ) =
      (B + (σ * τ) • (decoupleMu m a b σ τ • C + A)) y_next -
        decoupleChi B C A m a b σ τ fσ y_cur yAux_cur := by
    intro hAux
    have hτ1 : τ * (1 / τ) = 1 := mul_one_div_cancel hτ
    have hB_part : τ • B ((1 / τ) • (y_next - y_cur)) = B y_next - B y_cur := by
      rw [map_smul, smul_smul, hτ1, one_smul, map_sub]
    have hA_part : τ • A (sigmaWeight σ y_cur y_next) =
        (σ * τ) • A y_next + ((1 - σ) * τ) • A y_cur := by
      rw [sigmaWeight_eq, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul,
        mul_comm τ σ, mul_comm τ (1 - σ)]
    have hC_term : ∀ i : Fin m,
        τ • ((a i / b i) • C ((1 / τ) • (y_next - y_cur)) -
          (a i / b i) • C ((1 / τ) • (yAux_next i - yAux_cur i))) =
        ((σ * τ) * (a i / (1 + σ * b i * τ))) • C y_next -
          (a i / b i) •
            C (y_cur - yAux_cur i + decoupleChiAux (b i) σ τ (yAux_cur i) y_cur) := by
      intro i
      have hi := hAux i
      have hdiff : (y_next - y_cur) - (yAux_next i - yAux_cur i) =
          (1 - 1 / (1 + σ * b i * τ)) • y_next -
            (y_cur - yAux_cur i + decoupleChiAux (b i) σ τ (yAux_cur i) y_cur) := by
        rw [hi, sub_smul, one_smul]
        abel
      have hcoeff : (a i / b i) * (1 - 1 / (1 + σ * b i * τ)) =
          (σ * τ) * (a i / (1 + σ * b i * τ)) := by
        rw [one_sub_div (hd i), add_sub_cancel_left]
        field_simp [hb i, hd i]
      calc τ • ((a i / b i) • C ((1 / τ) • (y_next - y_cur)) -
              (a i / b i) • C ((1 / τ) • (yAux_next i - yAux_cur i)))
          = (a i / b i) • (τ • (C ((1 / τ) • (y_next - y_cur)) -
              C ((1 / τ) • (yAux_next i - yAux_cur i)))) := by
            rw [← smul_sub, smul_comm]
        _ = (a i / b i) • C ((y_next - y_cur) - (yAux_next i - yAux_cur i)) := by
            rw [← map_sub, ← map_smul, ← smul_sub, smul_smul, hτ1, one_smul]
        _ = (a i / b i) • C ((1 - 1 / (1 + σ * b i * τ)) • y_next -
              (y_cur - yAux_cur i + decoupleChiAux (b i) σ τ (yAux_cur i) y_cur)) := by
            rw [hdiff]
        _ = ((a i / b i) * (1 - 1 / (1 + σ * b i * τ))) • C y_next -
              (a i / b i) •
                C (y_cur - yAux_cur i + decoupleChiAux (b i) σ τ (yAux_cur i) y_cur) := by
            rw [map_sub, map_smul, smul_sub, smul_smul]
        _ = _ := by rw [hcoeff]
    have hC_sum :
        τ • ((∑ i : Fin m, (a i / b i) • C) ((1 / τ) • (y_next - y_cur)) -
          ∑ i : Fin m, (a i / b i) • C ((1 / τ) • (yAux_next i - yAux_cur i))) =
        (σ * τ) • (decoupleMu m a b σ τ • C) y_next -
          ∑ i : Fin m, (a i / b i) •
            C (y_cur - yAux_cur i + decoupleChiAux (b i) σ τ (yAux_cur i) y_cur) := by
      simp only [sum_apply, smul_apply]
      rw [← Finset.sum_sub_distrib, Finset.smul_sum]
      simp_rw [hC_term, Finset.sum_sub_distrib]
      congr 1
      rw [decoupleMu_apply, Finset.sum_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]
    calc τ • ((B + ∑ i : Fin m, (a i / b i) • C) ((1 / τ) • (y_next - y_cur)) -
            (∑ i : Fin m, (a i / b i) • C ((1 / τ) • (yAux_next i - yAux_cur i))) +
            A (sigmaWeight σ y_cur y_next) - fσ)
        = τ • B ((1 / τ) • (y_next - y_cur)) +
            τ • ((∑ i : Fin m, (a i / b i) • C) ((1 / τ) • (y_next - y_cur)) -
              ∑ i : Fin m, (a i / b i) • C ((1 / τ) • (yAux_next i - yAux_cur i))) +
            τ • A (sigmaWeight σ y_cur y_next) - τ • fσ := by
          rw [add_apply]
          simp only [smul_sub, smul_add]
          abel
      _ = (B y_next - B y_cur) +
            ((σ * τ) • (decoupleMu m a b σ τ • C) y_next -
              ∑ i : Fin m, (a i / b i) •
                C (y_cur - yAux_cur i + decoupleChiAux (b i) σ τ (yAux_cur i) y_cur)) +
            ((σ * τ) • A y_next + ((1 - σ) * τ) • A y_cur) - τ • fσ := by
          rw [hB_part, hC_sum, hA_part]
      _ = (B + (σ * τ) • (decoupleMu m a b σ τ • C + A)) y_next -
            decoupleChi B C A m a b σ τ fσ y_cur yAux_cur := by
          simp only [decoupleChi_apply, add_apply, sub_apply, smul_apply, smul_add]
          abel
  constructor
  · rintro ⟨hmain, haux⟩
    have hAux := haux_iff.mp haux
    refine ⟨?_, hAux⟩
    have h0 : τ • ((B + ∑ i : Fin m, (a i / b i) • C) ((1 / τ) • (y_next - y_cur)) -
        (∑ i : Fin m, (a i / b i) • C ((1 / τ) • (yAux_next i - yAux_cur i))) +
        A (sigmaWeight σ y_cur y_next) - fσ) = 0 := by rw [sub_eq_zero.mpr hmain, smul_zero]
    rw [hstep_ident hAux, sub_eq_zero] at h0
    exact h0
  · rintro ⟨hdec, hAux⟩
    refine ⟨?_, haux_iff.mpr hAux⟩
    have h0 : τ • ((B + ∑ i : Fin m, (a i / b i) • C) ((1 / τ) • (y_next - y_cur)) -
        (∑ i : Fin m, (a i / b i) • C ((1 / τ) • (yAux_next i - yAux_cur i))) +
        A (sigmaWeight σ y_cur y_next) - fσ) = 0 := by
      rw [hstep_ident hAux, hdec, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero_iff_right hτ).mp h0)

end AlgebraicDecoupling

section CoercivityAndUniqueSolvability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Nonnegativity of `decoupleMu m a b σ τ` for `0 ≤ σ`, `0 ≤ τ`, `0 ≤ a i`, and `0 ≤ b i`. -/
theorem decoupleMu_nonneg {m : ℕ} {a b : Fin m → ℝ} {σ τ : ℝ}
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    0 ≤ decoupleMu m a b σ τ := by
  rw [decoupleMu_apply]
  refine Finset.sum_nonneg fun i _ ↦ div_nonneg (ha i) ?_
  have hprod : 0 ≤ σ * b i * τ := mul_nonneg (mul_nonneg hσ (hb i)) hτ
  linarith

/-- Explicit recursive time-stepping construction of the componentwise scheme solution `(y, yAux)`
via `Ring.inverse` of the decoupled step operator `B + (σ * τ) • (decoupleMu m a b σ τ • C + A)`.
-/
def decoupledComponentSol (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ) (σ τ : ℝ)
    (fσ : ℕ → H) (u₀ : H) : ℕ → H × (Fin m → H)
  | 0 => (u₀, 0)
  | n + 1 =>
    let cur := decoupledComponentSol B C A m a b σ τ fσ u₀ n
    let stepOp : H →L[ℝ] H := B + (σ * τ) • (decoupleMu m a b σ τ • C + A)
    let yNext : H := Ring.inverse stepOp (decoupleChi B C A m a b σ τ (fσ n) cur.1 cur.2)
    let yAuxNext : Fin m → H := fun i ↦
      (1 / (1 + σ * b i * τ)) • yNext + decoupleChiAux (b i) σ τ (cur.2 i) cur.1
    (yNext, yAuxNext)

theorem decoupledComponentSol_def (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ) (σ τ : ℝ)
    (fσ : ℕ → H) (u₀ : H) :
    decoupledComponentSol B C A m a b σ τ fσ u₀ = fun n ↦
      match n with
      | 0 => (u₀, 0)
      | k + 1 =>
        let cur := decoupledComponentSol B C A m a b σ τ fσ u₀ k
        let stepOp : H →L[ℝ] H := B + (σ * τ) • (decoupleMu m a b σ τ • C + A)
        let yNext : H := Ring.inverse stepOp (decoupleChi B C A m a b σ τ (fσ k) cur.1 cur.2)
        let yAuxNext : Fin m → H := fun i ↦
          (1 / (1 + σ * b i * τ)) • yNext + decoupleChiAux (b i) σ τ (cur.2 i) cur.1
        (yNext, yAuxNext) := by
  funext n; cases n <;> rfl

@[simp, grind =]
theorem decoupledComponentSol_zero (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ) (σ τ : ℝ)
    (fσ : ℕ → H) (u₀ : H) :
    decoupledComponentSol B C A m a b σ τ fσ u₀ 0 = (u₀, 0) := rfl

@[simp, grind =]
theorem decoupledComponentSol_succ (B C A : H →L[ℝ] H) (m : ℕ) (a b : Fin m → ℝ) (σ τ : ℝ)
    (fσ : ℕ → H) (u₀ : H) (n : ℕ) :
    decoupledComponentSol B C A m a b σ τ fσ u₀ (n + 1) =
      let cur := decoupledComponentSol B C A m a b σ τ fσ u₀ n
      let yNext : H := Ring.inverse (B + (σ * τ) • (decoupleMu m a b σ τ • C + A))
        (decoupleChi B C A m a b σ τ (fσ n) cur.1 cur.2)
      (yNext, fun i ↦ (1 / (1 + σ * b i * τ)) • yNext + decoupleChiAux (b i) σ τ (cur.2 i) cur.1) :=
  rfl

variable [CompleteSpace H]

/-- Coercivity and self-adjointness of the decoupled time-step operator
`B + (σ * τ) • (decoupleMu m a b σ τ • C + A)` with coercivity constant `νB` for `0 ≤ σ`,
`0 ≤ τ`, `0 ≤ a i`, and `0 ≤ b i`. -/
theorem isCoerciveSelfAdjoint_decoupledStepOp {B C A : H →L[ℝ] H} {νA νB νC : ℝ}
    {m : ℕ} {a b : Fin m → ℝ} {σ τ : ℝ}
    (hA : IsCoerciveSelfAdjoint A νA) (hB : IsCoerciveSelfAdjoint B νB)
    (hC : IsCoerciveSelfAdjoint C νC) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    IsCoerciveSelfAdjoint (B + (σ * τ) • (decoupleMu m a b σ τ • C + A)) νB := by
  have hμ : 0 ≤ decoupleMu m a b σ τ := decoupleMu_nonneg hσ hτ ha hb
  have hpert : 0 ≤ (σ * τ) • (decoupleMu m a b σ τ • C + A) := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    refine ⟨(IsSelfAdjoint.all (σ * τ)).smul
        (((IsSelfAdjoint.all (decoupleMu m a b σ τ)).smul hC.isSelfAdjoint).add hA.isSelfAdjoint),
      fun x ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real,
      smul_apply, add_apply, smul_apply, real_inner_smul_left, inner_add_left,
      real_inner_smul_left]
    have hCx : 0 ≤ ⟪C x, x⟫_ℝ := (mul_nonneg hC.pos.le (sq_nonneg ‖x‖)).trans (hC.coercive x)
    have hAx : 0 ≤ ⟪A x, x⟫_ℝ := (mul_nonneg hA.pos.le (sq_nonneg ‖x‖)).trans (hA.coercive x)
    exact mul_nonneg (mul_nonneg hσ hτ) (add_nonneg (mul_nonneg hμ hCx) hAx)
  exact hB.add_nonneg hpert

/-- Invertibility (`IsUnit`) of the decoupled time-step operator
`B + (σ * τ) • (decoupleMu m a b σ τ • C + A)` on a real Hilbert space. -/
theorem isUnit_decoupledStepOp {B C A : H →L[ℝ] H} {νA νB νC : ℝ}
    {m : ℕ} {a b : Fin m → ℝ} {σ τ : ℝ}
    (hA : IsCoerciveSelfAdjoint A νA) (hB : IsCoerciveSelfAdjoint B νB)
    (hC : IsCoerciveSelfAdjoint C νC) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    IsUnit (B + (σ * τ) • (decoupleMu m a b σ τ • C + A)) :=
  (isCoerciveSelfAdjoint_decoupledStepOp hA hB hC hσ hτ ha hb).isUnit

/-- The explicit recursive sequence `decoupledComponentSol` satisfies `IsComponentTwoLevelScheme`
for `0 ≤ σ`, `0 < τ`, and coercive self-adjoint operators `A`, `B`, `C`. -/
theorem decoupledComponentSol_satisfies {B C A : H →L[ℝ] H} {νA νB νC : ℝ}
    {m : ℕ} {a b : Fin m → ℝ} {σ τ : ℝ} (fσ : ℕ → H) (u₀ : H)
    (hA : IsCoerciveSelfAdjoint A νA) (hB : IsCoerciveSelfAdjoint B νB)
    (hC : IsCoerciveSelfAdjoint C νC) (hσ : 0 ≤ σ) (hτ : 0 < τ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    IsComponentTwoLevelScheme B C A m a b σ τ fσ u₀
      (fun n ↦ (decoupledComponentSol B C A m a b σ τ fσ u₀ n).1)
      (fun i n ↦ (decoupledComponentSol B C A m a b σ τ fσ u₀ n).2 i) := by
  have hunit := isUnit_decoupledStepOp hA hB hC hσ hτ.le (fun i ↦ (ha i).le) (fun i ↦ (hb i).le)
  have hd : ∀ i, 1 + σ * b i * τ ≠ 0 := fun i ↦ by
    have hpos : 0 < 1 + σ * b i * τ := by
      have hprod : 0 ≤ σ * b i * τ := mul_nonneg (mul_nonneg hσ (hb i).le) hτ.le
      linarith
    exact hpos.ne'
  rw [isComponentTwoLevelScheme_iff]
  have hstep : ∀ n : ℕ,
      (B + ∑ i : Fin m, (a i / b i) • C)
          ((1 / τ) • ((decoupledComponentSol B C A m a b σ τ fσ u₀ (n + 1)).1 -
            (decoupledComponentSol B C A m a b σ τ fσ u₀ n).1)) -
        (∑ i : Fin m, (a i / b i) • C ((1 / τ) •
          ((decoupledComponentSol B C A m a b σ τ fσ u₀ (n + 1)).2 i -
            (decoupledComponentSol B C A m a b σ τ fσ u₀ n).2 i))) +
        A (sigmaWeight σ (decoupledComponentSol B C A m a b σ τ fσ u₀ n).1
          (decoupledComponentSol B C A m a b σ τ fσ u₀ (n + 1)).1) = fσ n ∧
      ∀ i : Fin m,
        (1 / τ) • ((decoupledComponentSol B C A m a b σ τ fσ u₀ (n + 1)).2 i -
            (decoupledComponentSol B C A m a b σ τ fσ u₀ n).2 i) +
          b i • sigmaWeight σ ((decoupledComponentSol B C A m a b σ τ fσ u₀ n).2 i)
            ((decoupledComponentSol B C A m a b σ τ fσ u₀ (n + 1)).2 i) -
          (1 / τ) • ((decoupledComponentSol B C A m a b σ τ fσ u₀ (n + 1)).1 -
            (decoupledComponentSol B C A m a b σ τ fσ u₀ n).1) = 0 := by
    intro n
    rw [componentStepEq_iff_decoupledEq B C A m a b hτ.ne' (fun i ↦ (hb i).ne') hd]
    refine ⟨?_, fun i ↦ by rw [decoupledComponentSol_succ]⟩
    rw [decoupledComponentSol_succ]
    dsimp only
    set stepOp := B + (σ * τ) • (decoupleMu m a b σ τ • C + A)
    have hmul : stepOp * Ring.inverse stepOp = 1 := Ring.mul_inverse_cancel stepOp hunit
    change (stepOp * Ring.inverse stepOp) _ = _
    rw [hmul, one_apply_eq_self]
  refine ⟨rfl, fun _ ↦ rfl, fun n ↦ (hstep n).1, fun i n ↦ (hstep n).2 i⟩

/-- Constructive existence and uniqueness of a solution `(y, yAux)` to the componentwise
two-level scheme for `0 ≤ σ`, `0 < τ`, coercive self-adjoint `A, B, C`, and `a_i, b_i > 0`. -/
theorem existsUnique_isComponentTwoLevelScheme {B C A : H →L[ℝ] H} {νA νB νC : ℝ}
    {m : ℕ} {a b : Fin m → ℝ} {σ τ : ℝ} (fσ : ℕ → H) (u₀ : H)
    (hA : IsCoerciveSelfAdjoint A νA) (hB : IsCoerciveSelfAdjoint B νB)
    (hC : IsCoerciveSelfAdjoint C νC) (hσ : 0 ≤ σ) (hτ : 0 < τ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ∃! sol : (ℕ → H) × (Fin m → ℕ → H),
      IsComponentTwoLevelScheme B C A m a b σ τ fσ u₀ sol.1 sol.2 := by
  let y₀ : ℕ → H := fun n ↦ (decoupledComponentSol B C A m a b σ τ fσ u₀ n).1
  let yAux₀ : Fin m → ℕ → H := fun i n ↦ (decoupledComponentSol B C A m a b σ τ fσ u₀ n).2 i
  refine ⟨(y₀, yAux₀), decoupledComponentSol_satisfies fσ u₀ hA hB hC hσ hτ ha hb, ?_⟩
  rintro ⟨y, yAux⟩ hsch
  have hunit := isUnit_decoupledStepOp hA hB hC hσ hτ.le (fun i ↦ (ha i).le) (fun i ↦ (hb i).le)
  have hd : ∀ i, 1 + σ * b i * τ ≠ 0 := fun i ↦ by
    have hpos : 0 < 1 + σ * b i * τ := by
      have hprod : 0 ≤ σ * b i * τ := mul_nonneg (mul_nonneg hσ (hb i).le) hτ.le
      linarith
    exact hpos.ne'
  rw [isComponentTwoLevelScheme_iff] at hsch
  rcases hsch with ⟨hy0, hyAux0, hmain, haux⟩
  have heq_step : ∀ n : ℕ, y n = y₀ n ∧ ∀ i : Fin m, yAux i n = yAux₀ i n := by
    intro n
    induction n with
    | zero => exact ⟨hy0, hyAux0⟩
    | succ k ih =>
      have hdec := (componentStepEq_iff_decoupledEq B C A m a b hτ.ne' (fun i ↦ (hb i).ne') hd
        (fσ k) (y k) (y (k + 1)) (fun i ↦ yAux i k) (fun i ↦ yAux i (k + 1))).mp
        ⟨hmain k, fun i ↦ haux i k⟩
      have hchi_eq :
          decoupleChi B C A m a b σ τ (fσ k) (y k) (fun i ↦ yAux i k) =
            decoupleChi B C A m a b σ τ (fσ k) (y₀ k) (fun i ↦ yAux₀ i k) := by
        rw [ih.1]
        congr 1
        ext i
        exact ih.2 i
      have hy_succ : y (k + 1) = y₀ (k + 1) := by
        set stepOp := B + (σ * τ) • (decoupleMu m a b σ τ • C + A)
        have h1 : stepOp (y (k + 1)) =
            decoupleChi B C A m a b σ τ (fσ k) (y₀ k) (fun i ↦ yAux₀ i k) :=
          hdec.1.trans hchi_eq
        have hinv := DFunLike.congr_fun (Ring.inverse_mul_cancel stepOp hunit) (y (k + 1))
        change Ring.inverse stepOp (stepOp (y (k + 1))) = (1 : H →L[ℝ] H) (y (k + 1)) at hinv
        rw [one_apply_eq_self] at hinv
        rw [← hinv, h1]
        dsimp only [y₀, yAux₀, stepOp]
        rw [decoupledComponentSol_succ]
      refine ⟨hy_succ, fun i ↦ ?_⟩
      rw [hdec.2 i, hy_succ, ih.1, ih.2 i]
      dsimp only [y₀, yAux₀]
      rw [decoupledComponentSol_succ]
  exact Prod.ext (funext fun n ↦ (heq_step n).1) (funext₂ fun i n ↦ (heq_step n).2 i)

/-- Constructive existence and uniqueness of a solution `Y` to the vector two-level scheme on
`DirectSumSpace H m` for `0 ≤ σ`, `0 < τ`, coercive self-adjoint `A, B, C`, and `a_i, b_i > 0`.
-/
theorem existsUnique_isVectorTwoLevelScheme {B C A : H →L[ℝ] H} {νA νB νC : ℝ}
    {m : ℕ} {a b : Fin m → ℝ} {σ τ : ℝ} (fσ : ℕ → H) (u₀ : H)
    (hA : IsCoerciveSelfAdjoint A νA) (hB : IsCoerciveSelfAdjoint B νB)
    (hC : IsCoerciveSelfAdjoint C νC) (hσ : 0 ≤ σ) (hτ : 0 < τ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ∃! Y : ℕ → DirectSumSpace H m, IsVectorTwoLevelScheme B C A m a b σ τ fσ u₀ Y := by
  obtain ⟨⟨y₀, yAux₀⟩, hsol₀, huniq⟩ :=
    existsUnique_isComponentTwoLevelScheme fσ u₀ hA hB hC hσ hτ ha hb
  refine ⟨fun n ↦ blockVec m (y₀ n) (fun i ↦ yAux₀ i n),
    isVectorTwoLevelScheme_of_isComponentTwoLevelScheme (fun i ↦ (hb i).ne') hsol₀, ?_⟩
  intro Y hY
  have hcomp : IsComponentTwoLevelScheme B C A m a b σ τ fσ u₀
      (fun n ↦ (Y n).fst) (fun i n ↦ (Y n).snd i) :=
    (isVectorTwoLevelScheme_iff_isComponentTwoLevelScheme hC ha hb).mp hY
  have hpair := huniq ⟨fun n ↦ (Y n).fst, fun i n ↦ (Y n).snd i⟩ hcomp
  have hfst : (fun n ↦ (Y n).fst) = y₀ := congrArg Prod.fst hpair
  have hsnd : (fun i n ↦ (Y n).snd i) = yAux₀ := congrArg Prod.snd hpair
  funext n
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ (WithLp.ofLp_injective 2 <| funext fun i ↦ ?_)
  · change (Y n).fst = (blockVec m (y₀ n) (fun i ↦ yAux₀ i n)).fst
    rw [blockVec_fst]
    exact congrFun hfst n
  · change (Y n).snd i = (blockVec m (y₀ n) (fun j ↦ yAux₀ j n)).snd i
    rw [blockVec_snd_apply]
    exact congrFun (congrFun hsnd i) n

end CoercivityAndUniqueSolvability

end ExplicitDecouplingAndSolvability

end Papers.arxiv_2111_05121
