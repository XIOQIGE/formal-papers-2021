module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Lampros Flokas, Emmanouil-Vasileios Vlatakis-Gkaragkounis,
and Georgios Piliouras, "Solving Min-Max Optimization with Hidden Structure via
Gradient Descent Ascent", arXiv:2101.05248 (arXiv:2101.05248v1),
https://arxiv.org/abs/2101.05248. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2101_05248.Stability.Lyapunov

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Calculus.Gradient

/-!
# Section 3.2: Convergence of Hidden Strictly Convex-Concave Games

Formalizes Section 3.2, Appendix C.2.1, and the 1D regularized WGAN instantiation from Section 4
of Flokas, Vlatakis-Gkaragkounis, and Piliouras (`arXiv:2101.05248v1`):

1. **LaSalle invariance on strictly convex-concave games (`\label{lemma:las}`)**:
   `largestInvariantSubset_sub_safeSaddle`, `lemma_las`.
2. **Global convergence from safe initializations (`\label{th:strict-convergence}`)**:
   `th_strict_convergence_transformed`, `th_strict_convergence`.
3. **Global asymptotic stability under universal safety (`\label{cor:global-conv}`)**:
   `tendsto_gda_of_strictlyConvexConcave_of_safe`, `cor_global_conv`.
4. **Classical non-hidden reductions & 1D regularized WGAN (`contents/insights.tex`)**:
   `coro_non_hidden_lemma_las`, `coro_non_hidden_strict_las`,
   `coro_non_hidden_strict_convex_concave`, `vonNeumannSolutions_wganL_eq_singleton`,
   `wganHiddenGame_converges_to_zero`.

## Source correspondence

Anchored to `arXiv:2101.05248v1`:

* `\label{lemma:las}` (`contents/theorems/lemma_las.tex`, `appendix/convex.tex:193-233`):
  `lemma_las`.
* `\label{coro:non-hidden-lemma-las}`, `\label{coro:non-hidden-strict-las}`
  (`appendix/convex.tex:165-167,235-237`):
  `coro_non_hidden_lemma_las`, `coro_non_hidden_strict_las`.
* `\label{th:strict-convergence}` (`contents/theorems/th_strict_conv.tex`,
  `appendix/convex.tex:258-298`): `th_strict_convergence`.
* `\label{coro:non-hidden-strict-convex-concave}` (`appendix/convex.tex:300-302`):
  `coro_non_hidden_strict_convex_concave`.
* `\label{cor:global-conv}` (`contents/theorems/corr_global_assymptotic.tex`):
  `cor_global_conv`.
* `contents/insights.tex:30-41`: `wganHiddenGame_converges_to_zero`.

## Formalization notes

None.
-/

public section

open Filter Function Metric Set Topology
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2101_05248

/-! ### 1. LaSalle Invariance for Strictly Convex-Concave Hidden Games (`\label{lemma:las}`) -/

section StrictLaSalle

variable {N M : ℕ} {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ}

private lemma differentiableAt_L_fst (G : HiddenGame N M n₁ m₁)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    DifferentiableAt ℝ (fun u ↦ G.L u y) x :=
  ((G.LContDiff.differentiable (by decide)).differentiableAt).comp x
    (differentiableAt_id.prodMk (differentiableAt_const y))

private lemma differentiableAt_L_snd (G : HiddenGame N M n₁ m₁)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    DifferentiableAt ℝ (fun v ↦ G.L x v) y :=
  ((G.LContDiff.differentiable (by decide)).differentiableAt).comp y
    ((differentiableAt_const x).prodMk differentiableAt_id)

private lemma eq_of_strictConvexOn_saddle
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {p x : EuclideanSpace ℝ (Fin N)} {q : EuclideanSpace ℝ (Fin M)}
    (hpq : (p, q) ∈ vonNeumannSolutions L)
    (hsconv : StrictConvexOn ℝ Set.univ (fun u ↦ L u q))
    (heq : L x q = L p q) : x = p := by
  have hmin_p : IsMinOn (fun u ↦ L u q) Set.univ p := isMinOn_iff.mpr fun u _ ↦
    ((mem_vonNeumannSolutions_iff.mp hpq) u q).2
  have hmin_x : IsMinOn (fun u ↦ L u q) Set.univ x := isMinOn_iff.mpr fun u _ ↦ by
    rw [heq]
    exact ((mem_vonNeumannSolutions_iff.mp hpq) u q).2
  exact hsconv.eq_of_isMinOn hmin_x hmin_p (mem_univ x) (mem_univ p)

private lemma eq_of_strictConcaveOn_saddle
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {p : EuclideanSpace ℝ (Fin N)} {q y : EuclideanSpace ℝ (Fin M)}
    (hpq : (p, q) ∈ vonNeumannSolutions L)
    (hsconc : StrictConcaveOn ℝ Set.univ (fun v ↦ L p v))
    (heq : L p y = L p q) : y = q := by
  have hmax_q : IsMaxOn (fun v ↦ L p v) Set.univ q := isMaxOn_iff.mpr fun v _ ↦
    ((mem_vonNeumannSolutions_iff.mp hpq) p v).1
  have hmax_y : IsMaxOn (fun v ↦ L p v) Set.univ y := isMaxOn_iff.mpr fun v _ ↦ by
    rw [heq]
    exact ((mem_vonNeumannSolutions_iff.mp hpq) p v).1
  exact hsconc.eq_of_isMaxOn hmax_y hmax_q (mem_univ y) (mem_univ q)

/-- **LaSalle invariant-subset inclusion**: for any subset `Ω ⊆ G.transformedDomain` of a
strictly convex-concave `HiddenGame` with `(p, q)` safe and in `vonNeumannSolutions G.L`, the
largest invariant subset of `{xy ∈ Ω | hccLyapunovFDeriv ... xy (G.transformedVec ... xy) = 0}`
is contained in `{z ∈ vonNeumannSolutions G.L | IsSafeInit G hf hg θ₀ φ₀ z.1 z.2}`. -/
theorem largestInvariantSubset_sub_safeSaddle (G : HiddenGame N M n₁ m₁)
    {hf : ∀ i, HasCompleteGradFlow (G.f i)} {hg : ∀ j, HasCompleteGradFlow (G.g j)}
    (hStrict : IsStrictlyConvexConcave G.L)
    {θ₀ : MinParam n₁} {φ₀ : MaxParam m₁}
    {p : EuclideanSpace ℝ (Fin N)} {q : EuclideanSpace ℝ (Fin M)}
    (hsafe : IsSafeInit G hf hg θ₀ φ₀ p q)
    (hpq : (p, q) ∈ vonNeumannSolutions G.L)
    {Ω : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M))}
    (hΩ_sub : Ω ⊆ G.transformedDomain hf hg θ₀ φ₀) :
    let E₀ : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) :=
      {xy ∈ Ω |
        hccLyapunovFDeriv G hf hg θ₀ φ₀ p q xy (G.transformedVec hf hg θ₀ φ₀ xy) = 0}
    largestInvariantSubset (G.transformedVec hf hg θ₀ φ₀) E₀ ⊆
      {z ∈ vonNeumannSolutions G.L | IsSafeInit G hf hg θ₀ φ₀ z.1 z.2} := by
  intro E₀ z hz
  obtain ⟨hne_f, hne_g, -, -⟩ := isSafeInit_iff.mp hsafe
  obtain ⟨⟨hzΩ, -⟩, δ, hδ0, hδ⟩ := hz
  have hzD : z ∈ G.transformedDomain hf hg θ₀ φ₀ := hΩ_sub hzΩ
  have hsafe_z : IsSafeInit G hf hg θ₀ φ₀ z.1 z.2 :=
    ⟨hne_f, hne_g, ((G.mem_transformedDomain_iff hf hg).mp hzD).1,
      ((G.mem_transformedDomain_iff hf hg).mp hzD).2⟩
  have hL_eq : ∀ t : ℝ, G.L p (δ t).2 = G.L p q ∧ G.L (δ t).1 q = G.L p q := fun t ↦ by
    have ht_zero :
        hccLyapunovFDeriv G hf hg θ₀ φ₀ p q (δ t) (G.transformedVec hf hg θ₀ φ₀ (δ t)) = 0 :=
      (hδ t).1.2
    have hle := hccLyapunovFDeriv_transformedVec_le hsafe (δ t)
    obtain ⟨hs1, hs2⟩ := (mem_vonNeumannSolutions_iff.mp hpq) (δ t).1 (δ t).2
    exact ⟨by linarith, by linarith⟩
  have hmem_vn : z ∈ vonNeumannSolutions G.L := by
    rcases hStrict.2 p q with hsconv | hsconc
    · have hδ_fst : ∀ t : ℝ, (δ t).1 = p := fun t ↦
        eq_of_strictConvexOn_saddle hpq hsconv (hL_eq t).2
      have hgrad_x : gradient (fun u ↦ G.L u z.2) z.1 = 0 := by
        have hderiv_const : HasDerivAt (fun t : ℝ ↦ (δ t).1) 0 0 :=
          (hasDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq (Eventually.of_forall hδ_fst)
        have hderiv_sol : HasDerivAt (fun t : ℝ ↦ (δ t).1)
            (G.transformedMinVec hf θ₀ z.1 z.2) 0 := by
          have h1 : HasDerivAt
              (fun t : ℝ ↦
                ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin M))
                  (δ t))
              (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin M))
                (G.transformedVec hf hg θ₀ φ₀ (δ 0))) 0 :=
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N))
              (EuclideanSpace ℝ (Fin M))).hasFDerivAt.comp_hasDerivAt 0 (hδ 0).2
          simpa only [ContinuousLinearMap.coe_fst', Function.comp_def, hδ0,
            HiddenGame.transformedVec_apply] using h1
        have hv0 : G.transformedMinVec hf θ₀ z.1 z.2 = 0 := hderiv_sol.unique hderiv_const
        ext i
        have hi := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v i) hv0
        rw [HiddenGame.transformedMinVec_apply, PiLp.zero_apply, neg_mul, neg_eq_zero,
          mul_eq_zero] at hi
        have hnorm_ne : ‖gradient (G.f i) (reparamMap (G.f i) (hf i) (θ₀ i) (z.1 i))‖ ^ 2 ≠ 0 :=
          pow_ne_zero 2 (norm_ne_zero_iff.mpr
            (gradient_reparamMap_ne_zero (G.fContDiff i) (hf i) (hne_f i) (z.1 i)))
        have hpart : partialMin G.L z.1 z.2 i = 0 := hi.resolve_left hnorm_ne
        simpa only [partialMin_apply, PiLp.zero_apply] using hpart
      have hgrad_y : gradient (fun v ↦ G.L z.1 v) z.2 = 0 := by
        have hz_fst : z.1 = p := by
          rw [← hδ0]
          exact hδ_fst 0
        have hconst_L : ∀ t : ℝ, G.L z.1 (δ t).2 = G.L p q := fun t ↦ by
          rw [hz_fst]
          exact (hL_eq t).1
        have hderiv_const : HasDerivAt (fun t : ℝ ↦ G.L z.1 (δ t).2) 0 0 :=
          (hasDerivAt_const (0 : ℝ) (G.L p q)).congr_of_eventuallyEq
            (Eventually.of_forall hconst_L)
        have hderiv_snd : HasDerivAt (fun t : ℝ ↦ (δ t).2)
            (G.transformedMaxVec hg φ₀ z.1 z.2) 0 := by
          have h1 : HasDerivAt
              (fun t : ℝ ↦
                ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin M))
                  (δ t))
              (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin M))
                (G.transformedVec hf hg θ₀ φ₀ (δ 0))) 0 :=
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N))
              (EuclideanSpace ℝ (Fin M))).hasFDerivAt.comp_hasDerivAt 0 (hδ 0).2
          simpa only [ContinuousLinearMap.coe_snd', Function.comp_def, hδ0,
            HiddenGame.transformedVec_apply] using h1
        have hderiv_L : HasDerivAt (fun t : ℝ ↦ G.L z.1 (δ t).2)
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin M))
              (gradient (fun v ↦ G.L z.1 v) z.2) (G.transformedMaxVec hg φ₀ z.1 z.2)) 0 := by
          have hg0 : (δ 0).2 = z.2 := by simp [hδ0]
          have hfd : HasFDerivAt (fun v ↦ G.L z.1 v)
              (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin M))
                (gradient (fun v ↦ G.L z.1 v) z.2)) ((δ 0).2) := by
            rw [hg0]
            exact (differentiableAt_L_snd G z.1 z.2).hasGradientAt.hasFDerivAt
          exact hfd.comp_hasDerivAt 0 hderiv_snd
        have hsum_zero : ⟪gradient (fun v ↦ G.L z.1 v) z.2,
            G.transformedMaxVec hg φ₀ z.1 z.2⟫_ℝ = 0 := by
          simpa only [InnerProductSpace.toDual_apply_apply] using
            hderiv_L.unique hderiv_const
        rw [PiLp.inner_apply] at hsum_zero
        have hsum_sq : ∑ j : Fin M,
            ‖gradient (G.g j) (reparamMap (G.g j) (hg j) (φ₀ j) (z.2 j))‖ ^ 2 *
              (partialMax G.L z.1 z.2 j) ^ 2 = 0 := by
          rw [← hsum_zero]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [HiddenGame.transformedMaxVec_apply, partialMax_apply, RCLike.inner_apply,
            conj_trivial]
          ring
        ext j
        have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          mul_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsum_sq j (Finset.mem_univ j)
        rw [mul_eq_zero] at hj
        have hnorm_ne : ‖gradient (G.g j) (reparamMap (G.g j) (hg j) (φ₀ j) (z.2 j))‖ ^ 2 ≠ 0 :=
          pow_ne_zero 2 (norm_ne_zero_iff.mpr
            (gradient_reparamMap_ne_zero (G.gContDiff j) (hg j) (hne_g j) (z.2 j)))
        have hpart : partialMax G.L z.1 z.2 j = 0 := sq_eq_zero_iff.mp (hj.resolve_left hnorm_ne)
        simpa only [partialMax_apply, PiLp.zero_apply] using hpart
      exact (mem_vonNeumannSolutions_iff_gradient_eq_zero G.LConvexConcave
        (differentiableAt_L_fst G z.1 z.2) (differentiableAt_L_snd G z.1 z.2)).mpr
        ⟨hgrad_x, hgrad_y⟩
    · have hδ_snd : ∀ t : ℝ, (δ t).2 = q := fun t ↦
        eq_of_strictConcaveOn_saddle hpq hsconc (hL_eq t).1
      have hgrad_y : gradient (fun v ↦ G.L z.1 v) z.2 = 0 := by
        have hderiv_const : HasDerivAt (fun t : ℝ ↦ (δ t).2) 0 0 :=
          (hasDerivAt_const (0 : ℝ) q).congr_of_eventuallyEq (Eventually.of_forall hδ_snd)
        have hderiv_sol : HasDerivAt (fun t : ℝ ↦ (δ t).2)
            (G.transformedMaxVec hg φ₀ z.1 z.2) 0 := by
          have h1 : HasDerivAt
              (fun t : ℝ ↦
                ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin M))
                  (δ t))
              (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin M))
                (G.transformedVec hf hg θ₀ φ₀ (δ 0))) 0 :=
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N))
              (EuclideanSpace ℝ (Fin M))).hasFDerivAt.comp_hasDerivAt 0 (hδ 0).2
          simpa only [ContinuousLinearMap.coe_snd', Function.comp_def, hδ0,
            HiddenGame.transformedVec_apply] using h1
        have hv0 : G.transformedMaxVec hg φ₀ z.1 z.2 = 0 := hderiv_sol.unique hderiv_const
        ext j
        have hj := congrArg (fun v : EuclideanSpace ℝ (Fin M) ↦ v j) hv0
        rw [HiddenGame.transformedMaxVec_apply, PiLp.zero_apply, mul_eq_zero] at hj
        have hnorm_ne : ‖gradient (G.g j) (reparamMap (G.g j) (hg j) (φ₀ j) (z.2 j))‖ ^ 2 ≠ 0 :=
          pow_ne_zero 2 (norm_ne_zero_iff.mpr
            (gradient_reparamMap_ne_zero (G.gContDiff j) (hg j) (hne_g j) (z.2 j)))
        have hpart : partialMax G.L z.1 z.2 j = 0 := hj.resolve_left hnorm_ne
        simpa only [partialMax_apply, PiLp.zero_apply] using hpart
      have hgrad_x : gradient (fun u ↦ G.L u z.2) z.1 = 0 := by
        have hz_snd : z.2 = q := by
          rw [← hδ0]
          exact hδ_snd 0
        have hconst_L : ∀ t : ℝ, G.L (δ t).1 z.2 = G.L p q := fun t ↦ by
          rw [hz_snd]
          exact (hL_eq t).2
        have hderiv_const : HasDerivAt (fun t : ℝ ↦ G.L (δ t).1 z.2) 0 0 :=
          (hasDerivAt_const (0 : ℝ) (G.L p q)).congr_of_eventuallyEq
            (Eventually.of_forall hconst_L)
        have hderiv_fst : HasDerivAt (fun t : ℝ ↦ (δ t).1)
            (G.transformedMinVec hf θ₀ z.1 z.2) 0 := by
          have h1 : HasDerivAt
              (fun t : ℝ ↦
                ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin M))
                  (δ t))
              (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin M))
                (G.transformedVec hf hg θ₀ φ₀ (δ 0))) 0 :=
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N))
              (EuclideanSpace ℝ (Fin M))).hasFDerivAt.comp_hasDerivAt 0 (hδ 0).2
          simpa only [ContinuousLinearMap.coe_fst', Function.comp_def, hδ0,
            HiddenGame.transformedVec_apply] using h1
        have hderiv_L : HasDerivAt (fun t : ℝ ↦ G.L (δ t).1 z.2)
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
              (gradient (fun u ↦ G.L u z.2) z.1) (G.transformedMinVec hf θ₀ z.1 z.2)) 0 := by
          have hf0 : (δ 0).1 = z.1 := by simp [hδ0]
          have hfd : HasFDerivAt (fun u ↦ G.L u z.2)
              (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
                (gradient (fun u ↦ G.L u z.2) z.1)) ((δ 0).1) := by
            rw [hf0]
            exact (differentiableAt_L_fst G z.1 z.2).hasGradientAt.hasFDerivAt
          exact hfd.comp_hasDerivAt 0 hderiv_fst
        have hsum_zero : ⟪gradient (fun u ↦ G.L u z.2) z.1,
            G.transformedMinVec hf θ₀ z.1 z.2⟫_ℝ = 0 := by
          simpa only [InnerProductSpace.toDual_apply_apply] using
            hderiv_L.unique hderiv_const
        have hsum_sq : ∑ i : Fin N,
            ‖gradient (G.f i) (reparamMap (G.f i) (hf i) (θ₀ i) (z.1 i))‖ ^ 2 *
              (partialMin G.L z.1 z.2 i) ^ 2 = 0 := by
          have hneg : -⟪gradient (fun u ↦ G.L u z.2) z.1,
              G.transformedMinVec hf θ₀ z.1 z.2⟫_ℝ = 0 := by
            rw [hsum_zero, neg_zero]
          rw [PiLp.inner_apply, ← Finset.sum_neg_distrib] at hneg
          rw [← hneg]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [HiddenGame.transformedMinVec_apply, partialMin_apply, RCLike.inner_apply,
            conj_trivial]
          ring
        ext i
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          mul_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsum_sq i (Finset.mem_univ i)
        rw [mul_eq_zero] at hi
        have hnorm_ne : ‖gradient (G.f i) (reparamMap (G.f i) (hf i) (θ₀ i) (z.1 i))‖ ^ 2 ≠ 0 :=
          pow_ne_zero 2 (norm_ne_zero_iff.mpr
            (gradient_reparamMap_ne_zero (G.fContDiff i) (hf i) (hne_f i) (z.1 i)))
        have hpart : partialMin G.L z.1 z.2 i = 0 := sq_eq_zero_iff.mp (hi.resolve_left hnorm_ne)
        simpa only [partialMin_apply, PiLp.zero_apply] using hpart
      exact (mem_vonNeumannSolutions_iff_gradient_eq_zero G.LConvexConcave
        (differentiableAt_L_fst G z.1 z.2) (differentiableAt_L_snd G z.1 z.2)).mpr
        ⟨hgrad_x, hgrad_y⟩
  exact ⟨hmem_vn, hsafe_z⟩

/-- **LaSalle Asymptotic Stability Lemma (`\label{lemma:las}`)**: for a strictly convex-concave
`HiddenGame`, if `Z = {z ∈ vonNeumannSolutions G.L | IsSafeInit G hf hg θ₀ φ₀ z.1 z.2}` is
nonempty, then `Z` is asymptotically stable for `G.transformedVec` on `G.transformedDomain`. -/
theorem lemma_las (G : HiddenGame N M n₁ m₁)
    {hf : ∀ i, HasCompleteGradFlow (G.f i)} {hg : ∀ j, HasCompleteGradFlow (G.g j)}
    (hStrict : IsStrictlyConvexConcave G.L)
    {θ₀ : MinParam n₁} {φ₀ : MaxParam m₁}
    (hZ_ne : {z ∈ vonNeumannSolutions G.L | IsSafeInit G hf hg θ₀ φ₀ z.1 z.2}.Nonempty) :
    IsSetAsymptoticallyStable (G.transformedVec hf hg θ₀ φ₀)
      (G.transformedDomain hf hg θ₀ φ₀)
      {z ∈ vonNeumannSolutions G.L | IsSafeInit G hf hg θ₀ φ₀ z.1 z.2} := by
  let Z := {z ∈ vonNeumannSolutions G.L | IsSafeInit G hf hg θ₀ φ₀ z.1 z.2}
  let D := G.transformedDomain hf hg θ₀ φ₀
  let v := G.transformedVec hf hg θ₀ φ₀
  obtain ⟨⟨p, q⟩, hpq, hsafe⟩ := hZ_ne
  obtain ⟨hne_f, hne_g, -, -⟩ := isSafeInit_iff.mp hsafe
  have hD_open : IsOpen D := G.isOpen_transformedDomain hf hg hne_f hne_g
  have hZ_sub_D : Z ⊆ D := fun _ hz ↦ hz.2.mem_transformedDomain
  have hv_lip : LocallyLipschitzOn D v :=
    locallyLipschitzOn_of_contDiffOn_isOpen hD_open (G.contDiffOn_transformedVec hf hg)
  refine ⟨D, hD_open, hZ_sub_D, Subset.rfl, fun y hy ↦ ?_, fun y hy γ hγ ↦ ?_⟩
  · obtain ⟨γ, hγ, -⟩ := existsUnique_globalForwardODESol_transformedVec G hsafe hpq hy
    exact ⟨γ, hγ⟩
  · let Ω := {xy ∈ D |
      hccLyapunov G hf hg θ₀ φ₀ p q xy ≤ hccLyapunov G hf hg θ₀ φ₀ p q y}
    have htrap := isCompactTrapping_hccLyapunov_sublevel G hsafe hpq
      (hccLyapunov G hf hg θ₀ φ₀ p q y)
    have hlas := lasalle_invariance_of_isCompactTrapping hv_lip htrap ⟨hy, le_rfl⟩ hγ
      (fun _ hxy ↦ hasFDerivAt_hccLyapunov hsafe hxy)
      (fun xy _ ↦ hccLyapunovFDeriv_transformedVec_nonpos hsafe hpq xy)
    have hM_sub_Z := largestInvariantSubset_sub_safeSaddle G hStrict hsafe hpq htrap.2.1
    have hγΩ : ∀ t ≥ 0, γ t ∈ Ω := fun t ht ↦
      htrap.2.mem_of_isGlobalForwardODESol ⟨hy, le_rfl⟩ hγ ht
    have hlim_ne : (PositiveLimitSet γ).Nonempty :=
      (approachesSet_positiveLimitSet_of_isCompact htrap.1 hγΩ).1
    have hM_ne : (largestInvariantSubset v _).Nonempty :=
      hlim_ne.mono hlas.1
    exact approachesSet_mono hM_ne hM_sub_Z hlas.2

end StrictLaSalle

/-! ### 2. Convergence to Safe Equilibria (`\label{th:strict-convergence}`) -/

section StrictConvergence

variable {N M : ℕ} {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ}

/-- **Transformed-space strict convergence theorem**: any global forward trajectory of
`G.transformedVec` in `G.transformedDomain` for a strictly convex-concave `HiddenGame` with
nonempty safe equilibrium set `Z` converges pointwise to some `(p, q) ∈ Z`. -/
theorem th_strict_convergence_transformed (G : HiddenGame N M n₁ m₁)
    {hf : ∀ i, HasCompleteGradFlow (G.f i)} {hg : ∀ j, HasCompleteGradFlow (G.g j)}
    (hStrict : IsStrictlyConvexConcave G.L)
    {θ₀ : MinParam n₁} {φ₀ : MaxParam m₁}
    (hZ_ne : {z ∈ vonNeumannSolutions G.L | IsSafeInit G hf hg θ₀ φ₀ z.1 z.2}.Nonempty)
    {xy₀ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)}
    (hxy₀ : xy₀ ∈ G.transformedDomain hf hg θ₀ φ₀)
    {γ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)}
    (hγ : ODE.IsGlobalForwardODESol (G.transformedVec hf hg θ₀ φ₀)
      (G.transformedDomain hf hg θ₀ φ₀) xy₀ γ) :
    ∃ z ∈ {z ∈ vonNeumannSolutions G.L | IsSafeInit G hf hg θ₀ φ₀ z.1 z.2},
      Tendsto γ atTop (𝓝 z) := by
  let Z := {z ∈ vonNeumannSolutions G.L | IsSafeInit G hf hg θ₀ φ₀ z.1 z.2}
  let D := G.transformedDomain hf hg θ₀ φ₀
  let v := G.transformedVec hf hg θ₀ φ₀
  obtain ⟨⟨p, q⟩, hpq, hsafe⟩ := hZ_ne
  obtain ⟨hne_f, hne_g, -, -⟩ := isSafeInit_iff.mp hsafe
  have hD_open : IsOpen D := G.isOpen_transformedDomain hf hg hne_f hne_g
  have hv_lip : LocallyLipschitzOn D v :=
    locallyLipschitzOn_of_contDiffOn_isOpen hD_open (G.contDiffOn_transformedVec hf hg)
  have htrap := isCompactTrapping_hccLyapunov_sublevel G hsafe hpq
    (hccLyapunov G hf hg θ₀ φ₀ p q xy₀)
  have hlas := lasalle_invariance_of_isCompactTrapping hv_lip htrap ⟨hxy₀, le_rfl⟩ hγ
    (fun _ hxy ↦ hasFDerivAt_hccLyapunov hsafe hxy)
    (fun xy _ ↦ hccLyapunovFDeriv_transformedVec_nonpos hsafe hpq xy)
  have hlim_sub_Z : PositiveLimitSet γ ⊆ Z :=
    hlas.1.trans (largestInvariantSubset_sub_safeSaddle G hStrict hsafe hpq htrap.2.1)
  have hγK : ∀ t ≥ 0, γ t ∈ {xy ∈ D |
      hccLyapunov G hf hg θ₀ φ₀ p q xy ≤ hccLyapunov G hf hg θ₀ φ₀ p q xy₀} :=
    fun t ht ↦ htrap.2.mem_of_isGlobalForwardODESol ⟨hxy₀, le_rfl⟩ hγ ht
  exact exists_tendsto_of_isCompact_of_subset_isLyapunovStable hD_open htrap.1 hγ hγK
    hlim_sub_Z (fun _ hz ↦ hz.2.mem_transformedDomain)
    fun z hz ↦ th_conv_conc_transformed G hz.2 hz.1

/-- **Main Strict Convergence Theorem (`\label{th:strict-convergence}`)**: for a strictly
convex-concave `HiddenGame` with nonempty safe equilibrium set
`Z = {z ∈ vonNeumannSolutions G.L | IsSafeInit G hf hg θ₀ φ₀ z.1 z.2}`, every global forward GDA
trajectory `(θ, φ)` starting at `(θ₀, φ₀)` maps in operator space to a curve converging to some
`z ∈ Z` as `t → +∞` (and such a unique global GDA trajectory exists). -/
theorem th_strict_convergence (G : HiddenGame N M n₁ m₁)
    {hf : ∀ i, HasCompleteGradFlow (G.f i)} {hg : ∀ j, HasCompleteGradFlow (G.g j)}
    (hStrict : IsStrictlyConvexConcave G.L)
    {θ₀ : MinParam n₁} {φ₀ : MaxParam m₁}
    (hZ_ne : {z ∈ vonNeumannSolutions G.L | IsSafeInit G hf hg θ₀ φ₀ z.1 z.2}.Nonempty)
    {θ : ℝ → MinParam n₁} {φ : ℝ → MaxParam m₁}
    (hsol : ODE.IsGlobalForwardODESol G.gdaVec Set.univ (θ₀, φ₀) (fun t ↦ (θ t, φ t))) :
    ∃ z ∈ {z ∈ vonNeumannSolutions G.L | IsSafeInit G hf hg θ₀ φ₀ z.1 z.2},
      Tendsto (fun t ↦ (G.evalMin (θ t), G.evalMax (φ t))) atTop (𝓝 z) := by
  obtain ⟨hmem, -, -, htr_sol⟩ := theorem_reparametrization G hf hg hsol
  have h0 : (G.evalMin θ₀, G.evalMax φ₀) ∈ G.transformedDomain hf hg θ₀ φ₀ := by
    have hθ0 : θ 0 = θ₀ := congrArg Prod.fst hsol.apply_zero
    have hφ0 : φ 0 = φ₀ := congrArg Prod.snd hsol.apply_zero
    simpa only [hθ0, hφ0] using hmem 0 le_rfl
  exact th_strict_convergence_transformed G hStrict hZ_ne h0 htr_sol

end StrictConvergence

/-! ### 3. Global Asymptotic Stability Under Universal Safety (`\label{cor:global-conv}`) -/

section GlobalConvergence

variable {N M : ℕ} {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ}

/-- **Parameter-space pointwise convergence under strict convexity-concavity and safety**:
if `Z(θ₀, φ₀)` is nonempty, then any global forward GDA trajectory `(θ, φ)` starting at
`(θ₀, φ₀)` converges pointwise in parameter space to `(θStar, φStar)` with
`(G.evalMin θStar, G.evalMax φStar) ∈ Z(θ₀, φ₀)`. -/
theorem tendsto_gda_of_strictlyConvexConcave_of_safe (G : HiddenGame N M n₁ m₁)
    {hf : ∀ i, HasCompleteGradFlow (G.f i)} {hg : ∀ j, HasCompleteGradFlow (G.g j)}
    (hStrict : IsStrictlyConvexConcave G.L)
    {θ₀ : MinParam n₁} {φ₀ : MaxParam m₁}
    (hZ_ne : {z ∈ vonNeumannSolutions G.L | IsSafeInit G hf hg θ₀ φ₀ z.1 z.2}.Nonempty)
    {θ : ℝ → MinParam n₁} {φ : ℝ → MaxParam m₁}
    (hsol : ODE.IsGlobalForwardODESol G.gdaVec Set.univ (θ₀, φ₀) (fun t ↦ (θ t, φ t))) :
    ∃ θStar : MinParam n₁, ∃ φStar : MaxParam m₁,
      (G.evalMin θStar, G.evalMax φStar) ∈
        {z ∈ vonNeumannSolutions G.L | IsSafeInit G hf hg θ₀ φ₀ z.1 z.2} ∧
      Tendsto (fun t ↦ (θ t, φ t)) atTop (𝓝 (θStar, φStar)) := by
  obtain ⟨-, hrec_f, hrec_g, htr_sol⟩ := theorem_reparametrization G hf hg hsol
  have htr_mem0 : (G.evalMin θ₀, G.evalMax φ₀) ∈ G.transformedDomain hf hg θ₀ φ₀ := by
    have hθ0 : θ 0 = θ₀ := congrArg Prod.fst hsol.apply_zero
    have hφ0 : φ 0 = φ₀ := congrArg Prod.snd hsol.apply_zero
    simpa only [hθ0, hφ0] using htr_sol.mem_domain le_rfl
  obtain ⟨⟨p, q⟩, ⟨hpq, hsafe⟩, hlim⟩ :=
    th_strict_convergence_transformed G hStrict hZ_ne htr_mem0 htr_sol
  obtain ⟨-, -, hp_mem, hq_mem⟩ := isSafeInit_iff.mp hsafe
  let θStar : MinParam n₁ :=
    WithLp.toLp 2 (fun i ↦ reparamMap (G.f i) (hf i) (θ₀ i) (p i))
  let φStar : MaxParam m₁ :=
    WithLp.toLp 2 (fun j ↦ reparamMap (G.g j) (hg j) (φ₀ j) (q j))
  have hevMin : G.evalMin θStar = p := by
    ext i
    rw [G.evalMin_apply]
    exact eval_reparamMap (G.f i) (hf i) (θ₀ i) (hp_mem i)
  have hevMax : G.evalMax φStar = q := by
    ext j
    rw [G.evalMax_apply]
    exact eval_reparamMap (G.g j) (hg j) (φ₀ j) (hq_mem j)
  have htend_θ : Tendsto θ atTop (𝓝 θStar) := by
    have hcont : Continuous (WithLp.toLp 2 :
        (∀ i : Fin N, EuclideanSpace ℝ (Fin (n₁ i))) → MinParam n₁) :=
      PiLp.continuous_toLp 2 (fun i ↦ EuclideanSpace ℝ (Fin (n₁ i)))
    have hpi : Tendsto (fun t i ↦ reparamMap (G.f i) (hf i) (θ₀ i) (G.f i (θ t i)))
        atTop (𝓝 (fun i ↦ reparamMap (G.f i) (hf i) (θ₀ i) (p i))) := by
      rw [tendsto_pi_nhds]
      intro i
      have hcoord : Tendsto (fun t ↦ G.f i (θ t i)) atTop (𝓝 (p i)) := by
        have h1 := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ ℝ) i).continuous.comp
          continuous_fst).continuousAt.tendsto.comp hlim
        simpa only [Function.comp_def, PiLp.proj_apply, G.evalMin_apply] using h1
      have hrep_cont : ContinuousAt (reparamMap (G.f i) (hf i) (θ₀ i)) (p i) := by
        have hne_i := (isSafeInit_iff.mp hsafe).1 i
        exact (continuousOn_reparamMap (G.fContDiff i) (hf i) (θ₀ i)).continuousAt
          ((isOpen_gradFlowRange (G.fContDiff i) (hf i) hne_i).mem_nhds (hp_mem i))
      exact hrep_cont.tendsto.comp hcoord
    refine (hcont.continuousAt.tendsto.comp hpi).congr'
      (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
    ext i k
    exact congrArg (fun v : EuclideanSpace ℝ (Fin (n₁ i)) ↦ v k) (hrec_f t ht i)
  have htend_φ : Tendsto φ atTop (𝓝 φStar) := by
    have hcont : Continuous (WithLp.toLp 2 :
        (∀ j : Fin M, EuclideanSpace ℝ (Fin (m₁ j))) → MaxParam m₁) :=
      PiLp.continuous_toLp 2 (fun j ↦ EuclideanSpace ℝ (Fin (m₁ j)))
    have hpi : Tendsto (fun t j ↦ reparamMap (G.g j) (hg j) (φ₀ j) (G.g j (φ t j)))
        atTop (𝓝 (fun j ↦ reparamMap (G.g j) (hg j) (φ₀ j) (q j))) := by
      rw [tendsto_pi_nhds]
      intro j
      have hcoord : Tendsto (fun t ↦ G.g j (φ t j)) atTop (𝓝 (q j)) := by
        have h1 := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin M ↦ ℝ) j).continuous.comp
          continuous_snd).continuousAt.tendsto.comp hlim
        simpa only [Function.comp_def, PiLp.proj_apply, G.evalMax_apply] using h1
      have hrep_cont : ContinuousAt (reparamMap (G.g j) (hg j) (φ₀ j)) (q j) := by
        have hne_j := (isSafeInit_iff.mp hsafe).2.1 j
        exact (continuousOn_reparamMap (G.gContDiff j) (hg j) (φ₀ j)).continuousAt
          ((isOpen_gradFlowRange (G.gContDiff j) (hg j) hne_j).mem_nhds (hq_mem j))
      exact hrep_cont.tendsto.comp hcoord
    refine (hcont.continuousAt.tendsto.comp hpi).congr'
      (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
    ext j k
    exact congrArg (fun v : EuclideanSpace ℝ (Fin (m₁ j)) ↦ v k) (hrec_g t ht j)
  refine ⟨θStar, φStar, ?_, htend_θ.prodMk_nhds htend_φ⟩
  rw [hevMin, hevMax]
  exact ⟨hpq, hsafe⟩

/-- **Global Asymptotic Stability Corollary (`\label{cor:global-conv}`)**: if `G.L` is strictly
convex-concave and every initialization `(θ₀, φ₀)` is safe for at least one von Neumann solution
of `G.L`, then the pullback equilibrium set
`{(θStar, φStar) | (G.evalMin θStar, G.evalMax φStar) ∈ vonNeumannSolutions G.L}` is globally
asymptotically stable for `G.gdaVec` on `Set.univ`. -/
theorem cor_global_conv (G : HiddenGame N M n₁ m₁)
    (hf : ∀ i, HasCompleteGradFlow (G.f i)) (hg : ∀ j, HasCompleteGradFlow (G.g j))
    (hStrict : IsStrictlyConvexConcave G.L)
    (hall_safe : ∀ θ₀ : MinParam n₁, ∀ φ₀ : MaxParam m₁,
      {z ∈ vonNeumannSolutions G.L | IsSafeInit G hf hg θ₀ φ₀ z.1 z.2}.Nonempty) :
    IsGloballySetAsymptoticallyStable G.gdaVec Set.univ
      {θφ : MinParam n₁ × MaxParam m₁ |
        (G.evalMin θφ.1, G.evalMax θφ.2) ∈ vonNeumannSolutions G.L} := by
  refine ⟨fun ⟨θ₀, φ₀⟩ _ ↦ ?_, fun ⟨θ₀, φ₀⟩ _ γ hγ ↦ ?_⟩
  · obtain ⟨⟨p, q⟩, hpq, hsafe⟩ := hall_safe θ₀ φ₀
    obtain ⟨η, hη, -⟩ := existsUnique_globalForwardODESol_gdaVec G hsafe hpq
    exact ⟨η, hη⟩
  · have hγ' : ODE.IsGlobalForwardODESol G.gdaVec Set.univ (θ₀, φ₀)
        (fun t ↦ ((γ t).1, (γ t).2)) := hγ
    obtain ⟨θStar, φStar, ⟨hmem_vn, -⟩, htend⟩ :=
      tendsto_gda_of_strictlyConvexConcave_of_safe G hStrict (hall_safe θ₀ φ₀) hγ'
    exact approachesSet_of_tendsto hmem_vn htend

end GlobalConvergence

/-! ### 4. Classical Non-Hidden Corollaries and 1D Regularized WGAN Witness -/

section NonHiddenAndWGAN

/-- **Classical non-hidden local asymptotic stability (`\label{coro:non-hidden-lemma-las}`,
`\label{coro:non-hidden-strict-las}`)**: for a strictly convex-concave `C²` game `L` with
nonempty equilibrium set, `vonNeumannSolutions L` is locally asymptotically stable for the
transformed non-hidden GDA vector field on `Set.univ`. -/
theorem coro_non_hidden_lemma_las {N M : ℕ}
    (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (hLC : ContDiff ℝ 2 (Function.uncurry L)) (hStrict : IsStrictlyConvexConcave L)
    (hne : (vonNeumannSolutions L).Nonempty)
    (θ₀ : MinParam (fun _ : Fin N ↦ 1)) (φ₀ : MaxParam (fun _ : Fin M ↦ 1)) :
    IsSetAsymptoticallyStable
      ((evalHiddenGame L hLC hStrict.isConvexConcave).transformedVec
        (fun _ ↦ hasCompleteGradFlow_coordZero)
        (fun _ ↦ hasCompleteGradFlow_coordZero) θ₀ φ₀)
      Set.univ (vonNeumannSolutions L) := by
  let Gev := evalHiddenGame L hLC hStrict.isConvexConcave
  let hf : ∀ i : Fin N, HasCompleteGradFlow (Gev.f i) :=
    fun _ ↦ hasCompleteGradFlow_coordZero
  let hg : ∀ j : Fin M, HasCompleteGradFlow (Gev.g j) :=
    fun _ ↦ hasCompleteGradFlow_coordZero
  have hdom : Gev.transformedDomain hf hg θ₀ φ₀ = Set.univ := by
    ext xy
    simp only [Set.mem_univ, iff_true]
    exact (Gev.mem_transformedDomain_iff hf hg).mpr
      ⟨fun i ↦ by change xy.1 i ∈ gradFlowRange coordZero hasCompleteGradFlow_coordZero (θ₀ i)
                  simp,
       fun j ↦ by change xy.2 j ∈ gradFlowRange coordZero hasCompleteGradFlow_coordZero (φ₀ j)
                  simp⟩
  have hZ_eq : {z ∈ vonNeumannSolutions Gev.L | IsSafeInit Gev hf hg θ₀ φ₀ z.1 z.2} =
      vonNeumannSolutions L := by
    ext z
    simp only [mem_sep_iff, Gev, evalHiddenGame_L, and_iff_left_iff_imp]
    intro _
    exact isSafeInit_evalHiddenGame L hLC hStrict.isConvexConcave θ₀ φ₀ z.1 z.2
  have hlas := lemma_las Gev hStrict (by
    rw [hZ_eq]
    exact hne)
  rw [hdom, hZ_eq] at hlas
  exact hlas

/-- **Classical non-hidden parameter-space asymptotic stability
(`\label{coro:non-hidden-strict-las}`)**: the pullback equilibrium set of
`evalHiddenGame L hLC hStrict.isConvexConcave` is globally asymptotically stable for `gdaVec` on
`Set.univ`. -/
theorem coro_non_hidden_strict_las {N M : ℕ}
    (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (hLC : ContDiff ℝ 2 (Function.uncurry L)) (hStrict : IsStrictlyConvexConcave L)
    (hne : (vonNeumannSolutions L).Nonempty) :
    IsGloballySetAsymptoticallyStable
      (evalHiddenGame L hLC hStrict.isConvexConcave).gdaVec Set.univ
      {θφ : MinParam (fun _ : Fin N ↦ 1) × MaxParam (fun _ : Fin M ↦ 1) |
        ((evalHiddenGame L hLC hStrict.isConvexConcave).evalMin θφ.1,
         (evalHiddenGame L hLC hStrict.isConvexConcave).evalMax θφ.2) ∈
          vonNeumannSolutions L} :=
  cor_global_conv (evalHiddenGame L hLC hStrict.isConvexConcave)
    (fun _ ↦ hasCompleteGradFlow_coordZero) (fun _ ↦ hasCompleteGradFlow_coordZero)
    hStrict fun θ₀ φ₀ ↦ by
      obtain ⟨⟨p, q⟩, hpq⟩ := hne
      exact ⟨(p, q), hpq, isSafeInit_evalHiddenGame L hLC hStrict.isConvexConcave θ₀ φ₀ p q⟩

/-- **Classical non-hidden strict convergence (`\label{coro:non-hidden-strict-convex-concave}`)**:
every global forward GDA trajectory of `evalHiddenGame L hLC hStrict.isConvexConcave` converges
pointwise to a saddle point in `vonNeumannSolutions L`. -/
theorem coro_non_hidden_strict_convex_concave {N M : ℕ}
    (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (hLC : ContDiff ℝ 2 (Function.uncurry L)) (hStrict : IsStrictlyConvexConcave L)
    (hne : (vonNeumannSolutions L).Nonempty)
    {θ₀ : MinParam (fun _ : Fin N ↦ 1)} {φ₀ : MaxParam (fun _ : Fin M ↦ 1)}
    {θ : ℝ → MinParam (fun _ : Fin N ↦ 1)} {φ : ℝ → MaxParam (fun _ : Fin M ↦ 1)}
    (hsol : ODE.IsGlobalForwardODESol
      (evalHiddenGame L hLC hStrict.isConvexConcave).gdaVec Set.univ (θ₀, φ₀)
      (fun t ↦ (θ t, φ t))) :
    ∃ z ∈ vonNeumannSolutions L,
      Tendsto (fun t ↦
        ((evalHiddenGame L hLC hStrict.isConvexConcave).evalMin (θ t),
         (evalHiddenGame L hLC hStrict.isConvexConcave).evalMax (φ t)))
        atTop (𝓝 z) := by
  obtain ⟨z, hz, htend⟩ := th_strict_convergence
    (evalHiddenGame L hLC hStrict.isConvexConcave) hStrict
    (by
      obtain ⟨⟨p, q⟩, hpq⟩ := hne
      exact ⟨(p, q), hpq, isSafeInit_evalHiddenGame L hLC hStrict.isConvexConcave θ₀ φ₀ p q⟩)
    hsol
  exact ⟨z, hz.1, htend⟩

/-- `(0, 0)` is the unique von Neumann solution of the 1D regularized WGAN utility `wganL`. -/
theorem vonNeumannSolutions_wganL_eq_singleton :
    vonNeumannSolutions wganL =
      {((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1)))} := by
  ext ⟨p, q⟩
  refine ⟨fun hpq ↦ ?_, fun hpq ↦ by
    rw [mem_singleton_iff] at hpq
    rw [hpq]
    exact zero_mem_vonNeumannSolutions_wganL⟩
  have h1 : ∀ y : EuclideanSpace ℝ (Fin 1), p 0 * y 0 - (y 0) ^ 2 / 2 ≤ p 0 * q 0 - (q 0) ^ 2 / 2 :=
    fun y ↦ by simpa only [wganL_apply] using (mem_vonNeumannSolutions_iff.mp hpq p y).1
  have h2 : ∀ x : EuclideanSpace ℝ (Fin 1), p 0 * q 0 - (q 0) ^ 2 / 2 ≤ x 0 * q 0 - (q 0) ^ 2 / 2 :=
    fun x ↦ by simpa only [wganL_apply] using (mem_vonNeumannSolutions_iff.mp hpq x q).2
  have hq_eq : q 0 = p 0 := by
    have h := h1 (EuclideanSpace.single 0 (p 0))
    simp only [PiLp.single_eq_same] at h
    nlinarith [sq_nonneg (p 0 - q 0)]
  have hp_eq : p 0 = 0 := by
    have hq_zero : q 0 = 0 := by
      have ha := h2 (EuclideanSpace.single 0 (p 0 - 1))
      have hb := h2 (EuclideanSpace.single 0 (p 0 + 1))
      simp only [PiLp.single_eq_same] at ha hb
      linarith
    linarith
  have hq_zero : q 0 = 0 := by linarith
  rw [mem_singleton_iff]
  refine Prod.ext ?_ ?_
  · ext k; fin_cases k; exact hp_eq
  · ext k; fin_cases k; exact hq_zero

/-- **1D Regularized WGAN Convergence (`contents/insights.tex:30-41`)**: for `αstar ≠ 0` and any
nonzero generator parameter `θ₀ ≠ 0`, `wganHiddenGame αstar` admits a unique global GDA trajectory
`(θ, φ)` on `[0, ∞)`, and its operator outputs `(evalMin (θ t), evalMax (φ t))` converge to `(0, 0)`
(so `α(t)^2 → αstar^2` and `v(t) → 0`). -/
theorem wganHiddenGame_converges_to_zero {αstar : ℝ} (hαstar : αstar ≠ 0)
    {θ₀ : MinParam (fun _ : Fin 1 ↦ 1)} (hθ₀ : θ₀ ≠ 0)
    (φ₀ : MaxParam (fun _ : Fin 1 ↦ 1)) :
    ∃ γ : ℝ → MinParam (fun _ : Fin 1 ↦ 1) × MaxParam (fun _ : Fin 1 ↦ 1),
      ODE.IsGlobalForwardODESol (wganHiddenGame αstar).gdaVec Set.univ (θ₀, φ₀) γ ∧
      (∀ η : ℝ → MinParam (fun _ : Fin 1 ↦ 1) × MaxParam (fun _ : Fin 1 ↦ 1),
        ODE.IsGlobalForwardODESol (wganHiddenGame αstar).gdaVec Set.univ (θ₀, φ₀) η →
        Set.EqOn η γ (Set.Ici 0)) ∧
      Tendsto (fun t ↦
        ((wganHiddenGame αstar).evalMin (γ t).1, (wganHiddenGame αstar).evalMax (γ t).2))
        atTop (𝓝 (0, 0)) := by
  have hsafe := isSafeInit_wganHiddenGame_of_ne_zero hαstar hθ₀ φ₀
  obtain ⟨γ, hγ, huniq⟩ := existsUnique_globalForwardODESol_gdaVec (wganHiddenGame αstar)
    hsafe zero_mem_vonNeumannSolutions_wganL
  have hZ_ne : {z ∈ vonNeumannSolutions (wganHiddenGame αstar).L |
      IsSafeInit (wganHiddenGame αstar)
        (fun _ ↦ hasCompleteGradFlow_wganF αstar) (fun _ ↦ hasCompleteGradFlow_coordZero)
        θ₀ φ₀ z.1 z.2}.Nonempty :=
    ⟨(0, 0), zero_mem_vonNeumannSolutions_wganL, hsafe⟩
  have hγ' : ODE.IsGlobalForwardODESol (wganHiddenGame αstar).gdaVec Set.univ (θ₀, φ₀)
      (fun t ↦ ((γ t).1, (γ t).2)) := hγ
  obtain ⟨z, ⟨hz_vn, -⟩, htend⟩ := th_strict_convergence (wganHiddenGame αstar)
    isStrictlyConvexConcave_wganL hZ_ne hγ'
  have hz_zero : z = (0, 0) := by
    have hz_sing : z ∈ ({((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1)))} :
        Set _) := by
      rw [← vonNeumannSolutions_wganL_eq_singleton]
      exact hz_vn
    simpa only [mem_singleton_iff] using hz_sing
  rw [hz_zero] at htend
  exact ⟨γ, hγ, huniq, htend⟩

end NonHiddenAndWGAN

end Papers.arxiv_2101_05248
