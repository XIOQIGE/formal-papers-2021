module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkady Leiderman, Vladimir Uspenskij, "Is
   the free locally convex space $L(X)$ nuclear?", arXiv:2106.13413,
   https://arxiv.org/abs/2106.13413. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13413.Defs
import PaperLib.Topology.Compactness.Michael
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Schwartz and Multi-Reflexive Free Locally Convex Spaces (`arXiv:2106.13413`, Section 3)

This module formalizes all results in Section 3 of Leiderman--Uspenskij (`arXiv:2106.13413`)
under standard Lean axioms:

- Lemma 3.2 (`exists_factor_isCompactOperator_of_isSchwartzSpace`): compact-operator
  factorization of continuous linear maps from a Schwartz locally convex space into a Banach
  space;
- Theorem 3.3 (`isMultiReflexive_of_isSchwartzSpace`): every Schwartz locally convex space is
  multi-reflexive;
- Lemma 3.4 (`isCompactOperator_arensEells_sqrt_to_dist`): for a continuous pseudometric `d` on
  a compact space `X`, the canonical operator `B_{\sqrt{d}} →L[ℝ] B_d` between Arens--Eells
  local completions is compact;
- Theorem 3.5 (`isSchwartzSpace_freeLcs_of_compactSpace`) and Theorem 3.6
  (`isMultiReflexive_freeLcs_of_compactSpace`): `L(X)` is Schwartz and multi-reflexive for
  every compact space `X`;
- Theorem 3.7 (`isSchwartzSpace_freeLcs_of_isKOmegaSpace`,
  `isSchwartzSpace_freeLcs_of_locallyCompact_sigmaCompact`): `L(X)` is Schwartz (and
  multi-reflexive when Tychonoff) for `k_ω`-spaces and locally compact `σ`-compact spaces;
- Lemma 3.8 (`exists_countable_weaklyCompact_cover_range_of_isMultiReflexive_freeLcs`),
  Fact 3.9 (`not_isMultiReflexive_freeLcs_of_discrete_uncountable`), Theorem 3.10
  (`isEmbedding_freeLcs_map_subtype_of_isClosed_paracompact`), Corollary 3.11
  (`not_isMultiReflexive_freeLcs_of_metrizable_not_separable`), Fact 3.12
  (`not_isMultiReflexive_freeLcs_metricFan`), Theorem 3.13
  (`tfae_freeLcs_multiReflexive_schwartz_locallyCompact_sigmaCompact`), Corollary 3.14
  (`tfae_freeLcs_multiReflexive_schwartz_locallyCompact_secondCountable`), and Example 3.15
  (`not_isMultiReflexive_freeLcs_irrational`, `not_isMultiReflexive_freeLcs_irrational_of_baire`).
-/

public section

namespace Papers.arxiv_2106_13413

universe u

open Filter Topology Pointwise Function BoundedContinuousFunction
open scoped NNReal ENNReal BoundedContinuousFunction

/-! ### Factorization of Schwartz Spaces (Lemma 3.2 and Theorem 3.3) -/

/-- Lemma 3.2: if `L` is a Schwartz locally convex space, then every
continuous linear map `f : L →L[ℝ] B` into a Banach space `B` admits a factorization
`f = p.comp g` through a Banach space `B₁` with `p : B₁ →L[ℝ] B` a compact operator.
Source correspondence: `main.tex`, Section 3, Lemma 3.2. -/
theorem exists_factor_isCompactOperator_of_isSchwartzSpace (L : Type u) [AddCommGroup L]
    [Module ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L] [IsSchwartzSpace ℝ L]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (f : L →L[ℝ] B) :
    ∃ (B₁ : Type u) (_ : NormedAddCommGroup B₁) (_ : NormedSpace ℝ B₁) (_ : CompleteSpace B₁)
      (g : L →L[ℝ] B₁) (p : B₁ →L[ℝ] B), IsCompactOperator p ∧ f = p.comp g :=
  IsSchwartzSpace.exists_factor_isCompactOperator f

/-- Theorem 3.3: every Hausdorff Schwartz locally convex space is
multi-reflexive.
Source correspondence: `main.tex`, Section 3, Theorem 3.3. -/
theorem isMultiReflexive_of_isSchwartzSpace (L : Type u) [AddCommGroup L] [Module ℝ L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L]
    [LocallyConvexSpace ℝ L] [T2Space L] [IsSchwartzSpace ℝ L] : IsMultiReflexive L :=
  IsSchwartzSpace.toIsMultiReflexive

/-! ### Compactness of `B_{\sqrt{d}} → B_d` and Schwartz `L(X)` on Compact Spaces -/

private theorem exists_nonneg_bound_of_isContinuousPseudoMetric {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {d : X → X → ℝ} (hd : FreeLocallyConvexSpace.IsContinuousPseudoMetric d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : X, d x y ≤ M := by
  by_cases hX : IsEmpty X
  · exact ⟨0, le_rfl, fun x _ ↦ hX.elim x⟩
  · rw [not_isEmpty_iff] at hX
    obtain ⟨M₀, hM₀⟩ :=
      isCompact_univ.bddAbove_image (f := fun p : X × X ↦ d p.1 p.2) hd.continuous.continuousOn
    refine ⟨max M₀ 0, le_max_right M₀ 0, fun x y ↦ ?_⟩
    exact (hM₀ ⟨(x, y), Set.mem_univ _, rfl⟩).trans (le_max_left M₀ 0)

/-- On a compact space `X`, any continuous pseudometric `d` is bounded by a nonnegative multiple
of `Real.sqrt (d x y)`, inducing a domination between the corresponding Arens--Eells
seminorms on `FreeLocallyConvexSpace.zeroSubspace X`.
Source correspondence: `main.tex`, Section 3, before Lemma 3.4. -/
theorem exists_arensEells_dist_le_smul_sqrt {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {d : X → X → ℝ} (hd : FreeLocallyConvexSpace.IsContinuousPseudoMetric d) :
    ∃ C : ℝ≥0, FreeLocallyConvexSpace.arensEellsSeminorm d hd.toIsPseudoMetric ≤
      C • FreeLocallyConvexSpace.arensEellsSeminorm
        (fun x y ↦ Real.sqrt (d x y)) hd.sqrt.toIsPseudoMetric := by
  obtain ⟨M, _, hM⟩ := exists_nonneg_bound_of_isContinuousPseudoMetric hd
  refine ⟨⟨Real.sqrt M, Real.sqrt_nonneg M⟩, ?_⟩
  refine FreeLocallyConvexSpace.arensEellsSeminorm_le_smul_of_le
    hd.toIsPseudoMetric hd.sqrt.toIsPseudoMetric fun x y ↦ ?_
  have hd_nonneg : 0 ≤ d x y := hd.nonneg x y
  calc d x y = Real.sqrt (d x y) * Real.sqrt (d x y) := (Real.mul_self_sqrt hd_nonneg).symm
    _ ≤ Real.sqrt M * Real.sqrt (d x y) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hM x y)) (Real.sqrt_nonneg _)

private def pointedLipschitzSet {X : Type u} [TopologicalSpace X] (d : X → X → ℝ) (x₀ : X) :
    Set (BoundedContinuousFunction X ℝ) :=
  {f : BoundedContinuousFunction X ℝ | f x₀ = 0 ∧ ∀ x y : X, |f x - f y| ≤ d x y}

private theorem isCompact_pointedLipschitzSet {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {d : X → X → ℝ} (hd : FreeLocallyConvexSpace.IsContinuousPseudoMetric d) (x₀ : X) :
    IsCompact (pointedLipschitzSet d x₀) := by
  obtain ⟨M, _, hM⟩ := exists_nonneg_bound_of_isContinuousPseudoMetric hd
  refine BoundedContinuousFunction.arzela_ascoli₂
    (Metric.closedBall (0 : ℝ) M) (isCompact_closedBall 0 M)
    (pointedLipschitzSet d x₀) ?_ ?_ ?_
  · have heq_set : pointedLipschitzSet d x₀ =
        {f : BoundedContinuousFunction X ℝ | f x₀ = 0} ∩
          ⋂ (x : X) (y : X), {f : BoundedContinuousFunction X ℝ | |f x - f y| ≤ d x y} := by
      ext f
      simp [pointedLipschitzSet]
    have heval : ∀ x : X, Continuous (fun f : BoundedContinuousFunction X ℝ ↦ f x) := fun x ↦
      (continuous_apply x).comp BoundedContinuousFunction.continuous_coe
    rw [heq_set]
    refine IsClosed.inter
      (isClosed_eq (heval x₀) continuous_const)
      (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ ?_)
    exact isClosed_le ((heval x).sub (heval y)).abs continuous_const
  · intro f x hf
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, ← sub_zero (f x), ← hf.1]
    exact (hf.2 x x₀).trans (hM x x₀)
  · intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro δ hδ
    have hcont_x : Continuous (fun y : X ↦ d y x) :=
      hd.continuous.comp (continuous_id.prodMk continuous_const)
    have hmem_nhds : {y : X | d y x < δ} ∈ 𝓝 x :=
      hcont_x.continuousAt.preimage_mem_nhds
        (t := Set.Iio δ) (by rw [hd.self x]; exact Iio_mem_nhds hδ)
    filter_upwards [hmem_nhds] with y hy ⟨f, hf⟩
    rw [Real.dist_eq, abs_sub_comm]
    exact lt_of_le_of_lt (hf.2 y x) hy

private theorem abs_sub_le_sqrt_of_dist_lt {X : Type*} [TopologicalSpace X] {d : X → X → ℝ}
    (hd : FreeLocallyConvexSpace.IsPseudoMetric d) {h g : BoundedContinuousFunction X ℝ}
    (hh : ∀ x y : X, |h x - h y| ≤ d x y)
    (hg : ∀ x y : X, |g x - g y| ≤ d x y) {ε : ℝ} (hε : 0 < ε)
    (hdist : dist h g < ε ^ 2 / 256) (x y : X) :
    |(h x - g x) - (h y - g y)| ≤ (ε / 8) * Real.sqrt (d x y) := by
  have hd_nonneg : 0 ≤ d x y := hd.nonneg x y
  by_cases hsmall : d x y ≤ ε ^ 2 / 256
  · have h2d : |(h x - g x) - (h y - g y)| ≤ 2 * d x y := by
      calc |(h x - g x) - (h y - g y)| = |(h x - h y) - (g x - g y)| := by ring_nf
        _ ≤ |h x - h y| + |g x - g y| := abs_sub _ _
        _ ≤ d x y + d x y := add_le_add (hh x y) (hg x y)
        _ = 2 * d x y := (two_mul _).symm
    have hsqrt_le : Real.sqrt (d x y) ≤ ε / 16 := by
      have hsq : Real.sqrt (ε ^ 2 / 256) = ε / 16 := by
        have heq : ε ^ 2 / 256 = (ε / 16) ^ 2 := by ring
        rw [heq, Real.sqrt_sq (by positivity)]
      exact (Real.sqrt_le_sqrt hsmall).trans_eq hsq
    calc |(h x - g x) - (h y - g y)| ≤ 2 * d x y := h2d
      _ = 2 * (Real.sqrt (d x y) * Real.sqrt (d x y)) := by rw [Real.mul_self_sqrt hd_nonneg]
      _ ≤ 2 * (ε / 16) * Real.sqrt (d x y) := by
          have : 2 * (Real.sqrt (d x y) * Real.sqrt (d x y)) =
              (2 * Real.sqrt (d x y)) * Real.sqrt (d x y) := by ring
          rw [this]
          gcongr
      _ = (ε / 8) * Real.sqrt (d x y) := by ring
  · push Not at hsmall
    have hconst : |(h x - g x) - (h y - g y)| ≤ ε ^ 2 / 128 := by
      have hx : |h x - g x| ≤ dist h g := by
        have hx' : dist (h x) (g x) ≤ dist h g := BoundedContinuousFunction.dist_coe_le_dist x
        rwa [Real.dist_eq] at hx'
      have hy : |h y - g y| ≤ dist h g := by
        have hy' : dist (h y) (g y) ≤ dist h g := BoundedContinuousFunction.dist_coe_le_dist y
        rwa [Real.dist_eq] at hy'
      calc |(h x - g x) - (h y - g y)| ≤ |h x - g x| + |h y - g y| := abs_sub _ _
        _ ≤ dist h g + dist h g := add_le_add hx hy
        _ ≤ ε ^ 2 / 256 + ε ^ 2 / 256 := add_le_add hdist.le hdist.le
        _ = ε ^ 2 / 128 := by ring
    have hsqrt_ge : ε / 16 ≤ Real.sqrt (d x y) := by
      have hsq : Real.sqrt (ε ^ 2 / 256) = ε / 16 := by
        have heq : ε ^ 2 / 256 = (ε / 16) ^ 2 := by ring
        rw [heq, Real.sqrt_sq (by positivity)]
      exact hsq.symm.trans_le (Real.sqrt_le_sqrt hsmall.le)
    calc |(h x - g x) - (h y - g y)| ≤ ε ^ 2 / 128 := hconst
      _ = (ε / 8) * (ε / 16) := by ring
      _ ≤ (ε / 8) * Real.sqrt (d x y) := by gcongr

private theorem exists_finset_approx_arensEells {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {d : X → X → ℝ} (hd : FreeLocallyConvexSpace.IsContinuousPseudoMetric d) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset (BoundedContinuousFunction X ℝ)) (hs_ne : s.Nonempty),
      (∀ g ∈ s, ∀ x y : X, |g x - g y| ≤ d x y) ∧
      ∀ v : FreeLocallyConvexSpace.zeroSubspace X,
        FreeLocallyConvexSpace.arensEellsSeminorm
          (fun x y ↦ Real.sqrt (d x y)) hd.sqrt.toIsPseudoMetric v ≤ 1 →
        FreeLocallyConvexSpace.arensEellsSeminorm d hd.toIsPseudoMetric v ≤
          (s.sup' hs_ne fun g ↦ |FreeLocallyConvexSpace.evalFun g (v : FreeLocallyConvexSpace X)|) +
            ε / 8 := by
  classical
  by_cases hX : IsEmpty X
  · refine ⟨{0}, Finset.singleton_nonempty 0, fun _ _ x _ ↦ hX.elim x, fun v _ ↦ ?_⟩
    have hv0 : v = 0 := Subsingleton.elim v 0
    subst hv0
    simp only [map_zero, Finset.sup'_singleton]
    positivity
  · rw [not_isEmpty_iff] at hX
    obtain ⟨x₀⟩ := hX
    obtain ⟨M, _, hM⟩ := exists_nonneg_bound_of_isContinuousPseudoMetric hd
    have hK_comp : IsCompact (pointedLipschitzSet d x₀) := isCompact_pointedLipschitzSet hd x₀
    let η : ℝ := ε ^ 2 / 512
    have hη : 0 < η := by positivity
    obtain ⟨S, hS_fin, hS_cov⟩ := Metric.totallyBounded_iff.mp hK_comp.totallyBounded η hη
    let S' : Set (BoundedContinuousFunction X ℝ) :=
      {f ∈ S | (Metric.ball f η ∩ pointedLipschitzSet d x₀).Nonempty}
    have hS'_fin : S'.Finite := hS_fin.subset fun _ hf ↦ hf.1
    choose g_pick hg_ball hg_mem using fun f : S' ↦ f.2.2
    let s : Finset (BoundedContinuousFunction X ℝ) :=
      insert 0 (hS'_fin.toFinset.attach.image fun f ↦
        g_pick ⟨f.1, hS'_fin.mem_toFinset.mp f.2⟩)
    have hs_ne : s.Nonempty := Finset.insert_nonempty _ _
    have hs_lip : ∀ g ∈ s, ∀ x y : X, |g x - g y| ≤ d x y := by
      intro g hg x y
      simp only [s, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists, Set.Finite.mem_toFinset] at hg
      rcases hg with rfl | ⟨f, hf, rfl⟩
      · simp [hd.nonneg x y]
      · exact (hg_mem ⟨f, hf⟩).2 x y
    refine ⟨s, hs_ne, hs_lip, fun v hv ↦ ?_⟩
    rw [FreeLocallyConvexSpace.arensEellsSeminorm_eq_sSup_lipschitz_at hd.toIsPseudoMetric x₀ v]
    refine csSup_le ?_ ?_
    · refine ⟨0, fun _ ↦ 0, rfl, fun x y ↦ by simp [hd.nonneg x y], ?_⟩
      simp [FreeLocallyConvexSpace.evalFun_eq_sum]
    · rintro r ⟨h_fn, hh0, hhlip, rfl⟩
      have hh_cont : Continuous h_fn := by
        rw [continuous_iff_continuousAt]
        intro x
        rw [ContinuousAt, Metric.nhds_basis_ball.tendsto_right_iff]
        intro δ hδ
        have hcont_x : Continuous (fun y : X ↦ d y x) :=
          hd.continuous.comp (continuous_id.prodMk continuous_const)
        have hmem_nhds : {y : X | d y x < δ} ∈ 𝓝 x :=
          hcont_x.continuousAt.preimage_mem_nhds
            (t := Set.Iio δ) (by rw [hd.self x]; exact Iio_mem_nhds hδ)
        filter_upwards [hmem_nhds] with y hy
        rw [Metric.mem_ball, Real.dist_eq]
        exact lt_of_le_of_lt (hhlip y x) hy
      have hh_bdd : ∀ x y : X, dist (h_fn x) (h_fn y) ≤ 2 * M := fun x y ↦ by
        rw [Real.dist_eq]
        have hx : |h_fn x| ≤ M := by
          simpa [hh0] using (hhlip x x₀).trans (hM x x₀)
        have hy : |h_fn y| ≤ M := by
          simpa [hh0] using (hhlip y x₀).trans (hM y x₀)
        calc |h_fn x - h_fn y| ≤ |h_fn x| + |h_fn y| := abs_sub _ _
          _ ≤ M + M := add_le_add hx hy
          _ = 2 * M := (two_mul M).symm
      let h_bcf : BoundedContinuousFunction X ℝ := ⟨⟨h_fn, hh_cont⟩, 2 * M, hh_bdd⟩
      have hh_mem_K : h_bcf ∈ pointedLipschitzSet d x₀ := ⟨hh0, hhlip⟩
      obtain ⟨f, hfS, hhf⟩ := Set.mem_iUnion₂.mp (hS_cov hh_mem_K)
      have hfS' : f ∈ S' := ⟨hfS, ⟨h_bcf, hhf, hh_mem_K⟩⟩
      let g : BoundedContinuousFunction X ℝ := g_pick ⟨f, hfS'⟩
      have hg_in_s : g ∈ s := by
        simp only [s, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and,
          Subtype.exists, Set.Finite.mem_toFinset]
        exact Or.inr ⟨f, hfS', rfl⟩
      have hdist_hg : dist h_bcf g < ε ^ 2 / 256 := by
        have h1 : dist h_bcf f < η := hhf
        have h2 : dist f g < η := by
          rw [dist_comm]
          exact hg_ball ⟨f, hfS'⟩
        calc dist h_bcf g ≤ dist h_bcf f + dist f g := dist_triangle _ _ _
          _ < η + η := add_lt_add h1 h2
          _ = ε ^ 2 / 256 := by dsimp only [η]; ring
      have hdiff_lip : ∀ x y : X,
          |(h_fn x - g x) - (h_fn y - g y)| ≤ (ε / 8) * Real.sqrt (d x y) := fun x y ↦
        abs_sub_le_sqrt_of_dist_lt hd.toIsPseudoMetric hhlip (hg_mem ⟨f, hfS'⟩).2 hε hdist_hg x y
      let c_nn : ℝ≥0 := ⟨ε / 8, by positivity⟩
      have hc_pm :
          FreeLocallyConvexSpace.IsPseudoMetric (fun x y ↦ (ε / 8) * Real.sqrt (d x y)) :=
        { nonneg := fun x y ↦ mul_nonneg (by positivity) (Real.sqrt_nonneg _)
          self := fun x ↦ by simp [hd.self x]
          symm := fun x y ↦ by rw [hd.symm x y]
          triangle := fun x y z ↦ by
            calc (ε / 8) * Real.sqrt (d x z) ≤
                  (ε / 8) * (Real.sqrt (d x y) + Real.sqrt (d y z)) :=
                mul_le_mul_of_nonneg_left (hd.sqrt.triangle x y z) (by positivity)
              _ = (ε / 8) * Real.sqrt (d x y) + (ε / 8) * Real.sqrt (d y z) := mul_add _ _ _ }
      have hdiff_bound :
          |FreeLocallyConvexSpace.evalFun (fun x ↦ h_fn x - g x) (v : FreeLocallyConvexSpace X)| ≤
            ε / 8 := by
        calc |FreeLocallyConvexSpace.evalFun (fun x ↦ h_fn x - g x)
                (v : FreeLocallyConvexSpace X)| ≤
              FreeLocallyConvexSpace.arensEellsSeminorm
                (fun x y ↦ (ε / 8) * Real.sqrt (d x y)) hc_pm v :=
            FreeLocallyConvexSpace.abs_evalFun_le_arensEellsSeminorm hc_pm hdiff_lip v
          _ ≤ (c_nn • FreeLocallyConvexSpace.arensEellsSeminorm
                (fun x y ↦ Real.sqrt (d x y)) hd.sqrt.toIsPseudoMetric) v :=
            FreeLocallyConvexSpace.arensEellsSeminorm_le_smul_of_le
              hc_pm hd.sqrt.toIsPseudoMetric (fun x y ↦ le_rfl) v
          _ = (ε / 8) * FreeLocallyConvexSpace.arensEellsSeminorm
                (fun x y ↦ Real.sqrt (d x y)) hd.sqrt.toIsPseudoMetric v := rfl
          _ ≤ (ε / 8) * 1 := mul_le_mul_of_nonneg_left hv (by positivity)
          _ = ε / 8 := mul_one _
      have heval_split :
          FreeLocallyConvexSpace.evalFun h_fn (v : FreeLocallyConvexSpace X) =
            FreeLocallyConvexSpace.evalFun (fun x ↦ h_fn x - g x) (v : FreeLocallyConvexSpace X) +
              FreeLocallyConvexSpace.evalFun g (v : FreeLocallyConvexSpace X) := by
        simp only [FreeLocallyConvexSpace.evalFun_eq_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        ring
      calc |FreeLocallyConvexSpace.evalFun h_fn (v : FreeLocallyConvexSpace X)| ≤
            |FreeLocallyConvexSpace.evalFun (fun x ↦ h_fn x - g x) (v : FreeLocallyConvexSpace X)| +
              |FreeLocallyConvexSpace.evalFun g (v : FreeLocallyConvexSpace X)| := by
            rw [heval_split]
            exact abs_add_le _ _
        _ ≤ ε / 8 + (s.sup' hs_ne fun g' : BoundedContinuousFunction X ℝ ↦
              |FreeLocallyConvexSpace.evalFun (g' : X → ℝ) (v : FreeLocallyConvexSpace X)|) :=
          add_le_add hdiff_bound (Finset.le_sup'
            (fun g' : BoundedContinuousFunction X ℝ ↦
              |FreeLocallyConvexSpace.evalFun (g' : X → ℝ) (v : FreeLocallyConvexSpace X)|)
            hg_in_s)
        _ = (s.sup' hs_ne fun g' : BoundedContinuousFunction X ℝ ↦
              |FreeLocallyConvexSpace.evalFun (g' : X → ℝ) (v : FreeLocallyConvexSpace X)|) +
            ε / 8 :=
          add_comm _ _

private theorem exists_unit_approx_localCompletion {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) {z : p.LocalCompletion}
    (hz : z ∈ Metric.closedBall (0 : p.LocalCompletion) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : E, p v ≤ 1 ∧ ‖z - p.toLocalCompletion v‖ < δ := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  let η : ℝ := min (δ / 3) (1 / 2)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨_, ⟨v₀, rfl⟩, hv₀⟩ :=
    Metric.mem_closure_iff.mp (p.denseRange_toLocalCompletion z) η hη
  rw [dist_eq_norm, norm_sub_rev] at hv₀
  have hpv₀ : p v₀ ≤ 1 + η := by
    calc p v₀ = ‖p.toLocalCompletion v₀‖ := (p.norm_toLocalCompletion v₀).symm
      _ = ‖z + (p.toLocalCompletion v₀ - z)‖ := by rw [add_sub_cancel]
      _ ≤ ‖z‖ + ‖p.toLocalCompletion v₀ - z‖ := norm_add_le _ _
      _ ≤ 1 + η := add_le_add hz (by simpa [norm_sub_rev] using hv₀.le)
  let c : ℝ := (1 + η)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (by linarith)
  refine ⟨c • v₀, ?_, ?_⟩
  · rw [map_smul_eq_mul, Real.norm_of_nonneg hc_pos.le]
    calc c * p v₀ ≤ c * (1 + η) := mul_le_mul_of_nonneg_left hpv₀ hc_pos.le
      _ = 1 := inv_mul_cancel₀ (by linarith)
  · have hv_diff : p.toLocalCompletion (c • v₀) - p.toLocalCompletion v₀ =
        (c - 1) • p.toLocalCompletion v₀ := by
      rw [map_smul, sub_smul, one_smul]
    have hc_sub : |c - 1| = η / (1 + η) := by
      have h1 : c - 1 = -(η / (1 + η)) := by
        dsimp only [c]
        field_simp
        ring
      rw [h1, abs_neg, abs_of_pos (div_pos hη (by linarith))]
    have hstep2 : ‖p.toLocalCompletion v₀ - p.toLocalCompletion (c • v₀)‖ ≤ η := by
      rw [norm_sub_rev, hv_diff, norm_smul, Real.norm_eq_abs, hc_sub, p.norm_toLocalCompletion]
      calc (η / (1 + η)) * p v₀ ≤ (η / (1 + η)) * (1 + η) :=
            mul_le_mul_of_nonneg_left hpv₀ (by positivity)
        _ = η := div_mul_cancel₀ _ (by linarith)
    calc ‖z - p.toLocalCompletion (c • v₀)‖ ≤
          ‖z - p.toLocalCompletion v₀‖ +
            ‖p.toLocalCompletion v₀ - p.toLocalCompletion (c • v₀)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < η + η := add_lt_add_of_lt_of_le (by simpa [norm_sub_rev] using hv₀) hstep2
      _ ≤ δ / 3 + δ / 3 := add_le_add (min_le_left _ _) (min_le_left _ _)
      _ < δ := by linarith

/-- Lemma 3.4: if `X` is a compact space and `d` is a continuous pseudometric
on `X`, then the natural operator `B_{\sqrt{d}} →L[ℝ] B_d` between the Arens--Eells local
completions is a compact operator.
Source correspondence: `main.tex`, Section 3, Lemma 3.4. -/
theorem isCompactOperator_arensEells_sqrt_to_dist {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {d : X → X → ℝ} (hd : FreeLocallyConvexSpace.IsContinuousPseudoMetric d) {C : ℝ≥0}
    (hC : FreeLocallyConvexSpace.arensEellsSeminorm d hd.toIsPseudoMetric ≤
      C • FreeLocallyConvexSpace.arensEellsSeminorm
        (fun x y ↦ Real.sqrt (d x y)) hd.sqrt.toIsPseudoMetric) :
    IsCompactOperator (Seminorm.localLinking hC) := by
  let p_sqrt := FreeLocallyConvexSpace.arensEellsSeminorm
    (fun x y ↦ Real.sqrt (d x y)) hd.sqrt.toIsPseudoMetric
  let p_d := FreeLocallyConvexSpace.arensEellsSeminorm d hd.toIsPseudoMetric
  let T : p_sqrt.LocalCompletion →L[ℝ] p_d.LocalCompletion := Seminorm.localLinking hC
  change IsCompactOperator T.toLinearMap
  rw [isCompactOperator_iff_totallyBounded_image_closedBall T.toLinearMap zero_lt_one,
    Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨s, hs_ne, hs_lip, hs_bound⟩ := exists_finset_approx_arensEells hd hε
  let Φ_lin : FreeLocallyConvexSpace.zeroSubspace X →ₗ[ℝ] (s → ℝ) :=
    { toFun := fun v g ↦
        FreeLocallyConvexSpace.evalFun (g : BoundedContinuousFunction X ℝ)
          (v : FreeLocallyConvexSpace X)
      map_add' := fun v₁ v₂ ↦ by ext g; simp [map_add]
      map_smul' := fun r v ↦ by ext g; simp [map_smul] }
  have hΦ_bound : ∀ v : FreeLocallyConvexSpace.zeroSubspace X, ‖Φ_lin v‖ ≤ 1 * p_d v := by
    intro v
    rw [one_mul, pi_norm_le_iff_of_nonneg (apply_nonneg _ _)]
    intro g
    rw [Real.norm_eq_abs]
    exact FreeLocallyConvexSpace.abs_evalFun_le_arensEellsSeminorm
      hd.toIsPseudoMetric (hs_lip g g.2) v
  let Φ : p_d.LocalCompletion →L[ℝ] (s → ℝ) := p_d.localCompletionLift Φ_lin 1 hΦ_bound
  have hΦ_bdd : Bornology.IsBounded (Φ '' (T '' Metric.closedBall 0 1)) :=
    Φ.lipschitzWith.isBounded_image (T.lipschitzWith.isBounded_image Metric.isBounded_closedBall)
  obtain ⟨R, hR_sub⟩ := (Metric.isBounded_iff_subset_closedBall (0 : s → ℝ)).mp hΦ_bdd
  obtain ⟨t_fin, ht_finite, ht_cov⟩ := Metric.totallyBounded_iff.mp
    ((isCompact_closedBall (0 : s → ℝ) R).totallyBounded.subset hR_sub) (ε / 8) (by positivity)
  let t' : Set (s → ℝ) :=
    {y ∈ t_fin | (Metric.ball y (ε / 8) ∩ (Φ '' (T '' Metric.closedBall 0 1))).Nonempty}
  have ht'_finite : t'.Finite := ht_finite.subset fun _ hy ↦ hy.1
  have hy_ex : ∀ y : t', ∃ z ∈ Metric.closedBall (0 : p_sqrt.LocalCompletion) 1,
      Φ (T z) ∈ Metric.ball y.1 (ε / 8) := by
    rintro ⟨y, _, w, hw_ball, _, ⟨z, hz_ball, rfl⟩, rfl⟩
    exact ⟨z, hz_ball, hw_ball⟩
  choose z_pick hz_mem hz_ball using hy_ex
  have : Finite t' := ht'_finite.to_subtype
  refine ⟨Set.range (fun y : t' ↦ T (z_pick y)), Set.finite_range _, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hΦTz : Φ (T z) ∈ Φ '' (T '' Metric.closedBall 0 1) := ⟨T z, ⟨z, hz, rfl⟩, rfl⟩
  obtain ⟨y₀, hy₀_fin, hΦ_dist⟩ := Set.mem_iUnion₂.mp (ht_cov hΦTz)
  have hy₀' : y₀ ∈ t' := ⟨hy₀_fin, ⟨Φ (T z), hΦ_dist, hΦTz⟩⟩
  let z₀ : p_sqrt.LocalCompletion := z_pick ⟨y₀, hy₀'⟩
  have hz₀_ball : z₀ ∈ Metric.closedBall (0 : p_sqrt.LocalCompletion) 1 := hz_mem ⟨y₀, hy₀'⟩
  have hT_opNorm : ‖T‖ ≤ C := Seminorm.norm_localLinking_le hC
  let δ : ℝ := ε / (8 * ((C : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨v, hpv, hzv⟩ := exists_unit_approx_localCompletion p_sqrt hz hδ
  obtain ⟨v₀, hpv₀, hz₀v₀⟩ := exists_unit_approx_localCompletion p_sqrt hz₀_ball hδ
  have hTz_Tv : ‖T z - T (p_sqrt.toLocalCompletion v)‖ < ε / 8 := by
    rw [← map_sub]
    calc ‖T (z - p_sqrt.toLocalCompletion v)‖ ≤ ‖T‖ * ‖z - p_sqrt.toLocalCompletion v‖ :=
          T.le_opNorm _
      _ ≤ (C : ℝ) * ‖z - p_sqrt.toLocalCompletion v‖ :=
          mul_le_mul_of_nonneg_right hT_opNorm (norm_nonneg _)
      _ ≤ ((C : ℝ) + 1) * ‖z - p_sqrt.toLocalCompletion v‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < ((C : ℝ) + 1) * δ := mul_lt_mul_of_pos_left hzv (by positivity)
      _ = ε / 8 := by dsimp only [δ]; field_simp
  have hTz₀_Tv₀ : ‖T z₀ - T (p_sqrt.toLocalCompletion v₀)‖ < ε / 8 := by
    rw [← map_sub]
    calc ‖T (z₀ - p_sqrt.toLocalCompletion v₀)‖ ≤ ‖T‖ * ‖z₀ - p_sqrt.toLocalCompletion v₀‖ :=
          T.le_opNorm _
      _ ≤ (C : ℝ) * ‖z₀ - p_sqrt.toLocalCompletion v₀‖ :=
          mul_le_mul_of_nonneg_right hT_opNorm (norm_nonneg _)
      _ ≤ ((C : ℝ) + 1) * ‖z₀ - p_sqrt.toLocalCompletion v₀‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < ((C : ℝ) + 1) * δ := mul_lt_mul_of_pos_left hz₀v₀ (by positivity)
      _ = ε / 8 := by dsimp only [δ]; field_simp
  have hΦ_lip : ∀ w₁ w₂ : p_d.LocalCompletion, ‖Φ w₁ - Φ w₂‖ ≤ ‖w₁ - w₂‖ := by
    intro w₁ w₂
    rw [← map_sub]
    simpa [one_mul] using p_d.norm_localCompletionLift_apply_le Φ_lin 1 hΦ_bound (w₁ - w₂)
  have hΦ_vv₀ : ‖Φ_lin (v - v₀)‖ < ε / 2 := by
    have hΦ_eq_v : Φ (T (p_sqrt.toLocalCompletion v)) = Φ_lin v := by
      simp only [T, Φ, Seminorm.localLinking_apply_toLocalCompletion,
        Seminorm.localCompletionLift_apply_toLocalCompletion]
    have hΦ_eq_v₀ : Φ (T (p_sqrt.toLocalCompletion v₀)) = Φ_lin v₀ := by
      simp only [T, Φ, Seminorm.localLinking_apply_toLocalCompletion,
        Seminorm.localCompletionLift_apply_toLocalCompletion]
    rw [map_sub, ← hΦ_eq_v, ← hΦ_eq_v₀]
    have h1 : ‖Φ (T (p_sqrt.toLocalCompletion v)) - Φ (T z)‖ < ε / 8 :=
      (hΦ_lip _ _).trans_lt (by simpa [norm_sub_rev] using hTz_Tv)
    have h2 : ‖Φ (T z) - Φ (T z₀)‖ < ε / 4 := by
      have h2a : dist (Φ (T z)) y₀ < ε / 8 := hΦ_dist
      have h2b : dist y₀ (Φ (T z₀)) < ε / 8 := by
        rw [dist_comm]; exact hz_ball ⟨y₀, hy₀'⟩
      calc ‖Φ (T z) - Φ (T z₀)‖ = dist (Φ (T z)) (Φ (T z₀)) := (dist_eq_norm _ _).symm
        _ ≤ dist (Φ (T z)) y₀ + dist y₀ (Φ (T z₀)) := dist_triangle _ _ _
        _ < ε / 8 + ε / 8 := add_lt_add h2a h2b
        _ = ε / 4 := by ring
    have h3 : ‖Φ (T z₀) - Φ (T (p_sqrt.toLocalCompletion v₀))‖ < ε / 8 :=
      (hΦ_lip _ _).trans_lt hTz₀_Tv₀
    calc ‖Φ (T (p_sqrt.toLocalCompletion v)) - Φ (T (p_sqrt.toLocalCompletion v₀))‖ ≤
          ‖Φ (T (p_sqrt.toLocalCompletion v)) - Φ (T z)‖ +
            ‖Φ (T z) - Φ (T (p_sqrt.toLocalCompletion v₀))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖Φ (T (p_sqrt.toLocalCompletion v)) - Φ (T z)‖ +
            (‖Φ (T z) - Φ (T z₀)‖ + ‖Φ (T z₀) - Φ (T (p_sqrt.toLocalCompletion v₀))‖) :=
          add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _
      _ < ε / 8 + (ε / 4 + ε / 8) := add_lt_add h1 (add_lt_add h2 h3)
      _ = ε / 2 := by ring
  let w_half : FreeLocallyConvexSpace.zeroSubspace X := (1 / 2 : ℝ) • (v - v₀)
  have hpw_half : p_sqrt w_half ≤ 1 := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity)]
    calc (1 / 2 : ℝ) * p_sqrt (v - v₀) ≤ (1 / 2 : ℝ) * (p_sqrt v + p_sqrt v₀) :=
          mul_le_mul_of_nonneg_left (map_sub_le_add p_sqrt v v₀) (by positivity)
      _ ≤ (1 / 2 : ℝ) * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add hpv hpv₀) (by positivity)
      _ = 1 := by ring
  have hpd_half := hs_bound w_half hpw_half
  have hpd_diff : p_d (v - v₀) ≤ ‖Φ_lin (v - v₀)‖ + ε / 4 := by
    have h2w : v - v₀ = (2 : ℝ) • w_half := by
      dsimp only [w_half]; rw [smul_smul]; norm_num
    nth_rw 1 [h2w]
    rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity)]
    have hsup_eq :
        (2 : ℝ) * (s.sup' hs_ne fun g ↦
          |FreeLocallyConvexSpace.evalFun (g : BoundedContinuousFunction X ℝ)
            (w_half : FreeLocallyConvexSpace X)|) =
          s.sup' hs_ne fun g ↦
            |FreeLocallyConvexSpace.evalFun (g : BoundedContinuousFunction X ℝ)
              ((v - v₀ : FreeLocallyConvexSpace.zeroSubspace X) : FreeLocallyConvexSpace X)| := by
      rw [h2w]
      have hterm : ∀ g ∈ s,
          (2 : ℝ) *
            |FreeLocallyConvexSpace.evalFun (g : BoundedContinuousFunction X ℝ)
              (w_half : FreeLocallyConvexSpace X)| =
          |FreeLocallyConvexSpace.evalFun (g : BoundedContinuousFunction X ℝ)
            (((2 : ℝ) • w_half : FreeLocallyConvexSpace.zeroSubspace X) :
              FreeLocallyConvexSpace X)| := by
        intro g _
        simp only [Submodule.coe_smul, map_smul, smul_eq_mul, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 2)]
      refine le_antisymm ?_ ?_
      · rw [mul_comm, ← le_div_iff₀ (by positivity : (0 : ℝ) < 2), Finset.sup'_le_iff]
        intro g hg
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2), mul_comm, hterm g hg]
        exact Finset.le_sup' (fun g' ↦
          |FreeLocallyConvexSpace.evalFun (g' : BoundedContinuousFunction X ℝ)
            (((2 : ℝ) • w_half : FreeLocallyConvexSpace.zeroSubspace X) :
              FreeLocallyConvexSpace X)|) hg
      · rw [Finset.sup'_le_iff]
        intro g hg
        rw [← hterm g hg]
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun g' ↦
            |FreeLocallyConvexSpace.evalFun (g' : BoundedContinuousFunction X ℝ)
              (w_half : FreeLocallyConvexSpace X)|) hg)
          (by positivity)
    have hsup_le_norm :
        (s.sup' hs_ne fun g ↦
          |FreeLocallyConvexSpace.evalFun (g : BoundedContinuousFunction X ℝ)
            ((v - v₀ : FreeLocallyConvexSpace.zeroSubspace X) : FreeLocallyConvexSpace X)|) ≤
          ‖Φ_lin (v - v₀)‖ := by
      rw [Finset.sup'_le_iff]
      intro g hg
      have hcomp :
          |FreeLocallyConvexSpace.evalFun (g : BoundedContinuousFunction X ℝ)
            ((v - v₀ : FreeLocallyConvexSpace.zeroSubspace X) : FreeLocallyConvexSpace X)| =
            ‖Φ_lin (v - v₀) ⟨g, hg⟩‖ := by
        simp [Φ_lin, Real.norm_eq_abs]
      rw [hcomp]
      exact norm_le_pi_norm (Φ_lin (v - v₀)) ⟨g, hg⟩
    calc (2 : ℝ) * p_d w_half ≤
          (2 : ℝ) * ((s.sup' hs_ne fun g ↦
            |FreeLocallyConvexSpace.evalFun (g : BoundedContinuousFunction X ℝ)
              (w_half : FreeLocallyConvexSpace X)|) + ε / 8) :=
        mul_le_mul_of_nonneg_left hpd_half (by positivity)
      _ = (2 : ℝ) * (s.sup' hs_ne fun g ↦
            |FreeLocallyConvexSpace.evalFun (g : BoundedContinuousFunction X ℝ)
              (w_half : FreeLocallyConvexSpace X)|) + ε / 4 := by ring
      _ = (s.sup' hs_ne fun g ↦
            |FreeLocallyConvexSpace.evalFun (g : BoundedContinuousFunction X ℝ)
              ((v - v₀ : FreeLocallyConvexSpace.zeroSubspace X) : FreeLocallyConvexSpace X)|) +
            ε / 4 := by rw [hsup_eq]
      _ ≤ ‖Φ_lin (v - v₀)‖ + ε / 4 := add_le_add_left hsup_le_norm _
  have hTv_Tv₀ :
      ‖T (p_sqrt.toLocalCompletion v) - T (p_sqrt.toLocalCompletion v₀)‖ < 3 * ε / 4 := by
    have heq_pd : ‖T (p_sqrt.toLocalCompletion v) - T (p_sqrt.toLocalCompletion v₀)‖ =
        p_d (v - v₀) := by
      simp only [T, Seminorm.localLinking_apply_toLocalCompletion, ← map_sub,
        p_d.norm_toLocalCompletion]
    rw [heq_pd]
    linarith
  refine Set.mem_iUnion₂.mpr ⟨T z₀, ⟨⟨y₀, hy₀'⟩, rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  calc ‖T z - T z₀‖ ≤
        ‖T z - T (p_sqrt.toLocalCompletion v)‖ +
          ‖T (p_sqrt.toLocalCompletion v) - T z₀‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖T z - T (p_sqrt.toLocalCompletion v)‖ +
          (‖T (p_sqrt.toLocalCompletion v) - T (p_sqrt.toLocalCompletion v₀)‖ +
            ‖T (p_sqrt.toLocalCompletion v₀) - T z₀‖) :=
        add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _
    _ < ε / 8 + (3 * ε / 4 + ε / 8) :=
        add_lt_add hTz_Tv (add_lt_add hTv_Tv₀ (by simpa [norm_sub_rev] using hTz₀_Tv₀))
    _ = ε := by ring

/-- Theorem 3.5: if `X` is a compact space, then `L(X)` is a Schwartz locally
convex space.
Source correspondence: `main.tex`, Section 3, Theorem 3.5. -/
theorem isSchwartzSpace_freeLcs_of_compactSpace (X : Type u) [TopologicalSpace X]
    [CompactSpace X] : IsSchwartzSpace ℝ (FreeLocallyConvexSpace X) := by
  rw [isSchwartzSpace_iff_forall_clm_isCompactOperator]
  intro B _ _ _ T
  by_cases hX : IsEmpty X
  · rw [isCompactOperator_iff_exists_mem_nhds_image_subset_compact]
    refine ⟨Set.univ, Filter.univ_mem, {0}, isCompact_singleton, ?_⟩
    rintro _ ⟨w, _, rfl⟩
    have hw : w = 0 := Subsingleton.elim w 0
    simp [hw]
  · rw [not_isEmpty_iff] at hX
    obtain ⟨x₀⟩ := hX
    let ι₀ : FreeLocallyConvexSpace.zeroSubspace X →L[ℝ] FreeLocallyConvexSpace X :=
      (FreeLocallyConvexSpace.zeroSubspace X).subtypeL
    let T₀ : FreeLocallyConvexSpace.zeroSubspace X →L[ℝ] B := T.comp ι₀
    let T₁ : ℝ →L[ℝ] B :=
      T.comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (FreeLocallyConvexSpace.of x₀))
    have hsplit : T =
        T₀.comp (FreeLocallyConvexSpace.projZeroSubspace x₀) +
          T₁.comp (FreeLocallyConvexSpace.augmentation X) := by
      ext w
      simp only [add_apply, ContinuousLinearMap.comp_apply, T₀, T₁, ι₀,
        Submodule.coe_subtypeL, Submodule.coe_subtype, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, ← map_add, FreeLocallyConvexSpace.projZeroSubspace_apply,
        sub_add_cancel]
    have hT₁_comp : IsCompactOperator T₁ :=
      (LinearMap.HasFiniteRange.of_finite_dom (f := (T₁ : ℝ →ₗ[ℝ] B))).isCompactOperator
    let q : Seminorm ℝ (FreeLocallyConvexSpace.zeroSubspace X) :=
      (normSeminorm ℝ B).comp T₀.toLinearMap
    have hq_cont : Continuous q := continuous_norm.comp T₀.continuous
    obtain ⟨d, hqd⟩ := FreeLocallyConvexSpace.seminorm_le_arensEellsSeminorm_of_continuous q hq_cont
    let p_d := FreeLocallyConvexSpace.arensEellsSeminorm
      d.dist d.isContinuousPseudoMetric.toIsPseudoMetric
    let p_sqrt := FreeLocallyConvexSpace.arensEellsSeminorm
      (fun x y ↦ Real.sqrt (d.dist x y)) d.isContinuousPseudoMetric.sqrt.toIsPseudoMetric
    obtain ⟨C, hC⟩ := exists_arensEells_dist_le_smul_sqrt d.isContinuousPseudoMetric
    have hT₀_bound : ∀ v : FreeLocallyConvexSpace.zeroSubspace X, ‖T₀ v‖ ≤ 1 * p_d v := by
      intro v
      simpa [q, Seminorm.comp_apply, coe_normSeminorm] using hqd v
    let T_lift : p_d.LocalCompletion →L[ℝ] B := p_d.localCompletionLift T₀.toLinearMap 1 hT₀_bound
    let ι_sqrt : FreeLocallyConvexSpace.zeroSubspace X →L[ℝ] p_sqrt.LocalCompletion :=
      ⟨p_sqrt.toLocalCompletion, p_sqrt.continuous_toLocalCompletion
        (FreeLocallyConvexSpace.continuous_arensEellsSeminorm d.isContinuousPseudoMetric.sqrt)⟩
    have hT₀_eq : (T₀ : FreeLocallyConvexSpace.zeroSubspace X → B) =
        T_lift ∘ (Seminorm.localLinking hC ∘ ι_sqrt) := by
      ext v
      dsimp only [Function.comp_apply, ι_sqrt, T_lift, ContinuousLinearMap.coe_mk']
      rw [Seminorm.localLinking_apply_toLocalCompletion,
        p_d.localCompletionLift_apply_toLocalCompletion]
      rfl
    have hT₀_comp : IsCompactOperator T₀ := by
      rw [hT₀_eq]
      exact ((isCompactOperator_arensEells_sqrt_to_dist d.isContinuousPseudoMetric hC).comp_clm
        ι_sqrt).clm_comp T_lift
    rw [hsplit]
    exact (hT₀_comp.comp_clm (FreeLocallyConvexSpace.projZeroSubspace x₀)).add
      (hT₁_comp.comp_clm (FreeLocallyConvexSpace.augmentation X))

/-- Theorem 3.6: if `X` is a compact space, then `L(X)` is multi-reflexive.
Source correspondence: `main.tex`, Section 3, Theorem 3.6. -/
theorem isMultiReflexive_freeLcs_of_compactSpace (X : Type u) [TopologicalSpace X]
    [T35Space X] [CompactSpace X] : IsMultiReflexive (FreeLocallyConvexSpace X) :=
  @isMultiReflexive_of_isSchwartzSpace (FreeLocallyConvexSpace X) _ _ _ _ _ _ _
    (isSchwartzSpace_freeLcs_of_compactSpace X)

/-! ### `k_ω`-Spaces and Locally Compact `σ`-Compact Spaces (Theorem 3.7) -/

/-- Generalization of Theorem 3.5 to `k_ω`-spaces: if `X` is a `k_ω`-space, then `L(X)` is a
Schwartz locally convex space.
Source correspondence: `main.tex`, Section 3, discussion before Theorem 3.7.
-/
theorem isSchwartzSpace_freeLcs_of_isKOmegaSpace (X : Type u) [TopologicalSpace X]
    [TopologicalSpace.IsKOmegaSpace X] : IsSchwartzSpace ℝ (FreeLocallyConvexSpace X) := by
  obtain ⟨K, hK_comp, hq⟩ := TopologicalSpace.isQuotientMap_sigma_of_isKOmegaSpace (X := X)
  have hK_schwartz : ∀ n : ℕ, IsSchwartzSpace ℝ (FreeLocallyConvexSpace (K n)) := by
    intro n
    have : CompactSpace (K n) := isCompact_iff_compactSpace.mp (hK_comp n)
    exact isSchwartzSpace_freeLcs_of_compactSpace (K n)
  let mk_n : ∀ n : ℕ, C(K n, Σ m : ℕ, K m) := fun n ↦
    ⟨Sigma.mk (β := fun m : ℕ ↦ K m) n, @continuous_sigmaMk ℕ (fun m : ℕ ↦ K m) _ n⟩
  let f : ∀ n : ℕ, FreeLocallyConvexSpace (K n) →ₗ[ℝ] FreeLocallyConvexSpace (Σ n : ℕ, K n) :=
    fun n ↦ (FreeLocallyConvexSpace.map (mk_n n)).toLinearMap
  have hspan : (⨆ n : ℕ, LinearMap.range (f n)) = ⊤ := by
    rw [eq_top_iff, ← FreeLocallyConvexSpace.span_range_of, Submodule.span_le]
    rintro _ ⟨⟨n, y⟩, rfl⟩
    refine Submodule.mem_iSup_of_mem n ⟨FreeLocallyConvexSpace.of y, ?_⟩
    simp [f, mk_n, FreeLocallyConvexSpace.map_of]
  have hS_schwartz : IsSchwartzSpace ℝ (FreeLocallyConvexSpace (Σ n : ℕ, K n)) := by
    have hfin := IsSchwartzSpace.of_finalLocallyConvexTopology_nat f hspan
    have htop := FreeLocallyConvexSpace.topologicalSpace_sigma_eq_finalLocallyConvexTopology
      (fun n : ℕ ↦ K n)
    rw [htop]
    exact hfin
  let q_map : C(Σ n : ℕ, K n, X) :=
    ⟨fun p ↦ (p.2 : X), continuous_sigma_iff.mpr fun _ ↦ continuous_subtype_val⟩
  exact IsSchwartzSpace.of_isOpenMap_surjective (FreeLocallyConvexSpace.map q_map)
    (FreeLocallyConvexSpace.isOpenMap_map hq)

/-- Generalization of Theorem 3.6 to `k_ω`-spaces: if `X` is a Tychonoff `k_ω`-space, then
`L(X)` is multi-reflexive.
Source correspondence: `main.tex`, Section 3, discussion before Theorem 3.7.
-/
theorem isMultiReflexive_freeLcs_of_isKOmegaSpace (X : Type u) [TopologicalSpace X]
    [T35Space X] [TopologicalSpace.IsKOmegaSpace X] :
    IsMultiReflexive (FreeLocallyConvexSpace X) :=
  @isMultiReflexive_of_isSchwartzSpace (FreeLocallyConvexSpace X) _ _ _ _ _ _ _
    (isSchwartzSpace_freeLcs_of_isKOmegaSpace X)

/-- Theorem 3.7: if `X` is a locally compact `σ`-compact space, then
`L(X)` is a Schwartz locally convex space.
Source correspondence: `main.tex`, Section 3, Theorem 3.7. -/
theorem isSchwartzSpace_freeLcs_of_locallyCompact_sigmaCompact (X : Type u) [TopologicalSpace X]
    [LocallyCompactSpace X] [SigmaCompactSpace X] :
    IsSchwartzSpace ℝ (FreeLocallyConvexSpace X) := by
  have : TopologicalSpace.IsKOmegaSpace X :=
    TopologicalSpace.IsKOmegaSpace.of_locallyCompact_sigmaCompact
  exact isSchwartzSpace_freeLcs_of_isKOmegaSpace X

/-- Theorem 3.7: if `X` is a locally compact `σ`-compact Tychonoff space,
then `L(X)` is multi-reflexive.
Source correspondence: `main.tex`, Section 3, Theorem 3.7. -/
theorem isMultiReflexive_freeLcs_of_locallyCompact_sigmaCompact (X : Type u) [TopologicalSpace X]
    [T35Space X] [LocallyCompactSpace X] [SigmaCompactSpace X] :
    IsMultiReflexive (FreeLocallyConvexSpace X) :=
  @isMultiReflexive_of_isSchwartzSpace (FreeLocallyConvexSpace X) _ _ _ _ _ _ _
    (isSchwartzSpace_freeLcs_of_locallyCompact_sigmaCompact X)

/-! ### Countable Weakly Compact Covers and Counterexamples (Lemmas 3.8--3.12) -/

private theorem isCompact_weakSpace_image_clm_closedBall {F E : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hF_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ F))
    (p : F →L[ℝ] E) (r : ℝ) :
    IsCompact (toWeakSpace ℝ E '' (p '' Metric.closedBall (0 : F) r)) := by
  have hcomp_F : IsCompact (toWeakSpace ℝ F '' Metric.closedBall (0 : F) r) :=
    TauCeti.isCompact_toWeakSpace_closedBall hF_refl 0 r
  have himg : toWeakSpace ℝ E '' (p '' Metric.closedBall (0 : F) r) =
      (WeakSpace.map p) '' (toWeakSpace ℝ F '' Metric.closedBall (0 : F) r) := by
    ext y
    simp only [Set.mem_image, exists_exists_and_eq_and]
    rfl
  rw [himg]
  exact hcomp_F.image (WeakSpace.map p).continuous

/-- Lemma 3.8: if `L(X)` is multi-reflexive, then for every Banach space `E` and
every continuous map `f : C(X, E)`, the image `Set.range f` can be covered by countably many
weakly compact subsets of `E`.
Source correspondence: `main.tex`, Section 3, Lemma 3.8. -/
theorem exists_countable_weaklyCompact_cover_range_of_isMultiReflexive_freeLcs
    (X : Type u) [TopologicalSpace X] [IsMultiReflexive (FreeLocallyConvexSpace X)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : C(X, E)) :
    ∃ K : ℕ → Set E, (∀ n : ℕ, IsCompact (toWeakSpace ℝ E '' K n)) ∧
      Set.range f ⊆ ⋃ n : ℕ, K n := by
  obtain ⟨F, _, _, _, hF_refl, g, p, hfac⟩ :=
    IsMultiReflexive.exists_factor_reflexive (FreeLocallyConvexSpace.lift f)
  refine ⟨fun n : ℕ ↦ p '' Metric.closedBall (0 : F) ((n : ℝ) + 1), ?_, ?_⟩
  · intro n
    exact isCompact_weakSpace_image_clm_closedBall hF_refl p ((n : ℝ) + 1)
  · rintro _ ⟨x, rfl⟩
    have hfx : f x = p (g (FreeLocallyConvexSpace.of x)) := by
      have h1 := DFunLike.congr_fun hfac (FreeLocallyConvexSpace.of x)
      simpa [FreeLocallyConvexSpace.lift_of] using h1
    rw [hfx, Set.mem_iUnion]
    let n : ℕ := ⌊‖g (FreeLocallyConvexSpace.of x)‖⌋₊
    refine ⟨n, g (FreeLocallyConvexSpace.of x), ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Nat.lt_floor_add_one _).le

private noncomputable def lpOneCoordDual (ι : Type*) (j : ι) :
    StrongDual ℝ (lp (fun _ : ι ↦ ℝ) 1) :=
  let lin : lp (fun _ : ι ↦ ℝ) 1 →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ z j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  lin.mkContinuous 1 fun z ↦ by
    rw [one_mul]
    exact lp.norm_apply_le_norm (by norm_num) z j

private theorem lpOneCoordDual_apply {ι : Type*} (j : ι) (z : lp (fun _ : ι ↦ ℝ) 1) :
    lpOneCoordDual ι j z = z j := rfl

private noncomputable def lpOneSumDual (ι : Type*) :
    StrongDual ℝ (lp (fun _ : ι ↦ ℝ) 1) :=
  let lin : lp (fun _ : ι ↦ ℝ) 1 →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ ∑' j : ι, z j
      map_add' := fun z₁ z₂ ↦ by
        have hs₁ : Summable (fun j : ι ↦ z₁ j) :=
          Summable.of_abs (by simpa [Real.norm_eq_abs] using (lp.memℓp z₁).summable (by norm_num))
        have hs₂ : Summable (fun j : ι ↦ z₂ j) :=
          Summable.of_abs (by simpa [Real.norm_eq_abs] using (lp.memℓp z₂).summable (by norm_num))
        exact hs₁.tsum_add hs₂
      map_smul' := fun r z ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact tsum_mul_left }
  lin.mkContinuous 1 fun z ↦ by
    rw [one_mul]
    have hs_abs : Summable (fun j : ι ↦ ‖z j‖) := by
      simpa using (lp.memℓp z).summable (by norm_num)
    calc ‖∑' j : ι, z j‖ ≤ ∑' j : ι, ‖z j‖ := norm_tsum_le_tsum_norm hs_abs
      _ = ‖z‖ := by simp [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]

private theorem lpOneSumDual_apply {ι : Type*} (z : lp (fun _ : ι ↦ ℝ) 1) :
    lpOneSumDual ι z = ∑' j : ι, z j := rfl

private theorem continuous_eval_weakSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : StrongDual ℝ E) :
    Continuous (fun y : WeakSpace ℝ E ↦ ψ ((toWeakSpace ℝ E).symm y)) :=
  WeakBilin.eval_continuous (topDualPairing ℝ E).flip ψ

private theorem not_isCompact_weakSpace_of_seq_shift_lp_single {ι : Type*} [DecidableEq ι]
    {K : Set (lp (fun _ : ι ↦ ℝ) 1)}
    (hK : IsCompact (toWeakSpace ℝ (lp (fun _ : ι ↦ ℝ) 1) '' K))
    (z₀ : lp (fun _ : ι ↦ ℝ) 1) {r : ℝ} (hr : r ≠ 0)
    (idx : ℕ → ι) (hidx : Function.Injective idx)
    (hmem : ∀ k : ℕ, z₀ + r • lp.single (E := fun _ : ι ↦ ℝ) 1 (idx k) 1 ∈ K) :
    False := by
  let E := lp (fun _ : ι ↦ ℝ) 1
  let seq : ℕ → E := fun k ↦ z₀ + r • lp.single (E := fun _ : ι ↦ ℝ) 1 (idx k) 1
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu_le : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hu_mem : (u.map fun k ↦ toWeakSpace ℝ E (seq k) : Filter (WeakSpace ℝ E)) ≤
      𝓟 (toWeakSpace ℝ E '' K) := by
    rw [Filter.le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]
    exact Filter.Eventually.of_forall fun k ↦ ⟨seq k, hmem k, rfl⟩
  obtain ⟨_, ⟨w, hwK, rfl⟩, hu_tendsto⟩ :=
    hK.ultrafilter_le_nhds (u.map fun k ↦ toWeakSpace ℝ E (seq k)) hu_mem
  have hw_eq : w = z₀ := by
    ext j
    have heval_cont : Continuous (fun y : WeakSpace ℝ E ↦
        lpOneCoordDual ι j ((toWeakSpace ℝ E).symm y)) :=
      continuous_eval_weakSpace (lpOneCoordDual ι j)
    have hlim1 : Tendsto (fun k ↦ lpOneCoordDual ι j (seq k)) u
        (𝓝 (lpOneCoordDual ι j w)) :=
      (heval_cont.tendsto _).comp hu_tendsto
    have hlim2 : Tendsto (fun k ↦ lpOneCoordDual ι j (seq k)) u (𝓝 (z₀ j)) := by
      have hev : ∀ᶠ k : ℕ in u, lpOneCoordDual ι j (seq k) = z₀ j := by
        by_cases hex : ∃ k₀ : ℕ, idx k₀ = j
        · obtain ⟨k₀, hk₀⟩ := hex
          refine hu_le ?_
          filter_upwards [eventually_gt_atTop k₀] with k hk
          have hne : idx k ≠ j := by
            rw [← hk₀]
            exact hidx.ne hk.ne'
          have hcoord_k : lpOneCoordDual ι j (seq k) =
              z₀ j + r * (lp.single (E := fun _ : ι ↦ ℝ) 1 (idx k) 1) j := rfl
          rw [hcoord_k, lp.single_apply, Pi.single_eq_of_ne (Ne.symm hne), mul_zero, add_zero]
        · push Not at hex
          filter_upwards with k
          have hcoord_k : lpOneCoordDual ι j (seq k) =
              z₀ j + r * (lp.single (E := fun _ : ι ↦ ℝ) 1 (idx k) 1) j := rfl
          rw [hcoord_k, lp.single_apply, Pi.single_eq_of_ne (Ne.symm (hex k)), mul_zero, add_zero]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    exact tendsto_nhds_unique hlim1 hlim2
  have hsum_cont : Continuous (fun y : WeakSpace ℝ E ↦
      lpOneSumDual ι ((toWeakSpace ℝ E).symm y)) :=
    continuous_eval_weakSpace (lpOneSumDual ι)
  have hsum_lim1 : Tendsto (fun k ↦ lpOneSumDual ι (seq k)) u
      (𝓝 (lpOneSumDual ι w)) :=
    (hsum_cont.tendsto _).comp hu_tendsto
  have hsum_const : ∀ k : ℕ, lpOneSumDual ι (seq k) = lpOneSumDual ι z₀ + r := by
    intro k
    dsimp only [seq]
    rw [map_add, map_smul, smul_eq_mul]
    have hsingle_sum : lpOneSumDual ι (lp.single (E := fun _ : ι ↦ ℝ) 1 (idx k) 1) = 1 := by
      rw [lpOneSumDual_apply]
      have hcoord : (fun j : ι ↦ (lp.single (E := fun _ : ι ↦ ℝ) 1 (idx k) 1) j) =
          Pi.single (idx k) (1 : ℝ) := by
        ext j
        simp [lp.single_apply, Pi.single_apply]
      rw [hcoord, tsum_pi_single]
    rw [hsingle_sum, mul_one]
  simp only [hsum_const, hw_eq] at hsum_lim1
  have heq_sum : lpOneSumDual ι z₀ + r = lpOneSumDual ι z₀ :=
    tendsto_nhds_unique (tendsto_const_nhds (x := lpOneSumDual ι z₀ + r)) hsum_lim1
  exact hr (by linarith)

/-- Fact 3.9: if `X` is an uncountable discrete space, then `L(X)` is not
multi-reflexive.
Source correspondence: `main.tex`, Section 3, Fact 3.9. -/
theorem not_isMultiReflexive_freeLcs_of_discrete_uncountable (X : Type u) [TopologicalSpace X]
    [DiscreteTopology X] (hX : ¬ Countable X) :
    ¬ IsMultiReflexive (FreeLocallyConvexSpace X) := by
  classical
  intro hMR
  let E := lp (fun _ : X ↦ ℝ) 1
  let f : C(X, E) :=
    ⟨fun x : X ↦ lp.single (E := fun _ : X ↦ ℝ) 1 x 1, continuous_of_discreteTopology⟩
  obtain ⟨K, hK_wc, hcov⟩ :=
    exists_countable_weaklyCompact_cover_range_of_isMultiReflexive_freeLcs _ f
  have hnot_all_count : ¬ ∀ n : ℕ, ({x : X | f x ∈ K n}).Countable := by
    intro hall
    have huniv_count : (Set.univ : Set X).Countable := by
      have huniv_eq : (Set.univ : Set X) = ⋃ n : ℕ, {x : X | f x ∈ K n} := by
        ext x
        simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
        exact Set.mem_iUnion.mp (hcov ⟨x, rfl⟩)
      rw [huniv_eq]
      exact Set.countable_iUnion hall
    exact hX (Set.countable_univ_iff.mp huniv_count)
  push Not at hnot_all_count
  obtain ⟨n₀, hn₀_uncount⟩ := hnot_all_count
  have hn₀_inf : ({x : X | f x ∈ K n₀}).Infinite := fun hfin ↦ hn₀_uncount hfin.countable
  let emb := hn₀_inf.natEmbedding
  refine not_isCompact_weakSpace_of_seq_shift_lp_single (hK_wc n₀) 0 one_ne_zero
    (fun k ↦ (emb k).1) (Subtype.val_injective.comp emb.injective) (fun k ↦ ?_)
  have hk : lp.single (E := fun _ : X ↦ ℝ) 1 (emb k).1 1 ∈ K n₀ := (emb k).2
  simpa [zero_add, one_smul] using hk

/-- Theorem 3.10: if `X` is a Hausdorff paracompact space and `Y ⊆ X` is
closed, then the natural map `L(Y) →L[ℝ] L(X)` is a topological embedding.
Source correspondence: `main.tex`, Section 3, Theorem 3.10. -/
theorem isEmbedding_freeLcs_map_subtype_of_isClosed_paracompact
    {X : Type u} [TopologicalSpace X] [ParacompactSpace X] [T2Space X]
    {Y : Set X} (hY : IsClosed Y) :
    Topology.IsEmbedding
      (FreeLocallyConvexSpace.map ⟨(Subtype.val : Y → X), continuous_subtype_val⟩) :=
  FreeLocallyConvexSpace.isEmbedding_map_subtype_of_isClosed_paracompact hY

/-- Corollary 3.11: if `X` is a non-separable metrizable space, then
`L(X)` is not multi-reflexive.
Source correspondence: `main.tex`, Section 3, Corollary 3.11. -/
theorem not_isMultiReflexive_freeLcs_of_metrizable_not_separable (X : Type u)
    [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    (hns : ¬ TopologicalSpace.SeparableSpace X) :
    ¬ IsMultiReflexive (FreeLocallyConvexSpace X) := by
  intro hMR
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have : ParacompactSpace X := TopologicalSpace.paracompactSpace_of_metricSpace X
  obtain ⟨D, hD_uncount, hD_closed, _⟩ :=
    TopologicalSpace.exists_uncountable_closed_discrete_of_not_separableSpace hns
  have hemb : Topology.IsEmbedding
      (FreeLocallyConvexSpace.map ⟨(Subtype.val : D → X), continuous_subtype_val⟩) :=
    isEmbedding_freeLcs_map_subtype_of_isClosed_paracompact hD_closed
  have hD_MR : IsMultiReflexive (FreeLocallyConvexSpace D) :=
    IsMultiReflexive.of_isEmbedding _ hemb
  exact not_isMultiReflexive_freeLcs_of_discrete_uncountable D
    (fun hc ↦ hD_uncount (Set.countable_coe_iff.mp hc)) hD_MR

/-- Fact 3.12: for the metric fan `M`, the free locally convex space `L(M)` is
not multi-reflexive.
Source correspondence: `main.tex`, Section 3, Fact 3.12. -/
theorem not_isMultiReflexive_freeLcs_metricFan :
    ¬ IsMultiReflexive (FreeLocallyConvexSpace TopologicalSpace.MetricFan) := by
  intro hMR
  let E := lp (fun _ : ℕ ↦ ℝ) 1
  let f : C(TopologicalSpace.MetricFan, E) :=
    ⟨fun x ↦ (TopologicalSpace.metricFanHomeomorphLpOne x).1,
      continuous_subtype_val.comp TopologicalSpace.metricFanHomeomorphLpOne.continuous⟩
  obtain ⟨F, _, _, _, hF_refl, g, p, hfac⟩ :=
    IsMultiReflexive.exists_factor_reflexive (FreeLocallyConvexSpace.lift f)
  let h : TopologicalSpace.MetricFan → F := fun m ↦
    g (FreeLocallyConvexSpace.of m) -
      g (FreeLocallyConvexSpace.of TopologicalSpace.MetricFan.top)
  have hh_cont : Continuous h :=
    (g.continuous.comp FreeLocallyConvexSpace.continuous_of).sub continuous_const
  have hh_top : h TopologicalSpace.MetricFan.top = 0 := sub_self _
  have hnhds : h ⁻¹' Metric.closedBall (0 : F) 1 ∈ 𝓝 TopologicalSpace.MetricFan.top :=
    hh_cont.continuousAt.preimage_mem_nhds
      (by simpa [hh_top] using Metric.closedBall_mem_nhds (0 : F) zero_lt_one)
  obtain ⟨k₀, _, hk₀⟩ := TopologicalSpace.MetricFan.hasBasis_nhds_top.mem_iff.mp hnhds
  let k : ℕ := k₀ + 1
  have hbranch_ball : ∀ n : ℕ,
      h (TopologicalSpace.MetricFan.branch n k) ∈ Metric.closedBall (0 : F) 1 := fun n ↦
    hk₀ (TopologicalSpace.MetricFan.mem_topNhds_iff.mpr
      (Or.inr ⟨n, k, Nat.lt_succ_self k₀, rfl⟩))
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  let K : Set E := p '' Metric.closedBall (0 : F) ((k : ℝ) + 1)
  have hK_wc : IsCompact (toWeakSpace ℝ E '' K) :=
    isCompact_weakSpace_image_clm_closedBall hF_refl p ((k : ℝ) + 1)
  refine not_isCompact_weakSpace_of_seq_shift_lp_single hK_wc 0 one_ne_zero
    (fun n : ℕ ↦ n) Function.injective_id fun n ↦ ?_
  refine ⟨((k : ℝ) + 1) • h (TopologicalSpace.MetricFan.branch n k), ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hk_pos.le]
    have hn_le : ‖h (TopologicalSpace.MetricFan.branch n k)‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hbranch_ball n
    calc ((k : ℝ) + 1) * ‖h (TopologicalSpace.MetricFan.branch n k)‖ ≤
          ((k : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left hn_le hk_pos.le
      _ = (k : ℝ) + 1 := mul_one _
  · have hph : p (h (TopologicalSpace.MetricFan.branch n k)) =
        (1 / ((k : ℝ) + 1)) • lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1 := by
      dsimp only [h]
      rw [map_sub]
      have h1 : p (g (FreeLocallyConvexSpace.of (TopologicalSpace.MetricFan.branch n k))) =
          f (TopologicalSpace.MetricFan.branch n k) := by
        have h1' := DFunLike.congr_fun hfac
          (FreeLocallyConvexSpace.of (TopologicalSpace.MetricFan.branch n k))
        simpa [FreeLocallyConvexSpace.lift_of] using h1'.symm
      have h2 : p (g (FreeLocallyConvexSpace.of TopologicalSpace.MetricFan.top)) =
          f TopologicalSpace.MetricFan.top := by
        have h2' := DFunLike.congr_fun hfac
          (FreeLocallyConvexSpace.of TopologicalSpace.MetricFan.top)
        simpa [FreeLocallyConvexSpace.lift_of] using h2'.symm
      rw [h1, h2]
      simp [f, TopologicalSpace.metricFanHomeomorphLpOne_apply_branch,
        TopologicalSpace.metricFanHomeomorphLpOne_apply_top]
    rw [map_smul, hph, smul_smul, mul_one_div_cancel hk_pos.ne', one_smul, zero_add]

/-! ### Characterization Theorems and Example (Theorem 3.13, Corollary 3.14, Example 3.15) -/

/-- Theorem 3.13: for a first-countable paracompact Tychonoff space `X`,
multi-reflexivity of `L(X)`, the Schwartz property of `L(X)`, and local compactness plus
`σ`-compactness of `X` are equivalent.
Source correspondence: `main.tex`, Section 3, Theorem 3.13. -/
theorem tfae_freeLcs_multiReflexive_schwartz_locallyCompact_sigmaCompact
    (X : Type u) [TopologicalSpace X] [T35Space X]
    [FirstCountableTopology X] [ParacompactSpace X] :
    List.TFAE [
      IsMultiReflexive (FreeLocallyConvexSpace X),
      IsSchwartzSpace ℝ (FreeLocallyConvexSpace X),
      LocallyCompactSpace X ∧ SigmaCompactSpace X
    ] := by
  tfae_have 2 → 1 := fun h ↦
    @isMultiReflexive_of_isSchwartzSpace (FreeLocallyConvexSpace X) _ _ _ _ _ _ _ h
  tfae_have 3 → 2 := fun ⟨hlc, hσ⟩ ↦
    @isSchwartzSpace_freeLcs_of_locallyCompact_sigmaCompact X _ hlc hσ
  tfae_have 1 → 3 := by
    intro hMR
    have hlc : LocallyCompactSpace X := by
      rw [TopologicalSpace.locallyCompactSpace_iff_not_exists_isClosedEmbedding_metricFan]
      rintro ⟨f, hf⟩
      have hemb : Topology.IsEmbedding
          (FreeLocallyConvexSpace.map
            ⟨(Subtype.val : Set.range f → X), continuous_subtype_val⟩) :=
        isEmbedding_freeLcs_map_subtype_of_isClosed_paracompact hf.isClosed_range
      have hrange_MR : IsMultiReflexive (FreeLocallyConvexSpace (Set.range f)) :=
        IsMultiReflexive.of_isEmbedding _ hemb
      have hfan_MR : IsMultiReflexive (FreeLocallyConvexSpace TopologicalSpace.MetricFan) :=
        IsMultiReflexive.of_continuousLinearEquiv (FreeLocallyConvexSpace.congr hf.toHomeomorph)
      exact not_isMultiReflexive_freeLcs_metricFan hfan_MR
    have hσ : SigmaCompactSpace X := by
      refine
      TopologicalSpace.sigmaCompactSpace_of_locallyCompact_paracompact_of_countable_closed_discrete
          fun D hD_closed _ ↦ ?_
      by_contra hD_uncount
      have hemb : Topology.IsEmbedding
          (FreeLocallyConvexSpace.map ⟨(Subtype.val : D → X), continuous_subtype_val⟩) :=
        isEmbedding_freeLcs_map_subtype_of_isClosed_paracompact hD_closed
      have hD_MR : IsMultiReflexive (FreeLocallyConvexSpace D) :=
        IsMultiReflexive.of_isEmbedding _ hemb
      exact not_isMultiReflexive_freeLcs_of_discrete_uncountable D
        (fun hc ↦ hD_uncount (Set.countable_coe_iff.mp hc)) hD_MR
    exact ⟨hlc, hσ⟩
  tfae_finish

/-- Corollary 3.14: for a metrizable space `X`, multi-reflexivity of `L(X)`,
the Schwartz property of `L(X)`, and local compactness plus second-countability of `X` are
equivalent.
Source correspondence: `main.tex`, Section 3, Corollary 3.14. -/
theorem tfae_freeLcs_multiReflexive_schwartz_locallyCompact_secondCountable
    (X : Type u) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] :
    List.TFAE [
      IsMultiReflexive (FreeLocallyConvexSpace X),
      IsSchwartzSpace ℝ (FreeLocallyConvexSpace X),
      LocallyCompactSpace X ∧ SecondCountableTopology X
    ] := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have : ParacompactSpace X := TopologicalSpace.paracompactSpace_of_metricSpace X
  have h13 := tfae_freeLcs_multiReflexive_schwartz_locallyCompact_sigmaCompact X
  tfae_have 1 ↔ 2 := h13.out 1 2
  tfae_have 1 ↔ 3 := (h13.out 1 3).trans
    TopologicalSpace.locallyCompact_sigmaCompact_iff_secondCountable_of_metrizable
  tfae_finish

/-- Example 3.15 (`\label{e:P}`, first proof via Theorem 3.13): for the space `P` of irrational
numbers, `L(P)` is not multi-reflexive.
Source correspondence: `main.tex`, Section 3, Example 3.15. -/
theorem not_isMultiReflexive_freeLcs_irrational :
    ¬ IsMultiReflexive (FreeLocallyConvexSpace {x : ℝ // Irrational x}) := by
  intro hMR
  have h13 := (tfae_freeLcs_multiReflexive_schwartz_locallyCompact_secondCountable
    {x : ℝ // Irrational x}).out 1 3
  exact TopologicalSpace.not_locallyCompactSpace_irrational (h13.mp hMR).1

/-- Example 3.15 (`\label{e:P}`, alternative proof via Lemma 3.8, a continuous surjection from
the irrationals onto the Polish space `l¹(ℕ)`, and the Baire Category Theorem): `L(P)` is not
multi-reflexive.
Source correspondence: `main.tex`, Section 3, Example 3.15. -/
theorem not_isMultiReflexive_freeLcs_irrational_of_baire :
    ¬ IsMultiReflexive (FreeLocallyConvexSpace {x : ℝ // Irrational x}) := by
  intro hMR
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 1) := by
    classical
    set S : Set (lp (fun _ : ℕ ↦ ℝ) 1) := ⋃ i : ℕ, Set.range (lp.single 1 i)
    have hS : TopologicalSpace.IsSeparable S :=
      .iUnion fun i ↦ TopologicalSpace.isSeparable_range (lp.isometry_single i).continuous
    rw [← TopologicalSpace.isSeparable_univ_iff]
    refine (hS.span (R := ℕ)).closure.mono fun z _ ↦
      mem_closure_of_tendsto (lp.hasSum_single (by decide : (1 : ℝ≥0∞) ≠ ⊤) z)
        (Filter.Eventually.of_forall fun s ↦ ?_)
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span (Set.mem_iUnion.2 ⟨i, z i, rfl⟩)
  have : SecondCountableTopology (lp (fun _ : ℕ ↦ ℝ) 1) :=
    UniformSpace.secondCountable_of_separable _
  have : PolishSpace (lp (fun _ : ℕ ↦ ℝ) 1) := PolishSpace.mk
  obtain ⟨f, hf_cont, hf_surj⟩ :=
    TopologicalSpace.exists_continuous_surjective_irrational_of_polishSpace
      (lp (fun _ : ℕ ↦ ℝ) 1)
  obtain ⟨K, hK_wc, hcov⟩ :=
    exists_countable_weaklyCompact_cover_range_of_isMultiReflexive_freeLcs _ ⟨f, hf_cont⟩
  have hK_closed : ∀ n : ℕ, IsClosed (K n) := by
    intro n
    let ι := NormedSpace.inclusionInDoubleDualWeak ℝ (lp (fun _ : ℕ ↦ ℝ) 1)
    have hι_inj : Function.Injective ι := by
      intro y₁ y₂ hy
      apply (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1)).symm.injective
      ext j
      have hj := DFunLike.congr_fun hy (lpOneCoordDual ℕ j)
      dsimp only [ι, NormedSpace.inclusionInDoubleDualWeak_apply, StrongDual.toWeakDual_apply]
        at hj
      exact hj
    have heq : K n =
        (ι ∘ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) ⁻¹'
          (ι '' (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) '' K n)) := by
      ext z
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_image, hι_inj.eq_iff,
        EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
    rw [heq]
    exact ((hK_wc n).image ι.continuous).isClosed.preimage
      (ι.continuous.comp (toWeakSpaceCLM ℝ (lp (fun _ : ℕ ↦ ℝ) 1)).continuous)
  have hK_int : ∀ n : ℕ, interior (K n) = ∅ := by
    intro n
    rw [Set.eq_empty_iff_forall_notMem]
    intro z₀ hz₀
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀
    have hball_sub : Metric.closedBall z₀ (r / 2) ⊆ K n := fun z hz ↦
      interior_subset (hr_sub (Metric.closedBall_subset_ball (by linarith) hz))
    refine not_isCompact_weakSpace_of_seq_shift_lp_single (hK_wc n) z₀ (r := r / 2) (by positivity)
      (fun m : ℕ ↦ m) Function.injective_id fun m ↦ hball_sub ?_
    rw [Metric.mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg (by positivity),
      lp.norm_single (by norm_num), norm_one, mul_one]
  have huniv_cov : (⋃ n : ℕ, K n) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro z
    obtain ⟨x, rfl⟩ := hf_surj z
    exact hcov ⟨x, rfl⟩
  have hdense : Dense (⋃ n : ℕ, interior (K n)) := by
    simpa [huniv_cov] using dense_iUnion_interior_of_closed hK_closed
  simp only [hK_int, Set.iUnion_empty] at hdense
  exact Set.not_nonempty_empty hdense.nonempty

end Papers.arxiv_2106_13413
