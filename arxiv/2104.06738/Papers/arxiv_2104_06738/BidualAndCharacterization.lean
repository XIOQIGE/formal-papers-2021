module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Rueda Zoca, "A characterisation of
   $L_1$-preduals in terms of extending Lipschitz maps", arXiv:2104.06738,
   https://arxiv.org/abs/2104.06738. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.BiLipschitzDistortion
public import Papers.arxiv_2104_06738.ExtensionProps
public import TauCeti.Analysis.Normed.Module.BanachMazur

import TauCeti.Analysis.Normed.Module.Dual.LocalReflexivity

/-!
# Bidual Lipschitz Extension, $L_1$-Predual Characterization, and Stability

This module completes the formalization of Abraham Rueda Zoca, *A characterisation of
$L_1$-preduals in terms of extending Lipschitz maps* (`main.tex`,
lines 258–352), establishing:

1. Bidual zero-distortion finite Lipschitz extension
   (`HasAlmostFiniteExtensionProperty.hasEpsilonFiniteExtensionProperty_doubleDual_zero` in
   `Papers.arxiv_2104_06738`) from the almost finite extension property via the Principle of
   Local Reflexivity and Banach--Alaoglu weak-star product compactness
   (`WeakDual.isCompact_closedBall`).
2. Sufficiency of the almost finite extension property for being an $L_1$-predual
   (`Papers.arxiv_2104_06738.HasAlmostFiniteExtensionProperty.isL1Predual`), without
   completeness of `X`.
3. The seven-way equivalence `Papers.arxiv_2104_06738.l1Predual_lipschitz_tfae` and its six
   pairwise characterizations of `IsL1Predual X`.
4. Universe-heterogeneous stability of `IsL1Predual` under $(1 + \varepsilon)$-bi-Lipschitz
   equivalences, $(1 + \varepsilon)$-bi-Lipschitz distortion (`Metric.IsBiLipschitzDistortion`),
   and Banach--Mazur distance `1` (`TauCeti.banachMazurDist ℝ X Y = 1`).

## Main declarations

* `HasAlmostFiniteExtensionProperty.hasEpsilonFiniteExtensionProperty_doubleDual_zero` (in
  `Papers.arxiv_2104_06738`): if `X` has the almost finite extension property, then `X**` has
  the `0`-finite extension property.
* `Papers.arxiv_2104_06738.HasAlmostFiniteExtensionProperty.isL1Predual`: if `X` has the almost
  finite extension property, then `X` is an $L_1$-predual.
* `Papers.arxiv_2104_06738.l1Predual_lipschitz_tfae`: seven-way `List.TFAE` characterization of
  $L_1$-predual Banach spaces.
* `Papers.arxiv_2104_06738.isL1Predual_iff_hasLipschitzCompactExtension`,
  `Papers.arxiv_2104_06738.isL1Predual_iff_hasLipschitzCompactToLipExtension`,
  `Papers.arxiv_2104_06738.isL1Predual_iff_hasFreeCompactExtension`,
  `Papers.arxiv_2104_06738.isL1Predual_iff_hasAlmostFiniteExtensionProperty`,
  `Papers.arxiv_2104_06738.isL1Predual_iff_hasEpsilonFiniteExtensionProperty_doubleDual_zero`,
  `Papers.arxiv_2104_06738.isL1Predual_iff_hasZeroFiniteFourPointExtensionProperty_doubleDual`:
  pairwise equivalences extracted from `l1Predual_lipschitz_tfae`.
* `Papers.arxiv_2104_06738.isL1Predual_of_forall_equiv_lipschitzSeminorm_mul_le`,
  `Papers.arxiv_2104_06738.isL1Predual_iff_of_forall_equiv_lipschitzSeminorm_mul_le`,
  `Papers.arxiv_2104_06738.isL1Predual_of_forall_isBiLipschitzDistortion`,
  `Papers.arxiv_2104_06738.isL1Predual_iff_of_forall_isBiLipschitzDistortion`,
  `Papers.arxiv_2104_06738.isL1Predual_of_banachMazurDist_eq_one`,
  `Papers.arxiv_2104_06738.isL1Predual_iff_of_banachMazurDist_eq_one`: stability of $L_1$-preduals
  under $(1 + \varepsilon)$-bi-Lipschitz equivalences and Banach--Mazur distance `1`.
* `Papers.arxiv_2104_06738.real_hasFreeCompactExtension`,
  `Papers.arxiv_2104_06738.euclideanTwo_not_hasFreeCompactExtension`,
  `Papers.arxiv_2104_06738.real_l1Predual_lipschitz_tfae_joint_witness`,
  `Papers.arxiv_2104_06738.real_piLp_top_fin1_stability_witness`,
  `Papers.arxiv_2104_06738.real_piLp_top_fin1_bilipschitz_stability_witness`: `[Nontrivial]`
  positive, negative, and joint-hypothesis witnesses for `HasFreeCompactExtension`,
  `l1Predual_lipschitz_tfae`, and bi-Lipschitz / Banach--Mazur stability.

## Source correspondence

* Proposition 3.2 (`main.tex` lines 258–281, repaired) —
  `HasAlmostFiniteExtensionProperty.hasEpsilonFiniteExtensionProperty_doubleDual_zero` (in
  `Papers.arxiv_2104_06738`).
* Theorem 3.4 (`main.tex` lines 293–305, repaired) —
  `Papers.arxiv_2104_06738.HasAlmostFiniteExtensionProperty.isL1Predual`.
* Theorem 3.5 (`main.tex` lines 309–329) —
  `Papers.arxiv_2104_06738.l1Predual_lipschitz_tfae`,
  `Papers.arxiv_2104_06738.isL1Predual_iff_hasLipschitzCompactExtension`,
  `Papers.arxiv_2104_06738.isL1Predual_iff_hasLipschitzCompactToLipExtension`,
  `Papers.arxiv_2104_06738.isL1Predual_iff_hasFreeCompactExtension`,
  `Papers.arxiv_2104_06738.isL1Predual_iff_hasAlmostFiniteExtensionProperty`,
  `Papers.arxiv_2104_06738.isL1Predual_iff_hasEpsilonFiniteExtensionProperty_doubleDual_zero`,
  `Papers.arxiv_2104_06738.isL1Predual_iff_hasZeroFiniteFourPointExtensionProperty_doubleDual`.
* Corollary 3.7 (`main.tex` lines 343–351) —
  `Papers.arxiv_2104_06738.isL1Predual_of_forall_equiv_lipschitzSeminorm_mul_le`,
  `Papers.arxiv_2104_06738.isL1Predual_iff_of_forall_equiv_lipschitzSeminorm_mul_le`,
  `Papers.arxiv_2104_06738.isL1Predual_of_forall_isBiLipschitzDistortion`,
  `Papers.arxiv_2104_06738.isL1Predual_iff_of_forall_isBiLipschitzDistortion`,
  `Papers.arxiv_2104_06738.isL1Predual_of_banachMazurDist_eq_one`,
  `Papers.arxiv_2104_06738.isL1Predual_iff_of_banachMazurDist_eq_one`.

## Implementation notes

* In Proposition 3.2, the empty-subset case `N = ∅` is handled directly via the zero map.
* In Corollary 3.7 (`main.tex` lines 343–351), the one-way transfer from `X : Type u` to
  `Y : Type w` holds without assuming `[CompleteSpace Y]` (across arbitrary target universes),
  whereas the symmetric `↔` formulations assume completeness of both spaces.
* Fixed-$\varepsilon$ statement discrepancy in Proposition 3.2 (`main.tex` line 259) and
  Theorem 3.4 (`main.tex` line 294): both statements are formalized under the
  $\forall \varepsilon > 0$ hypothesis `HasAlmostFiniteExtensionProperty` matching their proofs
  (`main.tex` lines 263 and 271); the literal fixed-$\varepsilon$ readings fail on
  $\ell_1^3(\mathbb{R})$ (see `Papers/arxiv_2104_06738/ErrataCounterexample.lean` and
  `README.md` `## Formalization Notes`).
-/

public section

open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2104_06738

open NormedSpace PaperLib.Analysis.Normed.L1Predual

universe u v w

section BidualExtension

private lemma mem_of_clusterPt_map_eventually {ι α : Type*} [TopologicalSpace α]
    {l : Filter ι} {φ : ι → α} {g : α} {S : Set α} (hS : IsClosed S)
    (hg : ClusterPt g (Filter.map φ l)) (hevt : ∀ᶠ i in l, φ i ∈ S) : g ∈ S := by
  have hle : Filter.map φ l ≤ Filter.principal S := Filter.le_principal_iff.mpr hevt
  exact hS.closure_eq ▸ (hg.mono hle).mem_closure

private structure LocalReflDir (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  ε : ℝ
  sub : Submodule ℝ (StrongDual ℝ X)
  hε_pos : 0 < ε
  hε_le : ε ≤ 1
  hfin : FiniteDimensional ℝ sub

private instance (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Nonempty (LocalReflDir X) :=
  ⟨⟨1, ⊥, zero_lt_one, le_rfl, inferInstance⟩⟩

private instance (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Preorder (LocalReflDir X) where
  le p q := q.ε ≤ p.ε ∧ p.sub ≤ q.sub
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h2.1.trans h1.1, h1.2.trans h2.2⟩

private instance (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsDirected (LocalReflDir X) (· ≤ ·) where
  directed p q := by
    have hp_fin : FiniteDimensional ℝ p.sub := p.hfin
    have hq_fin : FiniteDimensional ℝ q.sub := q.hfin
    refine ⟨⟨min p.ε q.ε, p.sub ⊔ q.sub, lt_min p.hε_pos q.hε_pos,
      (min_le_left _ _).trans p.hε_le, Submodule.finiteDimensional_sup p.sub q.sub⟩, ?_, ?_⟩
    · exact ⟨min_le_left _ _, le_sup_left⟩
    · exact ⟨min_le_right _ _, le_sup_right⟩

/-- Standard Lean axioms bidual descent (Proposition 3.2, repaired): if a real normed space
`X` satisfies the almost finite extension property at domain universe `v`, then its bidual `X**`
satisfies the `0`-finite extension property at domain universe `v`. -/
theorem HasAlmostFiniteExtensionProperty.hasEpsilonFiniteExtensionProperty_doubleDual_zero
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : HasAlmostFiniteExtensionProperty.{u, v} X) :
    HasEpsilonFiniteExtensionProperty.{u, v} (StrongDual ℝ (StrongDual ℝ X)) 0 := by
  classical
  intro M _ _ N f hf
  rcases N.eq_empty_or_nonempty with hN_empty | hN_ne
  · refine ⟨0, Metric.isLipschitz_zero, fun x ↦ ?_, ?_⟩
    · exfalso
      have hx : x.1 ∈ (∅ : Set M) := hN_empty ▸ x.2
      exact hx
    · rw [Metric.lipschitzSeminorm_zero]
      exact mul_nonneg (by norm_num) (Metric.lipschitzSeminorm_nonneg f)
  · obtain ⟨x₀⟩ := hN_ne.to_subtype
    let V : Submodule ℝ (StrongDual ℝ (StrongDual ℝ X)) := Submodule.span ℝ (Set.range f)
    have hV_fin : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
    have happrox : ∀ p : LocalReflDir X, ∃ Gp : M → X,
        Metric.IsLipschitz Gp ∧
        Metric.lipschitzSeminorm Gp ≤ (1 + p.ε) ^ 2 * Metric.lipschitzSeminorm f ∧
        (∀ (x : N) (g : StrongDual ℝ X), g ∈ p.sub → g (Gp x.1) = f x g) ∧
        ‖Gp x₀.1‖ ≤ (1 + p.ε) * ‖f x₀‖ := by
      intro p
      have hp_fin : FiniteDimensional ℝ p.sub := p.hfin
      obtain ⟨T, hT_norm, hT_pair, _⟩ :=
        LinearIsometry.exists_continuousLinearMap_of_doubleDual V.subtypeₗᵢ p.sub p.hε_pos
      let fp : N → X := fun x ↦ T ⟨f x, Submodule.subset_span ⟨x, rfl⟩⟩
      have hfp_bound : ∀ x y : N,
          dist (fp x) (fp y) ≤ ((1 + p.ε) * Metric.lipschitzSeminorm f) * dist x y := by
        intro x y
        let vx : V := ⟨f x, Submodule.subset_span ⟨x, rfl⟩⟩
        let vy : V := ⟨f y, Submodule.subset_span ⟨y, rfl⟩⟩
        calc dist (fp x) (fp y)
          _ = ‖T (vx - vy)‖ := by rw [dist_eq_norm, ← map_sub]
          _ ≤ (1 + p.ε) * ‖vx - vy‖ := (hT_norm (vx - vy)).2
          _ = (1 + p.ε) * dist (f x) (f y) := by rw [← dist_eq_norm]; rfl
          _ ≤ (1 + p.ε) * (Metric.lipschitzSeminorm f * dist x y) :=
            mul_le_mul_of_nonneg_left (Metric.dist_le_lipschitzSeminorm_mul_dist hf x y)
              (by linarith [p.hε_pos])
          _ = ((1 + p.ε) * Metric.lipschitzSeminorm f) * dist x y := (mul_assoc _ _ _).symm
      have hfp_nonneg : 0 ≤ (1 + p.ε) * Metric.lipschitzSeminorm f :=
        mul_nonneg (by linarith [p.hε_pos]) (Metric.lipschitzSeminorm_nonneg f)
      have hfp_lip : Metric.IsLipschitz fp :=
        Metric.isLipschitz_iff_exists_real.mpr ⟨_, hfp_nonneg, hfp_bound⟩
      have hfp_semi : Metric.lipschitzSeminorm fp ≤ (1 + p.ε) * Metric.lipschitzSeminorm f :=
        Metric.lipschitzSeminorm_le_of_forall hfp_nonneg hfp_bound
      obtain ⟨Gp, hGp_lip, hGp_ext, hGp_semi⟩ := hX p.ε p.hε_pos M N fp hfp_lip
      refine ⟨Gp, hGp_lip, ?_, ?_, ?_⟩
      · calc Metric.lipschitzSeminorm Gp
          _ ≤ (1 + p.ε) * Metric.lipschitzSeminorm fp := hGp_semi
          _ ≤ (1 + p.ε) * ((1 + p.ε) * Metric.lipschitzSeminorm f) :=
            mul_le_mul_of_nonneg_left hfp_semi (by linarith [p.hε_pos])
          _ = (1 + p.ε) ^ 2 * Metric.lipschitzSeminorm f := by ring
      · intro x g hg
        rw [hGp_ext x]
        exact hT_pair ⟨f x, Submodule.subset_span ⟨x, rfl⟩⟩ g hg
      · rw [hGp_ext x₀]
        exact (hT_norm ⟨f x₀, Submodule.subset_span ⟨x₀, rfl⟩⟩).2
    choose Gp hGp_lip hGp_semi hGp_ext hGp_x₀ using happrox
    let K : M → ℝ := fun m ↦ 4 * Metric.lipschitzSeminorm f * dist m x₀.1 + 2 * ‖f x₀‖
    have hGp_bound : ∀ (p : LocalReflDir X) (m : M), ‖Gp p m‖ ≤ K m := by
      intro p m
      have h1ε_le2 : 1 + p.ε ≤ 2 := by linarith [p.hε_le]
      have h1ε_nn : 0 ≤ 1 + p.ε := by linarith [p.hε_pos]
      have h1ε_sq : (1 + p.ε) ^ 2 ≤ 4 := by nlinarith
      calc ‖Gp p m‖
        _ = ‖(Gp p m - Gp p x₀.1) + Gp p x₀.1‖ := by rw [sub_add_cancel]
        _ ≤ ‖Gp p m - Gp p x₀.1‖ + ‖Gp p x₀.1‖ := norm_add_le _ _
        _ = dist (Gp p m) (Gp p x₀.1) + ‖Gp p x₀.1‖ := by rw [dist_eq_norm]
        _ ≤ Metric.lipschitzSeminorm (Gp p) * dist m x₀.1 + (1 + p.ε) * ‖f x₀‖ :=
          add_le_add (Metric.dist_le_lipschitzSeminorm_mul_dist (hGp_lip p) m x₀.1) (hGp_x₀ p)
        _ ≤ ((1 + p.ε) ^ 2 * Metric.lipschitzSeminorm f) * dist m x₀.1 + 2 * ‖f x₀‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (hGp_semi p) dist_nonneg)
            (mul_le_mul_of_nonneg_right h1ε_le2 (norm_nonneg _))
        _ ≤ (4 * Metric.lipschitzSeminorm f) * dist m x₀.1 + 2 * ‖f x₀‖ := by
          gcongr
          exact Metric.lipschitzSeminorm_nonneg f
        _ = K m := by ring
    let φ : LocalReflDir X → M → WeakDual ℝ (StrongDual ℝ X) :=
      fun p m ↦ StrongDual.toWeakDual (inclusionInDoubleDual ℝ X (Gp p m))
    let SK : Set (M → WeakDual ℝ (StrongDual ℝ X)) :=
      Set.univ.pi fun m ↦ WeakDual.toStrongDual ⁻¹'
        Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) (K m)
    have hSK_compact : IsCompact SK :=
      isCompact_univ_pi fun m ↦
        WeakDual.isCompact_closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) (K m)
    have hφ_mem : ∀ p : LocalReflDir X, φ p ∈ SK := by
      intro p m _
      change WeakDual.toStrongDual (φ p m) ∈
        Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ X)) (K m)
      rw [Metric.mem_closedBall, dist_zero_right]
      have hcoe : WeakDual.toStrongDual (φ p m) = inclusionInDoubleDual ℝ X (Gp p m) :=
        StrongDual.toStrongDual_toWeakDual _
      rw [hcoe]
      exact (double_dual_bound ℝ X (Gp p m)).trans (hGp_bound p m)
    have hle : Filter.map φ Filter.atTop ≤ Filter.principal SK :=
      Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hφ_mem))
    obtain ⟨Gweak, -, hGweak⟩ := hSK_compact.exists_clusterPt hle
    let G : M → StrongDual ℝ (StrongDual ℝ X) := fun m ↦ WeakDual.toStrongDual (Gweak m)
    have hG_ext : ∀ x : N, G x = f x := by
      intro x
      ext xstar
      let p₀ : LocalReflDir X :=
        ⟨1, Submodule.span ℝ {xstar}, zero_lt_one, le_rfl,
          FiniteDimensional.span_of_finite ℝ (Set.finite_singleton xstar)⟩
      let SExt : Set (M → WeakDual ℝ (StrongDual ℝ X)) :=
        {ψ | (ψ x.1) xstar = f x xstar}
      have hSExt_closed : IsClosed SExt :=
        isClosed_eq ((WeakDual.eval_continuous xstar).comp (continuous_apply x.1)) continuous_const
      have hevt_ext : ∀ᶠ p in Filter.atTop, φ p ∈ SExt := by
        refine Filter.eventually_atTop.mpr ⟨p₀, fun p hp ↦ ?_⟩
        have hxstar_mem : xstar ∈ p.sub :=
          hp.2 (Submodule.subset_span (Set.mem_singleton xstar))
        change (φ p x.1) xstar = f x xstar
        simp only [φ, StrongDual.toWeakDual_apply, dual_def]
        exact hGp_ext p x xstar hxstar_mem
      have hGweak_mem : Gweak ∈ SExt :=
        mem_of_clusterPt_map_eventually hSExt_closed hGweak hevt_ext
      exact hGweak_mem
    have hG_unit : ∀ (m₁ m₂ : M) (y : StrongDual ℝ X), ‖y‖ ≤ 1 →
        |G m₁ y - G m₂ y| ≤ Metric.lipschitzSeminorm f * dist m₁ m₂ := by
      intro m₁ m₂ y hy
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      let C : ℝ := Metric.lipschitzSeminorm f * dist m₁ m₂
      have hC_nn : 0 ≤ C := mul_nonneg (Metric.lipschitzSeminorm_nonneg f) dist_nonneg
      let δ : ℝ := min 1 (η / (3 * (C + 1)))
      have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hη (by linarith))
      have hδ_le1 : δ ≤ 1 := min_le_left 1 _
      have hδ_leη : δ ≤ η / (3 * (C + 1)) := min_le_right 1 _
      let p₁ : LocalReflDir X := ⟨δ, ⊥, hδ_pos, hδ_le1, inferInstance⟩
      let SLip : Set (M → WeakDual ℝ (StrongDual ℝ X)) :=
        {ψ | |(ψ m₁) y - (ψ m₂) y| ≤ C + η}
      have hSLip_closed : IsClosed SLip := by
        have hcont : Continuous (fun ψ : M → WeakDual ℝ (StrongDual ℝ X) ↦
            |(ψ m₁) y - (ψ m₂) y|) :=
          (((WeakDual.eval_continuous y).comp (continuous_apply m₁)).sub
            ((WeakDual.eval_continuous y).comp (continuous_apply m₂))).abs
        exact isClosed_le hcont continuous_const
      have hevt_lip : ∀ᶠ p in Filter.atTop, φ p ∈ SLip := by
        refine Filter.eventually_atTop.mpr ⟨p₁, fun p hp ↦ ?_⟩
        change |(φ p m₁) y - (φ p m₂) y| ≤ C + η
        simp only [φ, StrongDual.toWeakDual_apply, dual_def, ← map_sub]
        have h1_le : (1 + p.ε) ^ 2 ≤ 1 + 3 * δ := by
          have hpε : p.ε ≤ δ := hp.1
          have hpε_pos : 0 < p.ε := p.hε_pos
          nlinarith
        have h3δC : 3 * δ * C ≤ η := by
          have h3 : 3 * δ * C ≤ 3 * (η / (3 * (C + 1))) * (C + 1) := by gcongr; linarith
          have hpos : 0 < C + 1 := by linarith
          have hEq : 3 * (η / (3 * (C + 1))) * (C + 1) = η := by field_simp
          exact h3.trans_eq hEq
        calc |y (Gp p m₁ - Gp p m₂)|
          _ ≤ ‖y‖ * ‖Gp p m₁ - Gp p m₂‖ := y.le_opNorm _
          _ ≤ 1 * dist (Gp p m₁) (Gp p m₂) := by
            rw [dist_eq_norm]
            exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
          _ = dist (Gp p m₁) (Gp p m₂) := one_mul _
          _ ≤ Metric.lipschitzSeminorm (Gp p) * dist m₁ m₂ :=
            Metric.dist_le_lipschitzSeminorm_mul_dist (hGp_lip p) m₁ m₂
          _ ≤ ((1 + p.ε) ^ 2 * Metric.lipschitzSeminorm f) * dist m₁ m₂ :=
            mul_le_mul_of_nonneg_right (hGp_semi p) dist_nonneg
          _ = (1 + p.ε) ^ 2 * C := by dsimp [C]; ring
          _ ≤ (1 + 3 * δ) * C := mul_le_mul_of_nonneg_right h1_le hC_nn
          _ = C + 3 * δ * C := by ring
          _ ≤ C + η := add_le_add le_rfl h3δC
      have hGweak_mem : Gweak ∈ SLip :=
        mem_of_clusterPt_map_eventually hSLip_closed hGweak hevt_lip
      exact hGweak_mem
    have hG_dist : ∀ m₁ m₂ : M, dist (G m₁) (G m₂) ≤ Metric.lipschitzSeminorm f * dist m₁ m₂ := by
      intro m₁ m₂
      rw [dist_eq_norm]
      refine ContinuousLinearMap.opNorm_le_bound (G m₁ - G m₂)
        (mul_nonneg (Metric.lipschitzSeminorm_nonneg f) dist_nonneg) fun xstar ↦ ?_
      by_cases hxstar : ‖xstar‖ = 0
      · have hle : ‖(G m₁ - G m₂) xstar‖ ≤ ‖G m₁ - G m₂‖ * ‖xstar‖ :=
          (G m₁ - G m₂).le_opNorm xstar
        rw [hxstar, mul_zero] at hle ⊢
        exact hle
      · have hpos : 0 < ‖xstar‖ := lt_of_le_of_ne (norm_nonneg xstar) (Ne.symm hxstar)
        let y : StrongDual ℝ X := ‖xstar‖⁻¹ • xstar
        have hy_norm : ‖y‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hxstar]
        have hy_bound := hG_unit m₁ m₂ y hy_norm
        have hEq : (G m₁ - G m₂) xstar = ‖xstar‖ * (G m₁ y - G m₂ y) := by
          have hx_eq : xstar = ‖xstar‖ • y := by
            simp only [y, smul_smul, mul_inv_cancel₀ hxstar, one_smul]
          conv_lhs => rw [hx_eq, map_smul, smul_eq_mul]
          rfl
        rw [hEq, Real.norm_eq_abs, abs_mul, abs_of_pos hpos, mul_comm]
        exact mul_le_mul_of_nonneg_right hy_bound hpos.le
    refine ⟨G, Metric.isLipschitz_iff_exists_real.mpr
      ⟨Metric.lipschitzSeminorm f, Metric.lipschitzSeminorm_nonneg f, hG_dist⟩, hG_ext, ?_⟩
    rw [add_zero, one_mul]
    exact Metric.lipschitzSeminorm_le_of_forall (Metric.lipschitzSeminorm_nonneg f) hG_dist

end BidualExtension

section Characterization

/-- Sufficiency of the almost finite extension property (Theorem 3.4, repaired):
any real normed space `X` (without assuming completeness) satisfying
`HasAlmostFiniteExtensionProperty.{u, v} X` is an $L_1$-predual. -/
theorem HasAlmostFiniteExtensionProperty.isL1Predual {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hX : HasAlmostFiniteExtensionProperty.{u, v} X) : IsL1Predual X :=
  hX.hasEpsilonFiniteExtensionProperty_doubleDual_zero
    |>.hasZeroFiniteFourPointExtensionProperty.isL1Predual_doubleDual

/-- Main characterization of $L_1$-predual Banach spaces (Theorem 3.5):
seven-way equivalence relating `IsL1Predual X` to Lipschitz compact extension, Lipschitz-compact-to-
Lipschitz extension, Lipschitz-free compact operator extension, almost finite extension, bidual
`0`-finite extension, and bidual `4`-to-`5`-point norm-preserving extension. -/
theorem l1Predual_lipschitz_tfae (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] :
    List.TFAE
      [IsL1Predual X,
       HasLipschitzCompactExtension.{u, v} X,
       HasLipschitzCompactToLipExtension.{u, v} X,
       HasFreeCompactExtension.{u, v} X,
       HasAlmostFiniteExtensionProperty.{u, v} X,
       HasEpsilonFiniteExtensionProperty.{u, v} (StrongDual ℝ (StrongDual ℝ X)) 0,
       HasZeroFiniteFourPointExtensionProperty.{u, v} (StrongDual ℝ (StrongDual ℝ X))] := by
  have h12 : IsL1Predual X → HasLipschitzCompactExtension.{u, v} X :=
    isL1Predual_hasLipschitzCompactExtension
  have h24 : HasLipschitzCompactExtension.{u, v} X → HasFreeCompactExtension.{u, v} X :=
    HasLipschitzCompactExtension.hasFreeCompactExtension
  have h42 : HasFreeCompactExtension.{u, v} X → HasLipschitzCompactExtension.{u, v} X :=
    HasFreeCompactExtension.hasLipschitzCompactExtension
  have h23 : HasLipschitzCompactExtension.{u, v} X → HasLipschitzCompactToLipExtension.{u, v} X :=
    HasLipschitzCompactExtension.hasLipschitzCompactToLipExtension
  have h35 : HasLipschitzCompactToLipExtension.{u, v} X →
      HasAlmostFiniteExtensionProperty.{u, v} X :=
    HasLipschitzCompactToLipExtension.hasAlmostFiniteExtensionProperty
  have h56 : HasAlmostFiniteExtensionProperty.{u, v} X →
      HasEpsilonFiniteExtensionProperty.{u, v} (StrongDual ℝ (StrongDual ℝ X)) 0 :=
    HasAlmostFiniteExtensionProperty.hasEpsilonFiniteExtensionProperty_doubleDual_zero
  have h67 : HasEpsilonFiniteExtensionProperty.{u, v} (StrongDual ℝ (StrongDual ℝ X)) 0 →
      HasZeroFiniteFourPointExtensionProperty.{u, v} (StrongDual ℝ (StrongDual ℝ X)) :=
    HasEpsilonFiniteExtensionProperty.hasZeroFiniteFourPointExtensionProperty
  have h71 : HasZeroFiniteFourPointExtensionProperty.{u, v} (StrongDual ℝ (StrongDual ℝ X)) →
      IsL1Predual X :=
    HasZeroFiniteFourPointExtensionProperty.isL1Predual_doubleDual
  refine List.tfae_of_forall (b := IsL1Predual X) fun a ha ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact ⟨fun h ↦ h71 (h67 (h56 (h35 (h23 h)))), h12⟩
  · exact ⟨fun h ↦ h71 (h67 (h56 (h35 h))), fun h ↦ h23 (h12 h)⟩
  · exact ⟨fun h ↦ h71 (h67 (h56 (h35 (h23 (h42 h))))), fun h ↦ h24 (h12 h)⟩
  · exact ⟨fun h ↦ h71 (h67 (h56 h)), fun h ↦ h35 (h23 (h12 h))⟩
  · exact ⟨fun h ↦ h71 (h67 h), fun h ↦ h56 (h35 (h23 (h12 h)))⟩
  · exact ⟨h71, fun h ↦ h67 (h56 (h35 (h23 (h12 h))))⟩

/-- A real Banach space `X` is an $L_1$-predual if and only if it has the Lipschitz compact
extension property at domain universe `v`. -/
theorem isL1Predual_iff_hasLipschitzCompactExtension {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] :
    IsL1Predual X ↔ HasLipschitzCompactExtension.{u, v} X :=
  (l1Predual_lipschitz_tfae.{u, v} X).out 1 2

/-- A real Banach space `X` is an $L_1$-predual if and only if it has the
Lipschitz-compact-to-Lipschitz extension property at domain universe `v`. -/
theorem isL1Predual_iff_hasLipschitzCompactToLipExtension {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] :
    IsL1Predual X ↔ HasLipschitzCompactToLipExtension.{u, v} X :=
  (l1Predual_lipschitz_tfae.{u, v} X).out 1 3

/-- A real Banach space `X` is an $L_1$-predual if and only if it has the Lipschitz-free compact
operator extension property at domain universe `v`. -/
theorem isL1Predual_iff_hasFreeCompactExtension {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] :
    IsL1Predual X ↔ HasFreeCompactExtension.{u, v} X :=
  (l1Predual_lipschitz_tfae.{u, v} X).out 1 4

/-- A real Banach space `X` is an $L_1$-predual if and only if it has the almost finite extension
property at domain universe `v`. -/
theorem isL1Predual_iff_hasAlmostFiniteExtensionProperty {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] :
    IsL1Predual X ↔ HasAlmostFiniteExtensionProperty.{u, v} X :=
  (l1Predual_lipschitz_tfae.{u, v} X).out 1 5

/-- A real Banach space `X` is an $L_1$-predual if and only if its bidual `X**` has the
`0`-finite extension property at domain universe `v`. -/
theorem isL1Predual_iff_hasEpsilonFiniteExtensionProperty_doubleDual_zero {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    IsL1Predual X ↔
      HasEpsilonFiniteExtensionProperty.{u, v} (StrongDual ℝ (StrongDual ℝ X)) 0 :=
  (l1Predual_lipschitz_tfae.{u, v} X).out 1 6

/-- A real Banach space `X` is an $L_1$-predual if and only if its bidual `X**` has the
`4`-to-`5`-point norm-preserving extension property at domain universe `v`. -/
theorem isL1Predual_iff_hasZeroFiniteFourPointExtensionProperty_doubleDual {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    IsL1Predual X ↔
      HasZeroFiniteFourPointExtensionProperty.{u, v} (StrongDual ℝ (StrongDual ℝ X)) :=
  (l1Predual_lipschitz_tfae.{u, v} X).out 1 7

end Characterization

section StabilityCorollaries

/-- Stability of $L_1$-preduals under $(1 + \varepsilon)$-bi-Lipschitz equivalences (`main.tex`
lines 343–351): if for every `ε > 0` there is a bijection `φ : X ≃ Y` with
`lipschitzSeminorm φ * lipschitzSeminorm φ.symm ≤ 1 + ε` and `X` is an $L_1$-predual Banach space,
then `Y` is an $L_1$-predual (without assuming completeness of `Y`, across arbitrary target
universes). -/
theorem isL1Predual_of_forall_equiv_lipschitzSeminorm_mul_le
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hXY : ∀ ε : ℝ, 0 < ε → ∃ φ : X ≃ Y, Metric.IsLipschitz φ ∧ Metric.IsLipschitz φ.symm ∧
      Metric.lipschitzSeminorm φ * Metric.lipschitzSeminorm φ.symm ≤ 1 + ε)
    (hX : IsL1Predual X) : IsL1Predual Y := by
  have hX_almost : HasAlmostFiniteExtensionProperty.{u, 0} X :=
    (isL1Predual_iff_hasAlmostFiniteExtensionProperty.{u, 0}).mp hX
  have hY_almost : HasAlmostFiniteExtensionProperty.{w, 0} Y := by
    intro ε hε M _ _ N f hf
    let δ : ℝ := min 1 (ε / 3)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
    have hδ_le1 : δ ≤ 1 := min_le_left 1 _
    have hδ_le3 : δ ≤ ε / 3 := min_le_right 1 _
    have hδ_sq : (1 + δ) * (1 + δ) ≤ 1 + ε := by nlinarith
    obtain ⟨φ, hφ_lip, hφ_symm_lip, hφ_prod⟩ := hXY δ hδ_pos
    let g : N → X := φ.symm ∘ f
    have hg_lip : Metric.IsLipschitz g := hφ_symm_lip.comp hf
    obtain ⟨G, hG_lip, hG_ext, hG_semi⟩ := hX_almost δ hδ_pos M N g hg_lip
    let F : M → Y := φ ∘ G
    have hF_lip : Metric.IsLipschitz F := hφ_lip.comp hG_lip
    refine ⟨F, hF_lip, fun x ↦ ?_, ?_⟩
    · simp only [F, Function.comp_apply, hG_ext x, g, Equiv.apply_symm_apply]
    · have h1δ_nn : 0 ≤ 1 + δ := by linarith
      have hg_semi : Metric.lipschitzSeminorm g ≤
          Metric.lipschitzSeminorm φ.symm * Metric.lipschitzSeminorm f :=
        Metric.lipschitzSeminorm_comp_le hφ_symm_lip hf
      calc Metric.lipschitzSeminorm F
        _ ≤ Metric.lipschitzSeminorm φ * Metric.lipschitzSeminorm G :=
          Metric.lipschitzSeminorm_comp_le hφ_lip hG_lip
        _ ≤ Metric.lipschitzSeminorm φ * ((1 + δ) * Metric.lipschitzSeminorm g) :=
          mul_le_mul_of_nonneg_left hG_semi (Metric.lipschitzSeminorm_nonneg _)
        _ ≤ Metric.lipschitzSeminorm φ *
              ((1 + δ) * (Metric.lipschitzSeminorm φ.symm * Metric.lipschitzSeminorm f)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_semi h1δ_nn)
            (Metric.lipschitzSeminorm_nonneg _)
        _ = (1 + δ) * (Metric.lipschitzSeminorm φ * Metric.lipschitzSeminorm φ.symm) *
              Metric.lipschitzSeminorm f := by ring
        _ ≤ (1 + δ) * (1 + δ) * Metric.lipschitzSeminorm f :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφ_prod h1δ_nn)
            (Metric.lipschitzSeminorm_nonneg _)
        _ ≤ (1 + ε) * Metric.lipschitzSeminorm f :=
          mul_le_mul_of_nonneg_right hδ_sq (Metric.lipschitzSeminorm_nonneg _)
  exact hY_almost.isL1Predual

/-- Symmetric equivalence of `IsL1Predual` between real Banach spaces admitting
$(1 + \varepsilon)$-bi-Lipschitz bijections for every `ε > 0`. -/
theorem isL1Predual_iff_of_forall_equiv_lipschitzSeminorm_mul_le
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (hXY : ∀ ε : ℝ, 0 < ε → ∃ φ : X ≃ Y, Metric.IsLipschitz φ ∧ Metric.IsLipschitz φ.symm ∧
      Metric.lipschitzSeminorm φ * Metric.lipschitzSeminorm φ.symm ≤ 1 + ε) :
    IsL1Predual X ↔ IsL1Predual Y := by
  refine ⟨isL1Predual_of_forall_equiv_lipschitzSeminorm_mul_le hXY, ?_⟩
  refine isL1Predual_of_forall_equiv_lipschitzSeminorm_mul_le fun ε hε ↦ ?_
  obtain ⟨φ, hφ_lip, hφ_symm_lip, hφ_prod⟩ := hXY ε hε
  refine ⟨φ.symm, hφ_symm_lip, hφ_lip, ?_⟩
  simpa only [Equiv.symm_symm, mul_comm] using hφ_prod

private lemma equiv_lipschitz_of_isBiLipschitzDistortion
    {X : Type u} {Y : Type w} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {D : ℝ} (hD : 0 ≤ D) {φ : X ≃ Y} (hφ : Metric.IsBiLipschitzDistortion D φ) :
    Metric.IsLipschitz φ ∧ Metric.IsLipschitz φ.symm ∧
      Metric.lipschitzSeminorm φ * Metric.lipschitzSeminorm φ.symm ≤ D := by
  obtain ⟨c, hc, hdist⟩ := Metric.isBiLipschitzDistortion_iff.mp hφ
  have hDc_nn : 0 ≤ D * c := mul_nonneg hD hc.le
  have hφ_bound : ∀ x₁ x₂ : X, dist (φ x₁) (φ x₂) ≤ (D * c) * dist x₁ x₂ :=
    fun x₁ x₂ ↦ (hdist x₁ x₂).2
  have hφ_lip : Metric.IsLipschitz φ :=
    Metric.isLipschitz_iff_exists_real.mpr ⟨D * c, hDc_nn, hφ_bound⟩
  have hφ_semi : Metric.lipschitzSeminorm φ ≤ D * c :=
    Metric.lipschitzSeminorm_le_of_forall hDc_nn hφ_bound
  have hφs_bound : ∀ y₁ y₂ : Y, dist (φ.symm y₁) (φ.symm y₂) ≤ c⁻¹ * dist y₁ y₂ := by
    intro y₁ y₂
    have hlo := (hdist (φ.symm y₁) (φ.symm y₂)).1
    simp only [Equiv.apply_symm_apply] at hlo
    exact (le_inv_mul_iff₀ hc).mpr hlo
  have hφs_lip : Metric.IsLipschitz φ.symm :=
    Metric.isLipschitz_iff_exists_real.mpr ⟨c⁻¹, inv_nonneg.mpr hc.le, hφs_bound⟩
  have hφs_semi : Metric.lipschitzSeminorm φ.symm ≤ c⁻¹ :=
    Metric.lipschitzSeminorm_le_of_forall (inv_nonneg.mpr hc.le) hφs_bound
  refine ⟨hφ_lip, hφs_lip, ?_⟩
  calc Metric.lipschitzSeminorm φ * Metric.lipschitzSeminorm φ.symm
    _ ≤ (D * c) * c⁻¹ :=
      mul_le_mul hφ_semi hφs_semi (Metric.lipschitzSeminorm_nonneg _) hDc_nn
    _ = D := mul_inv_cancel_right₀ hc.ne' D

/-- Stability of $L_1$-preduals under $(1 + \varepsilon)$-bi-Lipschitz distortion bijections:
if for every `ε > 0` there is `φ : X ≃ Y` with `Metric.IsBiLipschitzDistortion (1 + ε) φ` and
`X` is an $L_1$-predual Banach space, then `Y` is an $L_1$-predual (without assuming completeness
of `Y`). -/
theorem isL1Predual_of_forall_isBiLipschitzDistortion
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hXY : ∀ ε : ℝ, 0 < ε → ∃ φ : X ≃ Y, Metric.IsBiLipschitzDistortion (1 + ε) φ)
    (hX : IsL1Predual X) : IsL1Predual Y := by
  refine isL1Predual_of_forall_equiv_lipschitzSeminorm_mul_le (fun ε hε ↦ ?_) hX
  obtain ⟨φ, hφ⟩ := hXY ε hε
  exact ⟨φ, equiv_lipschitz_of_isBiLipschitzDistortion (by linarith) hφ⟩

/-- Symmetric equivalence of $L_1$-preduals between real Banach spaces admitting bijections with
bi-Lipschitz distortion `1 + ε` for every `ε > 0`. -/
theorem isL1Predual_iff_of_forall_isBiLipschitzDistortion
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (hXY : ∀ ε : ℝ, 0 < ε → ∃ φ : X ≃ Y, Metric.IsBiLipschitzDistortion (1 + ε) φ) :
    IsL1Predual X ↔ IsL1Predual Y := by
  refine ⟨isL1Predual_of_forall_isBiLipschitzDistortion hXY, ?_⟩
  refine isL1Predual_of_forall_isBiLipschitzDistortion fun ε hε ↦ ?_
  obtain ⟨φ, hφ⟩ := hXY ε hε
  exact ⟨φ.symm, φ.isBiLipschitzDistortion_symm hφ⟩

/-- Stability of $L_1$-preduals under Banach--Mazur distance `1`: if `X` is an $L_1$-predual
Banach space and `TauCeti.banachMazurDist ℝ X Y = 1`, then `Y` is an $L_1$-predual (without
assuming completeness of `Y`, across arbitrary target universes). -/
theorem isL1Predual_of_banachMazurDist_eq_one
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hXY : TauCeti.banachMazurDist ℝ X Y = 1) (hX : IsL1Predual X) : IsL1Predual Y := by
  have hne : Nonempty (X ≃L[ℝ] Y) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h0 : TauCeti.banachMazurDist ℝ X Y = 0 := TauCeti.banachMazurDist_of_isEmpty
    linarith
  refine isL1Predual_of_forall_equiv_lipschitzSeminorm_mul_le (fun ε hε ↦ ?_) hX
  have hlt : TauCeti.banachMazurDist ℝ X Y < 1 + ε := by linarith
  obtain ⟨T, hT_mul⟩ := TauCeti.banachMazurDist_lt_iff.mp hlt
  let φ : X ≃ Y := T.toLinearEquiv.toEquiv
  have hφ_bound : ∀ x₁ x₂ : X, dist (φ x₁) (φ x₂) ≤ ‖(T : X →L[ℝ] Y)‖ * dist x₁ x₂ := by
    intro x₁ x₂
    calc dist (φ x₁) (φ x₂)
      _ = ‖T x₁ - T x₂‖ := dist_eq_norm _ _
      _ = ‖T (x₁ - x₂)‖ := by rw [← map_sub]
      _ ≤ ‖(T : X →L[ℝ] Y)‖ * ‖x₁ - x₂‖ := (T : X →L[ℝ] Y).le_opNorm _
      _ = ‖(T : X →L[ℝ] Y)‖ * dist x₁ x₂ := by rw [dist_eq_norm]
  have hφs_bound : ∀ y₁ y₂ : Y,
      dist (φ.symm y₁) (φ.symm y₂) ≤ ‖(T.symm : Y →L[ℝ] X)‖ * dist y₁ y₂ := by
    intro y₁ y₂
    calc dist (φ.symm y₁) (φ.symm y₂)
      _ = ‖T.symm y₁ - T.symm y₂‖ := dist_eq_norm _ _
      _ = ‖T.symm (y₁ - y₂)‖ := by rw [← map_sub]
      _ ≤ ‖(T.symm : Y →L[ℝ] X)‖ * ‖y₁ - y₂‖ := (T.symm : Y →L[ℝ] X).le_opNorm _
      _ = ‖(T.symm : Y →L[ℝ] X)‖ * dist y₁ y₂ := by rw [dist_eq_norm]
  have hφ_lip : Metric.IsLipschitz φ :=
    Metric.isLipschitz_iff_exists_real.mpr ⟨‖(T : X →L[ℝ] Y)‖, norm_nonneg _, hφ_bound⟩
  have hφs_lip : Metric.IsLipschitz φ.symm :=
    Metric.isLipschitz_iff_exists_real.mpr ⟨‖(T.symm : Y →L[ℝ] X)‖, norm_nonneg _, hφs_bound⟩
  have hφ_semi : Metric.lipschitzSeminorm φ ≤ ‖(T : X →L[ℝ] Y)‖ :=
    Metric.lipschitzSeminorm_le_of_forall (norm_nonneg _) hφ_bound
  have hφs_semi : Metric.lipschitzSeminorm φ.symm ≤ ‖(T.symm : Y →L[ℝ] X)‖ :=
    Metric.lipschitzSeminorm_le_of_forall (norm_nonneg _) hφs_bound
  refine ⟨φ, hφ_lip, hφs_lip, ?_⟩
  calc Metric.lipschitzSeminorm φ * Metric.lipschitzSeminorm φ.symm
    _ ≤ ‖(T : X →L[ℝ] Y)‖ * ‖(T.symm : Y →L[ℝ] X)‖ :=
      mul_le_mul hφ_semi hφs_semi (Metric.lipschitzSeminorm_nonneg _) (norm_nonneg _)
    _ ≤ 1 + ε := hT_mul.le

/-- Equivalence of $L_1$-preduals between real Banach spaces at Banach--Mazur distance `1`. -/
theorem isL1Predual_iff_of_banachMazurDist_eq_one
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (hXY : TauCeti.banachMazurDist ℝ X Y = 1) :
    IsL1Predual X ↔ IsL1Predual Y :=
  ⟨isL1Predual_of_banachMazurDist_eq_one hXY,
    isL1Predual_of_banachMazurDist_eq_one (TauCeti.banachMazurDist_comm.symm.trans hXY)⟩

end StabilityCorollaries

section Witnesses

/-- Positive `[Nontrivial]` witness (under standard Lean axioms): `ℝ` satisfies
  `HasFreeCompactExtension.{0, v} ℝ`
in every domain universe `v`. -/
theorem real_hasFreeCompactExtension : HasFreeCompactExtension.{0, v} ℝ :=
  real_hasLipschitzCompactExtension.hasFreeCompactExtension

/-- Negative `[Nontrivial]` witness (under standard Lean axioms): `EuclideanSpace ℝ (Fin 2)` fails
`HasFreeCompactExtension.{0, v}` in every domain universe `v`. -/
theorem euclideanTwo_not_hasFreeCompactExtension :
    ¬ HasFreeCompactExtension.{0, v} (EuclideanSpace ℝ (Fin 2)) :=
  mt HasFreeCompactExtension.hasLipschitzCompactExtension
    euclideanTwo_not_hasLipschitzCompactExtension

/-- Joint standard Lean axioms `[Nontrivial]` witness verifying that `ℝ` simultaneously satisfies
all seven clauses of `Papers.arxiv_2104_06738.l1Predual_lipschitz_tfae` in every domain universe
`v`. -/
theorem real_l1Predual_lipschitz_tfae_joint_witness :
    IsL1Predual ℝ ∧
      HasLipschitzCompactExtension.{0, v} ℝ ∧
      HasLipschitzCompactToLipExtension.{0, v} ℝ ∧
      HasFreeCompactExtension.{0, v} ℝ ∧
      HasAlmostFiniteExtensionProperty.{0, v} ℝ ∧
      HasEpsilonFiniteExtensionProperty.{0, v} (StrongDual ℝ (StrongDual ℝ ℝ)) 0 ∧
      HasZeroFiniteFourPointExtensionProperty.{0, v} (StrongDual ℝ (StrongDual ℝ ℝ)) := by
  have hdd0 : HasEpsilonFiniteExtensionProperty.{0, v} (StrongDual ℝ (StrongDual ℝ ℝ)) 0 :=
    real_hasAlmostFiniteExtensionProperty.hasEpsilonFiniteExtensionProperty_doubleDual_zero
  exact ⟨real_isL1Predual, real_hasLipschitzCompactExtension,
    real_hasLipschitzCompactToLipExtension, real_hasFreeCompactExtension,
    real_hasAlmostFiniteExtensionProperty, hdd0,
    hdd0.hasZeroFiniteFourPointExtensionProperty⟩

/-- Joint `[Nontrivial]` witness verifying the hypotheses and conclusion of
`Papers.arxiv_2104_06738.isL1Predual_of_banachMazurDist_eq_one` on the canonical isometric pair
`ℝ` and `PiLp ⊤ (fun _ : Fin 1 ↦ ℝ)`. -/
theorem real_piLp_top_fin1_stability_witness :
    TauCeti.banachMazurDist ℝ ℝ (PiLp ⊤ (fun _ : Fin 1 ↦ ℝ)) = 1 ∧
      IsL1Predual ℝ ∧
      IsL1Predual (PiLp ⊤ (fun _ : Fin 1 ↦ ℝ)) := by
  let e : ℝ ≃ₗᵢ[ℝ] PiLp ⊤ (fun _ : Fin 1 ↦ ℝ) :=
    { toFun := fun x ↦ WithLp.toLp ⊤ (fun _ ↦ x)
      invFun := fun y ↦ y.ofLp 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ by
        apply PiLp.ext
        intro i
        fin_cases i
        rfl
      norm_map' := fun x ↦ by
        change ‖WithLp.toLp ⊤ (fun _ : Fin 1 ↦ x)‖ = ‖x‖
        rw [PiLp.norm_eq_ciSup]
        simp }
  have hdist : TauCeti.banachMazurDist ℝ ℝ (PiLp ⊤ (fun _ : Fin 1 ↦ ℝ)) = 1 :=
    e.banachMazurDist_eq_one
  exact ⟨hdist, real_isL1Predual, isL1Predual_of_banachMazurDist_eq_one hdist real_isL1Predual⟩

/-- Joint `[Nontrivial]` witness verifying the hypotheses and conclusions of
`Papers.arxiv_2104_06738.isL1Predual_of_forall_isBiLipschitzDistortion` and
`Papers.arxiv_2104_06738.isL1Predual_of_forall_equiv_lipschitzSeminorm_mul_le` on the canonical
isometric pair `ℝ` and `PiLp ⊤ (fun _ : Fin 1 ↦ ℝ)`. -/
theorem real_piLp_top_fin1_bilipschitz_stability_witness :
    (∀ ε : ℝ, 0 < ε → ∃ φ : ℝ ≃ PiLp ⊤ (fun _ : Fin 1 ↦ ℝ),
      Metric.IsBiLipschitzDistortion (1 + ε) φ) ∧
      (∀ ε : ℝ, 0 < ε → ∃ φ : ℝ ≃ PiLp ⊤ (fun _ : Fin 1 ↦ ℝ),
        Metric.IsLipschitz φ ∧ Metric.IsLipschitz φ.symm ∧
          Metric.lipschitzSeminorm φ * Metric.lipschitzSeminorm φ.symm ≤ 1 + ε) ∧
      IsL1Predual ℝ ∧
      IsL1Predual (PiLp ⊤ (fun _ : Fin 1 ↦ ℝ)) := by
  let e : ℝ ≃ₗᵢ[ℝ] PiLp ⊤ (fun _ : Fin 1 ↦ ℝ) :=
    { toFun := fun x ↦ WithLp.toLp ⊤ (fun _ ↦ x)
      invFun := fun y ↦ y.ofLp 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ by
        apply PiLp.ext
        intro i
        fin_cases i
        rfl
      norm_map' := fun x ↦ by
        change ‖WithLp.toLp ⊤ (fun _ : Fin 1 ↦ x)‖ = ‖x‖
        rw [PiLp.norm_eq_ciSup]
        simp }
  let φ : ℝ ≃ PiLp ⊤ (fun _ : Fin 1 ↦ ℝ) := e.toHomeomorph.toEquiv
  have hφ_iso : Isometry φ := e.isometry
  have hdist : ∀ ε : ℝ, 0 < ε → ∃ ψ : ℝ ≃ PiLp ⊤ (fun _ : Fin 1 ↦ ℝ),
      Metric.IsBiLipschitzDistortion (1 + ε) ψ := fun ε hε ↦
    ⟨φ, hφ_iso.isBiLipschitzDistortion.mono (by linarith)⟩
  have hsemi : ∀ ε : ℝ, 0 < ε → ∃ ψ : ℝ ≃ PiLp ⊤ (fun _ : Fin 1 ↦ ℝ),
      Metric.IsLipschitz ψ ∧ Metric.IsLipschitz ψ.symm ∧
        Metric.lipschitzSeminorm ψ * Metric.lipschitzSeminorm ψ.symm ≤ 1 + ε := fun ε hε ↦
    ⟨φ, equiv_lipschitz_of_isBiLipschitzDistortion (by linarith)
      (hφ_iso.isBiLipschitzDistortion.mono (by linarith))⟩
  exact ⟨hdist, hsemi, real_isL1Predual,
    isL1Predual_of_forall_isBiLipschitzDistortion hdist real_isL1Predual⟩

end Witnesses

end Papers.arxiv_2104_06738
