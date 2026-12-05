module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-yao He, Li-Hong Xie, Peng-Fei Yan, "On
   $\star$-metric spaces", arXiv:2111.14752, https://arxiv.org/abs/2111.14752. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Compactness.CountablyParacompact
public import PaperLib.Topology.Compactness.LimitPointCompact
public import PaperLib.Topology.MetricSpace.StarMetric

import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.ShrinkingLemma

/-!
# Metrizability of $\star$-Metric Spaces

This module formalizes Sections 1 and 2 of Shi-yao He, Li-Hong Xie, and Peng-Fei Yan,
*On $\star$-metric spaces* (`arXiv:2111.14752v1`), building on
`PaperLib.Topology.MetricSpace.StarMetric` and
`PaperLib.Topology.UniformSpace.CoverUniformity`. All results are proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2111_14752.IsTDefiner`, `Papers.arxiv_2111_14752.IsStarMetric`: bridges to
  `StarMetric.IsTDefiner` and `StarMetric.IsStarMetric`.
- `Papers.arxiv_2111_14752.sqrtSq_isTDefiner_and_nonmetric_starMetric`: verification that
  $a \star b = (\sqrt{a} + \sqrt{b})^2$ is a $t$-definer and
  $d^\star(a, b) = (\sqrt{a} - \sqrt{b})^2$ is a $\star$-metric violating the ordinary triangle
  inequality.
- `Papers.arxiv_2111_14752.lukasiewicz_is_metric`,
  `Papers.arxiv_2111_14752.max_is_ultrametric`: metric and ultrametric specializations for the
  Łukasiewicz and maximum $t$-definers.
- `Papers.arxiv_2111_14752.t2Space_inducedTopology`,
  `Papers.arxiv_2111_14752.firstCountableTopology_inducedTopology`,
  `Papers.arxiv_2111_14752.normalSpace_inducedTopology`: Hausdorff, first-countability, and
  normality properties of the induced topology $\mathscr{T}_{d^\star}$.
- `Papers.arxiv_2111_14752.metrizableSpace_of_countable_cover_basis` and
  `Papers.arxiv_2111_14752.exists_metrizable_coverUniformity_without_countable_basis`: the
  metrizability of any separated cover uniform space with a countable cover basis, together with
  a counterexample on $\mathbb{R}$ showing that the converse fails for arbitrary cover
  uniformities inducing a metrizable topology.
- `Papers.arxiv_2111_14752.exists_ball_star_subset`: continuity of a $t$-definer at $(0, 0)$.
- `Papers.arxiv_2111_14752.starMetric_metrizable`: metrizability of $(X, \mathscr{T}_{d^\star})$
  for every $\star$-metric space $(X, d^\star)$.
- `Papers.arxiv_2111_14752.secondCountable_tfae`: six-way equivalence of second-countability,
  Lindelöfness, countability of closed discrete subspaces, countability of discrete subspaces,
  countability of pairwise disjoint open collections, and separability on
  $(X, \mathscr{T}_{d^\star})$.
- `Papers.arxiv_2111_14752.compact_tfae`: seven-way equivalence of pseudocompactness, existence
  of accumulation points for infinite subsets, existence of $\omega$-accumulation points for
  infinite subsets, existence of cluster points for sequences, countable compactness, sequential
  compactness, and compactness on $(X, \mathscr{T}_{d^\star})$.

## Source correspondence

- Definition 1.1: `IsTDefiner`, `isTDefiner_iff`.
- Definition 1.2: `IsStarMetric`, `isStarMetric_iff`.
- Example 1.3: `sqrtSq_isTDefiner_and_nonmetric_starMetric`.
- Remark 1.4: `lukasiewicz_is_metric`, `max_is_ultrametric`.
- Theorem 1.5 (`\cite[Theorems 3.2, 3.4, 3.5]{AG}`): `t2Space_inducedTopology`,
  `firstCountableTopology_inducedTopology`, `normalSpace_inducedTopology`.
- Lemma 2.2 (`\label{lem2}`, `\cite[Theorem 4.5.9]{GGS}`):
  `metrizableSpace_of_countable_cover_basis` (valid sufficiency direction) and
  `exists_metrizable_coverUniformity_without_countable_basis` (counterexample to necessity).
- Lemma 2.3: `exists_ball_star_subset`.
- Theorem 2.4: `starMetric_metrizable`.
- Corollary 2.5: `secondCountable_tfae`.
- Corollary 2.6: `compact_tfae`.
-/

public section

namespace Papers.arxiv_2111_14752

open Filter Set Topology
open scoped NNReal

/-! ### Preliminaries and Examples -/

/-- A binary operation $\star : \mathbb{R}_{\ge 0} \times \mathbb{R}_{\ge 0} \to
\mathbb{R}_{\ge 0}$ is a *$t$-definer* if it is commutative, associative, monotone in its first
argument, has $0$ as a right neutral element, and is continuous in its first argument. -/
abbrev IsTDefiner (star : ℝ≥0 → ℝ≥0 → ℝ≥0) : Prop :=
  StarMetric.IsTDefiner star

/-- Characterization of a $t$-definer in terms of its five defining axioms. -/
theorem isTDefiner_iff {star : ℝ≥0 → ℝ≥0 → ℝ≥0} :
    IsTDefiner star ↔
      (∀ a b, star a b = star b a) ∧
      (∀ a b c, star a (star b c) = star (star a b) c) ∧
      (∀ a b c, a ≤ b → star a c ≤ star b c) ∧
      (∀ a, star a 0 = a) ∧
      (∀ b, Continuous fun a ↦ star a b) :=
  StarMetric.isTDefiner_iff

/-- A function $d^\star : X \times X \to \mathbb{R}_{\ge 0}$ is a *$\star$-metric* with respect to
a $t$-definer $\star$ if it vanishes precisely on the diagonal, is symmetric, and satisfies the
$\star$-triangle inequality $d^\star(x, y) \le d^\star(x, z) \star d^\star(z, y)$. -/
abbrev IsStarMetric {X : Type*} (star : ℝ≥0 → ℝ≥0 → ℝ≥0) (d : X → X → ℝ≥0) : Prop :=
  StarMetric.IsStarMetric star d

/-- Characterization of a $\star$-metric in terms of its three defining axioms. -/
theorem isStarMetric_iff {X : Type*} {star : ℝ≥0 → ℝ≥0 → ℝ≥0} {d : X → X → ℝ≥0} :
    IsStarMetric star d ↔
      (∀ x y, d x y = 0 ↔ x = y) ∧
      (∀ x y, d x y = d y x) ∧
      (∀ x y z, d x y ≤ star (d x z) (d z y)) :=
  StarMetric.isStarMetric_iff

/-- The operation $a \star b = (\sqrt{a} + \sqrt{b})^2$ is a $t$-definer on $\mathbb{R}_{\ge 0}$,
and $d^\star(a, b) = (\sqrt{a} - \sqrt{b})^2$ is a $\star$-metric on $\mathbb{R}_{\ge 0}$ that
fails the ordinary triangle inequality at $(1, 16, 25)$. -/
theorem sqrtSq_isTDefiner_and_nonmetric_starMetric :
    StarMetric.IsTDefiner StarMetric.sqrtSqTDefiner ∧
      StarMetric.IsStarMetric StarMetric.sqrtSqTDefiner StarMetric.sqrtSqDist ∧
      ¬ (StarMetric.sqrtSqDist 1 25 ≤ StarMetric.sqrtSqDist 1 16 + StarMetric.sqrtSqDist 16 25) :=
  ⟨StarMetric.isTDefiner_sqrtSqTDefiner, StarMetric.isStarMetric_sqrtSqDist,
    StarMetric.not_triangle_sqrtSqDist⟩

/-- The Łukasiewicz operation $a \star_L b = a + b$ is a $t$-definer, and every $\star_L$-metric
satisfies the ordinary metric axioms. -/
theorem lukasiewicz_is_metric {X : Type*} {d : X → X → ℝ≥0}
    (hd : StarMetric.IsStarMetric StarMetric.lukasiewiczTDefiner d) :
    StarMetric.IsTDefiner StarMetric.lukasiewiczTDefiner ∧
      (∀ x y : X, (d x y : ℝ) = 0 ↔ x = y) ∧
      (∀ x y : X, (d x y : ℝ) = (d y x : ℝ)) ∧
      (∀ x y z : X, (d x y : ℝ) ≤ (d x z : ℝ) + (d z y : ℝ)) := by
  refine ⟨StarMetric.isTDefiner_lukasiewiczTDefiner, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · exact NNReal.coe_eq_zero.trans hd.eq_zero_iff
  · exact congrArg NNReal.toReal (hd.symm x y)
  · have htri := hd.triangle x y z
    rw [StarMetric.lukasiewiczTDefiner_apply] at htri
    exact_mod_cast htri

/-- The maximum operation $a \star_m b = \max\{a, b\}$ is a $t$-definer, and every
$\star_m$-metric satisfies the strong ultrametric triangle inequality. -/
theorem max_is_ultrametric {X : Type*} {d : X → X → ℝ≥0}
    (hd : StarMetric.IsStarMetric StarMetric.maxTDefiner d) :
    StarMetric.IsTDefiner StarMetric.maxTDefiner ∧
      (∀ x y : X, (d x y : ℝ) = 0 ↔ x = y) ∧
      (∀ x y : X, (d x y : ℝ) = (d y x : ℝ)) ∧
      (∀ x y z : X, (d x y : ℝ) ≤ max (d x z : ℝ) (d z y : ℝ)) := by
  refine ⟨StarMetric.isTDefiner_maxTDefiner, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · exact NNReal.coe_eq_zero.trans hd.eq_zero_iff
  · exact congrArg NNReal.toReal (hd.symm x y)
  · have htri := hd.triangle x y z
    rw [StarMetric.maxTDefiner_apply] at htri
    exact_mod_cast htri

/-- Every $\star$-metric space is Hausdorff in its induced topology $\mathscr{T}_{d^\star}$. -/
theorem t2Space_inducedTopology {X : Type*} {star : ℝ≥0 → ℝ≥0 → ℝ≥0} {d : X → X → ℝ≥0}
    (hstar : StarMetric.IsTDefiner star) (hd : StarMetric.IsStarMetric star d) :
    @T2Space X (StarMetric.inducedTopology d) := by
  let : TopologicalSpace X := StarMetric.inducedTopology d
  have : TopologicalSpace.MetrizableSpace X := hd.metrizableSpace hstar
  exact inferInstance

/-- Every $\star$-metric space is first-countable in its induced topology
$\mathscr{T}_{d^\star}$. -/
theorem firstCountableTopology_inducedTopology {X : Type*} {star : ℝ≥0 → ℝ≥0 → ℝ≥0}
    {d : X → X → ℝ≥0} (hstar : StarMetric.IsTDefiner star)
    (hd : StarMetric.IsStarMetric star d) :
    @FirstCountableTopology X (StarMetric.inducedTopology d) := by
  let : TopologicalSpace X := StarMetric.inducedTopology d
  have : TopologicalSpace.MetrizableSpace X := hd.metrizableSpace hstar
  exact inferInstance

/-- Every $\star$-metric space is normal in its induced topology $\mathscr{T}_{d^\star}$. -/
theorem normalSpace_inducedTopology {X : Type*} {star : ℝ≥0 → ℝ≥0 → ℝ≥0} {d : X → X → ℝ≥0}
    (hstar : StarMetric.IsTDefiner star) (hd : StarMetric.IsStarMetric star d) :
    @NormalSpace X (StarMetric.inducedTopology d) := by
  let : TopologicalSpace X := StarMetric.inducedTopology d
  have : TopologicalSpace.MetrizableSpace X := hd.metrizableSpace hstar
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact inferInstance

/-! ### Cover Uniformities and Metrizability -/

/-- Every separated cover uniform space admitting a countable basis of covers is metrizable in its
induced topology. -/
theorem metrizableSpace_of_countable_cover_basis {X : Type*} (Φ : UniformSpace.CoverUniformity X)
    (hcount : ∃ ℬ : Set (Set (Set X)), ℬ.Countable ∧ Φ.IsBasis ℬ) :
    @TopologicalSpace.MetrizableSpace X Φ.inducedTopology :=
  Φ.metrizableSpace_of_countable_basis hcount

private lemma real_open_cover_star_refines (𝒪 : Set (Set ℝ))
    (h𝒪_open : ∀ O ∈ 𝒪, IsOpen O) (h𝒪_cov : ⋃₀ 𝒪 = Set.univ) :
    ∃ 𝒱 : Set (Set ℝ), (∀ V ∈ 𝒱, IsOpen V) ∧ ⋃₀ 𝒱 = Set.univ ∧
      UniformSpace.CoverStarRefines 𝒪 𝒱 := by
  classical
  have hcov_iUnion : (⋃ O : 𝒪, O.1) = Set.univ := by
    rw [← sUnion_range, Subtype.range_coe]
    exact h𝒪_cov
  obtain ⟨u₁, hu₁_open, hu₁_cov, hu₁_lf, hu₁_sub⟩ :=
    precise_refinement (fun O : 𝒪 ↦ O.1) (fun O ↦ h𝒪_open O.1 O.2) hcov_iUnion
  obtain ⟨u₂, hu₂_cov, hu₂_open, hcl_sub⟩ :=
    exists_iUnion_eq_closure_subset hu₁_open (fun x ↦ hu₁_lf.point_finite x) hu₁_cov
  let W : ℝ → Set ℝ := fun x ↦
    ((⋂ O ∈ {O : 𝒪 | x ∈ u₁ O}, u₁ O) ∩ (⋂ O ∈ {O : 𝒪 | x ∈ u₂ O}, u₂ O)) \
      (⋃ O ∈ {O : 𝒪 | x ∉ closure (u₂ O)}, closure (u₂ O))
  have hW_open : ∀ x : ℝ, IsOpen (W x) := by
    intro x
    have hfin₁ : {O : 𝒪 | x ∈ u₁ O}.Finite := hu₁_lf.point_finite x
    have hfin₂ : {O : 𝒪 | x ∈ u₂ O}.Finite :=
      hfin₁.subset fun O hO ↦ hcl_sub O (subset_closure hO)
    have hopen₁ : IsOpen (⋂ O ∈ {O : 𝒪 | x ∈ u₁ O}, u₁ O) :=
      hfin₁.isOpen_biInter fun O _ ↦ hu₁_open O
    have hopen₂ : IsOpen (⋂ O ∈ {O : 𝒪 | x ∈ u₂ O}, u₂ O) :=
      hfin₂.isOpen_biInter fun O _ ↦ hu₂_open O
    have hlf_cl : LocallyFinite fun O : 𝒪 ↦ closure (u₂ O) :=
      hu₁_lf.subset fun O ↦ hcl_sub O
    have hclosed : IsClosed (⋃ O ∈ {O : 𝒪 | x ∉ closure (u₂ O)}, closure (u₂ O)) := by
      rw [biUnion_eq_iUnion]
      exact (hlf_cl.comp_injective Subtype.val_injective).isClosed_iUnion
        fun _ ↦ isClosed_closure
    exact (hopen₁.inter hopen₂).sdiff hclosed
  have hxW : ∀ x : ℝ, x ∈ W x := by
    intro x
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact mem_iInter₂.mpr fun _ hO ↦ hO
    · exact mem_iInter₂.mpr fun _ hO ↦ hO
    · simp only [mem_iUnion, mem_ofPred_eq, exists_prop, not_exists, not_and]
      exact fun _ hnot hmem ↦ hnot hmem
  refine ⟨Set.range W, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hW_open x
  · ext x
    simp only [mem_sUnion, mem_range, exists_exists_eq_and, mem_univ, iff_true]
    exact ⟨x, hxW x⟩
  · rw [UniformSpace.coverStarRefines_iff]
    rintro _ ⟨x, rfl⟩
    have hx_cov : x ∈ ⋃ O : 𝒪, u₂ O := hu₂_cov.symm ▸ mem_univ x
    rcases mem_iUnion.mp hx_cov with ⟨O₀, hxO₀⟩
    refine ⟨O₀.1, O₀.2, fun z hz ↦ ?_⟩
    rw [UniformSpace.mem_coverSetStar_iff] at hz
    rcases hz with ⟨y, hyx, _, ⟨x', rfl⟩, hyx', hzx'⟩
    have hy_u₂ : y ∈ u₂ O₀ := mem_iInter₂.mp hyx.1.2 O₀ hxO₀
    have hy_cl : y ∈ closure (u₂ O₀) := subset_closure hy_u₂
    have hx'_cl : x' ∈ closure (u₂ O₀) := by
      by_contra hx'_not
      apply hyx'.2
      exact mem_iUnion₂.mpr ⟨O₀, hx'_not, hy_cl⟩
    have hx'_u₁ : x' ∈ u₁ O₀ := hcl_sub O₀ hx'_cl
    have hz_u₁ : z ∈ u₁ O₀ := mem_iInter₂.mp hzx'.1.1 O₀ hx'_u₁
    exact hu₁_sub O₀ hz_u₁

private noncomputable def realFineCoverUniformity : UniformSpace.CoverUniformity ℝ where
  covers := {𝒰 : Set (Set ℝ) | ⋃₀ 𝒰 = Set.univ ∧
    ∃ 𝒪 : Set (Set ℝ), (∀ O ∈ 𝒪, IsOpen O) ∧ ⋃₀ 𝒪 = Set.univ ∧ UniformSpace.CoverRefines 𝒰 𝒪}
  nonempty' :=
    ⟨{Set.univ}, sUnion_singleton _, {Set.univ}, by simp, sUnion_singleton _,
      UniformSpace.coverRefines_refl _⟩
  isCover' _ h𝒰 := h𝒰.1
  upward_closed' _ _ h𝒰 h𝒱cov href := by
    rcases h𝒰 with ⟨_, 𝒪, h𝒪o, h𝒪c, h𝒰𝒪⟩
    exact ⟨h𝒱cov, 𝒪, h𝒪o, h𝒪c, href.trans h𝒰𝒪⟩
  directed' _ h𝒰₁ _ h𝒰₂ := by
    rcases h𝒰₁ with ⟨_, 𝒪₁, h𝒪₁o, h𝒪₁c, href₁⟩
    rcases h𝒰₂ with ⟨_, 𝒪₂, h𝒪₂o, h𝒪₂c, href₂⟩
    let 𝒪₃ : Set (Set ℝ) := {W | ∃ O₁ ∈ 𝒪₁, ∃ O₂ ∈ 𝒪₂, W = O₁ ∩ O₂}
    have h𝒪₃o : ∀ W ∈ 𝒪₃, IsOpen W := by
      rintro _ ⟨O₁, hO₁, O₂, hO₂, rfl⟩
      exact (h𝒪₁o O₁ hO₁).inter (h𝒪₂o O₂ hO₂)
    have h𝒪₃c : ⋃₀ 𝒪₃ = Set.univ := by
      ext x
      simp only [mem_sUnion, mem_univ, iff_true]
      rcases mem_sUnion.mp (h𝒪₁c.symm ▸ mem_univ x) with ⟨O₁, hO₁, hx₁⟩
      rcases mem_sUnion.mp (h𝒪₂c.symm ▸ mem_univ x) with ⟨O₂, hO₂, hx₂⟩
      exact ⟨O₁ ∩ O₂, ⟨O₁, hO₁, O₂, hO₂, rfl⟩, hx₁, hx₂⟩
    have h31 : UniformSpace.CoverRefines 𝒪₁ 𝒪₃ := by
      rw [UniformSpace.coverRefines_iff]
      rintro _ ⟨O₁, hO₁, O₂, _, rfl⟩
      exact ⟨O₁, hO₁, inter_subset_left⟩
    have h32 : UniformSpace.CoverRefines 𝒪₂ 𝒪₃ := by
      rw [UniformSpace.coverRefines_iff]
      rintro _ ⟨O₁, _, O₂, hO₂, rfl⟩
      exact ⟨O₂, hO₂, inter_subset_right⟩
    exact ⟨𝒪₃, ⟨h𝒪₃c, 𝒪₃, h𝒪₃o, h𝒪₃c, UniformSpace.coverRefines_refl 𝒪₃⟩,
      href₁.trans h31, href₂.trans h32⟩
  star_refine' _ h𝒰 := by
    rcases h𝒰 with ⟨_, 𝒪, h𝒪o, h𝒪c, h𝒰𝒪⟩
    rcases real_open_cover_star_refines 𝒪 h𝒪o h𝒪c with ⟨𝒱, h𝒱o, h𝒱c, hstar⟩
    refine ⟨𝒱, ⟨h𝒱c, 𝒱, h𝒱o, h𝒱c, UniformSpace.coverRefines_refl 𝒱⟩, ?_⟩
    rw [UniformSpace.coverStarRefines_iff] at hstar ⊢
    rw [UniformSpace.coverRefines_iff] at h𝒰𝒪
    intro V hV
    rcases hstar V hV with ⟨O, hO, hsub⟩
    rcases h𝒰𝒪 O hO with ⟨U, hU, hOU⟩
    exact ⟨U, hU, hsub.trans hOU⟩
  t0' x y hxy := by
    let 𝒪 : Set (Set ℝ) := {Metric.ball x (dist x y / 2), ({x} : Set ℝ)ᶜ}
    have h𝒪o : ∀ O ∈ 𝒪, IsOpen O := by
      rintro O (rfl | rfl)
      · exact Metric.isOpen_ball
      · exact isOpen_compl_singleton
    have h𝒪c : ⋃₀ 𝒪 = Set.univ := by
      ext z
      simp only [𝒪, mem_sUnion, mem_insert_iff, mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left, mem_compl_iff, mem_univ, iff_true]
      by_cases hzx : z = x
      · left
        subst hzx
        simp [dist_pos.mpr hxy]
      · exact Or.inr hzx
    refine ⟨𝒪, ⟨h𝒪c, 𝒪, h𝒪o, h𝒪c, UniformSpace.coverRefines_refl 𝒪⟩, ?_⟩
    rw [UniformSpace.mem_coverStar_iff]
    rintro ⟨O, (rfl | rfl), hyO, hxO⟩
    · rw [Metric.mem_ball, dist_comm] at hyO
      have hpos : 0 < dist x y := dist_pos.mpr hxy
      linarith
    · exact hxO rfl

private lemma realFineCoverUniformity_inducedTopology_eq :
    realFineCoverUniformity.inducedTopology = (inferInstance : TopologicalSpace ℝ) := by
  ext U
  rw [UniformSpace.CoverUniformity.isOpen_inducedTopology_iff, Metric.isOpen_iff]
  constructor
  · intro hU x hx
    rcases hU x hx with ⟨𝒰, ⟨_, 𝒪, h𝒪o, h𝒪c, h𝒰𝒪⟩, hsub⟩
    rw [UniformSpace.coverRefines_iff] at h𝒰𝒪
    rcases mem_sUnion.mp (h𝒪c.symm ▸ mem_univ x) with ⟨O, hO, hxO⟩
    rcases h𝒰𝒪 O hO with ⟨W, hW, hOW⟩
    rcases Metric.isOpen_iff.mp (h𝒪o O hO) x hxO with ⟨r, hr, hball⟩
    refine ⟨r, hr, hball.trans (hOW.trans fun y hy ↦ hsub ?_)⟩
    exact UniformSpace.mem_coverStar_iff.mpr ⟨W, hW, hOW hxO, hy⟩
  · intro hU x hx
    let 𝒪 : Set (Set ℝ) := {U, ({x} : Set ℝ)ᶜ}
    have h𝒪o : ∀ O ∈ 𝒪, IsOpen O := by
      rintro O (rfl | rfl)
      · exact Metric.isOpen_iff.mpr hU
      · exact isOpen_compl_singleton
    have h𝒪c : ⋃₀ 𝒪 = Set.univ := by
      ext z
      simp only [𝒪, mem_sUnion, mem_insert_iff, mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left, mem_compl_iff, mem_univ, iff_true]
      by_cases hzx : z = x
      · exact Or.inl (hzx ▸ hx)
      · exact Or.inr hzx
    refine ⟨𝒪, ⟨h𝒪c, 𝒪, h𝒪o, h𝒪c, UniformSpace.coverRefines_refl 𝒪⟩, ?_⟩
    intro y hy
    rw [UniformSpace.mem_coverStar_iff] at hy
    rcases hy with ⟨O, (rfl | rfl), hxO, hyO⟩
    · exact hyO
    · exact False.elim (hxO rfl)

private lemma isClosed_range_natCast_real : IsClosed (Set.range (Nat.cast : ℕ → ℝ)) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  simp only [mem_compl_iff, mem_range] at hx
  by_cases hx0 : x < 0
  · refine ⟨-x, neg_pos.mpr hx0, fun y hy ↦ ?_⟩
    simp only [Metric.mem_ball, Real.dist_eq, mem_compl_iff, mem_range, not_exists] at hy ⊢
    intro n
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [abs_lt] at hy
    linarith
  · push Not at hx0
    let k : ℕ := ⌊x⌋₊
    have hkx : (k : ℝ) < x := lt_of_le_of_ne (Nat.floor_le hx0) fun h ↦ hx ⟨k, h⟩
    have hxk1 : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
    let δ : ℝ := min (x - (k : ℝ)) ((k : ℝ) + 1 - x)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hkx) (sub_pos.mpr hxk1)
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    simp only [Metric.mem_ball, Real.dist_eq, mem_compl_iff, mem_range, not_exists] at hy ⊢
    intro n
    rw [abs_lt] at hy
    have hle1 : δ ≤ x - (k : ℝ) := min_le_left _ _
    have hle2 : δ ≤ (k : ℝ) + 1 - x := min_le_right _ _
    rcases le_or_gt n k with hnk | hkn
    · have : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hnk
      linarith
    · have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hkn
      linarith

/-- There exists a separated cover uniformity on $\mathbb{R}$ whose induced topology is the
standard metrizable Euclidean topology, yet which admits no countable basis of covers. -/
theorem exists_metrizable_coverUniformity_without_countable_basis :
    ∃ Φ : UniformSpace.CoverUniformity ℝ,
      @TopologicalSpace.MetrizableSpace ℝ Φ.inducedTopology ∧
      ¬ ∃ ℬ : Set (Set (Set ℝ)), ℬ.Countable ∧ Φ.IsBasis ℬ := by
  refine ⟨realFineCoverUniformity, ?_, ?_⟩
  · rw [realFineCoverUniformity_inducedTopology_eq]
    infer_instance
  · rintro ⟨ℬ, hℬ_count, hℬ_bas⟩
    rw [UniformSpace.CoverUniformity.isBasis_iff] at hℬ_bas
    rcases hℬ_bas with ⟨hℬ_sub, hℬ_ref⟩
    have hℬ_ne : ℬ.Nonempty := by
      rcases realFineCoverUniformity.nonempty' with ⟨𝒰₀, h𝒰₀⟩
      rcases hℬ_ref 𝒰₀ h𝒰₀ with ⟨𝒱, h𝒱, _⟩
      exact ⟨𝒱, h𝒱⟩
    obtain ⟨f, hf_surj⟩ := (Set.countable_iff_exists_surjective hℬ_ne).mp hℬ_count
    let 𝒰 : ℕ → Set (Set ℝ) := fun n ↦ (f n).1
    have h𝒰_mem : ∀ n : ℕ, 𝒰 n ∈ realFineCoverUniformity.covers := fun n ↦
      hℬ_sub (f n).2
    have hstep : ∀ n : ℕ, ∃ (U : Set ℝ) (r : ℝ),
        U ∈ 𝒰 n ∧ 0 < r ∧ r < 1 / 4 ∧ Metric.ball (n : ℝ) (2 * r) ⊆ U := by
      intro n
      rcases h𝒰_mem n with ⟨_, 𝒪, h𝒪o, h𝒪c, h𝒰𝒪⟩
      rw [UniformSpace.coverRefines_iff] at h𝒰𝒪
      rcases mem_sUnion.mp (h𝒪c.symm ▸ mem_univ (n : ℝ)) with ⟨O, hO, hnO⟩
      rcases h𝒰𝒪 O hO with ⟨U, hU, hOU⟩
      rcases Metric.isOpen_iff.mp (h𝒪o O hO) (n : ℝ) hnO with ⟨δ, hδ, hball⟩
      let r : ℝ := min (δ / 3) (1 / 8 : ℝ)
      have hr_pos : 0 < r := lt_min (by linarith) (by norm_num)
      have hr_lt : r < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have h2r_lt : 2 * r < δ := by
        have : r ≤ δ / 3 := min_le_left _ _
        linarith
      exact ⟨U, r, hU, hr_pos, hr_lt,
        (Metric.ball_subset_ball h2r_lt.le).trans (hball.trans hOU)⟩
    choose U r hU_mem hr_pos hr_lt hball_sub using hstep
    let 𝒲 : Set (Set ℝ) :=
      Set.range (fun n : ℕ ↦ Metric.ball (n : ℝ) (r n)) ∪ {(Set.range (Nat.cast : ℕ → ℝ))ᶜ}
    have h𝒲_open : ∀ W ∈ 𝒲, IsOpen W := by
      rintro W (⟨n, rfl⟩ | rfl)
      · exact Metric.isOpen_ball
      · exact isClosed_range_natCast_real.isOpen_compl
    have h𝒲_cov : ⋃₀ 𝒲 = Set.univ := by
      ext x
      simp only [𝒲, mem_sUnion, mem_union, mem_range, mem_singleton_iff, mem_univ, iff_true]
      by_cases hx : ∃ n : ℕ, (n : ℝ) = x
      · rcases hx with ⟨n, rfl⟩
        exact ⟨Metric.ball (n : ℝ) (r n), Or.inl ⟨n, rfl⟩, Metric.mem_ball_self (hr_pos n)⟩
      · exact ⟨(Set.range (Nat.cast : ℕ → ℝ))ᶜ, Or.inr rfl, hx⟩
    have h𝒲_mem : 𝒲 ∈ realFineCoverUniformity.covers :=
      ⟨h𝒲_cov, 𝒲, h𝒲_open, h𝒲_cov, UniformSpace.coverRefines_refl 𝒲⟩
    rcases hℬ_ref 𝒲 h𝒲_mem with ⟨𝒱, h𝒱, href⟩
    rcases hf_surj ⟨𝒱, h𝒱⟩ with ⟨n, hn⟩
    have h𝒰n : 𝒰 n = 𝒱 := congrArg Subtype.val hn
    rw [← h𝒰n, UniformSpace.coverRefines_iff] at href
    rcases href (U n) (hU_mem n) with ⟨W, hW, hUW⟩
    let y : ℝ := (n : ℝ) + (3 / 2 : ℝ) * r n
    have hy_in_U : y ∈ U n := by
      apply hball_sub n
      rw [Metric.mem_ball, Real.dist_eq]
      have hpos : 0 < r n := hr_pos n
      have heq : y - (n : ℝ) = (3 / 2 : ℝ) * r n := by ring
      rw [heq, abs_of_pos (by linarith)]
      linarith
    have hyW : y ∈ W := hUW hy_in_U
    rcases hW with ⟨m, rfl⟩ | rfl
    · rw [Metric.mem_ball, Real.dist_eq] at hyW
      by_cases hmn : m = n
      · subst hmn
        have hpos : 0 < r m := hr_pos m
        have heq : y - (m : ℝ) = (3 / 2 : ℝ) * r m := by ring
        rw [heq, abs_of_pos (by linarith)] at hyW
        linarith
      · have hdist_nat : (1 : ℝ) ≤ |(n : ℝ) - (m : ℝ)| := by
          have : (1 : ℤ) ≤ |(n : ℤ) - (m : ℤ)| :=
            Int.one_le_abs (sub_ne_zero.mpr (Nat.cast_injective.ne (Ne.symm hmn)))
          exact_mod_cast this
        have htri : |(n : ℝ) - (m : ℝ)| ≤ |y - (m : ℝ)| + |y - (n : ℝ)| := by
          have : (n : ℝ) - (m : ℝ) = (y - (m : ℝ)) - (y - (n : ℝ)) := by ring
          rw [this]
          exact abs_sub _ _
        have hyn : |y - (n : ℝ)| = (3 / 2 : ℝ) * r n := by
          have heq : y - (n : ℝ) = (3 / 2 : ℝ) * r n := by ring
          rw [heq, abs_of_pos (by linarith [hr_pos n])]
        have hrn := hr_lt n
        have hrm := hr_lt m
        linarith
    · exact hUW (hball_sub n (Metric.mem_ball_self (by linarith [hr_pos n]))) ⟨n, rfl⟩

/-! ### Continuity at the Origin and Metrizability of $\star$-Metric Spaces -/

/-- Continuity of a $t$-definer at $(0, 0)$: for every $r > 0$, there exists $r_1 > 0$ such that
$a < r_1$ and $b < r_1$ imply $a \star b < r$. -/
theorem exists_ball_star_subset {star : ℝ≥0 → ℝ≥0 → ℝ≥0} (hstar : StarMetric.IsTDefiner star)
    {r : ℝ} (hr : 0 < r) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ a b : ℝ≥0, (a : ℝ) < r₁ → (b : ℝ) < r₁ →
      ((star a b : ℝ≥0) : ℝ) < r :=
  hstar.exists_mul_lt hr

/-- For every $\star$-metric space $(X, d^\star)$, the topological space
$(X, \mathscr{T}_{d^\star})$ induced by $d^\star$ is metrizable. -/
theorem starMetric_metrizable {X : Type*} {star : ℝ≥0 → ℝ≥0 → ℝ≥0} {d : X → X → ℝ≥0}
    (hstar : StarMetric.IsTDefiner star) (hd : StarMetric.IsStarMetric star d) :
    @TopologicalSpace.MetrizableSpace X (StarMetric.inducedTopology d) :=
  hd.metrizableSpace hstar

/-! ### Second-Countability and Compactness Equivalences -/

private theorem metric_secondCountable_tfae (X : Type*) [MetricSpace X] :
    [SecondCountableTopology X,
     LindelofSpace X,
     ∀ s : Set X, IsClosed s → DiscreteTopology s → s.Countable,
     ∀ s : Set X, DiscreteTopology s → s.Countable,
     ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → 𝒰.PairwiseDisjoint id → 𝒰.Countable,
     TopologicalSpace.SeparableSpace X].TFAE := by
  tfae_have 1 → 2 := fun _ ↦ inferInstance
  tfae_have 2 → 3 := by
    intro _ s hs hdisc
    have : LindelofSpace s := (Topology.IsClosedEmbedding.subtypeVal hs).LindelofSpace
    obtain ⟨t, ht_count, ht_cov⟩ :=
      LindelofSpace.elim_nhds_subcover (fun x : s ↦ ({x} : Set s))
        fun x ↦ (isOpen_discrete ({x} : Set s)).mem_nhds (mem_singleton x)
    have ht_univ : t = Set.univ := by
      ext x
      simp only [mem_univ, iff_true]
      have hx : x ∈ ⋃ y ∈ t, ({y} : Set s) := ht_cov.symm ▸ mem_univ x
      rcases mem_iUnion₂.mp hx with ⟨y, hyt, rfl⟩
      exact hyt
    have : Countable s := by
      rw [← countable_univ_iff, ← ht_univ]
      exact ht_count
    exact to_countable s
  tfae_have 3 → 4 := by
    intro h3 s hdisc
    have hrad : ∀ x : s, ∃ r > 0, Metric.ball x.1 r ∩ s = {x.1} := by
      intro x
      have hopen : IsOpen ({x} : Set s) := isOpen_discrete _
      rw [Metric.isOpen_iff] at hopen
      rcases hopen x (mem_singleton x) with ⟨r, hr, hsub⟩
      refine ⟨r, hr, ?_⟩
      ext y
      simp only [mem_inter_iff, Metric.mem_ball, mem_singleton_iff]
      constructor
      · rintro ⟨hyx, hys⟩
        have hy' : (⟨y, hys⟩ : s) ∈ Metric.ball x r := hyx
        exact congrArg Subtype.val (mem_singleton_iff.mp (hsub hy'))
      · rintro rfl
        exact ⟨by simp [hr], x.2⟩
    choose r hr_pos hr_ball using hrad
    let sn : ℕ → Set X := fun n ↦
      {y : X | ∃ hys : y ∈ s, 1 / ((n : ℝ) + 1) ≤ r ⟨y, hys⟩}
    have hsep : ∀ n : ℕ, ∀ x ∈ sn n, ∀ y ∈ sn n, x ≠ y →
        1 / ((n : ℝ) + 1) ≤ dist x y := by
      rintro n x ⟨hxs, hxr⟩ y ⟨hys, _⟩ hxy
      by_contra hlt
      push Not at hlt
      have hymem : y ∈ Metric.ball x (r ⟨x, hxs⟩) ∩ s :=
        ⟨lt_of_lt_of_le (by rwa [dist_comm]) hxr, hys⟩
      rw [hr_ball ⟨x, hxs⟩, mem_singleton_iff] at hymem
      exact hxy hymem.symm
    have hsn_closed : ∀ n : ℕ, IsClosed (sn n) := by
      intro n
      rw [← isOpen_compl_iff, Metric.isOpen_iff]
      intro z hz
      let ε : ℝ := 1 / ((n : ℝ) + 1)
      have hε : 0 < ε := by positivity
      by_cases hex : ∃ w ∈ sn n, dist w z < ε / 2
      · rcases hex with ⟨w, hwn, hwz⟩
        have hwne : w ≠ z := fun h ↦ hz (h ▸ hwn)
        refine ⟨dist w z, dist_pos.mpr hwne, fun y hy hyn ↦ ?_⟩
        rw [Metric.mem_ball] at hy
        by_cases hyw : y = w
        · subst hyw
          exact lt_irrefl _ hy
        · have h1 : ε ≤ dist y w := hsep n y hyn w hwn hyw
          have h2 : dist y w ≤ dist y z + dist z w := dist_triangle y z w
          rw [dist_comm z w] at h2
          linarith
      · push Not at hex
        refine ⟨ε / 2, half_pos hε, fun y hy hyn ↦ ?_⟩
        rw [Metric.mem_ball] at hy
        linarith [hex y hyn]
    have hsn_disc : ∀ n : ℕ, DiscreteTopology (sn n) := by
      intro n
      rw [discreteTopology_iff_isOpen_singleton]
      rintro ⟨x, hxn⟩
      rw [Metric.isOpen_iff]
      rintro ⟨y, hyn⟩ hy
      rw [mem_singleton_iff, Subtype.mk.injEq] at hy
      subst hy
      refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_⟩
      rintro ⟨z, hzn⟩ hz
      rw [mem_singleton_iff, Subtype.mk.injEq]
      by_contra hzx
      simp only [Metric.mem_ball, Subtype.dist_eq] at hz
      have hsep_zy : 1 / ((n : ℝ) + 1) ≤ dist z y := hsep n z hzn y hxn hzx
      linarith
    have hs_eq : s = ⋃ n : ℕ, sn n := by
      ext x
      simp only [sn, mem_iUnion, mem_ofPred_eq]
      constructor
      · intro hxs
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / r ⟨x, hxs⟩)
        refine ⟨n, hxs, ?_⟩
        rw [div_le_iff₀ (by positivity)]
        have hpos := hr_pos ⟨x, hxs⟩
        have : 1 < (n : ℝ) * r ⟨x, hxs⟩ := (div_lt_iff₀ hpos).mp hn
        nlinarith
      · rintro ⟨_, hxs, _⟩
        exact hxs
    rw [hs_eq]
    exact countable_iUnion fun n ↦ h3 (sn n) (hsn_closed n) (hsn_disc n)
  tfae_have 4 → 5 := by
    intro h4 𝒰 h𝒰o h𝒰disj
    classical
    let 𝒰₀ : Set (Set X) := {U ∈ 𝒰 | U.Nonempty}
    have hsub_ins : 𝒰 ⊆ insert ∅ 𝒰₀ := by
      intro U hU
      by_cases hne : U.Nonempty
      · exact Or.inr ⟨hU, hne⟩
      · rw [not_nonempty_iff_eq_empty] at hne
        exact Or.inl hne
    suffices h𝒰₀_count : 𝒰₀.Countable from (h𝒰₀_count.insert ∅).mono hsub_ins
    let pt : 𝒰₀ → X := fun U ↦ U.2.2.some
    have hpt_mem : ∀ U : 𝒰₀, pt U ∈ U.1 := fun U ↦ U.2.2.some_mem
    have hpt_inj : Function.Injective pt := by
      intro U V huv
      by_contra hne
      have hdisj : Disjoint U.1 V.1 := h𝒰disj U.2.1 V.2.1 (Subtype.coe_ne_coe.mpr hne)
      exact Set.disjoint_left.mp hdisj (hpt_mem U) (huv ▸ hpt_mem V)
    have hrange_disc : DiscreteTopology (Set.range pt) := by
      rw [discreteTopology_iff_isOpen_singleton]
      rintro ⟨_, U, rfl⟩
      rw [isOpen_induced_iff]
      refine ⟨U.1, h𝒰o U.1 U.2.1, ?_⟩
      ext ⟨_, V, rfl⟩
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro hmem
        by_contra hne
        have hUV : U ≠ V := fun h ↦ hne (by subst h; rfl)
        have hdisj : Disjoint U.1 V.1 := h𝒰disj U.2.1 V.2.1 (Subtype.coe_ne_coe.mpr hUV)
        exact Set.disjoint_left.mp hdisj hmem (hpt_mem V)
      · intro h
        have h' : pt V = pt U := congrArg Subtype.val h
        exact h' ▸ hpt_mem U
    have hrange_count : (Set.range pt).Countable := h4 (Set.range pt) hrange_disc
    have huniv_count : (Set.univ : Set 𝒰₀).Countable := by
      have hpre : (pt ⁻¹' Set.range pt).Countable := hrange_count.preimage hpt_inj
      rwa [Set.preimage_range] at hpre
    have : Countable 𝒰₀ := Set.countable_univ_iff.mp huniv_count
    have hrange_sub : (Set.range fun U : 𝒰₀ ↦ U.1).Countable := Set.countable_range _
    rwa [Subtype.range_coe] at hrange_sub
  tfae_have 5 → 6 := by
    intro h5
    have hmax : ∀ n : ℕ, ∃ D : Set X,
        (∀ x ∈ D, ∀ y ∈ D, x ≠ y → 1 / ((n : ℝ) + 1) ≤ dist x y) ∧
        (∀ z : X, ∃ x ∈ D, dist z x < 1 / ((n : ℝ) + 1)) := by
      intro n
      let ε : ℝ := 1 / ((n : ℝ) + 1)
      let P : Set X → Prop := fun D ↦ ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ε ≤ dist x y
      obtain ⟨D, hDP, hDmax⟩ := zorn_subset {D : Set X | P D} fun c hcP hchain ↦ by
        refine ⟨⋃₀ c, fun x ⟨D₁, hD₁, hx⟩ y ⟨D₂, hD₂, hy⟩ hxy ↦ ?_,
          fun _ hD ↦ subset_sUnion_of_mem hD⟩
        rcases hchain.total hD₁ hD₂ with h12 | h21
        · exact hcP hD₂ x (h12 hx) y hy hxy
        · exact hcP hD₁ x hx y (h21 hy) hxy
      refine ⟨D, hDP, fun z ↦ ?_⟩
      by_contra hfar
      push Not at hfar
      have hinsP : P (insert z D) := by
        rintro x (rfl | hx) y (rfl | hy) hxy
        · exact False.elim (hxy rfl)
        · exact hfar y hy
        · rw [dist_comm]
          exact hfar x hx
        · exact hDP x hx y hy hxy
      have hzD : z ∈ D := hDmax hinsP (subset_insert z D) (mem_insert z D)
      have hε : 0 < ε := by positivity
      linarith [hfar z hzD, dist_self z]
    choose D hD_sep hD_net using hmax
    have hD_count : ∀ n : ℕ, (D n).Countable := by
      intro n
      let ε : ℝ := 1 / ((n : ℝ) + 1)
      have hε : 0 < ε := by positivity
      let b : D n → Set X := fun x ↦ Metric.ball x.1 (ε / 2)
      have hb_inj : Function.Injective b := by
        intro x y hxy
        have hx : x.1 ∈ b y := hxy ▸ Metric.mem_ball_self (half_pos hε)
        by_contra hne
        rw [Metric.mem_ball] at hx
        linarith [hD_sep n x.1 x.2 y.1 y.2 (Subtype.coe_ne_coe.mpr hne)]
      have hb_disj : (Set.range b).PairwiseDisjoint id := by
        rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
        change Disjoint (b x) (b y)
        rw [Set.disjoint_left]
        intro z hzx hzy
        rw [Metric.mem_ball] at hzx hzy
        have hxy : x ≠ y := fun h ↦ hne (congrArg b h)
        have htri : dist x.1 y.1 ≤ dist x.1 z + dist z y.1 := dist_triangle x.1 z y.1
        rw [dist_comm x.1 z] at htri
        linarith [hD_sep n x.1 x.2 y.1 y.2 (Subtype.coe_ne_coe.mpr hxy)]
      have hrange_count : (Set.range b).Countable :=
        h5 (Set.range b) (by rintro _ ⟨x, rfl⟩; exact Metric.isOpen_ball) hb_disj
      have huniv_count : (Set.univ : Set (D n)).Countable := by
        have hpre : (b ⁻¹' Set.range b).Countable := hrange_count.preimage hb_inj
        rwa [Set.preimage_range] at hpre
      have : Countable (D n) := Set.countable_univ_iff.mp huniv_count
      have hrange_sub : (Set.range (Subtype.val : D n → X)).Countable := Set.countable_range _
      rwa [Subtype.range_coe] at hrange_sub
    refine ⟨⋃ n : ℕ, D n, countable_iUnion hD_count, ?_⟩
    rw [Metric.dense_iff]
    intro z r hr
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
    have hn_lt : 1 / ((n : ℝ) + 1) < r := by
      rw [div_lt_iff₀ (by positivity)]
      have : 1 < (n : ℝ) * r := (div_lt_iff₀ hr).mp hn
      nlinarith
    rcases hD_net n z with ⟨x, hxD, hzx⟩
    refine ⟨x, Metric.mem_ball.mpr ?_, mem_iUnion.mpr ⟨n, hxD⟩⟩
    rw [dist_comm]
    exact lt_trans hzx hn_lt
  tfae_have 6 → 1 := fun _ ↦ UniformSpace.secondCountable_of_separable X
  tfae_finish

/-- In any $\star$-metric space $(X, d^\star)$ endowed with its induced topology
$\mathscr{T}_{d^\star}$, second-countability, Lindelöfness, countability of closed discrete
subspaces, countability of discrete subspaces, countability of pairwise disjoint collections of
open sets, and separability are pairwise equivalent. -/
theorem secondCountable_tfae {X : Type*} {star : ℝ≥0 → ℝ≥0 → ℝ≥0} {d : X → X → ℝ≥0}
    (hstar : StarMetric.IsTDefiner star) (hd : StarMetric.IsStarMetric star d) :
    [@SecondCountableTopology X (StarMetric.inducedTopology d),
     @LindelofSpace X (StarMetric.inducedTopology d),
     ∀ s : Set X, @IsClosed X (StarMetric.inducedTopology d) s →
       @DiscreteTopology s
         (@instTopologicalSpaceSubtype X (fun x ↦ x ∈ s) (StarMetric.inducedTopology d)) →
       s.Countable,
     ∀ s : Set X,
       @DiscreteTopology s
         (@instTopologicalSpaceSubtype X (fun x ↦ x ∈ s) (StarMetric.inducedTopology d)) →
       s.Countable,
     ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, @IsOpen X (StarMetric.inducedTopology d) U) →
       𝒰.PairwiseDisjoint id → 𝒰.Countable,
     @TopologicalSpace.SeparableSpace X (StarMetric.inducedTopology d)].TFAE := by
  let : TopologicalSpace X := StarMetric.inducedTopology d
  have : TopologicalSpace.MetrizableSpace X := hd.metrizableSpace hstar
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact metric_secondCountable_tfae X

/-- In any $\star$-metric space $(X, d^\star)$ endowed with its induced topology
$\mathscr{T}_{d^\star}$, pseudocompactness, existence of accumulation points for infinite
subsets, existence of $\omega$-accumulation points for infinite subsets, existence of cluster
points for sequences, countable compactness, sequential compactness, and compactness are pairwise
equivalent. -/
theorem compact_tfae {X : Type*} {star : ℝ≥0 → ℝ≥0 → ℝ≥0} {d : X → X → ℝ≥0}
    (hstar : StarMetric.IsTDefiner star) (hd : StarMetric.IsStarMetric star d) :
    [@TopologicalSpace.IsPseudocompact X (StarMetric.inducedTopology d),
     ∀ s : Set X, s.Infinite →
       ∃ x : X, @AccPt X (StarMetric.inducedTopology d) x (Filter.principal s),
     ∀ s : Set X, s.Infinite →
       ∃ x : X, ∀ U ∈ @nhds X (StarMetric.inducedTopology d) x, (U ∩ s).Infinite,
     ∀ u : ℕ → X, ∃ x : X,
       @MapClusterPt X (StarMetric.inducedTopology d) ℕ x Filter.atTop u,
     @CountablyCompactSpace X (StarMetric.inducedTopology d),
     @SeqCompactSpace X (StarMetric.inducedTopology d),
     @CompactSpace X (StarMetric.inducedTopology d)].TFAE := by
  let : TopologicalSpace X := StarMetric.inducedTopology d
  have : TopologicalSpace.MetrizableSpace X := hd.metrizableSpace hstar
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  tfae_have 7 → 1 := fun _ ↦ inferInstance
  tfae_have 1 → 7 := fun hps ↦
    ((compactSpace_tfae_of_paracompactSpace_t2Space X).out 4 1).mp hps
  tfae_have 7 → 6 := fun _ ↦ inferInstance
  tfae_have 6 → 7 := fun _ ↦ compactSpace_iff_seqCompactSpace.mpr ‹SeqCompactSpace X›
  tfae_have 6 → 5 := fun _ ↦ inferInstance
  tfae_have 5 → 6 := fun _ ↦ inferInstance
  tfae_have 5 → 2 := fun _ s hs ↦
    limitPointCompactSpace_iff.mp CountablyCompactSpace.toLimitPointCompactSpace s hs
  tfae_have 2 → 5 := fun h ↦
    limitPointCompactSpace_iff_countablyCompactSpace.mp (limitPointCompactSpace_iff.mpr h)
  tfae_have 2 ↔ 3 := by
    refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
    · rcases h s hs with ⟨x, hx⟩
      refine ⟨x, fun U hU hfin ↦ ?_⟩
      let F : Set X := (U ∩ s) \ {x}
      have hF_closed : IsClosed F := hfin.sdiff.isClosed
      have hFc_nhds : Fᶜ ∈ nhds x := hF_closed.isOpen_compl.mem_nhds fun hxF ↦ hxF.2 rfl
      rcases accPt_iff_nhds.mp hx (U ∩ Fᶜ) (inter_mem hU hFc_nhds) with ⟨y, ⟨⟨hyU, hyFc⟩, hys⟩, hyx⟩
      exact hyFc ⟨⟨hyU, hys⟩, hyx⟩
    · rcases h s hs with ⟨x, hx⟩
      refine ⟨x, accPt_iff_nhds.mpr fun U hU ↦ ?_⟩
      have hdiff : ((U ∩ s) \ {x}).Infinite := (hx U hU).sdiff (finite_singleton x)
      rcases hdiff.nonempty with ⟨y, ⟨hyU, hys⟩, hyx⟩
      exact ⟨y, ⟨hyU, hys⟩, hyx⟩
  tfae_have 6 → 4 := by
    intro _ u
    rcases SeqCompactSpace.tendsto_subseq u with ⟨x, φ, hφ, htend⟩
    refine ⟨x, mapClusterPt_iff_frequently.mpr fun U hU ↦ ?_⟩
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htend.eventually hU)
    exact ⟨φ (max N M), le_trans (le_max_left N M) (hφ.id_le _), hM _ (le_max_right N M)⟩
  tfae_have 4 → 5 := by
    intro h
    rw [← isCountablyCompact_univ_iff, isCountablyCompact_iff_seq_clusterPt]
    intro u _
    rcases h u with ⟨x, hx⟩
    exact ⟨x, mem_univ x, hx⟩
  tfae_finish

end Papers.arxiv_2111_14752
