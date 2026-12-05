module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oksana Bezushchak, Waldemar Hołubowski,
   Bogdana Oliynyk, "Ideals of general linear Lie algebras of infinite-dimensional vector
   spaces", arXiv:2112.02431v1, https://arxiv.org/abs/2112.02431v1. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_02431.AssociativeIdeals
public import Papers.arxiv_2112_02431.FiniteRankTrace

/-!
# Commutator Ideals of Rank-Bounded Lie Ideals and Codimension Results

This module establishes the commutator structure and codimension properties of the rank-bounded Lie
ideals $I_\alpha$ of $\mathfrak{gl}(V) = \mathrm{End}_{\mathbb{F}}(V)^{(-)}$:

- **Perfection of $I_\alpha$ for $\alpha > \aleph_0$**: over an infinite-dimensional vector space
  $V$ over a field $\mathbb{F}$, every rank-bounded Lie ideal $I_\alpha$ with $\alpha > \aleph_0$
  satisfies $[I_\alpha, I_\alpha] = I_\alpha$ and $[I_\alpha, \mathfrak{gl}(V)] = I_\alpha$.
- **Finite-rank commutator ideal $[I_{\aleph_0}, \mathfrak{gl}(V)]$**: over any vector space $V$,
  $[I_{\aleph_0}, \mathfrak{gl}(V)] = [I_{\aleph_0}, I_{\aleph_0}]$, its elements are precisely the
  traceless finite-rank endomorphisms, and when $V$ is nontrivial it has codimension $1$ in
  $I_{\aleph_0}$.
- **Codimension $2$ in $\mathbb{F} \cdot \mathrm{Id}_V + I_{\aleph_0}$ and intermediate ideals**:
  for infinite-dimensional $V$, $\mathbb{F} \cdot \mathrm{Id}_V + I_{\aleph_0}$ splits canonically
  as $\mathbb{F} \times I_{\aleph_0}$, the quotient
  $(\mathbb{F} \cdot \mathrm{Id}_V + I_{\aleph_0}) / [I_{\aleph_0}, \mathfrak{gl}(V)]$ is
  isomorphic to $\mathbb{F} \times \mathbb{F}$ (codimension $2$), every subspace $W$ with
  $[I_{\aleph_0}, \mathfrak{gl}(V)] \subseteq W \subseteq \mathbb{F} \cdot \mathrm{Id}_V
  + I_{\aleph_0}$
  is a Lie ideal of $\mathfrak{gl}(V)$, and when $\mathbb{F}$ is infinite this intermediate family
  of Lie ideals is infinite.

## Main declarations

* `Module.End.bracket_rankLtLieIdeal_self_eq_self`,
  `Module.End.bracket_rankLtLieIdeal_top_eq_self`: `[I_α, I_α] = I_α` and `[I_α, ⊤] = I_α` for
  infinite-dimensional `V` and `ℵ₀ < α`.
* `Module.End.rankLtLieIdeal_aleph0_toSubmodule_eq_finiteRankSubmodule`,
  `Module.End.bracket_finiteRankLieIdeal_top_eq_self`,
  `Module.End.mem_bracket_finiteRankLieIdeal_iff_trace_eq_zero`: identification of
  `[I_{ℵ₀}, ⊤] = [I_{ℵ₀}, I_{ℵ₀}]` with the kernel of `Module.End.finiteRankTrace`.
* `Module.End.comap_bracket_finiteRankLieIdeal_eq_ker`,
  `Module.End.quotientBracketFiniteRankEquiv`,
  `Module.End.quotientBracketFiniteRankEquiv_def`,
  `Module.End.quotientBracketFiniteRankEquiv_apply_mk`,
  `Module.End.quotientBracketFiniteRankEquiv_symm_apply`,
  `Module.End.finrank_quotient_bracket_finiteRankLieIdeal`,
  `Module.End.rank_quotient_bracket_finiteRankLieIdeal`: codimension `1` of `[I_{ℵ₀}, ⊤]` inside
  `I_{ℵ₀}` for nontrivial `V`.
* `Module.End.scalarProdFiniteRankEquiv`, `Module.End.scalarProdFiniteRankEquiv_apply`,
  `Module.End.scalarProdFiniteRankEquiv_symm_apply_add`,
  `Module.End.scalarSupFiniteRankToProd`, `Module.End.scalarSupFiniteRankToProd_def`,
  `Module.End.scalarSupFiniteRankToProd_apply_add`,
  `Module.End.scalarSupFiniteRankToProd_surjective`,
  `Module.End.ker_scalarSupFiniteRankToProd_eq`: direct-sum coordinates on
  `scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl` and the surjective linear map
  onto `F × F` with kernel `[I_{ℵ₀}, ⊤]`.
* `Module.End.quotientScalarSupFiniteRankEquiv`,
  `Module.End.quotientScalarSupFiniteRankEquiv_def`,
  `Module.End.quotientScalarSupFiniteRankEquiv_apply_mk`,
  `Module.End.quotientScalarSupFiniteRankEquiv_symm_apply`,
  `Module.End.finrank_quotient_scalarSupFiniteRank`,
  `Module.End.rank_quotient_scalarSupFiniteRank`: codimension `2` of `[I_{ℵ₀}, ⊤]` in
  `scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl`.
* `Module.End.lieIdealOfBetweenBracketAndScalarSup`,
  `Module.End.lieIdealOfBetweenBracketAndScalarSup_def`,
  `Module.End.toSubmodule_lieIdealOfBetweenBracketAndScalarSup`,
  `Module.End.mem_lieIdealOfBetweenBracketAndScalarSup_iff`,
  `Module.End.infinite_familyThree_of_infinite`: every intermediate subspace between `[I_{ℵ₀}, ⊤]`
  and `F · Id_V + I_{ℵ₀}` is a Lie ideal, yielding an infinite family when `F` is infinite.

## Source correspondence

* `main.tex`:
  * Section 1, Lemma 6, part `(1)` (lines 237–247) —
    `Module.End.bracket_rankLtLieIdeal_self_eq_self`,
    `Module.End.bracket_rankLtLieIdeal_top_eq_self` (proved without requiring `α ≤ Module.rank F V`
    given `¬ Module.Finite F V`).
  * Section 1, Lemma 6, part `(2)` (lines 239 & 249–292) —
    `Module.End.rankLtLieIdeal_aleph0_toSubmodule_eq_finiteRankSubmodule`,
    `Module.End.bracket_finiteRankLieIdeal_top_eq_self`,
    `Module.End.mem_bracket_finiteRankLieIdeal_iff_trace_eq_zero`,
    `Module.End.quotientBracketFiniteRankEquiv`,
    `Module.End.finrank_quotient_bracket_finiteRankLieIdeal`,
    `Module.End.rank_quotient_bracket_finiteRankLieIdeal`.
  * Introduction (line 110) and proof of Theorem 1 (line 311) —
    `Module.End.scalarSupFiniteRankToProd`,
    `Module.End.quotientScalarSupFiniteRankEquiv`,
    `Module.End.finrank_quotient_scalarSupFiniteRank`,
    `Module.End.rank_quotient_scalarSupFiniteRank`,
    `Module.End.lieIdealOfBetweenBracketAndScalarSup`,
    `Module.End.infinite_familyThree_of_infinite`.
-/

public section

universe u v

namespace Papers.arxiv_2112_02431

namespace Module.End

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Perfection of $I_\alpha$ for $\alpha > \aleph_0$ -/

section RankLtDerived

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- Helper: given an infinite-dimensional vector space `V`, an uncountable cardinal `α > ℵ₀`, and
an endomorphism `φ` with `Module.rank F (LinearMap.range φ) < α`, there exists an
infinite-dimensional subspace `V' ≤ V` containing `LinearMap.range φ` with `Module.rank F V' < α`.
-/
private lemma exists_infinite_subspace_range_le_rank_lt (hinf : ¬ Module.Finite F V)
    {α : Cardinal.{v}} (hα : Cardinal.aleph0 < α) {φ : Module.End F V}
    (hφ : Module.rank F (LinearMap.range φ) < α) :
    ∃ V' : Submodule F V,
      LinearMap.range φ ≤ V' ∧ ¬ Module.Finite F V' ∧ Module.rank F V' < α := by
  by_cases hfin : Module.Finite F (LinearMap.range φ)
  · obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range φ)
    have hC_inf : ¬ Module.Finite F C := by
      intro hCfin
      have hsup : Module.Finite F (LinearMap.range φ ⊔ C : Submodule F V) :=
        Submodule.finite_sup (LinearMap.range φ) C
      rw [hC.sup_eq_top] at hsup
      exact hinf (Module.Finite.equiv (Submodule.topEquiv (R := F) (M := V)))
    have hC_rank : Cardinal.aleph0 ≤ Module.rank F C := by
      rwa [← not_lt, Module.rank_lt_aleph0_iff]
    obtain ⟨s, hs_card, hs_indep⟩ := le_rank_iff_exists_linearIndependent.mp hC_rank
    let W : Submodule F V := (Submodule.span F s).map C.subtype
    have hW_rank : Module.rank F W = Cardinal.aleph0 := by
      have heq := (Submodule.equivMapOfInjective C.subtype C.injective_subtype
        (Submodule.span F s)).rank_eq
      rw [← heq, rank_span_set hs_indep, hs_card]
    refine ⟨LinearMap.range φ ⊔ W, le_sup_left, ?_, ?_⟩
    · intro hV'fin
      have hlt : Module.rank F (LinearMap.range φ ⊔ W : Submodule F V) < Cardinal.aleph0 :=
        Module.rank_lt_aleph0_iff.mpr hV'fin
      have hle : Cardinal.aleph0 ≤ Module.rank F (LinearMap.range φ ⊔ W : Submodule F V) := by
        rw [← hW_rank]
        exact Submodule.rank_mono le_sup_right
      exact hlt.not_ge hle
    · have hW_lt : Module.rank F W < α := hW_rank ▸ hα
      exact (Submodule.rank_add_le_rank_add_rank (LinearMap.range φ) W).trans_lt
        (Cardinal.add_lt_of_lt hα.le hφ hW_lt)
  · exact ⟨LinearMap.range φ, le_rfl, hfin, hφ⟩

/-- For any infinite-dimensional vector space `V` over a field `F` and any uncountable cardinal
`α > ℵ₀`, the rank-bounded Lie ideal `rankLtLieIdeal F V α hα.le` is perfect:
`⁅I_α, I_α⁆ = I_α`. -/
theorem bracket_rankLtLieIdeal_self_eq_self (hinf : ¬ Module.Finite F V)
    {α : Cardinal.{v}} (hα : Cardinal.aleph0 < α) :
    ⁅rankLtLieIdeal F V α hα.le, rankLtLieIdeal F V α hα.le⁆ = rankLtLieIdeal F V α hα.le := by
  refine le_antisymm (LieSubmodule.lie_le_right _ _) fun φ hφ ↦ ?_
  have hφ_rank : Module.rank F (LinearMap.range φ) < α := mem_rankLtLieIdeal_iff.mp hφ
  obtain ⟨V', hφV', hV'_inf, hV'_rank⟩ :=
    exists_infinite_subspace_range_le_rank_lt hinf hα hφ_rank
  obtain ⟨V'', hcompl⟩ := Submodule.exists_isCompl V'
  let q : V →ₗ[F] V' := V'.projectionOnto V'' hcompl
  let ι : V' →ₗ[F] V := V'.subtype
  let p : Module.End F V := ι.comp q
  have hqι : q.comp ι = LinearMap.id := Submodule.projectionOnto_comp_subtype hcompl
  have hpp : p * p = p := by
    ext v
    change ι (q (ι (q v))) = ι (q v)
    exact congrArg ι (LinearMap.congr_fun hqι (q v))
  have hpφ : p * φ = φ := by
    ext v
    change ι (q (ι ⟨φ v, hφV' (LinearMap.mem_range_self φ v)⟩)) = φ v
    exact congrArg ι (LinearMap.congr_fun hqι ⟨φ v, hφV' (LinearMap.mem_range_self φ v)⟩)
  have hp_mem : p ∈ rankLtLieIdeal F V α hα.le := by
    rw [mem_rankLtLieIdeal_iff]
    have hle : LinearMap.range p ≤ V' :=
      (LinearMap.range_comp_le_range q ι).trans (le_of_eq (Submodule.range_subtype V'))
    exact (Submodule.rank_mono hle).trans_lt hV'_rank
  let extMap : Module.End F V' →ₗ[F] Module.End F V :=
    { toFun := fun A ↦ ι.comp (A.comp q)
      map_add' := fun A B ↦ by ext v; simp
      map_smul' := fun c A ↦ by ext v; simp }
  have hext_mem : ∀ A : Module.End F V', extMap A ∈ rankLtLieIdeal F V α hα.le := fun A ↦ by
    rw [mem_rankLtLieIdeal_iff]
    have hle : LinearMap.range (extMap A) ≤ V' :=
      (LinearMap.range_comp_le_range (A.comp q) ι).trans (le_of_eq (Submodule.range_subtype V'))
    exact (Submodule.rank_mono hle).trans_lt hV'_rank
  have hext_mul : ∀ A B : Module.End F V', extMap (A * B) = extMap A * extMap B := fun A B ↦ by
    ext v
    change ι (A (B (q v))) = ι (A (q (ι (B (q v)))))
    exact congrArg (fun x ↦ ι (A x)) (LinearMap.congr_fun hqι (B (q v))).symm
  have hext_lie : ∀ A B : Module.End F V', extMap ⁅A, B⁆ = ⁅extMap A, extMap B⁆ := fun A B ↦ by
    simp only [Ring.lie_def, map_sub, hext_mul]
  have hmaps : ∀ x ∈ V', φ x ∈ V' := fun x _ ↦ hφV' (LinearMap.mem_range_self φ x)
  obtain ⟨b₁, s₁, b₂, s₂, hdecomp⟩ := exists_eq_lie_add_lie_of_not_finite hV'_inf (φ.restrict hmaps)
  have hφ₁_eq : φ * p = ⁅extMap b₁, extMap s₁⁆ + ⁅extMap b₂, extMap s₂⁆ := by
    have heq₁ : extMap (φ.restrict hmaps) = φ * p := by
      ext v
      rfl
    rw [← heq₁, hdecomp, map_add, hext_lie, hext_lie]
  have hφ₁_mem : φ * p ∈ ⁅rankLtLieIdeal F V α hα.le, rankLtLieIdeal F V α hα.le⁆ := by
    rw [hφ₁_eq]
    exact add_mem
      (LieSubmodule.lie_mem_lie (hext_mem b₁) (hext_mem s₁))
      (LieSubmodule.lie_mem_lie (hext_mem b₂) (hext_mem s₂))
  let φ₂ : Module.End F V := φ - φ * p
  have hφ₂_ideal : φ₂ ∈ rankLtLieIdeal F V α hα.le := by
    rw [rankLtLieIdeal_def, TwoSidedIdeal.mem_toLieIdeal_iff]
    have hφ_id : φ ∈ rankLtIdeal F V α hα.le := by
      rwa [rankLtLieIdeal_def, TwoSidedIdeal.mem_toLieIdeal_iff] at hφ
    exact (rankLtIdeal F V α hα.le).sub_mem hφ_id
      ((rankLtIdeal F V α hα.le).mul_mem_right φ p hφ_id)
  have hφ₂_lie : ⁅p, φ₂⁆ = φ₂ := by
    dsimp only [φ₂]
    rw [Ring.lie_def, mul_sub, sub_mul, ← mul_assoc, hpφ, mul_assoc φ p p, hpp, sub_self, sub_zero]
  have hφ₂_mem : φ₂ ∈ ⁅rankLtLieIdeal F V α hα.le, rankLtLieIdeal F V α hα.le⁆ := by
    rw [← hφ₂_lie]
    exact LieSubmodule.lie_mem_lie hp_mem hφ₂_ideal
  have hsplit : φ = φ * p + φ₂ := (add_sub_cancel (φ * p) φ).symm
  rw [hsplit]
  exact add_mem hφ₁_mem hφ₂_mem

/-- For any infinite-dimensional vector space `V` over a field `F` and any uncountable cardinal
`α > ℵ₀`, the commutator ideal `⁅rankLtLieIdeal F V α hα.le, ⊤⁆` equals
`rankLtLieIdeal F V α hα.le`. -/
theorem bracket_rankLtLieIdeal_top_eq_self (hinf : ¬ Module.Finite F V)
    {α : Cardinal.{v}} (hα : Cardinal.aleph0 < α) :
    ⁅rankLtLieIdeal F V α hα.le, ⊤⁆ = rankLtLieIdeal F V α hα.le := by
  refine le_antisymm (LieSubmodule.lie_le_left _ _) ?_
  exact (bracket_rankLtLieIdeal_self_eq_self hinf hα).symm.le.trans
    (LieSubmodule.mono_lie le_rfl le_top)

end RankLtDerived

/-! ### 2. The finite-rank commutator ideal and codimension 1 in $I_{\aleph_0}$ -/

section FiniteRankBracket

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

variable (F V) in
/-- The underlying `F`-submodule of `rankLtLieIdeal F V Cardinal.aleph0 le_rfl` coincides with
`Module.End.finiteRankSubmodule F V`. -/
theorem rankLtLieIdeal_aleph0_toSubmodule_eq_finiteRankSubmodule :
    (rankLtLieIdeal F V Cardinal.aleph0 le_rfl).toSubmodule = finiteRankSubmodule F V := by
  ext f
  rw [LieSubmodule.mem_toSubmodule, mem_rankLtLieIdeal_iff, mem_finiteRankSubmodule_iff,
    Module.rank_lt_aleph0_iff]

/-- Over any vector space `V` over a field `F`, the commutator ideals
`⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆` and
`⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, rankLtLieIdeal F V Cardinal.aleph0 le_rfl⁆`
coincide. -/
theorem bracket_finiteRankLieIdeal_top_eq_self :
    ⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆ =
      ⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, rankLtLieIdeal F V Cardinal.aleph0 le_rfl⁆ := by
  apply LieSubmodule.toSubmodule_injective
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span', LieSubmodule.lieIdeal_oper_eq_linear_span']
  have h1 :
      {z : Module.End F V |
        ∃ x ∈ rankLtLieIdeal F V Cardinal.aleph0 le_rfl,
        ∃ y ∈ (⊤ : LieIdeal F (Module.End F V)), ⁅x, y⁆ = z} =
      {z : Module.End F V |
        ∃ a ∈ Module.End.finiteRankIdeal F V, ∃ b : Module.End F V, ⁅a, b⁆ = z} := by
    ext z
    simp only [Set.mem_ofPred_eq, rankLtLieIdeal_def, TwoSidedIdeal.mem_toLieIdeal_iff,
      rankLtIdeal_aleph0_eq_finiteRankIdeal, LieSubmodule.mem_top, true_and]
  have h2 :
      {z : Module.End F V |
        ∃ x ∈ rankLtLieIdeal F V Cardinal.aleph0 le_rfl,
        ∃ y ∈ rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⁅x, y⁆ = z} =
      {z : Module.End F V |
        ∃ a ∈ Module.End.finiteRankIdeal F V,
        ∃ b ∈ Module.End.finiteRankIdeal F V, ⁅a, b⁆ = z} := by
    ext z
    simp only [Set.mem_ofPred_eq, rankLtLieIdeal_def, TwoSidedIdeal.mem_toLieIdeal_iff,
      rankLtIdeal_aleph0_eq_finiteRankIdeal]
  rw [h1, h2]
  exact span_commutators_finiteRank_top_eq_span_commutators_finiteRank

/-- A finite-rank endomorphism `φ` lies in `⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆` if and
only if its canonical trace `Module.End.finiteRankTrace F V ⟨φ, hφ⟩` is zero. -/
theorem mem_bracket_finiteRankLieIdeal_iff_trace_eq_zero {φ : Module.End F V}
    (hφ : φ ∈ finiteRankSubmodule F V) :
    φ ∈ (⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆ : LieIdeal F (Module.End F V)) ↔
      finiteRankTrace F V ⟨φ, hφ⟩ = 0 := by
  rw [bracket_finiteRankLieIdeal_top_eq_self, ← LieSubmodule.mem_toSubmodule,
    LieSubmodule.lieIdeal_oper_eq_linear_span']
  have hset :
      {z : Module.End F V |
        ∃ x ∈ rankLtLieIdeal F V Cardinal.aleph0 le_rfl,
        ∃ y ∈ rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⁅x, y⁆ = z} =
      {z : Module.End F V |
        ∃ a ∈ Module.End.finiteRankIdeal F V,
        ∃ b ∈ Module.End.finiteRankIdeal F V, ⁅a, b⁆ = z} := by
    ext z
    simp only [Set.mem_ofPred_eq, rankLtLieIdeal_def, TwoSidedIdeal.mem_toLieIdeal_iff,
      rankLtIdeal_aleph0_eq_finiteRankIdeal]
  rw [hset]
  exact (finiteRankTrace_eq_zero_iff_mem_span_commutators ⟨φ, hφ⟩).symm

/-- The pullback of `⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆` to
`(rankLtLieIdeal F V Cardinal.aleph0 le_rfl).toSubmodule` equals the kernel of
`Module.End.finiteRankTrace F V` transported along the submodule equality. -/
theorem comap_bracket_finiteRankLieIdeal_eq_ker :
    (⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆ :
        LieIdeal F (Module.End F V)).toSubmodule.comap
        (rankLtLieIdeal F V Cardinal.aleph0 le_rfl).toSubmodule.subtype =
      LinearMap.ker
        ((finiteRankTrace F V).comp
          (LinearEquiv.ofEq _ _
            (rankLtLieIdeal_aleph0_toSubmodule_eq_finiteRankSubmodule F V)).toLinearMap) := by
  ext φ
  have hφ : φ.1 ∈ finiteRankSubmodule F V :=
    rankLtLieIdeal_aleph0_toSubmodule_eq_finiteRankSubmodule F V ▸ φ.2
  simp only [Submodule.mem_comap, Submodule.coe_subtype, LieSubmodule.mem_toSubmodule,
    LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact mem_bracket_finiteRankLieIdeal_iff_trace_eq_zero hφ

/-- For a nontrivial `F`-vector space `V`, the quotient of
`(rankLtLieIdeal F V Cardinal.aleph0 le_rfl).toSubmodule` by the commutator ideal
`⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆` is linearly equivalent to `F`. -/
noncomputable def quotientBracketFiniteRankEquiv [Nontrivial V] :
    ((rankLtLieIdeal F V Cardinal.aleph0 le_rfl).toSubmodule ⧸
      (⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆ :
        LieIdeal F (Module.End F V)).toSubmodule.comap
        (rankLtLieIdeal F V Cardinal.aleph0 le_rfl).toSubmodule.subtype) ≃ₗ[F] F :=
  (Submodule.quotEquivOfEq _ _ (comap_bracket_finiteRankLieIdeal_eq_ker (F := F) (V := V))).trans
    (LinearMap.quotKerEquivOfSurjective
      ((finiteRankTrace F V).comp
        (LinearEquiv.ofEq _ _
          (rankLtLieIdeal_aleph0_toSubmodule_eq_finiteRankSubmodule F V)).toLinearMap)
      (finiteRankTrace_surjective.comp (LinearEquiv.ofEq _ _
        (rankLtLieIdeal_aleph0_toSubmodule_eq_finiteRankSubmodule F V)).surjective))

/-- Definitional expansion of `Module.End.quotientBracketFiniteRankEquiv`. -/
theorem quotientBracketFiniteRankEquiv_def [Nontrivial V] :
    (quotientBracketFiniteRankEquiv (F := F) (V := V)) =
      (Submodule.quotEquivOfEq _ _
        (comap_bracket_finiteRankLieIdeal_eq_ker (F := F) (V := V))).trans
        (LinearMap.quotKerEquivOfSurjective
          ((finiteRankTrace F V).comp
            (LinearEquiv.ofEq _ _
              (rankLtLieIdeal_aleph0_toSubmodule_eq_finiteRankSubmodule F V)).toLinearMap)
          (finiteRankTrace_surjective.comp (LinearEquiv.ofEq _ _
            (rankLtLieIdeal_aleph0_toSubmodule_eq_finiteRankSubmodule F V)).surjective)) := by
  rfl

/-- Evaluation of `Module.End.quotientBracketFiniteRankEquiv` on a quotient coset. -/
@[simp, grind =]
theorem quotientBracketFiniteRankEquiv_apply_mk [Nontrivial V]
    (φ : (rankLtLieIdeal F V Cardinal.aleph0 le_rfl).toSubmodule) :
    quotientBracketFiniteRankEquiv (Submodule.Quotient.mk φ) =
      finiteRankTrace F V
        ⟨φ.1, rankLtLieIdeal_aleph0_toSubmodule_eq_finiteRankSubmodule F V ▸ φ.2⟩ := by
  rfl

/-- The inverse of `Module.End.quotientBracketFiniteRankEquiv` sends `finiteRankTrace F V φ` to
the quotient coset of `φ`. -/
@[simp, grind =]
theorem quotientBracketFiniteRankEquiv_symm_apply [Nontrivial V]
    (φ : finiteRankSubmodule F V) :
    quotientBracketFiniteRankEquiv.symm (finiteRankTrace F V φ) =
      Submodule.Quotient.mk
        ⟨φ.1, (rankLtLieIdeal_aleph0_toSubmodule_eq_finiteRankSubmodule F V).symm ▸ φ.2⟩ := by
  rw [LinearEquiv.symm_apply_eq, quotientBracketFiniteRankEquiv_apply_mk]

/-- For a nontrivial `F`-vector space `V`, `⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆` has
finite codimension `1` in `rankLtLieIdeal F V Cardinal.aleph0 le_rfl`. -/
theorem finrank_quotient_bracket_finiteRankLieIdeal [Nontrivial V] :
    Module.finrank F
      ((rankLtLieIdeal F V Cardinal.aleph0 le_rfl).toSubmodule ⧸
        (⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆ :
          LieIdeal F (Module.End F V)).toSubmodule.comap
          (rankLtLieIdeal F V Cardinal.aleph0 le_rfl).toSubmodule.subtype) = 1 :=
  (quotientBracketFiniteRankEquiv (F := F) (V := V)).finrank_eq.trans (Module.finrank_self F)

/-- For a nontrivial `F`-vector space `V`, `⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆` has
cardinal codimension `1` in `rankLtLieIdeal F V Cardinal.aleph0 le_rfl`. -/
theorem rank_quotient_bracket_finiteRankLieIdeal [Nontrivial V] :
    Module.rank F
      ((rankLtLieIdeal F V Cardinal.aleph0 le_rfl).toSubmodule ⧸
        (⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆ :
          LieIdeal F (Module.End F V)).toSubmodule.comap
          (rankLtLieIdeal F V Cardinal.aleph0 le_rfl).toSubmodule.subtype) = 1 := by
  have h := (quotientBracketFiniteRankEquiv (F := F) (V := V)).lift_rank_eq
  rw [Module.rank_self, Cardinal.lift_one] at h
  exact Cardinal.lift_inj.mp (h.trans Cardinal.lift_one.symm)

end FiniteRankBracket

/-! ### 3. Codimension 2 in $\mathbb{F} \cdot \mathrm{Id}_V + I_{\aleph_0}$ and ideals -/

section ScalarSupFiniteRank

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- Helper: an infinite-dimensional vector space `V` is nontrivial. -/
private lemma nontrivial_of_not_finite (hinf : ¬ Module.Finite F V) : Nontrivial V := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact hinf inferInstance

/-- Helper: `c • 1 + φ.1` lies in `scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl`
for any `c : F` and finite-rank `φ`. -/
private lemma scalar_add_finiteRank_mem_sup (c : F) (φ : finiteRankSubmodule F V) :
    c • (1 : Module.End F V) + φ.1 ∈
      (scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl :
        LieIdeal F (Module.End F V)).toSubmodule := by
  rw [LieSubmodule.sup_toSubmodule]
  refine Submodule.add_mem_sup ?_ ?_
  · exact mem_scalarLieIdeal_iff.mpr ⟨c, rfl⟩
  · rw [LieSubmodule.mem_toSubmodule, mem_rankLtLieIdeal_iff, Module.rank_lt_aleph0_iff]
    exact mem_finiteRankSubmodule_iff.mp φ.2

/-- Helper: the linear map `(c, φ) ↦ c • 1 + φ.1` from `F × finiteRankSubmodule F V` into
`(scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl).toSubmodule`. -/
private def scalarProdFiniteRankLin :
    F × finiteRankSubmodule F V →ₗ[F]
      (scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl :
        LieIdeal F (Module.End F V)).toSubmodule where
  toFun p := ⟨p.1 • (1 : Module.End F V) + p.2.1, scalar_add_finiteRank_mem_sup p.1 p.2⟩
  map_add' p q := by
    apply Subtype.ext
    change (p.1 + q.1) • (1 : Module.End F V) + (p.2.1 + q.2.1) =
      (p.1 • (1 : Module.End F V) + p.2.1) + (q.1 • (1 : Module.End F V) + q.2.1)
    rw [add_smul]
    abel
  map_smul' a p := by
    apply Subtype.ext
    change (a * p.1) • (1 : Module.End F V) + a • p.2.1 =
      a • (p.1 • (1 : Module.End F V) + p.2.1)
    rw [smul_add, mul_smul]

/-- For an infinite-dimensional vector space `V` over a field `F`, the canonical direct-sum linear
equivalence `(F × finiteRankSubmodule F V) ≃ₗ[F] (scalarLieIdeal F V ⊔ I_{ℵ₀}).toSubmodule`
sending `(c, φ)` to `c • 1 + φ.1`. -/
noncomputable def scalarProdFiniteRankEquiv (hinf : ¬ Module.Finite F V) :
    (F × finiteRankSubmodule F V) ≃ₗ[F]
      (scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl :
        LieIdeal F (Module.End F V)).toSubmodule :=
  LinearEquiv.ofBijective (scalarProdFiniteRankLin (F := F) (V := V)) <| by
    have hV_rank : Cardinal.aleph0 ≤ Module.rank F V := by
      rwa [← not_lt, Module.rank_lt_aleph0_iff]
    have hdisj : Disjoint (scalarLieIdeal F V) (rankLtLieIdeal F V Cardinal.aleph0 le_rfl) :=
      disjoint_scalarLieIdeal_rankLtLieIdeal le_rfl hV_rank
    have : Nontrivial V := nontrivial_of_not_finite hinf
    constructor
    · intro p q hpq
      have hval : p.1 • (1 : Module.End F V) + p.2.1 = q.1 • (1 : Module.End F V) + q.2.1 :=
        congrArg Subtype.val hpq
      have hdiff : (p.1 - q.1) • (1 : Module.End F V) = q.2.1 - p.2.1 := by
        rw [sub_smul]
        exact sub_eq_sub_iff_add_eq_add.mpr (by rw [hval, add_comm])
      have hmem_s : (p.1 - q.1) • (1 : Module.End F V) ∈ scalarLieIdeal F V :=
        mem_scalarLieIdeal_iff.mpr ⟨p.1 - q.1, rfl⟩
      have hmem_r : (p.1 - q.1) • (1 : Module.End F V) ∈
          rankLtLieIdeal F V Cardinal.aleph0 le_rfl := by
        rw [hdiff, ← LieSubmodule.mem_toSubmodule,
          rankLtLieIdeal_aleph0_toSubmodule_eq_finiteRankSubmodule]
        exact Submodule.sub_mem _ q.2.2 p.2.2
      have hzero : (p.1 - q.1) • (1 : Module.End F V) = 0 := by
        have hinf_mem : (p.1 - q.1) • (1 : Module.End F V) ∈
            scalarLieIdeal F V ⊓ rankLtLieIdeal F V Cardinal.aleph0 le_rfl :=
          ⟨hmem_s, hmem_r⟩
        rw [disjoint_iff.mp hdisj, LieSubmodule.mem_bot] at hinf_mem
        exact hinf_mem
      have h1_ne : (1 : Module.End F V) ≠ 0 := one_ne_zero
      have hfst : p.1 = q.1 := sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right h1_ne)
      have hsnd : p.2 = q.2 := by
        apply Subtype.ext
        rw [hfst, sub_self, zero_smul] at hdiff
        exact (sub_eq_zero.mp hdiff.symm).symm
      exact Prod.ext hfst hsnd
    · intro x
      have hx : x.1 ∈ (scalarLieIdeal F V).toSubmodule ⊔
          (rankLtLieIdeal F V Cardinal.aleph0 le_rfl).toSubmodule := by
        rw [← LieSubmodule.sup_toSubmodule]
        exact x.2
      obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp hx
      obtain ⟨c, rfl⟩ := mem_scalarLieIdeal_iff.mp hs
      have ht' : t ∈ finiteRankSubmodule F V :=
        rankLtLieIdeal_aleph0_toSubmodule_eq_finiteRankSubmodule F V ▸ ht
      exact ⟨(c, ⟨t, ht'⟩), Subtype.ext hst⟩

/-- Evaluation of `Module.End.scalarProdFiniteRankEquiv` as an element of `Module.End F V`. -/
@[simp, grind =]
theorem scalarProdFiniteRankEquiv_apply (hinf : ¬ Module.Finite F V)
    (c : F) (φ : finiteRankSubmodule F V) :
    (scalarProdFiniteRankEquiv hinf (c, φ) : Module.End F V) =
      c • (1 : Module.End F V) + φ.1 := by
  rfl

/-- Inverse evaluation of `Module.End.scalarProdFiniteRankEquiv` on a sum `c • 1 + φ.1`. -/
@[simp, grind =]
theorem scalarProdFiniteRankEquiv_symm_apply_add (hinf : ¬ Module.Finite F V)
    (c : F) (φ : finiteRankSubmodule F V)
    (hmem : c • (1 : Module.End F V) + φ.1 ∈
      (scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl :
        LieIdeal F (Module.End F V)).toSubmodule) :
    (scalarProdFiniteRankEquiv hinf).symm ⟨c • (1 : Module.End F V) + φ.1, hmem⟩ = (c, φ) := by
  rw [LinearEquiv.symm_apply_eq]
  apply Subtype.ext
  rfl

/-- For an infinite-dimensional vector space `V` over a field `F`, the surjective linear coordinate
functional from `(scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl).toSubmodule` to
`F × F` sending `c • 1 + φ` to `(c, finiteRankTrace F V φ)`. -/
noncomputable def scalarSupFiniteRankToProd (hinf : ¬ Module.Finite F V) :
    (scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl :
      LieIdeal F (Module.End F V)).toSubmodule →ₗ[F] F × F :=
  (LinearMap.id.prodMap (finiteRankTrace F V)).comp
    (scalarProdFiniteRankEquiv hinf).symm.toLinearMap

/-- Definitional expansion of `Module.End.scalarSupFiniteRankToProd`. -/
theorem scalarSupFiniteRankToProd_def (hinf : ¬ Module.Finite F V) :
    scalarSupFiniteRankToProd hinf =
      (LinearMap.id.prodMap (finiteRankTrace F V)).comp
        (scalarProdFiniteRankEquiv hinf).symm.toLinearMap := by
  rfl

/-- Evaluation of `Module.End.scalarSupFiniteRankToProd` on a sum `c • 1 + φ.1`. -/
@[simp, grind =]
theorem scalarSupFiniteRankToProd_apply_add (hinf : ¬ Module.Finite F V)
    (c : F) (φ : finiteRankSubmodule F V)
    (hmem : c • (1 : Module.End F V) + φ.1 ∈
      (scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl :
        LieIdeal F (Module.End F V)).toSubmodule) :
    scalarSupFiniteRankToProd hinf ⟨c • (1 : Module.End F V) + φ.1, hmem⟩ =
      (c, finiteRankTrace F V φ) := by
  rw [scalarSupFiniteRankToProd_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
    scalarProdFiniteRankEquiv_symm_apply_add]
  rfl

/-- For an infinite-dimensional vector space `V`, `Module.End.scalarSupFiniteRankToProd hinf` is
surjective onto `F × F`. -/
theorem scalarSupFiniteRankToProd_surjective (hinf : ¬ Module.Finite F V) :
    Function.Surjective (scalarSupFiniteRankToProd hinf) := by
  have : Nontrivial V := nontrivial_of_not_finite hinf
  intro ⟨c, t⟩
  obtain ⟨φ, hφ⟩ := finiteRankTrace_surjective (F := F) (V := V) t
  refine ⟨⟨c • (1 : Module.End F V) + φ.1, scalar_add_finiteRank_mem_sup c φ⟩, ?_⟩
  rw [scalarSupFiniteRankToProd_apply_add, hφ]

/-- The kernel of `Module.End.scalarSupFiniteRankToProd hinf` coincides with the pullback of
`⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆` to
`(scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl).toSubmodule`. -/
theorem ker_scalarSupFiniteRankToProd_eq (hinf : ¬ Module.Finite F V) :
    LinearMap.ker (scalarSupFiniteRankToProd hinf) =
      (⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆ :
        LieIdeal F (Module.End F V)).toSubmodule.comap
        (scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl :
          LieIdeal F (Module.End F V)).toSubmodule.subtype := by
  have hV_rank : Cardinal.aleph0 ≤ Module.rank F V := by
    rwa [← not_lt, Module.rank_lt_aleph0_iff]
  have hdisj : Disjoint (scalarLieIdeal F V) (rankLtLieIdeal F V Cardinal.aleph0 le_rfl) :=
    disjoint_scalarLieIdeal_rankLtLieIdeal le_rfl hV_rank
  have : Nontrivial V := nontrivial_of_not_finite hinf
  ext x
  obtain ⟨⟨c, φ⟩, rfl⟩ := (scalarProdFiniteRankEquiv hinf).surjective x
  have hval : (scalarProdFiniteRankEquiv hinf (c, φ) : Module.End F V) =
      c • (1 : Module.End F V) + φ.1 := rfl
  have heval : scalarSupFiniteRankToProd hinf (scalarProdFiniteRankEquiv hinf (c, φ)) =
      (c, finiteRankTrace F V φ) := by
    rw [scalarSupFiniteRankToProd_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    rfl
  simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype,
    LieSubmodule.mem_toSubmodule, heval, Prod.mk_eq_zero, hval]
  constructor
  · rintro ⟨rfl, htr⟩
    rw [zero_smul, zero_add]
    exact (mem_bracket_finiteRankLieIdeal_iff_trace_eq_zero φ.2).mpr htr
  · intro hbr
    have hmem_r : c • (1 : Module.End F V) + φ.1 ∈ rankLtLieIdeal F V Cardinal.aleph0 le_rfl :=
      LieSubmodule.lie_le_left _ _ hbr
    have hφ_r : φ.1 ∈ rankLtLieIdeal F V Cardinal.aleph0 le_rfl := by
      rw [← LieSubmodule.mem_toSubmodule, rankLtLieIdeal_aleph0_toSubmodule_eq_finiteRankSubmodule]
      exact φ.2
    have hc_r : c • (1 : Module.End F V) ∈ rankLtLieIdeal F V Cardinal.aleph0 le_rfl := by
      have hsub := sub_mem hmem_r hφ_r
      simpa using hsub
    have hc_s : c • (1 : Module.End F V) ∈ scalarLieIdeal F V :=
      mem_scalarLieIdeal_iff.mpr ⟨c, rfl⟩
    have hc_zero : c • (1 : Module.End F V) = 0 := by
      have hinf_mem : c • (1 : Module.End F V) ∈
          scalarLieIdeal F V ⊓ rankLtLieIdeal F V Cardinal.aleph0 le_rfl :=
        ⟨hc_s, hc_r⟩
      rw [disjoint_iff.mp hdisj, LieSubmodule.mem_bot] at hinf_mem
      exact hinf_mem
    have hc : c = 0 := (smul_eq_zero.mp hc_zero).resolve_right one_ne_zero
    refine ⟨hc, ?_⟩
    rw [hc, zero_smul, zero_add] at hbr
    exact (mem_bracket_finiteRankLieIdeal_iff_trace_eq_zero φ.2).mp hbr

/-- For an infinite-dimensional vector space `V` over a field `F`, the quotient of
`(scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl).toSubmodule` by
`⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆` is linearly equivalent to `F × F`. -/
noncomputable def quotientScalarSupFiniteRankEquiv (hinf : ¬ Module.Finite F V) :
    ((scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl :
      LieIdeal F (Module.End F V)).toSubmodule ⧸
      (⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆ :
        LieIdeal F (Module.End F V)).toSubmodule.comap
        (scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl :
          LieIdeal F (Module.End F V)).toSubmodule.subtype) ≃ₗ[F] F × F :=
  (Submodule.quotEquivOfEq _ _ (ker_scalarSupFiniteRankToProd_eq hinf).symm).trans
    (LinearMap.quotKerEquivOfSurjective (scalarSupFiniteRankToProd hinf)
      (scalarSupFiniteRankToProd_surjective hinf))

/-- Definitional expansion of `Module.End.quotientScalarSupFiniteRankEquiv`. -/
theorem quotientScalarSupFiniteRankEquiv_def (hinf : ¬ Module.Finite F V) :
    quotientScalarSupFiniteRankEquiv hinf =
      (Submodule.quotEquivOfEq _ _ (ker_scalarSupFiniteRankToProd_eq hinf).symm).trans
        (LinearMap.quotKerEquivOfSurjective (scalarSupFiniteRankToProd hinf)
          (scalarSupFiniteRankToProd_surjective hinf)) := by
  rfl

/-- Evaluation of `Module.End.quotientScalarSupFiniteRankEquiv` on a quotient coset. -/
@[simp, grind =]
theorem quotientScalarSupFiniteRankEquiv_apply_mk (hinf : ¬ Module.Finite F V)
    (x : (scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl :
      LieIdeal F (Module.End F V)).toSubmodule) :
    quotientScalarSupFiniteRankEquiv hinf (Submodule.Quotient.mk x) =
      scalarSupFiniteRankToProd hinf x := by
  rfl

/-- The inverse of `Module.End.quotientScalarSupFiniteRankEquiv` sends
`scalarSupFiniteRankToProd hinf x` to the quotient coset of `x`. -/
@[simp, grind =]
theorem quotientScalarSupFiniteRankEquiv_symm_apply (hinf : ¬ Module.Finite F V)
    (x : (scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl :
      LieIdeal F (Module.End F V)).toSubmodule) :
    (quotientScalarSupFiniteRankEquiv hinf).symm (scalarSupFiniteRankToProd hinf x) =
      Submodule.Quotient.mk x := by
  rw [LinearEquiv.symm_apply_eq, quotientScalarSupFiniteRankEquiv_apply_mk]

/-- For an infinite-dimensional vector space `V`, `⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆`
has finite codimension `2` in `scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl`. -/
theorem finrank_quotient_scalarSupFiniteRank (hinf : ¬ Module.Finite F V) :
    Module.finrank F
      ((scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl :
        LieIdeal F (Module.End F V)).toSubmodule ⧸
        (⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆ :
          LieIdeal F (Module.End F V)).toSubmodule.comap
          (scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl :
            LieIdeal F (Module.End F V)).toSubmodule.subtype) = 2 := by
  rw [(quotientScalarSupFiniteRankEquiv hinf).finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- For an infinite-dimensional vector space `V`, `⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆`
has cardinal codimension `2` in `scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl`. -/
theorem rank_quotient_scalarSupFiniteRank (hinf : ¬ Module.Finite F V) :
    Module.rank F
      ((scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl :
        LieIdeal F (Module.End F V)).toSubmodule ⧸
        (⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆ :
          LieIdeal F (Module.End F V)).toSubmodule.comap
          (scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl :
            LieIdeal F (Module.End F V)).toSubmodule.subtype) = 2 := by
  have h := (quotientScalarSupFiniteRankEquiv hinf).lift_rank_eq
  rw [rank_prod', Module.rank_self, one_add_one_eq_two, Cardinal.lift_two] at h
  exact Cardinal.lift_inj.mp (h.trans Cardinal.lift_two.symm)

/-- Every `F`-subspace `W` of `Module.End F V` sandwiched between
`⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆` and
`scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl` is automatically a Lie ideal of
`Module.End F V`. -/
def lieIdealOfBetweenBracketAndScalarSup (W : Submodule F (Module.End F V))
    (hlo : (⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆ :
      LieIdeal F (Module.End F V)).toSubmodule ≤ W)
    (hhi : W ≤ (scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl :
      LieIdeal F (Module.End F V)).toSubmodule) :
    LieIdeal F (Module.End F V) :=
  { W with
    lie_mem := fun {x u} hu ↦ by
      have hu_sup : u ∈ (scalarLieIdeal F V).toSubmodule ⊔
          (rankLtLieIdeal F V Cardinal.aleph0 le_rfl).toSubmodule := by
        rw [← LieSubmodule.sup_toSubmodule]
        exact hhi hu
      obtain ⟨s, hs, φ, hφ, rfl⟩ := Submodule.mem_sup.mp hu_sup
      obtain ⟨c, rfl⟩ := mem_scalarLieIdeal_iff.mp hs
      have hxs : ⁅x, c • (1 : Module.End F V)⁆ = 0 := by
        rw [lie_smul, Ring.lie_def, mul_one, one_mul, sub_self, smul_zero]
      have hcomm : ⁅x, c • (1 : Module.End F V) + φ⁆ = -⁅φ, x⁆ := by
        rw [lie_add, hxs, zero_add, ← lie_skew]
      rw [hcomm]
      have hmem : -⁅φ, x⁆ ∈ (⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆ :
          LieIdeal F (Module.End F V)).toSubmodule :=
        neg_mem (LieSubmodule.lie_mem_lie hφ (LieSubmodule.mem_top x))
      exact hlo hmem }

/-- Definitional carrier equality for `Module.End.lieIdealOfBetweenBracketAndScalarSup`. -/
theorem lieIdealOfBetweenBracketAndScalarSup_def (W : Submodule F (Module.End F V))
    (hlo : (⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆ :
      LieIdeal F (Module.End F V)).toSubmodule ≤ W)
    (hhi : W ≤ (scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl :
      LieIdeal F (Module.End F V)).toSubmodule) :
    (lieIdealOfBetweenBracketAndScalarSup W hlo hhi : Set (Module.End F V)) =
      (W : Set (Module.End F V)) := by
  rfl

/-- The underlying `F`-submodule of `Module.End.lieIdealOfBetweenBracketAndScalarSup W hlo hhi` is
`W`. -/
@[simp, grind =]
theorem toSubmodule_lieIdealOfBetweenBracketAndScalarSup (W : Submodule F (Module.End F V))
    (hlo : (⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆ :
      LieIdeal F (Module.End F V)).toSubmodule ≤ W)
    (hhi : W ≤ (scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl :
      LieIdeal F (Module.End F V)).toSubmodule) :
    (lieIdealOfBetweenBracketAndScalarSup W hlo hhi).toSubmodule = W := by
  rfl

/-- Membership in `Module.End.lieIdealOfBetweenBracketAndScalarSup W hlo hhi` coincides with
membership in `W`. -/
@[simp, grind =]
theorem mem_lieIdealOfBetweenBracketAndScalarSup_iff {W : Submodule F (Module.End F V)}
    {hlo : (⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆ :
      LieIdeal F (Module.End F V)).toSubmodule ≤ W}
    {hhi : W ≤ (scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl :
      LieIdeal F (Module.End F V)).toSubmodule}
    {x : Module.End F V} :
    x ∈ lieIdealOfBetweenBracketAndScalarSup W hlo hhi ↔ x ∈ W := by
  rfl

/-- When `F` is an infinite field and `V` is infinite-dimensional over `F`, the family of Lie
ideals `U` of `Module.End F V` sandwiched between `⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆`
and `scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl` is infinite. -/
theorem infinite_familyThree_of_infinite [Infinite F] (hinf : ¬ Module.Finite F V) :
    {U : LieIdeal F (Module.End F V) |
      ⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆ ≤ U ∧
      U ≤ scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl}.Infinite := by
  let M : Submodule F (Module.End F V) :=
    (scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl :
      LieIdeal F (Module.End F V)).toSubmodule
  let f : M →ₗ[F] F × F := scalarSupFiniteRankToProd hinf
  let W : F → Submodule F (Module.End F V) := fun a ↦
    ((F ∙ ((1 : F), a)).comap f).map M.subtype
  have hlo : ∀ a : F,
      (⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆ :
        LieIdeal F (Module.End F V)).toSubmodule ≤ W a := fun a x hx ↦ by
    have hxM : x ∈ M :=
      (LieSubmodule.lie_le_left _ _ hx) |> fun h ↦
        (le_sup_right : rankLtLieIdeal F V Cardinal.aleph0 le_rfl ≤
          scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl) h
    have hker : (⟨x, hxM⟩ : M) ∈ LinearMap.ker f := by
      rw [ker_scalarSupFiniteRankToProd_eq hinf]
      exact hx
    refine ⟨⟨x, hxM⟩, ?_, rfl⟩
    change f ⟨x, hxM⟩ ∈ F ∙ ((1 : F), a)
    rw [LinearMap.mem_ker.mp hker]
    exact Submodule.zero_mem _
  have hhi : ∀ a : F, W a ≤ M := fun a ↦ Submodule.map_subtype_le M _
  let U : F → LieIdeal F (Module.End F V) := fun a ↦
    lieIdealOfBetweenBracketAndScalarSup (W a) (hlo a) (hhi a)
  refine Set.infinite_of_injective_forall_mem (f := U) ?_ ?_
  · intro a b hab
    obtain ⟨x, hx⟩ := scalarSupFiniteRankToProd_surjective hinf ((1 : F), a)
    have hxa : x.1 ∈ U a := by
      rw [mem_lieIdealOfBetweenBracketAndScalarSup_iff]
      refine ⟨x, ?_, rfl⟩
      change f x ∈ F ∙ ((1 : F), a)
      rw [hx]
      exact Submodule.mem_span_singleton_self _
    have hxb : x.1 ∈ W b := by
      have hxb' : x.1 ∈ U b := hab ▸ hxa
      exact (mem_lieIdealOfBetweenBracketAndScalarSup_iff (hlo := hlo b) (hhi := hhi b)).mp hxb'
    obtain ⟨y, hy, hyx⟩ := hxb
    have heq : y = x := Subtype.ext hyx
    rw [heq] at hy
    change f x ∈ F ∙ ((1 : F), b) at hy
    rw [hx, Submodule.mem_span_singleton] at hy
    obtain ⟨c, hc⟩ := hy
    have hc1 : c = 1 := by
      have h1 := congrArg Prod.fst hc
      simpa using h1
    have hc2 := congrArg Prod.snd hc
    simpa [hc1] using hc2.symm
  · intro a
    refine ⟨?_, ?_⟩
    · rw [← LieSubmodule.toSubmodule_le_toSubmodule,
        toSubmodule_lieIdealOfBetweenBracketAndScalarSup]
      exact hlo a
    · rw [← LieSubmodule.toSubmodule_le_toSubmodule,
        toSubmodule_lieIdealOfBetweenBracketAndScalarSup]
      exact hhi a

end ScalarSupFiniteRank

end Module.End

end Papers.arxiv_2112_02431
