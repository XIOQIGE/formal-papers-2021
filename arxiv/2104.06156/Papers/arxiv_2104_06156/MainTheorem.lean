module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bingbing Liang, Enhui Shi, Zhiwen Xie, Hui Xu,
"The nonexistence of expansive actions on Suslinian continua by groups of subexponential growth",
arXiv:2104.06156 (v1), https://arxiv.org/abs/2104.06156. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Dynamics.Topological.ExpansiveAction
public import PaperLib.GroupTheory.Amenable.Growth
public import PaperLib.Topology.Connected.Suslinian

import Papers.arxiv_2104_06156.Defs
import Papers.arxiv_2104_06156.CollarInduction
import PaperLib.GroupTheory.Growth.Nilpotent

/-!
# Nonexistence of Expansive Actions on Suslinian Continua by Groups of Subexponential Growth

This module completes the formalization of Section 3 and establishes the main nonexistence theorems
of Section 1 of Liang, Shi, Xie, and Xu, *"The nonexistence of expansive actions on Suslinian
continua by groups of subexponential growth"* (`arXiv:2104.06156v1`), building on
`Papers.arxiv_2104_06156.CollarInduction`:

1. **Compatible-metric invariance on compact spaces**: `Subcontinuum.katoDerived` and
   `Subcontinuum.katoSeq` depend only on the compact topology induced by a metric (`coe_image_*`,
   `heq_*`, `katoSeq_nonempty_iff_of_metricSpace_eq_topologicalSpace`,
   `katoSeq_eq_empty_iff_of_metricSpace_eq_topologicalSpace`).
2. **Countable-ordinal nonemptiness (`katoSeq_nonempty_of_isExpansive`)**: transferring along
   the Meyerovitch–Tsukamoto compatible hyperbolic metric
   (`exists_compatible_metricSpace_of_isExpansive`) and running transfinite induction up to
   `Ordinal.omega 1` yields `(Subcontinuum.katoSeq X α).Nonempty` for every countable ordinal
   `α < Ordinal.omega 1`.
3. **Main Theorem 1.3**: no group of subexponential word growth admits a
   continuous expansive action on a nondegenerate Suslinian continuum
   (`not_isExpansive_of_hasSubexponentialGrowth_of_isSuslinian`,
   `not_isExpansiveAction_of_hasSubexponentialGrowth_of_isSuslinian`).
4. **Corollary 1.4**: no finitely generated nilpotent group admits a continuous expansive action on
   a nondegenerate Suslinian continuum
   (`not_isExpansive_of_fg_isNilpotent_of_isSuslinian`,
   `not_isExpansiveAction_of_fg_isNilpotent_of_isSuslinian`).
5. **Theorem 1.2 (Kato's theorem)**: neither `Multiplicative ℤ` nor any self-homeomorphism
   `f : X ≃ₜ X` acts expansively on a nondegenerate Suslinian continuum
   (`not_isExpansive_multiplicative_int_of_isSuslinian`,
   `not_isExpansiveAction_multiplicative_int_of_isSuslinian`,
   `not_isTwoSidedExpansive_of_isSuslinian`).

## Formalization Notes

In `arXiv:2104.06156v1`, Section 1 (lines 131–132) defines a *continuum* as a nonempty compact
connected metric space and defines *nondegenerate* separately ("not a single point"), while
Theorem 1.2, Main Theorem 1.3, and Corollary 1.4 state the nonexistence of
expansive actions for a "Suslinian continuum" without explicitly repeating "nondegenerate". On a
one-point space, the Suslinian property holds because no nondegenerate subcontinua exist and the
expansivity condition $\sup_{g \in G} d(g x, g y) > c$ for $x \neq y$ holds vacuously; moreover,
Section 3 (lines 291, 310) uses a nondegenerate subcontinuum of $X$ to initiate the construction.
All main nonexistence theorems here therefore include `[Nontrivial X]` explicitly.
-/

public section

namespace Papers.arxiv_2104_06156

open Filter Function Set TopologicalSpace Topology

universe u

/-! ### 1. Compatible-Metric Invariance of `katoDerived` and `katoSeq` on Compact Spaces -/

section CompatibleMetricInvariance

private def castSubcontinuum {X : Type*} {t₁ t₂ : TopologicalSpace X} (htop : t₁ = t₂)
    (A : @Subcontinuum X t₁) : @Subcontinuum X t₂ :=
  @Subcontinuum.ofIsContinuum X t₂
    (@SetLike.coe (@Subcontinuum X t₁) X (@Subcontinuum.instSetLike X t₁) A)
    (htop ▸ @Subcontinuum.isContinuum X t₁ A)

private lemma coe_castSubcontinuum {X : Type*} {t₁ t₂ : TopologicalSpace X} (htop : t₁ = t₂)
    (A : @Subcontinuum X t₁) :
    (@SetLike.coe (@Subcontinuum X t₂) X (@Subcontinuum.instSetLike X t₂)
      (castSubcontinuum htop A)) =
      @SetLike.coe (@Subcontinuum X t₁) X (@Subcontinuum.instSetLike X t₁) A := rfl

private lemma castSubcontinuum_left_inv {X : Type*} {t₁ t₂ : TopologicalSpace X}
    (htop : t₁ = t₂) (A : @Subcontinuum X t₁) :
    castSubcontinuum htop.symm (castSubcontinuum htop A) = A := by
  apply @SetLike.coe_injective (@Subcontinuum X t₁) X (@Subcontinuum.instSetLike X t₁)
  rfl

private lemma castSubcontinuum_surjective {X : Type*} {t₁ t₂ : TopologicalSpace X}
    (htop : t₁ = t₂) : Surjective (castSubcontinuum (X := X) htop) :=
  fun B ↦ ⟨castSubcontinuum htop.symm B, castSubcontinuum_left_inv htop.symm B⟩

private lemma continuous_castSubcontinuum {X : Type*} {t₁ t₂ : TopologicalSpace X}
    (htop : t₁ = t₂) :
    @Continuous (@Subcontinuum X t₁) (@Subcontinuum X t₂)
      (@Subcontinuum.instTopologicalSpace X t₁)
      (@Subcontinuum.instTopologicalSpace X t₂)
      (castSubcontinuum htop) := by
  subst htop
  have hid : castSubcontinuum (X := X) (rfl : t₁ = t₁) = id := funext fun A ↦ by
    apply @SetLike.coe_injective (@Subcontinuum X t₁) X (@Subcontinuum.instSetLike X t₁)
    rfl
  rw [hid]
  exact @continuous_id (@Subcontinuum X t₁) (@Subcontinuum.instTopologicalSpace X t₁)

private lemma heq_set_subcontinuum_of_coe_image_eq {X : Type*}
    {t₁ t₂ : TopologicalSpace X} (htop : t₁ = t₂)
    {M₁ : Set (@Subcontinuum X t₁)} {M₂ : Set (@Subcontinuum X t₂)}
    (h : (@SetLike.coe (@Subcontinuum X t₁) X (@Subcontinuum.instSetLike X t₁) '' M₁) =
      (@SetLike.coe (@Subcontinuum X t₂) X (@Subcontinuum.instSetLike X t₂) '' M₂)) :
    HEq M₁ M₂ := by
  subst htop
  exact heq_of_eq ((Set.image_injective.mpr
    (@SetLike.coe_injective (@Subcontinuum X t₁) X (@Subcontinuum.instSetLike X t₁))) h)

private lemma heq_fun_subcontinuum_of_forall_coe_image_eq {X : Type*}
    {t₁ t₂ : TopologicalSpace X} (htop : t₁ = t₂)
    {F₁ : Set (@Subcontinuum X t₁) → Set (@Subcontinuum X t₁)}
    {F₂ : Set (@Subcontinuum X t₂) → Set (@Subcontinuum X t₂)}
    (h : ∀ (M₁ : Set (@Subcontinuum X t₁)) (M₂ : Set (@Subcontinuum X t₂)),
      (@SetLike.coe (@Subcontinuum X t₁) X (@Subcontinuum.instSetLike X t₁) '' M₁) =
        (@SetLike.coe (@Subcontinuum X t₂) X (@Subcontinuum.instSetLike X t₂) '' M₂) →
      (@SetLike.coe (@Subcontinuum X t₁) X (@Subcontinuum.instSetLike X t₁) '' F₁ M₁) =
        (@SetLike.coe (@Subcontinuum X t₂) X (@Subcontinuum.instSetLike X t₂) '' F₂ M₂)) :
    HEq F₁ F₂ := by
  subst htop
  refine heq_of_eq (funext fun M ↦ ?_)
  exact (Set.image_injective.mpr
    (@SetLike.coe_injective (@Subcontinuum X t₁) X (@Subcontinuum.instSetLike X t₁))) (h M M rfl)

private lemma image_castSubcontinuum_katoDerived_subset {X : Type u}
    (m₁ m₂ : MetricSpace X)
    (htop : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace)
    (hcomp : @CompactSpace X m₁.toUniformSpace.toTopologicalSpace)
    (M : Set (@Subcontinuum X m₁.toUniformSpace.toTopologicalSpace)) :
    castSubcontinuum htop '' @Subcontinuum.katoDerived X m₁ M ⊆
      @Subcontinuum.katoDerived X m₂ (castSubcontinuum htop '' M) := by
  let t₁ := m₁.toUniformSpace.toTopologicalSpace
  let t₂ := m₂.toUniformSpace.toTopologicalSpace
  let ms₁ : MetricSpace (@Subcontinuum X t₁) := @Subcontinuum.instMetricSpace X m₁
  let ms₂ : MetricSpace (@Subcontinuum X t₂) := @Subcontinuum.instMetricSpace X m₂
  have ht₂ : @T2Space X t₁ := by
    let _ : MetricSpace X := m₁
    exact inferInstance
  have hcomp_sub : @CompactSpace (@Subcontinuum X t₁) ms₁.toUniformSpace.toTopologicalSpace :=
    @Subcontinuum.instCompactSpace X t₁ hcomp ht₂
  have huc : @UniformContinuous (@Subcontinuum X t₁) (@Subcontinuum X t₂)
      ms₁.toUniformSpace ms₂.toUniformSpace (castSubcontinuum htop) :=
    @CompactSpace.uniformContinuous_of_continuous (@Subcontinuum X t₁) (@Subcontinuum X t₂)
      ms₁.toUniformSpace ms₂.toUniformSpace hcomp_sub (castSubcontinuum htop)
      (continuous_castSubcontinuum htop)
  rintro _ ⟨A, hA, rfl⟩
  rw [@Subcontinuum.mem_katoDerived_iff X m₂]
  intro ε hε k
  obtain ⟨δ, hδ, hdist_uc⟩ := (@Metric.uniformContinuous_iff (@Subcontinuum X t₁)
    (@Subcontinuum X t₂) ms₁.toPseudoMetricSpace ms₂.toPseudoMetricSpace
    (castSubcontinuum htop)).mp huc ε hε
  obtain ⟨B, hdisj, hB⟩ := (@Subcontinuum.mem_katoDerived_iff X m₁).mp hA δ hδ k
  exact ⟨fun i ↦ castSubcontinuum htop (B i), fun i j hij ↦ hdisj hij,
    fun i ↦ ⟨(hB i).1, mem_image_of_mem _ (hB i).2.1, hdist_uc (hB i).2.2⟩⟩

private lemma image_castSubcontinuum_katoDerived_eq {X : Type u}
    (m₁ m₂ : MetricSpace X)
    (htop : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace)
    (hcomp : @CompactSpace X m₁.toUniformSpace.toTopologicalSpace)
    (M : Set (@Subcontinuum X m₁.toUniformSpace.toTopologicalSpace)) :
    castSubcontinuum htop '' @Subcontinuum.katoDerived X m₁ M =
      @Subcontinuum.katoDerived X m₂ (castSubcontinuum htop '' M) := by
  refine Subset.antisymm (image_castSubcontinuum_katoDerived_subset m₁ m₂ htop hcomp M) ?_
  intro C hC
  have hcomp₂ : @CompactSpace X m₂.toUniformSpace.toTopologicalSpace := htop ▸ hcomp
  have hback := image_castSubcontinuum_katoDerived_subset m₂ m₁ htop.symm hcomp₂
    (castSubcontinuum htop '' M) (mem_image_of_mem (castSubcontinuum htop.symm) hC)
  have himg_id : castSubcontinuum htop.symm '' (castSubcontinuum htop '' M) = M := by
    rw [← image_comp]
    have hcomp_eq : castSubcontinuum htop.symm ∘ castSubcontinuum htop = id :=
      funext (castSubcontinuum_left_inv htop)
    rw [hcomp_eq, image_id]
  rw [himg_id] at hback
  exact ⟨castSubcontinuum htop.symm C, hback, castSubcontinuum_left_inv htop.symm C⟩

private lemma image_castSubcontinuum_katoSeq_eq {X : Type u}
    (m₁ m₂ : MetricSpace X)
    (htop : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace)
    (hcomp : @CompactSpace X m₁.toUniformSpace.toTopologicalSpace) (α : Ordinal.{u}) :
    castSubcontinuum htop '' @Subcontinuum.katoSeq X m₁ α = @Subcontinuum.katoSeq X m₂ α := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [@Subcontinuum.katoSeq_zero X m₁, @Subcontinuum.katoSeq_zero X m₂]
    ext B
    simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact castSubcontinuum_surjective htop B
  | add_one γ ih =>
    rw [@Subcontinuum.katoSeq_add_one X m₁, @Subcontinuum.katoSeq_add_one X m₂,
      image_castSubcontinuum_katoDerived_eq m₁ m₂ htop hcomp, ih]
  | limit o ho ih =>
    rw [@Subcontinuum.katoSeq_of_isSuccLimit X m₁ o ho,
      @Subcontinuum.katoSeq_of_isSuccLimit X m₂ o ho]
    ext B
    simp only [Set.mem_image, Set.mem_iInter]
    refine ⟨?_, ?_⟩
    · rintro ⟨A, hA, rfl⟩ α hα
      rw [← ih α hα]
      exact Set.mem_image_of_mem _ (hA α hα)
    · intro hB
      refine ⟨castSubcontinuum htop.symm B, fun α hα ↦ ?_, castSubcontinuum_left_inv htop.symm B⟩
      have hmem := hB α hα
      rw [← ih α hα] at hmem
      obtain ⟨A, hA, hAB⟩ := hmem
      rwa [← hAB, castSubcontinuum_left_inv]

/-- **Compatible-metric invariance of `Subcontinuum.katoDerived`** (carrier-set image form): if
`m₁ m₂ : MetricSpace X` induce the same compact topology on `X`, then `Subcontinuum.katoDerived`
computes the exact same family of underlying subsets of `X` under `m₁` and `m₂`. -/
theorem coe_image_katoDerived_eq_of_metricSpace_eq_topologicalSpace {X : Type u}
    (m₁ m₂ : MetricSpace X)
    (htop : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace)
    (hcomp : @CompactSpace X m₁.toUniformSpace.toTopologicalSpace)
    {M₁ : Set (@Subcontinuum X m₁.toUniformSpace.toTopologicalSpace)}
    {M₂ : Set (@Subcontinuum X m₂.toUniformSpace.toTopologicalSpace)}
    (hM : (@SetLike.coe _ X (@Subcontinuum.instSetLike X m₁.toUniformSpace.toTopologicalSpace) ''
        M₁) =
      (@SetLike.coe _ X (@Subcontinuum.instSetLike X m₂.toUniformSpace.toTopologicalSpace) ''
        M₂)) :
    (@SetLike.coe _ X (@Subcontinuum.instSetLike X m₁.toUniformSpace.toTopologicalSpace) ''
        @Subcontinuum.katoDerived X m₁ M₁) =
      (@SetLike.coe _ X (@Subcontinuum.instSetLike X m₂.toUniformSpace.toTopologicalSpace) ''
        @Subcontinuum.katoDerived X m₂ M₂) := by
  let coe₁ := @SetLike.coe _ X (@Subcontinuum.instSetLike X m₁.toUniformSpace.toTopologicalSpace)
  let coe₂ := @SetLike.coe _ X (@Subcontinuum.instSetLike X m₂.toUniformSpace.toTopologicalSpace)
  have hcoe_comp : coe₂ ∘ castSubcontinuum htop = coe₁ := funext (coe_castSubcontinuum htop)
  have hM_cast : castSubcontinuum htop '' M₁ = M₂ := by
    refine (Set.image_injective.mpr
      (@SetLike.coe_injective _ X
        (@Subcontinuum.instSetLike X m₂.toUniformSpace.toTopologicalSpace))) ?_
    rw [← image_comp, hcoe_comp]
    exact hM
  rw [← hM_cast, ← image_castSubcontinuum_katoDerived_eq m₁ m₂ htop hcomp M₁, ← image_comp,
    hcoe_comp]

/-- **Compatible-metric invariance of `Subcontinuum.katoDerived`** (`HEq` operator form): if
`m₁ m₂ : MetricSpace X` induce the same compact topology on `X`, then
`HEq (@Subcontinuum.katoDerived X m₁) (@Subcontinuum.katoDerived X m₂)`. -/
theorem heq_katoDerived_of_metricSpace_eq_topologicalSpace {X : Type u}
    (m₁ m₂ : MetricSpace X)
    (htop : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace)
    (hcomp : @CompactSpace X m₁.toUniformSpace.toTopologicalSpace) :
    HEq (@Subcontinuum.katoDerived X m₁) (@Subcontinuum.katoDerived X m₂) :=
  heq_fun_subcontinuum_of_forall_coe_image_eq htop fun _ _ hM ↦
    coe_image_katoDerived_eq_of_metricSpace_eq_topologicalSpace m₁ m₂ htop hcomp hM

/-- **Compatible-metric invariance of `Subcontinuum.katoSeq`** (carrier-set image form): if
`m₁ m₂ : MetricSpace X` induce the same compact topology on `X`, then at every ordinal `α`,
`Subcontinuum.katoSeq` computes the same family of subsets of `X` under `m₁` and `m₂`. -/
theorem coe_image_katoSeq_eq_of_metricSpace_eq_topologicalSpace {X : Type u}
    (m₁ m₂ : MetricSpace X)
    (htop : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace)
    (hcomp : @CompactSpace X m₁.toUniformSpace.toTopologicalSpace) (α : Ordinal.{u}) :
    (@SetLike.coe _ X (@Subcontinuum.instSetLike X m₁.toUniformSpace.toTopologicalSpace) ''
        @Subcontinuum.katoSeq X m₁ α) =
      (@SetLike.coe _ X (@Subcontinuum.instSetLike X m₂.toUniformSpace.toTopologicalSpace) ''
        @Subcontinuum.katoSeq X m₂ α) := by
  let coe₁ := @SetLike.coe _ X (@Subcontinuum.instSetLike X m₁.toUniformSpace.toTopologicalSpace)
  let coe₂ := @SetLike.coe _ X (@Subcontinuum.instSetLike X m₂.toUniformSpace.toTopologicalSpace)
  have hcoe_comp : coe₂ ∘ castSubcontinuum htop = coe₁ := funext (coe_castSubcontinuum htop)
  rw [← image_castSubcontinuum_katoSeq_eq m₁ m₂ htop hcomp α, ← image_comp, hcoe_comp]

/-- **Compatible-metric invariance of `Subcontinuum.katoSeq`** (`HEq` form): if
`m₁ m₂ : MetricSpace X` induce the same compact topology on `X`, then
`HEq (@Subcontinuum.katoSeq X m₁ α) (@Subcontinuum.katoSeq X m₂ α)` for every ordinal `α`. -/
theorem heq_katoSeq_of_metricSpace_eq_topologicalSpace {X : Type u}
    (m₁ m₂ : MetricSpace X)
    (htop : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace)
    (hcomp : @CompactSpace X m₁.toUniformSpace.toTopologicalSpace) (α : Ordinal.{u}) :
    HEq (@Subcontinuum.katoSeq X m₁ α) (@Subcontinuum.katoSeq X m₂ α) :=
  heq_set_subcontinuum_of_coe_image_eq htop
    (coe_image_katoSeq_eq_of_metricSpace_eq_topologicalSpace m₁ m₂ htop hcomp α)

/-- If `m₁ m₂ : MetricSpace X` induce the same compact topology on `X`, then
`(@Subcontinuum.katoSeq X m₁ α).Nonempty` holds if and only if
`(@Subcontinuum.katoSeq X m₂ α).Nonempty` holds. -/
theorem katoSeq_nonempty_iff_of_metricSpace_eq_topologicalSpace {X : Type u}
    (m₁ m₂ : MetricSpace X)
    (htop : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace)
    (hcomp : @CompactSpace X m₁.toUniformSpace.toTopologicalSpace) (α : Ordinal.{u}) :
    (@Subcontinuum.katoSeq X m₁ α).Nonempty ↔ (@Subcontinuum.katoSeq X m₂ α).Nonempty := by
  rw [← image_castSubcontinuum_katoSeq_eq m₁ m₂ htop hcomp α, image_nonempty]

/-- If `m₁ m₂ : MetricSpace X` induce the same compact topology on `X`, then
`@Subcontinuum.katoSeq X m₁ α = ∅` holds if and only if `@Subcontinuum.katoSeq X m₂ α = ∅`
holds. -/
theorem katoSeq_eq_empty_iff_of_metricSpace_eq_topologicalSpace {X : Type u}
    (m₁ m₂ : MetricSpace X)
    (htop : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace)
    (hcomp : @CompactSpace X m₁.toUniformSpace.toTopologicalSpace) (α : Ordinal.{u}) :
    @Subcontinuum.katoSeq X m₁ α = ∅ ↔ @Subcontinuum.katoSeq X m₂ α = ∅ := by
  rw [← not_nonempty_iff_eq_empty, ← not_nonempty_iff_eq_empty,
    katoSeq_nonempty_iff_of_metricSpace_eq_topologicalSpace m₁ m₂ htop hcomp α]

end CompatibleMetricInvariance

/-! ### 2. Transfinite Nonemptiness of `katoSeq` Under Expansive Subexponential-Growth Actions -/

section TransfiniteNonemptiness

private lemma exists_nontrivial_and_isCollarClosed_katoSeq_of_mt
    {G : Type*} {X : Type u} [Group G] [Group.HasSubexponentialGrowth G]
    [MetricSpace X] [CompactSpace X] [ConnectedSpace X] [Nontrivial X]
    [MulAction G X] [ContinuousConstSMul G X]
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {α : ℝ} (hα : 1 < α)
    (hMT : ∀ ⦃n : ℕ⦄, 0 < n → ∀ ⦃x y : X⦄, α ^ (-(n : ℤ)) ≤ dist x y →
      ∃ g : G, Group.wordLength (S : Set G) g ≤ n ∧ 1 / (4 * α) ≤ dist (g • x) (g • y)) :
    ∀ β : Ordinal.{u}, β < Ordinal.omega 1 →
      (∃ A ∈ Subcontinuum.katoSeq X β, (A : Set X).Nontrivial) ∧
        IsCollarClosed (Subcontinuum.katoSeq X β) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  intro β
  induction β using Ordinal.limitRecOn with
  | zero =>
    intro _
    rw [Subcontinuum.katoSeq_zero]
    exact ⟨⟨Subcontinuum.univ, Set.mem_univ _,
      by simpa only [Subcontinuum.coe_univ] using Set.nontrivial_univ⟩, isCollarClosed_univ⟩
  | add_one γ ih =>
    intro hlt
    obtain ⟨hnt, hcol⟩ := ih ((Order.lt_succ γ).trans hlt)
    rw [Subcontinuum.katoSeq_add_one]
    obtain ⟨A', hA', hdiam⟩ := exists_mem_katoDerived_diam_ge hS hα hMT
      (fun g K hK ↦ (Subcontinuum.smul_mem_katoSeq_iff g γ K).mpr hK) hcol hnt
    exact ⟨⟨A', hA', Subcontinuum.nontrivial_coe_iff_diam_pos.mpr
      (lt_of_lt_of_le (by positivity) hdiam)⟩, isCollarClosed_katoDerived hcol⟩
  | limit o ho ih =>
    intro ho_lt
    obtain ⟨⟨A, hA, hdiam⟩, hcol⟩ :=
      exists_mem_katoSeq_diam_ge_and_isCollarClosed_of_isSuccLimit hS hα hMT ho_lt ho
        fun γ hγ ↦ ih γ hγ (hγ.trans ho_lt)
    exact ⟨⟨A, hA, Subcontinuum.nontrivial_coe_iff_diam_pos.mpr
      (lt_of_lt_of_le (by positivity) hdiam)⟩, hcol⟩

/-- If a group `G` of subexponential word growth acts continuously and expansively on a
nontrivial compact connected metric space `X`, then `Subcontinuum.katoSeq X α` is nonempty for
every countable ordinal `α < Ordinal.omega 1`. -/
theorem katoSeq_nonempty_of_isExpansive {G : Type*} {X : Type u}
    [Group G] [Group.HasSubexponentialGrowth G]
    [MetricSpace X] [CompactSpace X] [ConnectedSpace X] [Nontrivial X]
    [MulAction G X] [ContinuousConstSMul G X]
    (hexp : MulAction.IsExpansive G X) :
    ∀ ⦃α : Ordinal.{u}⦄, α < Ordinal.omega 1 → (Subcontinuum.katoSeq X α).Nonempty := by
  let m₀ : MetricSpace X := inferInstance
  have hcomp₀ : @CompactSpace X m₀.toUniformSpace.toTopologicalSpace := inferInstance
  have hconn₀ : @ConnectedSpace X m₀.toUniformSpace.toTopologicalSpace := inferInstance
  have hcont₀ : @ContinuousConstSMul G X m₀.toUniformSpace.toTopologicalSpace _ := inferInstance
  obtain ⟨_, S, -, hS⟩ := Group.fg_iff'.mp (inferInstance : Group.FG G)
  obtain ⟨α_base, mD, hα_base, htop, hMT⟩ :=
    @exists_compatible_metricSpace_of_isExpansive G X _ m₀ hcomp₀ _ hcont₀ S hS hexp
  have hcompD : @CompactSpace X mD.toUniformSpace.toTopologicalSpace := htop.symm ▸ hcomp₀
  have hconnD : @ConnectedSpace X mD.toUniformSpace.toTopologicalSpace := htop.symm ▸ hconn₀
  have hcontD : @ContinuousConstSMul G X mD.toUniformSpace.toTopologicalSpace _ :=
    htop.symm ▸ hcont₀
  intro α hα
  obtain ⟨⟨A, hA, _⟩, _⟩ :=
    @exists_nontrivial_and_isCollarClosed_katoSeq_of_mt G X _ _ mD hcompD hconnD _ _ hcontD
      S hS α_base hα_base hMT α hα
  exact (katoSeq_nonempty_iff_of_metricSpace_eq_topologicalSpace mD m₀ htop hcompD α).mp ⟨A, hA⟩

end TransfiniteNonemptiness

/-! ### 3. Nonexistence of Expansive Actions on Nondegenerate Suslinian Continua -/

section MainResults

/-- **Main Theorem 1.3 (`MulAction` form)**: no group `G` of subexponential
word growth admits a continuous expansive action on a nontrivial compact connected Suslinian metric
space `X`. -/
theorem not_isExpansive_of_hasSubexponentialGrowth_of_isSuslinian
    {G X : Type*} [Group G] [Group.HasSubexponentialGrowth G]
    [MetricSpace X] [CompactSpace X] [ConnectedSpace X] [Nontrivial X]
    [IsSuslinian X] [MulAction G X] [ContinuousConstSMul G X] :
    ¬ MulAction.IsExpansive G X := by
  intro hexp
  obtain ⟨α, hα_lt, hα_empty⟩ :=
    (isSuslinian_iff_exists_lt_omega_one_katoSeq_eq_empty (X := X)).mp inferInstance
  exact (katoSeq_nonempty_of_isExpansive hexp hα_lt).ne_empty hα_empty

/-- **Main Theorem 1.3 (`Homeomorph.IsExpansiveAction` form)**: for any group
`G` of subexponential word growth and nontrivial compact connected Suslinian metric space `X`, no
homomorphism `φ : G →* (X ≃ₜ X)` is expansive. -/
theorem not_isExpansiveAction_of_hasSubexponentialGrowth_of_isSuslinian
    {G X : Type*} [Group G] [Group.HasSubexponentialGrowth G]
    [MetricSpace X] [CompactSpace X] [ConnectedSpace X] [Nontrivial X]
    [IsSuslinian X] (φ : G →* (X ≃ₜ X)) :
    ¬ Homeomorph.IsExpansiveAction φ := by
  rw [← Homeomorph.isExpansive_mulActionOfHom_iff]
  let _ : MulAction G X := Homeomorph.mulActionOfHom φ
  have _ : ContinuousConstSMul G X := Homeomorph.continuousConstSMul_of_hom φ
  exact not_isExpansive_of_hasSubexponentialGrowth_of_isSuslinian

/-- **Corollary 1.4 (`MulAction` form)**: no finitely generated nilpotent group `G` admits a
continuous expansive action on a nontrivial compact connected Suslinian metric space `X`. -/
theorem not_isExpansive_of_fg_isNilpotent_of_isSuslinian
    {G X : Type*} [Group G] [Group.FG G] [Group.IsNilpotent G]
    [MetricSpace X] [CompactSpace X] [ConnectedSpace X] [Nontrivial X]
    [IsSuslinian X] [MulAction G X] [ContinuousConstSMul G X] :
    ¬ MulAction.IsExpansive G X := by
  have : Group.HasSubexponentialGrowth G := Group.HasSubexponentialGrowth.of_fg_isNilpotent
  exact not_isExpansive_of_hasSubexponentialGrowth_of_isSuslinian

/-- **Corollary 1.4 (`Homeomorph.IsExpansiveAction` form)**: for any finitely generated nilpotent
group `G` and nontrivial compact connected Suslinian metric space `X`, no homomorphism
`φ : G →* (X ≃ₜ X)` is expansive. -/
theorem not_isExpansiveAction_of_fg_isNilpotent_of_isSuslinian
    {G X : Type*} [Group G] [Group.FG G] [Group.IsNilpotent G]
    [MetricSpace X] [CompactSpace X] [ConnectedSpace X] [Nontrivial X]
    [IsSuslinian X] (φ : G →* (X ≃ₜ X)) :
    ¬ Homeomorph.IsExpansiveAction φ := by
  have : Group.HasSubexponentialGrowth G := Group.HasSubexponentialGrowth.of_fg_isNilpotent
  exact not_isExpansiveAction_of_hasSubexponentialGrowth_of_isSuslinian φ

/-- **Kato's Theorem (Theorem 1.2, `MulAction` form)**: `Multiplicative ℤ` admits no continuous
expansive action on a nontrivial compact connected Suslinian metric space `X`. -/
theorem not_isExpansive_multiplicative_int_of_isSuslinian
    {X : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X] [Nontrivial X]
    [IsSuslinian X] [MulAction (Multiplicative ℤ) X] [ContinuousConstSMul (Multiplicative ℤ) X] :
    ¬ MulAction.IsExpansive (Multiplicative ℤ) X :=
  not_isExpansive_of_hasSubexponentialGrowth_of_isSuslinian

/-- **Kato's Theorem (Theorem 1.2, `Homeomorph.IsExpansiveAction` form)**: for any nontrivial
compact connected Suslinian metric space `X`, no homomorphism
`φ : Multiplicative ℤ →* (X ≃ₜ X)` is expansive. -/
theorem not_isExpansiveAction_multiplicative_int_of_isSuslinian
    {X : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X] [Nontrivial X]
    [IsSuslinian X] (φ : Multiplicative ℤ →* (X ≃ₜ X)) :
    ¬ Homeomorph.IsExpansiveAction φ :=
  not_isExpansiveAction_of_hasSubexponentialGrowth_of_isSuslinian φ

/-- **Kato's Theorem (Theorem 1.2, `Dynamics.IsTwoSidedExpansive` form)**: no self-homeomorphism
`f : X ≃ₜ X` of a nontrivial compact connected Suslinian metric space `X` is two-sided expansive. -/
theorem not_isTwoSidedExpansive_of_isSuslinian
    {X : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X] [Nontrivial X]
    [IsSuslinian X] (f : X ≃ₜ X) :
    ¬ Dynamics.IsTwoSidedExpansive f := by
  rw [← Homeomorph.isExpansiveAction_zpowHom_iff]
  exact not_isExpansiveAction_multiplicative_int_of_isSuslinian (Homeomorph.zpowHom f)

end MainResults

end Papers.arxiv_2104_06156
