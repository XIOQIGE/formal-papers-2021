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

public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2112_02431.AssociativeIdeals
public import Papers.arxiv_2112_02431.CommutatorIdeals

import PaperLib.RingTheory.SimpleRing.Herstein
import PaperLib.RingTheory.SimpleRing.Primitive
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic.FinCases
import Papers.arxiv_2112_02431.FiniteRankTrace
import Papers.arxiv_2112_02431.QuotientCenter

/-!
# Classification of Ideals of Infinite-Dimensional General Linear Lie Algebras

This module establishes the main classification theorem for Lie ideals of
$\mathfrak{gl}(V) = \mathrm{End}_{\mathbb{F}}(V)^{(-)}$ over an infinite-dimensional vector space
$V$ over a field $\mathbb{F}$ of characteristic $\neq 2$, together with its countable-dimensional
specialization, strict lattice separations among the classified ideals, concrete countable- and
uncountable-dimensional intended-domain witnesses, and characteristic-`2` sharpness of Herstein's
abelian Lie ideal lemma.

## Main declarations

* `Module.End.lieIdeal_eq_bot_or_eq_scalarLieIdeal_of_le`,
  `Module.End.lieIdeal_eq_or_eq_scalarSup_of_rankLt_le`: one-dimensional extension dichotomies for
  Lie ideals bounded inside $\mathbb{F} \cdot \mathrm{Id}_V$ or between $I_\alpha$ and
  $\mathbb{F} \cdot \mathrm{Id}_V + I_\alpha$.
* `Module.End.lieIdeal_classification`: every Lie ideal `U : LieIdeal F (Module.End F V)` of
  $\mathfrak{gl}(V)$ (for infinite-dimensional $V$ and $\mathrm{char}(\mathbb{F}) \neq 2$) lies
  in one of the three families:
  (1) `⊥`, `scalarLieIdeal F V`, or `⊤`;
  (2) `rankLtLieIdeal F V α hα` or `scalarLieIdeal F V ⊔ rankLtLieIdeal F V α hα` for some
      `ℵ₀ ≤ α ≤ Module.rank F V`;
  (3) `⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆ ≤ U ≤ scalarLieIdeal F V ⊔
      rankLtLieIdeal F V Cardinal.aleph0 le_rfl`.
* `Module.End.lieIdeal_classification_iff`, `Module.End.forall_lie_mem_iff_classification`:
  complete necessary-and-sufficient characterization of `F`-submodules of `Module.End F V` that are
  Lie ideals of $\mathfrak{gl}(V)$.
* `Module.End.lieIdeal_classification_of_rank_eq_aleph0`: countable-dimensional specialization
  showing that family (2) collapses into family (3) when `Module.rank F V = Cardinal.aleph0`.
* `Module.End.bracket_finiteRankLieIdeal_ne_bot`,
  `Module.End.bracket_finiteRankLieIdeal_lt_rankLtLieIdeal`,
  `Module.End.scalarLieIdeal_ne_bot`, `Module.End.scalarLieIdeal_lt_scalarSup`,
  `Module.End.rankLtLieIdeal_lt_scalarSup`, `Module.End.scalarSup_ne_top`: strict lattice
  separations across all classified ideal families.
* `Module.End.not_finite_nat_finsupp_rat`, `Module.End.ringChar_rat_ne_two`,
  `Module.End.rank_nat_finsupp_rat`,
  `Module.End.exists_strictly_intermediate_familyThree_nat_finsupp_rat`,
  `Module.End.not_finite_uncountable_finsupp_rat`,
  `Module.End.aleph0_lt_rank_uncountable_finsupp_rat`,
  `Module.End.exists_uncountable_rankLtLieIdeal_chain`: concrete countable-dimensional
  (`ℕ →₀ ℚ`) and uncountable-dimensional (`(ℕ → Bool) →₀ ℚ`) intended-domain witnesses.
* `LieIdeal.exists_abelian_not_subset_center_zmod_two`: characteristic-`2` sharpness witness for
  Herstein's abelian Lie ideal lemma on `Matrix (Fin 2) (Fin 2) (ZMod 2)`.

## Source correspondence

* `main.tex`:
  * Introduction, Theorem 1 (lines 95–108) and proof (lines 294–311) —
    `Module.End.lieIdeal_classification`, `Module.End.lieIdeal_classification_iff`,
    `Module.End.forall_lie_mem_iff_classification`.
  * Section 1, countable-dimensional remark (line 313) —
    `Module.End.lieIdeal_classification_of_rank_eq_aleph0`.
  * Section 1, Lemma 2 (lines 136–138, characteristic $\neq 2$ sharpness) —
    `LieIdeal.exists_abelian_not_subset_center_zmod_two`.
-/

public section

universe u v

namespace Papers.arxiv_2112_02431

namespace Module.End

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. One-dimensional extension dichotomies -/

section ExtensionDichotomies

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- Any Lie ideal `U` contained in `Module.End.scalarLieIdeal F V` equals `⊥` or
`scalarLieIdeal F V`. -/
theorem lieIdeal_eq_bot_or_eq_scalarLieIdeal_of_le {U : LieIdeal F (Module.End F V)}
    (hU : U ≤ scalarLieIdeal F V) :
    U = ⊥ ∨ U = scalarLieIdeal F V := by
  by_cases hbot : U = ⊥
  · exact Or.inl hbot
  · right
    refine le_antisymm hU ?_
    have ⟨u, huU, hu0⟩ : ∃ u ∈ U, u ≠ 0 := by
      by_contra! hall
      exact hbot (eq_bot_iff.mpr fun x hx ↦ (LieSubmodule.mem_bot _).mpr (hall x hx))
    obtain ⟨c, rfl⟩ := mem_scalarLieIdeal_iff.mp (hU huU)
    have hc : c ≠ 0 := fun hc0 ↦ hu0 (by simp [hc0])
    have h1 : (1 : Module.End F V) ∈ U := by
      have hinv := U.smul_mem c⁻¹ huU
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hinv
    intro x hx
    obtain ⟨d, rfl⟩ := mem_scalarLieIdeal_iff.mp hx
    exact U.smul_mem d h1

/-- Any Lie ideal `U` sandwiched between `rankLtLieIdeal F V α hα` and
`scalarLieIdeal F V ⊔ rankLtLieIdeal F V α hα` equals `rankLtLieIdeal F V α hα` or
`scalarLieIdeal F V ⊔ rankLtLieIdeal F V α hα`. -/
theorem lieIdeal_eq_or_eq_scalarSup_of_rankLt_le {α : Cardinal.{v}} (hα : Cardinal.aleph0 ≤ α)
    {U : LieIdeal F (Module.End F V)} (hlo : rankLtLieIdeal F V α hα ≤ U)
    (hhi : U ≤ scalarLieIdeal F V ⊔ rankLtLieIdeal F V α hα) :
    U = rankLtLieIdeal F V α hα ∨ U = scalarLieIdeal F V ⊔ rankLtLieIdeal F V α hα := by
  by_cases hle : U ≤ rankLtLieIdeal F V α hα
  · exact Or.inl (le_antisymm hle hlo)
  · right
    refine le_antisymm hhi (sup_le ?_ hlo)
    obtain ⟨u, huU, hu_not⟩ : ∃ u ∈ U, u ∉ rankLtLieIdeal F V α hα := by
      by_contra! hall
      exact hle hall
    have hu_sup : u ∈ (scalarLieIdeal F V).toSubmodule ⊔
        (rankLtLieIdeal F V α hα).toSubmodule := by
      rw [← LieSubmodule.sup_toSubmodule]
      exact hhi huU
    obtain ⟨s, hs, φ, hφ, rfl⟩ := Submodule.mem_sup.mp hu_sup
    obtain ⟨c, rfl⟩ := mem_scalarLieIdeal_iff.mp hs
    have hc : c ≠ 0 := by
      intro hc0
      apply hu_not
      simpa [hc0] using hφ
    have hc1 : c • (1 : Module.End F V) ∈ U := by
      have hsub : (c • (1 : Module.End F V) + φ) - φ ∈ U := U.sub_mem huU (hlo hφ)
      simpa using hsub
    have h1 : (1 : Module.End F V) ∈ U := by
      have hinv := U.smul_mem c⁻¹ hc1
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hinv
    intro x hx
    obtain ⟨d, rfl⟩ := mem_scalarLieIdeal_iff.mp hx
    exact U.smul_mem d h1

end ExtensionDichotomies

/-! ### 2. Main classification theorem -/

section Classification

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

private lemma nontrivial_of_not_finite_cls (hinf : ¬ Module.Finite F V) : Nontrivial V := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact hinf inferInstance

private lemma quotient_lieIdeal_le_scalarSup (hinf : ¬ Module.Finite F V)
    (hchar : ringChar F ≠ 2) {α : Cardinal.{v}} (hα : Cardinal.aleph0 ≤ α)
    (hαV : α ≤ Module.rank F V) {U : LieIdeal F (Module.End F V)}
    (hUU : ⁅U, U⁆ ≤ rankLtLieIdeal F V α hα) :
    U ≤ scalarLieIdeal F V ⊔ rankLtLieIdeal F V α hα := by
  let I : TwoSidedIdeal (Module.End F V) := rankLtIdeal F V α hα
  let B := Module.End F V ⧸ I
  let π := TwoSidedIdeal.Quotient.mk I
  let πₐ : Module.End F V →ₐ[F] B := Ideal.Quotient.mkₐ F I.asIdeal
  have hπ_smul : ∀ (c : F) (x : Module.End F V), π (c • x) = c • π x := fun c x ↦ by
    rw [← TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk,
      ← TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk]
    exact map_smul πₐ c x
  let Q : LieIdeal F B :=
    { carrier := π '' (U : Set (Module.End F V))
      zero_mem' := ⟨0, U.zero_mem, map_zero π⟩
      add_mem' := by
        rintro _ _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩
        exact ⟨u₁ + u₂, U.add_mem hu₁ hu₂, map_add π u₁ u₂⟩
      smul_mem' := by
        rintro c _ ⟨u, hu, rfl⟩
        exact ⟨c • u, U.smul_mem c hu, hπ_smul c u⟩
      lie_mem := by
        rintro y _ ⟨u, hu, rfl⟩
        obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I y
        refine ⟨⁅a, u⁆, U.lie_mem hu, ?_⟩
        change π (a * u - u * a) = π a * π u - π u * π a
        rw [map_sub, map_mul, map_mul] }
  have hQQ : ⁅Q, Q⁆ = ⊥ := by
    rw [eq_bot_iff, LieSubmodule.lie_le_iff]
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩
    rw [LieSubmodule.mem_bot]
    have hlie : ⁅π u₁, π u₂⁆ = π ⁅u₁, u₂⁆ := by
      change π u₁ * π u₂ - π u₂ * π u₁ = π (u₁ * u₂ - u₂ * u₁)
      rw [map_sub, map_mul, map_mul]
    have hmemI : ⁅u₁, u₂⁆ ∈ I :=
      mem_rankLtIdeal_iff.mpr (mem_rankLtLieIdeal_iff.mp (hUU (LieSubmodule.lie_mem_lie hu₁ hu₂)))
    rw [hlie, TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr hmemI]
  have hprime : IsPrimeRing B := isPrimeRing_quotient_rankLtIdeal hinf hα hαV
  have hQ_center : (Q : Set B) ⊆ Subring.center B :=
    @LieIdeal.le_center_of_bracket_eq_bot F B _ _ _ hprime hchar Q hQQ
  intro u hu
  have hpu_center : π u ∈ Subring.center B := hQ_center ⟨u, hu, rfl⟩
  obtain ⟨c, hpc⟩ := (mem_center_quotient_rankLtIdeal_iff hinf hα hαV (π u)).mp hpu_center
  have hdiff_mem : u - c • (1 : Module.End F V) ∈ I := TwoSidedIdeal.Quotient.eq.mp hpc
  have hdiff_lie : u - c • (1 : Module.End F V) ∈ rankLtLieIdeal F V α hα :=
    mem_rankLtLieIdeal_iff.mpr (mem_rankLtIdeal_iff.mp hdiff_mem)
  have hu_eq : u = c • (1 : Module.End F V) + (u - c • (1 : Module.End F V)) :=
    (add_sub_cancel (c • (1 : Module.End F V)) u).symm
  rw [hu_eq]
  exact add_mem
    (LieSubmodule.mem_sup_left (mem_scalarLieIdeal_iff.mpr ⟨c, rfl⟩))
    (LieSubmodule.mem_sup_right hdiff_lie)

/-- **Classification of Lie ideals of $\mathfrak{gl}(V)$**: for an infinite-dimensional vector
space `V` over a field `F` of characteristic `≠ 2`, every Lie ideal
`U : LieIdeal F (Module.End F V)` belongs to one of the following three families:
1. `⊥`, `scalarLieIdeal F V`, or `⊤`;
2. `rankLtLieIdeal F V α hα` or `scalarLieIdeal F V ⊔ rankLtLieIdeal F V α hα` for some cardinal
   `ℵ₀ ≤ α ≤ Module.rank F V`;
3. an intermediate Lie ideal satisfying
   `⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆ ≤ U` and
   `U ≤ scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl`. -/
theorem lieIdeal_classification (hinf : ¬ Module.Finite F V) (hchar : ringChar F ≠ 2)
    (U : LieIdeal F (Module.End F V)) :
    (U = ⊥ ∨ U = scalarLieIdeal F V ∨ U = ⊤) ∨
      (∃ (α : Cardinal.{v}) (hα : Cardinal.aleph0 ≤ α),
        α ≤ Module.rank F V ∧
        (U = rankLtLieIdeal F V α hα ∨ U = scalarLieIdeal F V ⊔ rankLtLieIdeal F V α hα)) ∨
      (⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆ ≤ U ∧
        U ≤ scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl) := by
  by_cases htop : U = ⊤
  · exact Or.inl (Or.inr (Or.inr htop))
  let J : TwoSidedIdeal (Module.End F V) := TwoSidedIdeal.span (↑⁅U, U⁆ : Set (Module.End F V))
  rcases twoSidedIdeal_eq_bot_or_eq_rankLtIdeal_or_eq_top hinf J with
    hJ_bot | ⟨α, hα, hαV, hJ_eq⟩ | hJ_top
  · have hUU : ⁅U, U⁆ = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      rw [LieSubmodule.mem_bot]
      have hzJ : z ∈ J := TwoSidedIdeal.subset_span hz
      rwa [hJ_bot, TwoSidedIdeal.mem_bot] at hzJ
    have : Nontrivial V := nontrivial_of_not_finite_cls hinf
    have hU_center : (U : Set (Module.End F V)) ⊆ Subring.center (Module.End F V) :=
      LieIdeal.le_center_of_bracket_eq_bot hchar U hUU
    have hU_le : U ≤ scalarLieIdeal F V := by
      intro u hu
      change u ∈ (scalarLieIdeal F V : Set (Module.End F V))
      rw [scalarLieIdeal_eq_center]
      exact hU_center hu
    rcases lieIdeal_eq_bot_or_eq_scalarLieIdeal_of_le hU_le with rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
  · have hJ_lie : TwoSidedIdeal.toLieIdeal F J = rankLtLieIdeal F V α hα := by
      rw [rankLtLieIdeal_def, hJ_eq]
    have hlo : ⁅rankLtLieIdeal F V α hα, ⊤⁆ ≤ U := by
      rw [← hJ_lie]
      exact LieIdeal.bracket_twoSidedIdealSpan_bracket_le U
    have hUU_le : ⁅U, U⁆ ≤ rankLtLieIdeal F V α hα := by
      intro z hz
      rw [rankLtLieIdeal_def, TwoSidedIdeal.mem_toLieIdeal_iff, ← hJ_eq]
      exact TwoSidedIdeal.subset_span hz
    have hhi : U ≤ scalarLieIdeal F V ⊔ rankLtLieIdeal F V α hα :=
      quotient_lieIdeal_le_scalarSup hinf hchar hα hαV hUU_le
    rcases eq_or_lt_of_le hα with rfl | hα_gt
    · exact Or.inr (Or.inr ⟨hlo, hhi⟩)
    · have hself : ⁅rankLtLieIdeal F V α hα, ⊤⁆ = rankLtLieIdeal F V α hα :=
        bracket_rankLtLieIdeal_top_eq_self hinf hα_gt
      rw [hself] at hlo
      rcases lieIdeal_eq_or_eq_scalarSup_of_rankLt_le hα hlo hhi with h1 | h2
      · exact Or.inr (Or.inl ⟨α, hα, hαV, Or.inl h1⟩)
      · exact Or.inr (Or.inl ⟨α, hα, hαV, Or.inr h2⟩)
  · exfalso
    have htop_le : (⊤ : LieIdeal F (Module.End F V)) ≤ U := by
      calc
        (⊤ : LieIdeal F (Module.End F V)) = ⁅⊤, ⊤⁆ := (lie_top_top_eq_top hinf).symm
        _ = ⁅TwoSidedIdeal.toLieIdeal F J, ⊤⁆ := by rw [hJ_top, TwoSidedIdeal.toLieIdeal_top]
        _ ≤ U := LieIdeal.bracket_twoSidedIdealSpan_bracket_le U
    exact htop (top_le_iff.mp htop_le)

/-- Complete necessary-and-sufficient characterization of `F`-submodules of `Module.End F V` that
arise as Lie ideals of $\mathfrak{gl}(V)$ when `V` is infinite-dimensional and `ringChar F ≠ 2`. -/
theorem lieIdeal_classification_iff (hinf : ¬ Module.Finite F V) (hchar : ringChar F ≠ 2)
    (W : Submodule F (Module.End F V)) :
    (∃ U : LieIdeal F (Module.End F V), U.toSubmodule = W) ↔
      (W = ⊥ ∨ W = (scalarLieIdeal F V).toSubmodule ∨ W = ⊤) ∨
        (∃ (α : Cardinal.{v}) (hα : Cardinal.aleph0 ≤ α),
          α ≤ Module.rank F V ∧
          (W = (rankLtLieIdeal F V α hα).toSubmodule ∨
            W = (scalarLieIdeal F V ⊔ rankLtLieIdeal F V α hα).toSubmodule)) ∨
        ((⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆ :
            LieIdeal F (Module.End F V)).toSubmodule ≤ W ∧
          W ≤ (scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl :
            LieIdeal F (Module.End F V)).toSubmodule) := by
  constructor
  · rintro ⟨U, rfl⟩
    rcases lieIdeal_classification hinf hchar U with
      (rfl | rfl | rfl) | ⟨α, hα, hαV, rfl | rfl⟩ | ⟨hlo, hhi⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inl ⟨α, hα, hαV, Or.inl rfl⟩)
    · exact Or.inr (Or.inl ⟨α, hα, hαV, Or.inr rfl⟩)
    · exact Or.inr (Or.inr ⟨hlo, hhi⟩)
  · rintro ((rfl | rfl | rfl) | ⟨α, hα, _, rfl | rfl⟩ | ⟨hlo, hhi⟩)
    · exact ⟨⊥, rfl⟩
    · exact ⟨scalarLieIdeal F V, rfl⟩
    · exact ⟨⊤, rfl⟩
    · exact ⟨rankLtLieIdeal F V α hα, rfl⟩
    · exact ⟨scalarLieIdeal F V ⊔ rankLtLieIdeal F V α hα, rfl⟩
    · exact ⟨lieIdealOfBetweenBracketAndScalarSup W hlo hhi,
        toSubmodule_lieIdealOfBetweenBracketAndScalarSup W hlo hhi⟩

/-- An `F`-subspace `W : Submodule F (Module.End F V)` is closed under Lie brackets with
`Module.End F V` (`∀ x, ∀ w ∈ W, ⁅x, w⁆ ∈ W`) if and only if it belongs to one of the three
classification families. -/
theorem forall_lie_mem_iff_classification (hinf : ¬ Module.Finite F V) (hchar : ringChar F ≠ 2)
    (W : Submodule F (Module.End F V)) :
    (∀ x : Module.End F V, ∀ w ∈ W, ⁅x, w⁆ ∈ W) ↔
      (W = ⊥ ∨ W = (scalarLieIdeal F V).toSubmodule ∨ W = ⊤) ∨
        (∃ (α : Cardinal.{v}) (hα : Cardinal.aleph0 ≤ α),
          α ≤ Module.rank F V ∧
          (W = (rankLtLieIdeal F V α hα).toSubmodule ∨
            W = (scalarLieIdeal F V ⊔ rankLtLieIdeal F V α hα).toSubmodule)) ∨
        ((⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆ :
            LieIdeal F (Module.End F V)).toSubmodule ≤ W ∧
          W ≤ (scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl :
            LieIdeal F (Module.End F V)).toSubmodule) := by
  rw [← lieIdeal_classification_iff hinf hchar W]
  refine ⟨fun hW ↦ ⟨{ W with lie_mem := fun {x w} hw ↦ hW x w hw }, rfl⟩, ?_⟩
  rintro ⟨U, rfl⟩ x w hw
  exact U.lie_mem hw

/-- **Countable-dimensional specialization**: when `Module.rank F V = ℵ₀` and `ringChar F ≠ 2`,
every Lie ideal `U : LieIdeal F (Module.End F V)` is `⊥`, `scalarLieIdeal F V`, `⊤`, or a
subspace sandwiched between `⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆` and
`scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl`. -/
theorem lieIdeal_classification_of_rank_eq_aleph0 (hrank : Module.rank F V = Cardinal.aleph0)
    (hchar : ringChar F ≠ 2) (U : LieIdeal F (Module.End F V)) :
    (U = ⊥ ∨ U = scalarLieIdeal F V ∨ U = ⊤) ∨
      (⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆ ≤ U ∧
        U ≤ scalarLieIdeal F V ⊔ rankLtLieIdeal F V Cardinal.aleph0 le_rfl) := by
  have hinf : ¬ Module.Finite F V := by
    rw [← Module.rank_lt_aleph0_iff, hrank]
    exact lt_irrefl _
  rcases lieIdeal_classification hinf hchar U with
    h1 | ⟨α, hα, hαV, h2⟩ | h3
  · exact Or.inl h1
  · have hα_eq : α = Cardinal.aleph0 := le_antisymm (hrank ▸ hαV) hα
    subst hα_eq
    refine Or.inr ?_
    rcases h2 with rfl | rfl
    · exact ⟨LieSubmodule.lie_le_left _ _, le_sup_right⟩
    · exact ⟨(LieSubmodule.lie_le_left _ _).trans le_sup_right, le_rfl⟩
  · exact Or.inr h3

end Classification

/-! ### 3. Strict lattice separations across ideal families -/

section LatticeSeparations

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- For an infinite-dimensional vector space `V`, the finite-rank commutator ideal
`⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆` is nonzero (`≠ ⊥`). -/
theorem bracket_finiteRankLieIdeal_ne_bot (hinf : ¬ Module.Finite F V) :
    (⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆ : LieIdeal F (Module.End F V)) ≠ ⊥ := by
  have : Nontrivial V := nontrivial_of_not_finite_cls hinf
  have h2_le : (2 : Cardinal.{v}) ≤ Module.rank F V := by
    have hinf_rank : Cardinal.aleph0 ≤ Module.rank F V := by
      rwa [← not_lt, Module.rank_lt_aleph0_iff]
    exact (Cardinal.ofNat_lt_aleph0.le).trans hinf_rank
  obtain ⟨s, hs_card, hs_indep⟩ := le_rank_iff_exists_linearIndependent.mp h2_le
  have h1lt : (1 : Cardinal.{v}) < Cardinal.mk s := by
    rw [hs_card]
    exact_mod_cast Nat.one_lt_two
  have : Nontrivial s := Cardinal.one_lt_iff_nontrivial.mp h1lt
  obtain ⟨⟨v₀, hv₀s⟩, ⟨v₁, hv₁s⟩, hne⟩ := exists_pair_ne s
  have hv₀₁ : v₀ ≠ v₁ := fun h ↦ hne (Subtype.ext h)
  let b := Module.Basis.extend hs_indep
  let i₀ : hs_indep.extend (Set.subset_univ s) :=
    ⟨v₀, hs_indep.subset_extend (Set.subset_univ s) hv₀s⟩
  let i₁ : hs_indep.extend (Set.subset_univ s) :=
    ⟨v₁, hs_indep.subset_extend (Set.subset_univ s) hv₁s⟩
  have hi_ne : i₀ ≠ i₁ := fun h ↦ hv₀₁ (congrArg Subtype.val h)
  let T : Module.End F V := (LinearMap.toSpanSingleton F V v₀).comp (b.coord i₁)
  have hT_mem : T ∈ finiteRankSubmodule F V := rankOne_mem_finiteRankSubmodule (b.coord i₁) v₀
  have hT_tr : finiteRankTrace F V ⟨T, hT_mem⟩ = 0 := by
    rw [finiteRankTrace_rankOne]
    have hv₀_b : v₀ = b i₀ := (Module.Basis.extend_apply_self hs_indep i₀).symm
    rw [hv₀_b, Module.Basis.coord_apply, Module.Basis.repr_self]
    exact Finsupp.single_eq_of_ne hi_ne.symm
  have hT_br : T ∈ (⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆ : LieIdeal F (Module.End F V)) :=
    (mem_bracket_finiteRankLieIdeal_iff_trace_eq_zero hT_mem).mpr hT_tr
  have hT_ne : T ≠ 0 := by
    intro hT0
    have h1 : T v₁ = v₀ := by
      have hv₁_b : v₁ = b i₁ := (Module.Basis.extend_apply_self hs_indep i₁).symm
      change (b.coord i₁ v₁) • v₀ = v₀
      rw [hv₁_b, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]
    rw [hT0, LinearMap.zero_apply] at h1
    exact hs_indep.ne_zero hv₀s h1.symm
  intro hbot
  rw [hbot, LieSubmodule.mem_bot] at hT_br
  exact hT_ne hT_br

/-- For an infinite-dimensional vector space `V`, `⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆`
is strictly contained in `rankLtLieIdeal F V Cardinal.aleph0 le_rfl`. -/
theorem bracket_finiteRankLieIdeal_lt_rankLtLieIdeal (hinf : ¬ Module.Finite F V) :
    ⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆ <
      rankLtLieIdeal F V Cardinal.aleph0 le_rfl := by
  have : Nontrivial V := nontrivial_of_not_finite_cls hinf
  refine lt_of_le_of_ne (LieSubmodule.lie_le_left _ _) fun heq ↦ ?_
  have hfin := finrank_quotient_bracket_finiteRankLieIdeal (F := F) (V := V)
  have htop : (⁅rankLtLieIdeal F V Cardinal.aleph0 le_rfl, ⊤⁆ :
      LieIdeal F (Module.End F V)).toSubmodule.comap
        (rankLtLieIdeal F V Cardinal.aleph0 le_rfl).toSubmodule.subtype = ⊤ := by
    rw [heq, eq_top_iff]
    intro x _
    exact x.2
  rw [htop] at hfin
  have : Subsingleton ((rankLtLieIdeal F V Cardinal.aleph0 le_rfl).toSubmodule ⧸
      (⊤ : Submodule F (rankLtLieIdeal F V Cardinal.aleph0 le_rfl).toSubmodule)) :=
    Submodule.Quotient.subsingleton_iff.mpr rfl
  rw [Module.finrank_zero_of_subsingleton] at hfin
  exact one_ne_zero hfin.symm

/-- For a nontrivial vector space `V`, `scalarLieIdeal F V ≠ ⊥`. -/
theorem scalarLieIdeal_ne_bot [Nontrivial V] : scalarLieIdeal F V ≠ ⊥ := by
  intro hbot
  have h1 : (1 : Module.End F V) ∈ (⊥ : LieIdeal F (Module.End F V)) :=
    hbot ▸ mem_scalarLieIdeal_iff.mpr ⟨1, (one_smul F (1 : Module.End F V)).symm⟩
  rw [LieSubmodule.mem_bot] at h1
  exact one_ne_zero h1

/-- Whenever `α ≤ Module.rank F V`,
`scalarLieIdeal F V < scalarLieIdeal F V ⊔ rankLtLieIdeal F V α hα`. -/
theorem scalarLieIdeal_lt_scalarSup {α : Cardinal.{v}} (hα : Cardinal.aleph0 ≤ α)
    (hαV : α ≤ Module.rank F V) :
    scalarLieIdeal F V < scalarLieIdeal F V ⊔ rankLtLieIdeal F V α hα := by
  have hV_nt : Nontrivial V := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hsub
    have h0 : Module.rank F V = 0 := rank_subsingleton' F V
    have hle : Cardinal.aleph0 ≤ (0 : Cardinal.{v}) := h0 ▸ hα.trans hαV
    exact Cardinal.aleph0_pos.not_ge hle
  refine lt_of_le_of_ne le_sup_left fun heq ↦ ?_
  have hle : rankLtLieIdeal F V α hα ≤ scalarLieIdeal F V := le_sup_right.trans heq.symm.le
  have hdisj := disjoint_scalarLieIdeal_rankLtLieIdeal (F := F) (V := V) hα hαV
  have hbot : rankLtLieIdeal F V α hα = ⊥ :=
    eq_bot_iff.mpr fun x hx ↦ hdisj.le_bot (x := x) ⟨hle hx, hx⟩
  have hne := rankLtIdeal_ne_bot F V hα
  have heq' : TwoSidedIdeal.toLieIdeal F (rankLtIdeal F V α hα) =
      TwoSidedIdeal.toLieIdeal F (⊥ : TwoSidedIdeal (Module.End F V)) := by
    rw [← rankLtLieIdeal_def, TwoSidedIdeal.toLieIdeal_bot, hbot]
  exact hne ((TwoSidedIdeal.toLieIdeal_inj (R := F)).mp heq')

/-- Whenever `α ≤ Module.rank F V`,
`rankLtLieIdeal F V α hα < scalarLieIdeal F V ⊔ rankLtLieIdeal F V α hα`. -/
theorem rankLtLieIdeal_lt_scalarSup {α : Cardinal.{v}} (hα : Cardinal.aleph0 ≤ α)
    (hαV : α ≤ Module.rank F V) :
    rankLtLieIdeal F V α hα < scalarLieIdeal F V ⊔ rankLtLieIdeal F V α hα := by
  have hV_nt : Nontrivial V := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hsub
    have h0 : Module.rank F V = 0 := rank_subsingleton' F V
    have hle : Cardinal.aleph0 ≤ (0 : Cardinal.{v}) := h0 ▸ hα.trans hαV
    exact Cardinal.aleph0_pos.not_ge hle
  refine lt_of_le_of_ne le_sup_right fun heq ↦ ?_
  have hle : scalarLieIdeal F V ≤ rankLtLieIdeal F V α hα := le_sup_left.trans heq.symm.le
  have hdisj := disjoint_scalarLieIdeal_rankLtLieIdeal (F := F) (V := V) hα hαV
  have hbot : scalarLieIdeal F V = ⊥ :=
    eq_bot_iff.mpr fun x hx ↦ hdisj.le_bot (x := x) ⟨hx, hle hx⟩
  exact scalarLieIdeal_ne_bot hbot

/-- Whenever `ℵ₀ ≤ α ≤ Module.rank F V`, `scalarLieIdeal F V ⊔ rankLtLieIdeal F V α hα ≠ ⊤`. -/
theorem scalarSup_ne_top {α : Cardinal.{v}} (hα : Cardinal.aleph0 ≤ α)
    (hαV : α ≤ Module.rank F V) :
    scalarLieIdeal F V ⊔ rankLtLieIdeal F V α hα ≠ ⊤ := by
  classical
  intro htop
  have h2α : α + α = α := Cardinal.add_eq_self hα
  obtain ⟨s, hs_card, hs_indep⟩ := le_rank_iff_exists_linearIndependent.mp hαV
  have hmk : Cardinal.mk (Sum s s) = Cardinal.mk s := by
    rw [Cardinal.mk_sum, hs_card, Cardinal.lift_id, h2α]
  obtain ⟨e⟩ := Cardinal.eq.mp hmk
  let S₁ : Set s := Set.range (fun a : s ↦ e (Sum.inl a))
  let S₂ : Set s := Set.range (fun a : s ↦ e (Sum.inr a))
  let s₁ : Set V := (fun x : s ↦ (x : V)) '' S₁
  let s₂ : Set V := (fun x : s ↦ (x : V)) '' S₂
  let W₁ : Submodule F V := Submodule.span F s₁
  let W₂ : Submodule F V := Submodule.span F s₂
  have hdisj_S : Disjoint S₁ S₂ := by
    rw [Set.disjoint_iff]
    rintro x ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hinj := e.injective (ha.trans hb.symm)
    cases hinj
  have hdisj_W : Disjoint W₁ W₂ := hs_indep.disjoint_span_image hdisj_S
  have hrank₁ : Module.rank F W₁ = α := by
    have hs₁_sub : s₁ ⊆ s := by
      rintro _ ⟨x, _, rfl⟩
      exact x.2
    rw [show W₁ = Submodule.span F s₁ from rfl, rank_span_set (hs_indep.mono hs₁_sub),
      Cardinal.mk_image_eq Subtype.val_injective,
      show S₁ = Set.range (fun a : s ↦ e (Sum.inl a)) from rfl,
      Cardinal.mk_range_eq (fun a : s ↦ e (Sum.inl a)) (e.injective.comp Sum.inl_injective),
      hs_card]
  have hrank₂ : Module.rank F W₂ = α := by
    have hs₂_sub : s₂ ⊆ s := by
      rintro _ ⟨x, _, rfl⟩
      exact x.2
    rw [show W₂ = Submodule.span F s₂ from rfl, rank_span_set (hs_indep.mono hs₂_sub),
      Cardinal.mk_image_eq Subtype.val_injective,
      show S₂ = Set.range (fun a : s ↦ e (Sum.inr a)) from rfl,
      Cardinal.mk_range_eq (fun a : s ↦ e (Sum.inr a)) (e.injective.comp Sum.inr_injective),
      hs_card]
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (W₁ ⊔ W₂)
  have hcompl : IsCompl W₁ (W₂ ⊔ C) := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hx₁ hx₂C
      obtain ⟨w₂, hw₂, c, hc, rfl⟩ := Submodule.mem_sup.mp hx₂C
      have hc_in : c ∈ W₁ ⊔ W₂ := by
        have hsub : (w₂ + c) - w₂ = c := add_sub_cancel_left w₂ c
        rw [← hsub]
        exact (W₁ ⊔ W₂).sub_mem (Submodule.mem_sup_left hx₁) (Submodule.mem_sup_right hw₂)
      have hc0 : c = 0 := Submodule.disjoint_def.mp hC.disjoint c hc_in hc
      rw [hc0, add_zero] at hx₁ ⊢
      exact Submodule.disjoint_def.mp hdisj_W w₂ hx₁ hw₂
    · rw [codisjoint_iff, ← sup_assoc, hC.sup_eq_top]
  let p : Module.End F V := W₁.projection (W₂ ⊔ C) hcompl
  have hp_mem : p ∈ (scalarLieIdeal F V ⊔ rankLtLieIdeal F V α hα : LieIdeal F (Module.End F V)) :=
    by rw [htop]; trivial
  rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.sup_toSubmodule] at hp_mem
  obtain ⟨u, hu, φ, hφ, hup⟩ := Submodule.mem_sup.mp hp_mem
  obtain ⟨c, rfl⟩ := mem_scalarLieIdeal_iff.mp hu
  have hφ_rank : Module.rank F (LinearMap.range φ) < α := mem_rankLtLieIdeal_iff.mp hφ
  by_cases hc : c = 0
  · have hp_eq : p = φ := by simpa [hc] using hup.symm
    have hW₁_le : W₁ ≤ LinearMap.range φ := by
      intro w hw
      refine ⟨w, ?_⟩
      rw [← hp_eq]
      exact Submodule.projection_apply_of_mem_left hcompl hw
    have hlt : α < α := by
      calc
        α = Module.rank F W₁ := hrank₁.symm
        _ ≤ Module.rank F (LinearMap.range φ) := Submodule.rank_mono hW₁_le
        _ < α := hφ_rank
    exact hlt.false
  · have hW₂_le : W₂ ≤ LinearMap.range φ := by
      intro w hw
      refine ⟨(-c)⁻¹ • w, ?_⟩
      have hpw : p w = 0 :=
        Submodule.projection_apply_of_mem_right hcompl (Submodule.mem_sup_left hw)
      have hφw : φ w = -(c • w) := by
        have h0 : c • w + φ w = 0 := by
          have := LinearMap.congr_fun hup w
          simpa [hpw, LinearMap.add_apply, LinearMap.smul_apply] using this
        exact eq_neg_of_add_eq_zero_right h0
      rw [map_smul, hφw, smul_neg, inv_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hc,
        one_smul]
    have hlt : α < α := by
      calc
        α = Module.rank F W₂ := hrank₂.symm
        _ ≤ Module.rank F (LinearMap.range φ) := Submodule.rank_mono hW₂_le
        _ < α := hφ_rank
    exact hlt.false

end LatticeSeparations

/-! ### 4. Intended-domain witnesses and characteristic-2 sharpness -/

section Witnesses

/-- `ℕ →₀ ℚ` is infinite-dimensional over `ℚ`. -/
theorem not_finite_nat_finsupp_rat : ¬ Module.Finite ℚ (ℕ →₀ ℚ) := by
  rw [Module.finite_finsupp_self_iff]
  rintro (hsub | hfin)
  · exact not_subsingleton ℚ hsub
  · exact not_finite ℕ

/-- `ℚ` has characteristic `≠ 2`. -/
theorem ringChar_rat_ne_two : ringChar ℚ ≠ 2 := by
  rw [ringChar.eq_zero]
  decide

/-- The `ℚ`-rank of `ℕ →₀ ℚ` equals `ℵ₀`. -/
theorem rank_nat_finsupp_rat : Module.rank ℚ (ℕ →₀ ℚ) = Cardinal.aleph0 := by
  rw [rank_finsupp_self, Cardinal.mk_nat, Cardinal.lift_aleph0]

/-- Concrete intended-domain witness on `ℕ →₀ ℚ` over `ℚ`: there exists a Lie ideal `U` in
family (3) (`⁅I_{ℵ₀}, ⊤⁆ ≤ U ≤ scalarLieIdeal ⊔ I_{ℵ₀}`) that is strictly intermediate and
distinct from `⊥`, `scalarLieIdeal`, `⊤`, `I_{ℵ₀}`, `scalarLieIdeal ⊔ I_{ℵ₀}`, and
`⁅I_{ℵ₀}, ⊤⁆`, while `infinite_familyThree_of_infinite` yields infinitely many such ideals. -/
theorem exists_strictly_intermediate_familyThree_nat_finsupp_rat :
    ∃ U : LieIdeal ℚ (Module.End ℚ (ℕ →₀ ℚ)),
      ⁅rankLtLieIdeal ℚ (ℕ →₀ ℚ) Cardinal.aleph0 le_rfl, ⊤⁆ < U ∧
      U < scalarLieIdeal ℚ (ℕ →₀ ℚ) ⊔ rankLtLieIdeal ℚ (ℕ →₀ ℚ) Cardinal.aleph0 le_rfl ∧
      U ≠ ⊥ ∧
      U ≠ scalarLieIdeal ℚ (ℕ →₀ ℚ) ∧
      U ≠ ⊤ ∧
      U ≠ rankLtLieIdeal ℚ (ℕ →₀ ℚ) Cardinal.aleph0 le_rfl := by
  let V := ℕ →₀ ℚ
  have hinf : ¬ Module.Finite ℚ V := not_finite_nat_finsupp_rat
  let e₀₀ : Module.End ℚ V :=
    (LinearMap.toSpanSingleton ℚ V (Finsupp.single 0 (1 : ℚ))).comp (Finsupp.lapply (R := ℚ) 0)
  have he₀₀_fin : e₀₀ ∈ finiteRankSubmodule ℚ V :=
    rankOne_mem_finiteRankSubmodule (Finsupp.lapply (R := ℚ) 0) (Finsupp.single 0 (1 : ℚ))
  have he₀₀_tr : finiteRankTrace ℚ V ⟨e₀₀, he₀₀_fin⟩ = 1 := by
    rw [finiteRankTrace_rankOne]
    exact Finsupp.single_eq_same
  let x₀ : Module.End ℚ V := (1 : Module.End ℚ V) + e₀₀
  let B : LieIdeal ℚ (Module.End ℚ V) := ⁅rankLtLieIdeal ℚ V Cardinal.aleph0 le_rfl, ⊤⁆
  let M : LieIdeal ℚ (Module.End ℚ V) :=
    scalarLieIdeal ℚ V ⊔ rankLtLieIdeal ℚ V Cardinal.aleph0 le_rfl
  let W : Submodule ℚ (Module.End ℚ V) := (ℚ ∙ x₀) ⊔ B.toSubmodule
  have hlo : B.toSubmodule ≤ W := le_sup_right
  have hx₀_M : x₀ ∈ M.toSubmodule := by
    rw [LieSubmodule.sup_toSubmodule]
    refine Submodule.add_mem_sup (mem_scalarLieIdeal_iff.mpr ⟨1, (one_smul ℚ 1).symm⟩) ?_
    rw [LieSubmodule.mem_toSubmodule, ← LieSubmodule.mem_toSubmodule,
      rankLtLieIdeal_aleph0_toSubmodule_eq_finiteRankSubmodule]
    exact he₀₀_fin
  have hB_le_M : B.toSubmodule ≤ M.toSubmodule := by
    change B ≤ M
    exact (LieSubmodule.lie_le_left _ _).trans le_sup_right
  have hhi : W ≤ M.toSubmodule :=
    sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx₀_M)) hB_le_M
  let U : LieIdeal ℚ (Module.End ℚ V) := lieIdealOfBetweenBracketAndScalarSup W hlo hhi
  have hB_le_U : B ≤ U := by
    rw [← LieSubmodule.toSubmodule_le_toSubmodule,
      toSubmodule_lieIdealOfBetweenBracketAndScalarSup]
    exact hlo
  have hU_le_M : U ≤ M := by
    rw [← LieSubmodule.toSubmodule_le_toSubmodule,
      toSubmodule_lieIdealOfBetweenBracketAndScalarSup]
    exact hhi
  have hU_mem : ∀ y, y ∈ U ↔ y ∈ W := fun y ↦ mem_lieIdealOfBetweenBracketAndScalarSup_iff
  let f := scalarSupFiniteRankToProd hinf
  have hfx₀ : f ⟨x₀, hx₀_M⟩ = (1, 1) := by
    have hx₀_M' : (1 : ℚ) • (1 : Module.End ℚ V) +
        (⟨e₀₀, he₀₀_fin⟩ : finiteRankSubmodule ℚ V).1 ∈ M.toSubmodule := by
      simpa [x₀] using hx₀_M
    have hx₀_eq : (⟨x₀, hx₀_M⟩ : M.toSubmodule) =
        ⟨(1 : ℚ) • (1 : Module.End ℚ V) + (⟨e₀₀, he₀₀_fin⟩ : finiteRankSubmodule ℚ V).1,
          hx₀_M'⟩ := by
      apply Subtype.ext
      simp [x₀]
    rw [hx₀_eq]
    change scalarSupFiniteRankToProd hinf _ = (1, 1)
    rw [scalarSupFiniteRankToProd_apply_add, he₀₀_tr]
  have hfB : ∀ b (hb : b ∈ B.toSubmodule), f ⟨b, hB_le_M hb⟩ = 0 := by
    intro b hb
    rw [← LinearMap.mem_ker, ker_scalarSupFiniteRankToProd_eq hinf]
    exact hb
  have hdiag : ∀ y (hy : y ∈ U), (f ⟨y, hU_le_M hy⟩).1 = (f ⟨y, hU_le_M hy⟩).2 := by
    intro y hy
    have hyW : y ∈ W := (hU_mem y).mp hy
    obtain ⟨s, hs, b, hb, rfl⟩ := Submodule.mem_sup.mp hyW
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hs
    have hsplit : (⟨c • x₀ + b, hU_le_M hy⟩ : M.toSubmodule) =
        c • (⟨x₀, hx₀_M⟩ : M.toSubmodule) + ⟨b, hB_le_M hb⟩ := by
      apply Subtype.ext
      rfl
    rw [hsplit, map_add, map_smul, hfB b hb, add_zero, hfx₀]
    simp
  have hx₀_U : x₀ ∈ U :=
    (hU_mem x₀).mpr (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x₀))
  have hx₀_not_B : x₀ ∉ B := by
    intro hx₀B
    have h0 := hfB x₀ hx₀B
    rw [hfx₀] at h0
    exact one_ne_zero (congrArg Prod.fst h0)
  have h1_M : (1 : Module.End ℚ V) ∈ M.toSubmodule :=
    LieSubmodule.mem_sup_left (mem_scalarLieIdeal_iff.mpr ⟨1, (one_smul ℚ 1).symm⟩)
  have h1_not_U : (1 : Module.End ℚ V) ∉ U := by
    intro h1U
    have hd := hdiag 1 h1U
    have hf1 : f ⟨(1 : Module.End ℚ V), h1_M⟩ = (1, 0) := by
      have h1_M' : (1 : ℚ) • (1 : Module.End ℚ V) +
          (0 : finiteRankSubmodule ℚ V).1 ∈ M.toSubmodule := by
        simpa using h1_M
      have h1_eq : (⟨(1 : Module.End ℚ V), h1_M⟩ : M.toSubmodule) =
          ⟨(1 : ℚ) • (1 : Module.End ℚ V) + (0 : finiteRankSubmodule ℚ V).1, h1_M'⟩ := by
        apply Subtype.ext
        simp
      rw [h1_eq]
      change scalarSupFiniteRankToProd hinf _ = (1, 0)
      rw [scalarSupFiniteRankToProd_apply_add, map_zero]
    rw [hf1] at hd
    exact one_ne_zero hd
  have hx₀_ne0 : x₀ ≠ 0 := by
    intro hx0
    have h0 : (⟨x₀, hx₀_M⟩ : M.toSubmodule) = 0 := Subtype.ext hx0
    have hf0 : f ⟨x₀, hx₀_M⟩ = 0 := by rw [h0, map_zero]
    rw [hfx₀] at hf0
    exact one_ne_zero (congrArg Prod.fst hf0)
  have hx₀_not_I : x₀ ∉ rankLtLieIdeal ℚ V Cardinal.aleph0 le_rfl := by
    intro hx₀I
    have he₀₀_I : e₀₀ ∈ rankLtLieIdeal ℚ V Cardinal.aleph0 le_rfl := by
      rw [← LieSubmodule.mem_toSubmodule, rankLtLieIdeal_aleph0_toSubmodule_eq_finiteRankSubmodule]
      exact he₀₀_fin
    have h1_I : (1 : Module.End ℚ V) ∈ rankLtLieIdeal ℚ V Cardinal.aleph0 le_rfl := by
      have hsub : x₀ - e₀₀ ∈ rankLtLieIdeal ℚ V Cardinal.aleph0 le_rfl := sub_mem hx₀I he₀₀_I
      simpa [x₀] using hsub
    have h1_S : (1 : Module.End ℚ V) ∈ scalarLieIdeal ℚ V :=
      mem_scalarLieIdeal_iff.mpr ⟨1, (one_smul ℚ 1).symm⟩
    have hdisj := disjoint_scalarLieIdeal_rankLtLieIdeal (F := ℚ) (V := V) le_rfl
      (by rw [rank_nat_finsupp_rat])
    have h1_bot : (1 : Module.End ℚ V) ∈ (⊥ : LieIdeal ℚ (Module.End ℚ V)) :=
      hdisj.le_bot ⟨h1_S, h1_I⟩
    exact one_ne_zero ((LieSubmodule.mem_bot _).mp h1_bot)
  have hB_lt_U : B < U := lt_of_le_of_ne hB_le_U fun h ↦ hx₀_not_B (h ▸ hx₀_U)
  have hU_lt_M : U < M := lt_of_le_of_ne hU_le_M fun h ↦ h1_not_U (h.symm ▸ h1_M)
  refine ⟨U, hB_lt_U, hU_lt_M, ?_, ?_, ?_, ?_⟩
  · intro hbot
    exact hx₀_ne0 ((LieSubmodule.mem_bot _).mp (hbot ▸ hx₀_U))
  · intro hS
    exact h1_not_U (hS.symm ▸ mem_scalarLieIdeal_iff.mpr ⟨1, (one_smul ℚ 1).symm⟩)
  · intro hT
    exact h1_not_U (hT.symm ▸ LieSubmodule.mem_top _)
  · intro hI
    exact hx₀_not_I (hI ▸ hx₀_U)

/-- `(ℕ → Bool) →₀ ℚ` is infinite-dimensional over `ℚ`. -/
theorem not_finite_uncountable_finsupp_rat : ¬ Module.Finite ℚ ((ℕ → Bool) →₀ ℚ) := by
  rw [Module.finite_finsupp_self_iff]
  rintro (hsub | hfin)
  · exact not_subsingleton ℚ hsub
  · exact not_finite (ℕ → Bool)

/-- The `ℚ`-rank of `(ℕ → Bool) →₀ ℚ` is strictly greater than `ℵ₀`. -/
theorem aleph0_lt_rank_uncountable_finsupp_rat :
    Cardinal.aleph0 < Module.rank ℚ ((ℕ → Bool) →₀ ℚ) := by
  rw [rank_finsupp_self, Cardinal.lift_id, Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat,
    Cardinal.lift_id, Cardinal.lift_id]
  exact Cardinal.cantor Cardinal.aleph0

/-- Concrete uncountable-dimensional witness on `(ℕ → Bool) →₀ ℚ` over `ℚ`: for
`α = Module.rank ℚ ((ℕ → Bool) →₀ ℚ) > ℵ₀`, `rankLtLieIdeal` yields a strictly ascending proper
ideal chain `I_{ℵ₀} < I_α < scalarLieIdeal ⊔ I_α < ⊤` where `⁅I_α, I_α⁆ = I_α`. -/
theorem exists_uncountable_rankLtLieIdeal_chain :
    let V := (ℕ → Bool) →₀ ℚ
    let α : Cardinal.{0} := Module.rank ℚ V
    ∃ hα : Cardinal.aleph0 < α,
      rankLtLieIdeal ℚ V Cardinal.aleph0 le_rfl < rankLtLieIdeal ℚ V α hα.le ∧
      rankLtLieIdeal ℚ V α hα.le < scalarLieIdeal ℚ V ⊔ rankLtLieIdeal ℚ V α hα.le ∧
      scalarLieIdeal ℚ V ⊔ rankLtLieIdeal ℚ V α hα.le < ⊤ ∧
      ⁅rankLtLieIdeal ℚ V α hα.le, rankLtLieIdeal ℚ V α hα.le⁆ =
        rankLtLieIdeal ℚ V α hα.le := by
  intro V α
  have hα : Cardinal.aleph0 < α := aleph0_lt_rank_uncountable_finsupp_rat
  refine ⟨hα, rankLtLieIdeal_strictMono le_rfl hα le_rfl,
    rankLtLieIdeal_lt_scalarSup hα.le le_rfl, ?_,
    bracket_rankLtLieIdeal_self_eq_self not_finite_uncountable_finsupp_rat hα⟩
  exact lt_top_iff_ne_top.mpr (scalarSup_ne_top hα.le le_rfl)

end Witnesses

end Module.End

namespace LieIdeal

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Characteristic-2 sharpness witness for Herstein's abelian Lie ideal lemma**:
`Matrix (Fin 2) (Fin 2) (ZMod 2)` is a simple (hence prime) unital `ZMod 2`-algebra of
characteristic `2`, and its bisymmetric matrices form an abelian Lie ideal (`⁅U, U⁆ = ⊥`) that is
not contained in `Subring.center (Matrix (Fin 2) (Fin 2) (ZMod 2))`. -/
theorem exists_abelian_not_subset_center_zmod_two :
    IsPrimeRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
      ringChar (ZMod 2) = 2 ∧
      ∃ U : LieIdeal (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)),
        ⁅U, U⁆ = ⊥ ∧
        ¬ ((U : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) ⊆
          Subring.center (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  refine ⟨inferInstance, ZMod.ringChar_zmod_n 2, ?_⟩
  let S : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod 2)) := Matrix.charTwoBisymmetricSubgroup
  let U : LieIdeal (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    { carrier := (S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)))
      zero_mem' := S.zero_mem
      add_mem' := fun ha hb ↦ S.add_mem ha hb
      smul_mem' := fun c {x} hx ↦ by
        fin_cases c
        · change (0 : ZMod 2) • x ∈ S
          rw [zero_smul]
          exact S.zero_mem
        · change (1 : ZMod 2) • x ∈ S
          rw [one_smul]
          exact hx
      lie_mem := fun {x y} hy ↦ Matrix.charTwoBisymmetricSubgroup_isLieIdeal.lie_mem_right x hy }
  refine ⟨U, ?_, Matrix.not_charTwoBisymmetricSubgroup_subset_center⟩
  rw [eq_bot_iff, LieSubmodule.lie_le_iff]
  intro A hA B hB
  rw [LieSubmodule.mem_bot]
  have hA' : A 0 0 = A 1 1 ∧ A 0 1 = A 1 0 :=
    Matrix.mem_charTwoBisymmetricSubgroup_iff.mp hA
  have hB' : B 0 0 = B 1 1 ∧ B 0 1 = B 1 0 :=
    Matrix.mem_charTwoBisymmetricSubgroup_iff.mp hB
  change A * B - B * A = 0
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.zero_apply]
    rw [hA'.2, hB'.2]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.isValue, Matrix.zero_apply]
    rw [hA'.1, hA'.2, hB'.1, hB'.2]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.isValue, Matrix.zero_apply]
    rw [hA'.1, hB'.1]
    ring
  · simp only [Fin.mk_one, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.zero_apply]
    rw [hA'.2, hB'.2]
    ring

end LieIdeal

end Papers.arxiv_2112_02431
