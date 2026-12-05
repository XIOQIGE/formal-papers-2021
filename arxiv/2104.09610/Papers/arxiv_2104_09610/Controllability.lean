module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Balisacan, Monique Chyba, Corey
   Shanbrom, George Wilkens, "Geometric methods for efficient planar swimming of copepod
   nauplii", arXiv:2104.09610 (v1), https://arxiv.org/abs/2104.09610, DOI:
   https://doi.org/10.3390/mi12060706. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SubRiemannian.ChowRashevsky
public import Papers.arxiv_2104_09610.LieBrackets

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Singular Strata, Small Growth Vectors, and Global Controllability

This module formalizes the singular locus decomposition, small growth vector classification, and
global Chow–Rashevskii controllability of the two-legged planar copepod microswimmer from
Section 3.1 of `arXiv:2104.09610v1`.

## Main declarations
- `Papers.arxiv_2104_09610.singularSetS1`, `Papers.arxiv_2104_09610.singularSetS2`,
  `Papers.arxiv_2104_09610.singularSet`, `Papers.arxiv_2104_09610.regularSet`: the singular
  strata `S₁` (`θ₁ - θ₂ = 2πn ± 2 arctan 2`) and `S₂` (`θ₁ - θ₂ = 2πn`), their union `S`, and the
  open dense regular locus `Sᶜ`.
- `Papers.arxiv_2104_09610.mem_singularSetS1_iff`,
  `Papers.arxiv_2104_09610.mem_singularSetS2_iff`,
  `Papers.arxiv_2104_09610.mem_singularSet_iff_det_eq_zero`: trigonometric and `5 × 5`
  determinant characterizations of `S₁`, `S₂`, and `S`.
- `Papers.arxiv_2104_09610.copepodDistribution`,
  `Papers.arxiv_2104_09610.copepodBracketFiltration`,
  `Papers.arxiv_2104_09610.copepod_small_growth_vector`: the rank-2 control distribution
  `D = span{F₁, F₂}`, its Lie bracket filtration, and Theorem 3.3 proving
  small growth vectors `(2, 3, 5)` on `regularSet`, `(2, 3, 4, 5)` on `singularSetS1`, and
  `(2, 2, 3, 4, 5)` on `singularSetS2`.
- `Papers.arxiv_2104_09610.copepodFamily`,
  `Papers.arxiv_2104_09610.isBracketGeneratingFamily_copepodFamily`,
  `Papers.arxiv_2104_09610.isBracketGenerating_copepodDistribution`,
  `Papers.arxiv_2104_09610.copepod_controllable_smoothHorizontal`,
  `Papers.arxiv_2104_09610.copepod_controllable_flowReachable`,
  `Papers.arxiv_2104_09610.copepod_degree_of_nonholonomy`: Corollary 3.4 establishing global
  Chow–Rashevskii controllability on `EuclideanSpace ℝ (Fin 5)` and degree of non-holonomy `3`,
  `4`, and `5` across the three strata.

## Source correspondence
- `copepod_draft_v.arxiv.afterreviews.tex`: Section 3.1 (`\label{section-controllability}`,
  Corollary 3.4).

## Formalization Notes
None.
-/

namespace Papers.arxiv_2104_09610

open Real Matrix Set
open scoped ContDiff Manifold

@[expose] public section

/-! ### Singular strata `S₁`, `S₂`, `S`, and regular locus -/

/-- The first singular stratum `S₁`, where the relative leg angle `ψ = θ₁ - θ₂` satisfies
`ψ = 2πn ± 2 arctan 2` for some `n : ℤ`. -/
def singularSetS1 : Set (EuclideanSpace ℝ (Fin 5)) :=
  {q | ∃ n : ℤ,
    q 3 - q 4 = 2 * Real.pi * n + 2 * Real.arctan 2 ∨
      q 3 - q 4 = 2 * Real.pi * n - 2 * Real.arctan 2}

/-- Definitional unfolding of `singularSetS1`. -/
lemma singularSetS1_def :
    singularSetS1 =
      {q : EuclideanSpace ℝ (Fin 5) | ∃ n : ℤ,
        q 3 - q 4 = 2 * Real.pi * n + 2 * Real.arctan 2 ∨
          q 3 - q 4 = 2 * Real.pi * n - 2 * Real.arctan 2} :=
  rfl

/-- Membership characterization for `singularSetS1`. -/
@[simp]
lemma mem_singularSetS1 (q : EuclideanSpace ℝ (Fin 5)) :
    q ∈ singularSetS1 ↔
      ∃ n : ℤ,
        q 3 - q 4 = 2 * Real.pi * n + 2 * Real.arctan 2 ∨
          q 3 - q 4 = 2 * Real.pi * n - 2 * Real.arctan 2 :=
  Iff.rfl

/-- The second singular stratum `S₂`, where the relative leg angle `ψ = θ₁ - θ₂` is an integer
multiple of `2π`. -/
def singularSetS2 : Set (EuclideanSpace ℝ (Fin 5)) :=
  {q | ∃ n : ℤ, q 3 - q 4 = 2 * Real.pi * n}

/-- Definitional unfolding of `singularSetS2`. -/
lemma singularSetS2_def :
    singularSetS2 =
      {q : EuclideanSpace ℝ (Fin 5) | ∃ n : ℤ, q 3 - q 4 = 2 * Real.pi * n} :=
  rfl

/-- Membership characterization for `singularSetS2`. -/
@[simp]
lemma mem_singularSetS2 (q : EuclideanSpace ℝ (Fin 5)) :
    q ∈ singularSetS2 ↔ ∃ n : ℤ, q 3 - q 4 = 2 * Real.pi * n :=
  Iff.rfl

/-- The singular locus `S = S₁ ∪ S₂` of the two-legged copepod distribution. -/
def singularSet : Set (EuclideanSpace ℝ (Fin 5)) :=
  singularSetS1 ∪ singularSetS2

/-- Definitional unfolding of `singularSet`. -/
lemma singularSet_def : singularSet = singularSetS1 ∪ singularSetS2 := rfl

/-- Membership characterization for `singularSet`. -/
@[simp]
lemma mem_singularSet (q : EuclideanSpace ℝ (Fin 5)) :
    q ∈ singularSet ↔ q ∈ singularSetS1 ∨ q ∈ singularSetS2 :=
  Iff.rfl

/-- The regular locus `Sᶜ` of the two-legged copepod distribution. -/
def regularSet : Set (EuclideanSpace ℝ (Fin 5)) :=
  singularSetᶜ

/-- Definitional unfolding of `regularSet`. -/
lemma regularSet_def : regularSet = singularSetᶜ := rfl

/-- Membership characterization for `regularSet`. -/
@[simp]
lemma mem_regularSet (q : EuclideanSpace ℝ (Fin 5)) :
    q ∈ regularSet ↔ q ∉ singularSet :=
  Iff.rfl

private lemma cos_sq_arctan_two : Real.cos (Real.arctan 2) ^ 2 = 1 / 5 := by
  rw [Real.cos_arctan]
  have h5 : (0 : ℝ) ≤ 1 + (2 : ℝ) ^ 2 := by norm_num
  rw [div_pow, one_pow, Real.sq_sqrt h5]
  norm_num

/-- Trigonometric characterization of `singularSetS1`: `q ∈ S₁` if and only if
`cos²((θ₁ - θ₂) / 2) = 1 / 5`. -/
theorem mem_singularSetS1_iff (q : EuclideanSpace ℝ (Fin 5)) :
    q ∈ singularSetS1 ↔ Real.cos ((q 3 - q 4) / 2) ^ 2 = 1 / 5 := by
  set ψ := q 3 - q 4
  set α := Real.arctan 2
  have hα : Real.cos α ^ 2 = 1 / 5 := cos_sq_arctan_two
  constructor
  · rintro ⟨n, hn | hn⟩
    · have hhalf : ψ / 2 = Real.pi * n + α := by linarith
      rw [hhalf]
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hper : Real.pi * ((k + k : ℤ) : ℝ) + α = α + (k : ℝ) * (2 * Real.pi) := by
          push_cast; ring
        rw [hper, Real.cos_add_int_mul_two_pi, hα]
      · have hper :
            Real.pi * ((2 * k + 1 : ℤ) : ℝ) + α =
              (α + Real.pi) + (k : ℝ) * (2 * Real.pi) := by
          push_cast; ring
        rw [hper, Real.cos_add_int_mul_two_pi, Real.cos_add_pi, neg_sq, hα]
    · have hhalf : ψ / 2 = Real.pi * n - α := by linarith
      rw [hhalf]
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hper : Real.pi * ((k + k : ℤ) : ℝ) - α = -α + (k : ℝ) * (2 * Real.pi) := by
          push_cast; ring
        rw [hper, Real.cos_add_int_mul_two_pi, Real.cos_neg, hα]
      · have hper :
            Real.pi * ((2 * k + 1 : ℤ) : ℝ) - α =
              (-α + Real.pi) + (k : ℝ) * (2 * Real.pi) := by
          push_cast; ring
        rw [hper, Real.cos_add_int_mul_two_pi, Real.cos_add_pi, Real.cos_neg, neg_sq, hα]
  · intro hcos2
    have hsq : Real.cos (ψ / 2) ^ 2 = Real.cos α ^ 2 := hcos2.trans hα.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hpos
      · refine ⟨-(2 * k), Or.inl ?_⟩
        push_cast; linarith
      · refine ⟨2 * k, Or.inr ?_⟩
        push_cast; linarith
    · have hcos_pi : Real.cos (ψ / 2) = Real.cos (α + Real.pi) := by
        rw [Real.cos_add_pi, hneg]
      obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hcos_pi
      · refine ⟨1 - 2 * k, Or.inl ?_⟩
        push_cast; linarith
      · refine ⟨2 * k - 1, Or.inr ?_⟩
        push_cast; linarith

/-- Trigonometric characterization of `singularSetS2`: `q ∈ S₂` if and only if
`sin((θ₁ - θ₂) / 2) = 0`. -/
theorem mem_singularSetS2_iff (q : EuclideanSpace ℝ (Fin 5)) :
    q ∈ singularSetS2 ↔ Real.sin ((q 3 - q 4) / 2) = 0 := by
  rw [mem_singularSetS2, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    linarith
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    linarith

/-- Determinant characterization of `singularSet`: `q ∈ S` if and only if the `5 × 5` frame
determinant of `(F₁, F₂, F₃, F₄, F₅)` vanishes at `q`. -/
theorem mem_singularSet_iff_det_eq_zero (q : EuclideanSpace ℝ (Fin 5)) :
    q ∈ singularSet ↔
      frameDet5 (copepodF1 q) (copepodF2 q) (copepodF3 q) (copepodF4 q) (copepodF5 q) = 0 := by
  rw [mem_singularSet, mem_singularSetS1_iff, mem_singularSetS2_iff,
    frameDet5_F1_F2_F3_F4_F5_eq_zero_iff, or_comm]

/-- The singular strata `S₁` and `S₂` are disjoint. -/
theorem disjoint_singularSetS1_singularSetS2 : Disjoint singularSetS1 singularSetS2 := by
  rw [Set.disjoint_left]
  intro q hS1 hS2
  rw [mem_singularSetS1_iff] at hS1
  rw [mem_singularSetS2_iff] at hS2
  have h1 := Real.sin_sq_add_cos_sq ((q 3 - q 4) / 2)
  rw [hS2, hS1] at h1
  norm_num at h1

/-- The singular locus `S = S₁ ∪ S₂` is closed in `EuclideanSpace ℝ (Fin 5)`. -/
theorem isClosed_singularSet : IsClosed singularSet := by
  have heq :
      singularSet =
        {q : EuclideanSpace ℝ (Fin 5) | Real.cos ((q 3 - q 4) / 2) ^ 2 = 1 / 5} ∪
          {q : EuclideanSpace ℝ (Fin 5) | Real.sin ((q 3 - q 4) / 2) = 0} := by
    ext q
    exact (mem_singularSet q).trans
      (or_congr (mem_singularSetS1_iff q) (mem_singularSetS2_iff q))
  rw [heq]
  have hp3 : Continuous (fun q : EuclideanSpace ℝ (Fin 5) ↦ q 3) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5)).continuous
  have hp4 : Continuous (fun q : EuclideanSpace ℝ (Fin 5) ↦ q 4) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).continuous
  have hhalf : Continuous (fun q : EuclideanSpace ℝ (Fin 5) ↦ (q 3 - q 4) / 2) :=
    (hp3.sub hp4).div_const 2
  have hcos : Continuous (fun q : EuclideanSpace ℝ (Fin 5) ↦ Real.cos ((q 3 - q 4) / 2) ^ 2) :=
    (Real.continuous_cos.comp hhalf).pow 2
  have hsin : Continuous (fun q : EuclideanSpace ℝ (Fin 5) ↦ Real.sin ((q 3 - q 4) / 2)) :=
    Real.continuous_sin.comp hhalf
  exact (isClosed_eq hcos continuous_const).union (isClosed_eq hsin continuous_const)

/-- The regular locus `Sᶜ` is open in `EuclideanSpace ℝ (Fin 5)`. -/
theorem isOpen_regularSet : IsOpen regularSet :=
  isClosed_singularSet.isOpen_compl

/-! ### Control distribution, Lie bracket filtration, and small growth vectors -/

/-- The rank-2 control distribution `D(q) = span{F₁(q), F₂(q)}` on `EuclideanSpace ℝ (Fin 5)`. -/
noncomputable def copepodDistribution (q : EuclideanSpace ℝ (Fin 5)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 5)) :=
  Submodule.span ℝ {copepodF1 q, copepodF2 q}

/-- Definitional unfolding of `copepodDistribution`. -/
lemma copepodDistribution_def (q : EuclideanSpace ℝ (Fin 5)) :
    copepodDistribution q = Submodule.span ℝ {copepodF1 q, copepodF2 q} :=
  rfl

/-- The Lie bracket filtration `D⁽ᵏ⁾(q)` of the two-legged copepod distribution `D`:
`D⁽⁰⁾ = ⊥`, `D⁽¹⁾ = span{F₁, F₂}`, `D⁽²⁾ = span{F₁, F₂, F₃}`,
`D⁽³⁾ = span{F₁, …, F₅}`, `D⁽⁴⁾ = span{F₁, …, F₉}`, and `D⁽ᵏ⁾ = span{F₁, …, F₁₀}` for `k ≥ 5`. -/
noncomputable def copepodBracketFiltration :
    ℕ → EuclideanSpace ℝ (Fin 5) → Submodule ℝ (EuclideanSpace ℝ (Fin 5))
  | 0, _ => ⊥
  | 1, q => Submodule.span ℝ {copepodF1 q, copepodF2 q}
  | 2, q => Submodule.span ℝ {copepodF1 q, copepodF2 q, copepodF3 q}
  | 3, q => Submodule.span ℝ {copepodF1 q, copepodF2 q, copepodF3 q, copepodF4 q, copepodF5 q}
  | 4, q =>
      Submodule.span ℝ
        {copepodF1 q, copepodF2 q, copepodF3 q, copepodF4 q, copepodF5 q,
          copepodF6 q, copepodF7 q, copepodF8 q, copepodF9 q}
  | _ + 5, q =>
      Submodule.span ℝ
        {copepodF1 q, copepodF2 q, copepodF3 q, copepodF4 q, copepodF5 q,
          copepodF6 q, copepodF7 q, copepodF8 q, copepodF9 q, copepodF10 q}

@[simp]
lemma copepodBracketFiltration_zero (q : EuclideanSpace ℝ (Fin 5)) :
    copepodBracketFiltration 0 q = ⊥ :=
  rfl

@[simp]
lemma copepodBracketFiltration_one (q : EuclideanSpace ℝ (Fin 5)) :
    copepodBracketFiltration 1 q = Submodule.span ℝ {copepodF1 q, copepodF2 q} :=
  rfl

@[simp]
lemma copepodBracketFiltration_two (q : EuclideanSpace ℝ (Fin 5)) :
    copepodBracketFiltration 2 q = Submodule.span ℝ {copepodF1 q, copepodF2 q, copepodF3 q} :=
  rfl

@[simp]
lemma copepodBracketFiltration_three (q : EuclideanSpace ℝ (Fin 5)) :
    copepodBracketFiltration 3 q =
      Submodule.span ℝ {copepodF1 q, copepodF2 q, copepodF3 q, copepodF4 q, copepodF5 q} :=
  rfl

@[simp]
lemma copepodBracketFiltration_four (q : EuclideanSpace ℝ (Fin 5)) :
    copepodBracketFiltration 4 q =
      Submodule.span ℝ
        {copepodF1 q, copepodF2 q, copepodF3 q, copepodF4 q, copepodF5 q,
          copepodF6 q, copepodF7 q, copepodF8 q, copepodF9 q} :=
  rfl

@[simp]
lemma copepodBracketFiltration_add_five (k : ℕ) (q : EuclideanSpace ℝ (Fin 5)) :
    copepodBracketFiltration (k + 5) q =
      Submodule.span ℝ
        {copepodF1 q, copepodF2 q, copepodF3 q, copepodF4 q, copepodF5 q,
          copepodF6 q, copepodF7 q, copepodF8 q, copepodF9 q, copepodF10 q} :=
  rfl

private lemma range_vecCons5 {α : Type*} (v₁ v₂ v₃ v₄ v₅ : α) :
    Set.range ![v₁, v₂, v₃, v₄, v₅] = {v₁, v₂, v₃, v₄, v₅} := by
  ext x
  simp only [mem_range, Fin.exists_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    IsEmpty.exists_iff, or_false, mem_insert_iff, mem_singleton_iff, eq_comm]

/-- Nonvanishing of `frameDet5 V₁ V₂ V₃ V₄ V₅` implies linear independence of `![V₁, …, V₅]`,
that their span is all of `EuclideanSpace ℝ (Fin 5)`, and that the span has `finrank = 5`. -/
theorem finrank_span_five_eq_five_of_frameDet5_ne_zero
    {V₁ V₂ V₃ V₄ V₅ : EuclideanSpace ℝ (Fin 5)}
    (hdet : frameDet5 V₁ V₂ V₃ V₄ V₅ ≠ 0) :
    LinearIndependent ℝ ![V₁, V₂, V₃, V₄, V₅] ∧
      Submodule.span ℝ {V₁, V₂, V₃, V₄, V₅} = ⊤ ∧
      Module.finrank ℝ (Submodule.span ℝ {V₁, V₂, V₃, V₄, V₅}) = 5 := by
  let A : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.of fun i j : Fin 5 ↦ (![V₁, V₂, V₃, V₄, V₅] j) i
  have hcols : LinearIndependent ℝ A.col := Matrix.linearIndependent_cols_of_det_ne_zero hdet
  have hcomp :
      (EuclideanSpace.equiv (Fin 5) ℝ).toLinearMap ∘ ![V₁, V₂, V₃, V₄, V₅] = A.col := by
    funext j i
    rfl
  have hli : LinearIndependent ℝ ![V₁, V₂, V₃, V₄, V₅] := by
    refine LinearIndependent.of_comp (EuclideanSpace.equiv (Fin 5) ℝ).toLinearMap ?_
    rwa [hcomp]
  have hfr : Module.finrank ℝ (Submodule.span ℝ {V₁, V₂, V₃, V₄, V₅}) = 5 := by
    rw [← range_vecCons5, finrank_span_eq_card hli, Fintype.card_fin]
  have htop : Submodule.span ℝ {V₁, V₂, V₃, V₄, V₅} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hfr, finrank_euclideanSpace_fin]
  exact ⟨hli, htop, hfr⟩

private lemma linearIndependent_F1_F2 (q : EuclideanSpace ℝ (Fin 5)) :
    LinearIndependent ℝ ![copepodF1 q, copepodF2 q] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h3 : (∑ i : Fin 2, g i • ![copepodF1 q, copepodF2 q] i) 3 = 0 := by rw [hg]; rfl
  have h4 : (∑ i : Fin 2, g i • ![copepodF1 q, copepodF2 q] i) 4 = 0 := by rw [hg]; rfl
  simp only [Fin.sum_univ_two, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, copepodF1_apply_three,
    copepodF1_apply_four, copepodF2_apply_three, copepodF2_apply_four, mul_one, mul_zero,
    add_zero, zero_add] at h3 h4
  intro i
  fin_cases i
  · exact h3
  · exact h4

private lemma finrank_span_two_eq_two {V₁ V₂ : EuclideanSpace ℝ (Fin 5)}
    (hli : LinearIndependent ℝ ![V₁, V₂]) :
    Module.finrank ℝ (Submodule.span ℝ {V₁, V₂}) = 2 := by
  have hr : Set.range ![V₁, V₂] = {V₁, V₂} := by
    ext x
    simp only [mem_range, Fin.exists_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      IsEmpty.exists_iff, or_false, mem_insert_iff, mem_singleton_iff, eq_comm]
  rw [← hr, finrank_span_eq_card hli, Fintype.card_fin]

private lemma finrank_span_three_eq_three {V₁ V₂ V₃ : EuclideanSpace ℝ (Fin 5)}
    (hli : LinearIndependent ℝ ![V₁, V₂, V₃]) :
    Module.finrank ℝ (Submodule.span ℝ {V₁, V₂, V₃}) = 3 := by
  have hr : Set.range ![V₁, V₂, V₃] = {V₁, V₂, V₃} := by
    ext x
    simp only [mem_range, Fin.exists_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      IsEmpty.exists_iff, or_false, mem_insert_iff, mem_singleton_iff, eq_comm]
  rw [← hr, finrank_span_eq_card hli, Fintype.card_fin]

private lemma finrank_span_four_eq_four {V₁ V₂ V₃ V₄ : EuclideanSpace ℝ (Fin 5)}
    (hli : LinearIndependent ℝ ![V₁, V₂, V₃, V₄]) :
    Module.finrank ℝ (Submodule.span ℝ {V₁, V₂, V₃, V₄}) = 4 := by
  have hr : Set.range ![V₁, V₂, V₃, V₄] = {V₁, V₂, V₃, V₄} := by
    ext x
    simp only [mem_range, Fin.exists_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      IsEmpty.exists_iff, or_false, mem_insert_iff, mem_singleton_iff, eq_comm]
  rw [← hr, finrank_span_eq_card hli, Fintype.card_fin]

private lemma li_sub3_of_li5 {V₁ V₂ V₃ V₄ V₅ : EuclideanSpace ℝ (Fin 5)}
    (hli : LinearIndependent ℝ ![V₁, V₂, V₃, V₄, V₅]) :
    LinearIndependent ℝ ![V₁, V₂, V₃] := by
  have hinj : Function.Injective (![0, 1, 2] : Fin 3 → Fin 5) := by decide
  have hcomp : (![V₁, V₂, V₃, V₄, V₅] ∘ ![0, 1, 2]) = ![V₁, V₂, V₃] := by
    ext i; fin_cases i <;> rfl
  rw [← hcomp]
  exact hli.comp _ hinj

private lemma li_sub4_of_li5 {V₁ V₂ V₃ V₄ V₅ : EuclideanSpace ℝ (Fin 5)}
    (hli : LinearIndependent ℝ ![V₁, V₂, V₃, V₄, V₅]) :
    LinearIndependent ℝ ![V₁, V₂, V₃, V₄] := by
  have hinj : Function.Injective (![0, 1, 2, 3] : Fin 4 → Fin 5) := by decide
  have hcomp : (![V₁, V₂, V₃, V₄, V₅] ∘ ![0, 1, 2, 3]) = ![V₁, V₂, V₃, V₄] := by
    ext i; fin_cases i <;> rfl
  rw [← hcomp]
  exact hli.comp _ hinj

private lemma span_insert_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (s : Set E) :
    Submodule.span ℝ (insert (0 : E) s) = Submodule.span ℝ s :=
  Submodule.span_insert_zero

private lemma span_insert_neg_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x : E} {s : Set E} (hx : x ∈ s) :
    Submodule.span ℝ (insert (-x) s) = Submodule.span ℝ s :=
  Submodule.span_insert_eq_span (Submodule.neg_mem _ (Submodule.subset_span hx))

private lemma finrank_filtration_one (q : EuclideanSpace ℝ (Fin 5)) :
    Module.finrank ℝ (copepodBracketFiltration 1 q) = 2 :=
  finrank_span_two_eq_two (linearIndependent_F1_F2 q)

private lemma regular_filtration_dims (q : EuclideanSpace ℝ (Fin 5)) (hq : q ∈ regularSet) :
    Module.finrank ℝ (copepodBracketFiltration 1 q) = 2 ∧
      Module.finrank ℝ (copepodBracketFiltration 2 q) = 3 ∧
      Module.finrank ℝ (copepodBracketFiltration 3 q) = 5 := by
  have hdet :
      frameDet5 (copepodF1 q) (copepodF2 q) (copepodF3 q) (copepodF4 q) (copepodF5 q) ≠ 0 := by
    intro h0
    exact hq ((mem_singularSet_iff_det_eq_zero q).mpr h0)
  obtain ⟨hli5, _, hfr5⟩ := finrank_span_five_eq_five_of_frameDet5_ne_zero hdet
  exact ⟨finrank_filtration_one q, finrank_span_three_eq_three (li_sub3_of_li5 hli5), hfr5⟩

private lemma S1_filtration_dims (q : EuclideanSpace ℝ (Fin 5)) (hq : q ∈ singularSetS1) :
    Module.finrank ℝ (copepodBracketFiltration 1 q) = 2 ∧
      Module.finrank ℝ (copepodBracketFiltration 2 q) = 3 ∧
      Module.finrank ℝ (copepodBracketFiltration 3 q) = 4 ∧
      Module.finrank ℝ (copepodBracketFiltration 4 q) = 5 := by
  have hS1 : Real.cos ((q 3 - q 4) / 2) ^ 2 = 1 / 5 := (mem_singularSetS1_iff q).mp hq
  have hdet := frameDet5_F1_F2_F3_F4_F6_ne_zero_of_S1 q hS1
  obtain ⟨hli5, htop5, _⟩ := finrank_span_five_eq_five_of_frameDet5_ne_zero hdet
  have hF5 : copepodF5 q = -copepodF4 q :=
    eq_neg_of_add_eq_zero_right (copepodF4_add_copepodF5_eq_zero_of_S1 q hS1)
  have hspan3 :
      copepodBracketFiltration 3 q =
        Submodule.span ℝ {copepodF1 q, copepodF2 q, copepodF3 q, copepodF4 q} := by
    rw [copepodBracketFiltration_three, hF5]
    have hset :
        ({copepodF1 q, copepodF2 q, copepodF3 q, copepodF4 q, -copepodF4 q} :
          Set (EuclideanSpace ℝ (Fin 5))) =
        insert (-copepodF4 q) {copepodF1 q, copepodF2 q, copepodF3 q, copepodF4 q} := by
      ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
    rw [hset]
    exact span_insert_neg_mem (by simp)
  have htop4 : copepodBracketFiltration 4 q = ⊤ := by
    apply top_unique
    calc (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 5))) =
          Submodule.span ℝ {copepodF1 q, copepodF2 q, copepodF3 q, copepodF4 q, copepodF6 q} :=
        htop5.symm
      _ ≤ copepodBracketFiltration 4 q := by
        rw [copepodBracketFiltration_four]
        apply Submodule.span_mono
        intro x hx
        simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢
        tauto
  refine ⟨finrank_filtration_one q, finrank_span_three_eq_three (li_sub3_of_li5 hli5), ?_, ?_⟩
  · rw [hspan3]
    exact finrank_span_four_eq_four (li_sub4_of_li5 hli5)
  · rw [htop4, finrank_top, finrank_euclideanSpace_fin]

private lemma S2_filtration_dims (q : EuclideanSpace ℝ (Fin 5)) (hq : q ∈ singularSetS2) :
    Module.finrank ℝ (copepodBracketFiltration 1 q) = 2 ∧
      Module.finrank ℝ (copepodBracketFiltration 2 q) = 2 ∧
      Module.finrank ℝ (copepodBracketFiltration 3 q) = 3 ∧
      Module.finrank ℝ (copepodBracketFiltration 4 q) = 4 ∧
      Module.finrank ℝ (copepodBracketFiltration 5 q) = 5 := by
  have hS2 : Real.sin ((q 3 - q 4) / 2) = 0 := (mem_singularSetS2_iff q).mp hq
  have hdet := frameDet5_F1_F2_F4_F6_F10_ne_zero_of_S2 q hS2
  obtain ⟨hli5, htop5, _⟩ := finrank_span_five_eq_five_of_frameDet5_ne_zero hdet
  have hF3 : copepodF3 q = 0 := copepodF3_eq_zero_of_S2 q hS2
  have hF5 : copepodF5 q = -copepodF4 q :=
    eq_neg_of_add_eq_zero_right (copepodF4_add_copepodF5_eq_zero_of_S2 q hS2)
  have hF7 : copepodF7 q = 0 := copepodF7_eq_zero_of_S2 q hS2
  have hF8 : copepodF8 q = 0 := copepodF8_eq_zero_of_S2 q hS2
  have hF9 : copepodF9 q = -copepodF6 q :=
    eq_neg_of_add_eq_zero_right (copepodF6_add_copepodF9_eq_zero_of_S2 q hS2)
  have hspan2 : copepodBracketFiltration 2 q = copepodBracketFiltration 1 q := by
    rw [copepodBracketFiltration_two, copepodBracketFiltration_one, hF3]
    have hset :
        ({copepodF1 q, copepodF2 q, (0 : EuclideanSpace ℝ (Fin 5))} :
          Set (EuclideanSpace ℝ (Fin 5))) =
        insert 0 {copepodF1 q, copepodF2 q} := by
      ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
    rw [hset]
    exact span_insert_zero _
  have hspan3 :
      copepodBracketFiltration 3 q =
        Submodule.span ℝ {copepodF1 q, copepodF2 q, copepodF4 q} := by
    rw [copepodBracketFiltration_three, hF3, hF5]
    have hset1 :
        ({copepodF1 q, copepodF2 q, (0 : EuclideanSpace ℝ (Fin 5)), copepodF4 q, -copepodF4 q} :
          Set (EuclideanSpace ℝ (Fin 5))) =
        insert 0 (insert (-copepodF4 q) {copepodF1 q, copepodF2 q, copepodF4 q}) := by
      ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
    rw [hset1, span_insert_zero]
    exact span_insert_neg_mem (by simp)
  have hspan4 :
      copepodBracketFiltration 4 q =
        Submodule.span ℝ {copepodF1 q, copepodF2 q, copepodF4 q, copepodF6 q} := by
    rw [copepodBracketFiltration_four, hF3, hF5, hF7, hF8, hF9]
    have hset1 :
        ({copepodF1 q, copepodF2 q, (0 : EuclideanSpace ℝ (Fin 5)), copepodF4 q, -copepodF4 q,
            copepodF6 q, 0, 0, -copepodF6 q} :
          Set (EuclideanSpace ℝ (Fin 5))) =
        insert 0
          (insert (-copepodF4 q)
            (insert (-copepodF6 q) {copepodF1 q, copepodF2 q, copepodF4 q, copepodF6 q})) := by
      ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
    rw [hset1, span_insert_zero, span_insert_neg_mem (by simp)]
    exact span_insert_neg_mem (by simp)
  have htop5' : copepodBracketFiltration 5 q = ⊤ := by
    apply top_unique
    calc (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 5))) =
          Submodule.span ℝ {copepodF1 q, copepodF2 q, copepodF4 q, copepodF6 q, copepodF10 q} :=
        htop5.symm
      _ ≤ copepodBracketFiltration (0 + 5) q := by
        rw [copepodBracketFiltration_add_five]
        apply Submodule.span_mono
        intro x hx
        simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢
        tauto
  refine ⟨finrank_filtration_one q, ?_, ?_, ?_, ?_⟩
  · rw [hspan2]; exact finrank_filtration_one q
  · rw [hspan3]; exact finrank_span_three_eq_three (li_sub3_of_li5 hli5)
  · rw [hspan4]; exact finrank_span_four_eq_four (li_sub4_of_li5 hli5)
  · rw [htop5', finrank_top, finrank_euclideanSpace_fin]

/-- Classification of the small growth vectors of the two-legged copepod control distribution:
- `(2, 3, 5)` at every regular point `q ∈ regularSet`,
- `(2, 3, 4, 5)` at every point `q ∈ singularSetS1`,
- `(2, 2, 3, 4, 5)` at every point `q ∈ singularSetS2`. -/
theorem copepod_small_growth_vector (q : EuclideanSpace ℝ (Fin 5)) :
    (q ∈ regularSet →
      Module.finrank ℝ (copepodBracketFiltration 1 q) = 2 ∧
        Module.finrank ℝ (copepodBracketFiltration 2 q) = 3 ∧
        Module.finrank ℝ (copepodBracketFiltration 3 q) = 5) ∧
    (q ∈ singularSetS1 →
      Module.finrank ℝ (copepodBracketFiltration 1 q) = 2 ∧
        Module.finrank ℝ (copepodBracketFiltration 2 q) = 3 ∧
        Module.finrank ℝ (copepodBracketFiltration 3 q) = 4 ∧
        Module.finrank ℝ (copepodBracketFiltration 4 q) = 5) ∧
    (q ∈ singularSetS2 →
      Module.finrank ℝ (copepodBracketFiltration 1 q) = 2 ∧
        Module.finrank ℝ (copepodBracketFiltration 2 q) = 2 ∧
        Module.finrank ℝ (copepodBracketFiltration 3 q) = 3 ∧
        Module.finrank ℝ (copepodBracketFiltration 4 q) = 4 ∧
        Module.finrank ℝ (copepodBracketFiltration 5 q) = 5) :=
  ⟨regular_filtration_dims q, S1_filtration_dims q, S2_filtration_dims q⟩

/-! ### Lie bracket generation, Chow–Rashevskii controllability, and degree of non-holonomy -/

/-- The pair `{F₁, F₂}` of control vector fields on `EuclideanSpace ℝ (Fin 5)`. -/
noncomputable def copepodFamily :
    Set (Π q : EuclideanSpace ℝ (Fin 5), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) q) :=
  {copepodF1, copepodF2}

/-- Definitional unfolding of `copepodFamily`. -/
lemma copepodFamily_def :
    copepodFamily =
      ({copepodF1, copepodF2} :
        Set (Π q : EuclideanSpace ℝ (Fin 5), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) q)) :=
  rfl

private lemma inBracketClosure_copepodF1 :
    Manifold.InBracketClosure 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) copepodFamily copepodF1 :=
  .of_mem (mem_insert _ _)

private lemma inBracketClosure_copepodF2 :
    Manifold.InBracketClosure 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) copepodFamily copepodF2 :=
  .of_mem (mem_insert_of_mem _ (mem_singleton _))

/-- `F₃ = [F₁, F₂]` belongs to the Lie bracket closure of `{F₁, F₂}`. -/
theorem inBracketClosure_copepodF3 :
    Manifold.InBracketClosure 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) copepodFamily copepodF3 := by
  rw [← copepodF3_eq_mlieBracket]
  exact .bracket inBracketClosure_copepodF1 inBracketClosure_copepodF2

/-- `F₄ = [F₁, F₃]` belongs to the Lie bracket closure of `{F₁, F₂}`. -/
theorem inBracketClosure_copepodF4 :
    Manifold.InBracketClosure 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) copepodFamily copepodF4 := by
  rw [← copepodF4_eq_mlieBracket]
  exact .bracket inBracketClosure_copepodF1 inBracketClosure_copepodF3

/-- `F₅ = [F₂, F₃]` belongs to the Lie bracket closure of `{F₁, F₂}`. -/
theorem inBracketClosure_copepodF5 :
    Manifold.InBracketClosure 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) copepodFamily copepodF5 := by
  rw [← copepodF5_eq_mlieBracket]
  exact .bracket inBracketClosure_copepodF2 inBracketClosure_copepodF3

/-- `F₆ = [F₁, F₄]` belongs to the Lie bracket closure of `{F₁, F₂}`. -/
theorem inBracketClosure_copepodF6 :
    Manifold.InBracketClosure 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) copepodFamily copepodF6 := by
  rw [← copepodF6_eq_mlieBracket]
  exact .bracket inBracketClosure_copepodF1 inBracketClosure_copepodF4

/-- `F₇ = [F₁, F₅]` belongs to the Lie bracket closure of `{F₁, F₂}`. -/
theorem inBracketClosure_copepodF7 :
    Manifold.InBracketClosure 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) copepodFamily copepodF7 := by
  rw [← copepodF7_eq_mlieBracket]
  exact .bracket inBracketClosure_copepodF1 inBracketClosure_copepodF5

/-- `F₈ = [F₂, F₄]` belongs to the Lie bracket closure of `{F₁, F₂}`. -/
theorem inBracketClosure_copepodF8 :
    Manifold.InBracketClosure 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) copepodFamily copepodF8 := by
  rw [← copepodF8_eq_mlieBracket]
  exact .bracket inBracketClosure_copepodF2 inBracketClosure_copepodF4

/-- `F₉ = [F₂, F₅]` belongs to the Lie bracket closure of `{F₁, F₂}`. -/
theorem inBracketClosure_copepodF9 :
    Manifold.InBracketClosure 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) copepodFamily copepodF9 := by
  rw [← copepodF9_eq_mlieBracket]
  exact .bracket inBracketClosure_copepodF2 inBracketClosure_copepodF5

/-- `F₁₀ = [F₁, F₆]` belongs to the Lie bracket closure of `{F₁, F₂}`. -/
theorem inBracketClosure_copepodF10 :
    Manifold.InBracketClosure 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) copepodFamily copepodF10 := by
  rw [← copepodF10_eq_mlieBracket]
  exact .bracket inBracketClosure_copepodF1 inBracketClosure_copepodF6

private lemma cmdiff_copepodF1 :
    let V : Π q : EuclideanSpace ℝ (Fin 5), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) q :=
      copepodF1
    CMDiff ∞ (T% V) := by
  let V : Π q : EuclideanSpace ℝ (Fin 5), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) q :=
    copepodF1
  exact (contMDiff_vectorSpace_iff_contDiff (V := V)).2 (contDiff_copepodF1.of_le le_top)

private lemma cmdiff_copepodF2 :
    let V : Π q : EuclideanSpace ℝ (Fin 5), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) q :=
      copepodF2
    CMDiff ∞ (T% V) := by
  let V : Π q : EuclideanSpace ℝ (Fin 5), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) q :=
    copepodF2
  exact (contMDiff_vectorSpace_iff_contDiff (V := V)).2 (contDiff_copepodF2.of_le le_top)

/-- The control family `{F₁, F₂}` of the two-legged copepod satisfies Hörmander's bracket-generating
rank condition at every point of `EuclideanSpace ℝ (Fin 5)`. -/
theorem isBracketGeneratingFamily_copepodFamily :
    Manifold.IsBracketGeneratingFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) copepodFamily := by
  intro q
  apply top_unique
  by_cases hreg : q ∈ regularSet
  · have hdet :
        frameDet5 (copepodF1 q) (copepodF2 q) (copepodF3 q) (copepodF4 q) (copepodF5 q) ≠ 0 :=
      fun h0 ↦ hreg ((mem_singularSet_iff_det_eq_zero q).mpr h0)
    obtain ⟨_, htop, _⟩ := finrank_span_five_eq_five_of_frameDet5_ne_zero hdet
    have hsub :
        Submodule.span ℝ {copepodF1 q, copepodF2 q, copepodF3 q, copepodF4 q, copepodF5 q} ≤
          Submodule.span ℝ
            {v | ∃ W, Manifold.InBracketClosure 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))
              copepodFamily W ∧ W q = v} := by
      apply Submodule.span_mono
      intro v hv
      simp only [mem_insert_iff, mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact ⟨copepodF1, inBracketClosure_copepodF1, rfl⟩
      · exact ⟨copepodF2, inBracketClosure_copepodF2, rfl⟩
      · exact ⟨copepodF3, inBracketClosure_copepodF3, rfl⟩
      · exact ⟨copepodF4, inBracketClosure_copepodF4, rfl⟩
      · exact ⟨copepodF5, inBracketClosure_copepodF5, rfl⟩
    rw [htop] at hsub
    exact hsub
  · rw [mem_regularSet, not_not, mem_singularSet] at hreg
    rcases hreg with hS1 | hS2
    · have hdet := frameDet5_F1_F2_F3_F4_F6_ne_zero_of_S1 q ((mem_singularSetS1_iff q).mp hS1)
      obtain ⟨_, htop, _⟩ := finrank_span_five_eq_five_of_frameDet5_ne_zero hdet
      have hsub :
          Submodule.span ℝ {copepodF1 q, copepodF2 q, copepodF3 q, copepodF4 q, copepodF6 q} ≤
            Submodule.span ℝ
              {v | ∃ W, Manifold.InBracketClosure 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))
                copepodFamily W ∧ W q = v} := by
        apply Submodule.span_mono
        intro v hv
        simp only [mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨copepodF1, inBracketClosure_copepodF1, rfl⟩
        · exact ⟨copepodF2, inBracketClosure_copepodF2, rfl⟩
        · exact ⟨copepodF3, inBracketClosure_copepodF3, rfl⟩
        · exact ⟨copepodF4, inBracketClosure_copepodF4, rfl⟩
        · exact ⟨copepodF6, inBracketClosure_copepodF6, rfl⟩
      rw [htop] at hsub
      exact hsub
    · have hdet := frameDet5_F1_F2_F4_F6_F10_ne_zero_of_S2 q ((mem_singularSetS2_iff q).mp hS2)
      obtain ⟨_, htop, _⟩ := finrank_span_five_eq_five_of_frameDet5_ne_zero hdet
      have hsub :
          Submodule.span ℝ {copepodF1 q, copepodF2 q, copepodF4 q, copepodF6 q, copepodF10 q} ≤
            Submodule.span ℝ
              {v | ∃ W, Manifold.InBracketClosure 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))
                copepodFamily W ∧ W q = v} := by
        apply Submodule.span_mono
        intro v hv
        simp only [mem_insert_iff, mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨copepodF1, inBracketClosure_copepodF1, rfl⟩
        · exact ⟨copepodF2, inBracketClosure_copepodF2, rfl⟩
        · exact ⟨copepodF4, inBracketClosure_copepodF4, rfl⟩
        · exact ⟨copepodF6, inBracketClosure_copepodF6, rfl⟩
        · exact ⟨copepodF10, inBracketClosure_copepodF10, rfl⟩
      rw [htop] at hsub
      exact hsub

/-- The rank-2 control distribution `D = span{F₁, F₂}` of the two-legged copepod is
bracket-generating everywhere on `EuclideanSpace ℝ (Fin 5)`. -/
theorem isBracketGenerating_copepodDistribution :
    Manifold.IsBracketGenerating 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) copepodDistribution := by
  refine Manifold.isBracketGenerating_of_subset ?_ isBracketGeneratingFamily_copepodFamily
  intro W hW
  rcases hW with rfl | rfl
  · refine ⟨cmdiff_copepodF1, fun q ↦ ?_⟩
    change copepodF1 q ∈ Submodule.span ℝ {copepodF1 q, copepodF2 q}
    exact Submodule.subset_span (mem_insert _ _)
  · refine ⟨cmdiff_copepodF2, fun q ↦ ?_⟩
    change copepodF2 q ∈ Submodule.span ℝ {copepodF1 q, copepodF2 q}
    exact Submodule.subset_span (mem_insert_of_mem _ (mem_singleton _))

/-- Global smooth horizontal controllability of the two-legged copepod: any target state `q₁`
is reachable from any initial state `q₀` by a globally smooth horizontal curve of `D`. -/
theorem copepod_controllable_smoothHorizontal (q₀ q₁ : EuclideanSpace ℝ (Fin 5)) :
    q₁ ∈ Manifold.smoothHorizontalOrbit 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) copepodDistribution q₀ := by
  rw [Manifold.chow_rashevsky_smoothHorizontalOrbit isBracketGenerating_copepodDistribution q₀]
  exact mem_univ q₁

/-- Global flow reachability of the two-legged copepod: any target state `q₁` is reachable from
any initial state `q₀` by finitely many flow steps along `{F₁, F₂}`. -/
theorem copepod_controllable_flowReachable (q₀ q₁ : EuclideanSpace ℝ (Fin 5)) :
    Manifold.FlowReachable 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) copepodFamily q₀ q₁ := by
  refine Manifold.flowReachable_of_isBracketGeneratingFamily
    (fun W hW ↦ ?_) isBracketGeneratingFamily_copepodFamily q₀ q₁
  rcases hW with rfl | rfl
  · exact cmdiff_copepodF1
  · exact cmdiff_copepodF2

/-- Degree of non-holonomy `sInf {k | copepodBracketFiltration k q = ⊤}` of the two-legged copepod
distribution: `3` on `regularSet`, `4` on `singularSetS1`, and `5` on `singularSetS2`. -/
theorem copepod_degree_of_nonholonomy (q : EuclideanSpace ℝ (Fin 5)) :
    (q ∈ regularSet → sInf {k : ℕ | copepodBracketFiltration k q = ⊤} = 3) ∧
      (q ∈ singularSetS1 → sInf {k : ℕ | copepodBracketFiltration k q = ⊤} = 4) ∧
      (q ∈ singularSetS2 → sInf {k : ℕ | copepodBracketFiltration k q = ⊤} = 5) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hq
    obtain ⟨hd1, hd2, hd3⟩ := regular_filtration_dims q hq
    have hmem3 : 3 ∈ {k : ℕ | copepodBracketFiltration k q = ⊤} := by
      apply Submodule.eq_top_of_finrank_eq
      rw [hd3, finrank_euclideanSpace_fin]
    refine le_antisymm (Nat.sInf_le hmem3) (le_csInf ⟨3, hmem3⟩ fun k hk ↦ ?_)
    have hfk : Module.finrank ℝ (copepodBracketFiltration k q) = 5 := by
      rw [hk, finrank_top, finrank_euclideanSpace_fin]
    rcases Nat.lt_trichotomy k 3 with hlt | rfl | hgt
    · interval_cases k
      · rw [copepodBracketFiltration_zero, finrank_bot] at hfk; omega
      · omega
      · omega
    · exact le_rfl
    · exact hgt.le
  · intro hq
    obtain ⟨hd1, hd2, hd3, hd4⟩ := S1_filtration_dims q hq
    have hmem4 : 4 ∈ {k : ℕ | copepodBracketFiltration k q = ⊤} := by
      apply Submodule.eq_top_of_finrank_eq
      rw [hd4, finrank_euclideanSpace_fin]
    refine le_antisymm (Nat.sInf_le hmem4) (le_csInf ⟨4, hmem4⟩ fun k hk ↦ ?_)
    have hfk : Module.finrank ℝ (copepodBracketFiltration k q) = 5 := by
      rw [hk, finrank_top, finrank_euclideanSpace_fin]
    rcases Nat.lt_trichotomy k 4 with hlt | rfl | hgt
    · interval_cases k
      · rw [copepodBracketFiltration_zero, finrank_bot] at hfk; omega
      · omega
      · omega
      · omega
    · exact le_rfl
    · exact hgt.le
  · intro hq
    obtain ⟨hd1, hd2, hd3, hd4, hd5⟩ := S2_filtration_dims q hq
    have hmem5 : 5 ∈ {k : ℕ | copepodBracketFiltration k q = ⊤} := by
      apply Submodule.eq_top_of_finrank_eq
      rw [hd5, finrank_euclideanSpace_fin]
    refine le_antisymm (Nat.sInf_le hmem5) (le_csInf ⟨5, hmem5⟩ fun k hk ↦ ?_)
    have hfk : Module.finrank ℝ (copepodBracketFiltration k q) = 5 := by
      rw [hk, finrank_top, finrank_euclideanSpace_fin]
    rcases Nat.lt_trichotomy k 5 with hlt | rfl | hgt
    · interval_cases k
      · rw [copepodBracketFiltration_zero, finrank_bot] at hfk; omega
      · omega
      · omega
      · omega
      · omega
    · exact le_rfl
    · exact hgt.le

end

end Papers.arxiv_2104_09610
