module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bivas Dinda, Santanu Kumar Ghosh, T. K.
   Samanta, "Relations on continuities and boundedness in intuitionistic fuzzy pseudo normed
   linear spaces", arXiv:2102.06519 (v1), https://arxiv.org/abs/2102.06519. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06519.Continuity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.Basic

/-!
# Intuitionistic Fuzzy Boundedness of Operators and Interrelations (Section 4)

This module formalizes Section 4 of Bivas Dinda, Santanu Kumar Ghosh, and T. K. Samanta,
*"Relations on continuities and boundedness in intuitionistic fuzzy pseudo normed linear
spaces"* (`arXiv:2102.06519v1`), establishing strong intuitionistic fuzzy boundedness
(`IsStronglyIFB`), weak intuitionistic fuzzy boundedness (`IsWeaklyIFB`), and uniform
intuitionistic fuzzy boundedness (`IsUniformlyIFB`), their intra-relations, their
interrelations with the continuity notions of Section 3, and explicit counterexamples for the
unconditioned converses of Theorems 4.6 and 4.9.

## Main declarations

- `Papers.arxiv_2102_06519.IsStronglyIFB` (Definition 4.1).
- `Papers.arxiv_2102_06519.IsWeaklyIFB`, `Papers.arxiv_2102_06519.isWeaklyIFB_iff`
  (Definition 4.2).
- `Papers.arxiv_2102_06519.isWeaklyIFB_of_isStronglyIFB` (Theorem 4.3).
- `Papers.arxiv_2102_06519.IsUniformlyIFB` (Definition 4.4).
- `Papers.arxiv_2102_06519.isStronglyIFB_iff_isUniformlyIFB` (Theorem 4.5).
- `Papers.arxiv_2102_06519.isStronglyIFC_of_isStronglyIFB`,
  `Papers.arxiv_2102_06519.isStronglyIFB_of_isStronglyIFC_ge`,
  `Papers.arxiv_2102_06519.exists_linear_stronglyIFC_not_isStronglyIFB`
  (Theorem 4.6 & counterexample).
- `Papers.arxiv_2102_06519.isSequentiallyIFC_of_isStronglyIFB` (Corollary 4.7).
- `Papers.arxiv_2102_06519.isIFC_of_isStronglyIFB` (Corollary 4.8).
- `Papers.arxiv_2102_06519.isWeaklyIFC_of_isWeaklyIFB`,
  `Papers.arxiv_2102_06519.isWeaklyIFB_of_isWeaklyIFC_ge`,
  `Papers.arxiv_2102_06519.exists_linear_weaklyIFC_not_isWeaklyIFB`
  (Theorem 4.9 & counterexample).

## Source correspondence

All references correspond to `main.tex` (`arXiv:2102.06519v1`):

- Definitions 4.1, 4.2, 4.4 (lines 318–326, 339–345): `IsStronglyIFB`, `IsWeaklyIFB`,
  `IsUniformlyIFB`.
- Theorem 4.3 (lines 328–333): `isWeaklyIFB_of_isStronglyIFB`.
- Theorem 4.5 (lines 347–378): `isStronglyIFB_iff_isUniformlyIFB`.
- Theorem 4.6 (lines 380–394): `isStronglyIFC_of_isStronglyIFB`,
  `isStronglyIFB_of_isStronglyIFC_ge`, `exists_linear_stronglyIFC_not_isStronglyIFB`.
- Corollary 4.7 (lines 396–401): `isSequentiallyIFC_of_isStronglyIFB`.
- Corollary 4.8 (lines 403–408): `isIFC_of_isStronglyIFB`.
- Theorem 4.9 (lines 410–424): `isWeaklyIFC_of_isWeaklyIFB`, `isWeaklyIFB_of_isWeaklyIFC_ge`,
  `exists_linear_weaklyIFC_not_isWeaklyIFB`.

## Formalization notes

See `README.md#formalization-notes` for full details on:
1. Definition 4.4 quantifiers (`∀ α ∈ (0, 1)` rather than `∃ c > 0, α ∈ (0, 1)` with unused `c`).
2. Theorems 4.6 and 4.9 converses (`exists_linear_stronglyIFC_not_isStronglyIFB` and
   `exists_linear_weaklyIFC_not_isWeaklyIFB` via `T(x) = 2x` on `ℝ`).
-/

public section

namespace Papers.arxiv_2102_06519

section Definitions

variable {𝕜 : Type*} {X : Type*} {Y : Type*}
  [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]

/-- Strong intuitionistic fuzzy boundedness (IFB) of a mapping `T : X → Y` (Definition 4.1). -/
def IsStronglyIFB (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X → Y) : Prop :=
  ∀ (x : X) (t : ℝ), 0 < t →
    N₁.mem x t ≤ N₂.mem (T x) t ∧ N₂.nonMem (T x) t ≤ N₁.nonMem x t

/-- Weak intuitionistic fuzzy boundedness (IFB) of a mapping `T : X → Y` (Definition 4.2). -/
def IsWeaklyIFB (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X → Y) : Prop :=
  ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ (x : X) (t : ℝ), 0 < t →
    (α ≤ N₁.mem x t → α ≤ N₂.mem (T x) t) ∧
    (N₁.nonMem x t ≤ 1 - α → N₂.nonMem (T x) t ≤ 1 - α)

/-- Symmetric reformulation of `IsWeaklyIFB` using `α` in both level inequalities. -/
theorem isWeaklyIFB_iff (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X → Y) :
    IsWeaklyIFB N₁ N₂ T ↔
      ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ (x : X) (t : ℝ), 0 < t →
        (α ≤ N₁.mem x t → α ≤ N₂.mem (T x) t) ∧
        (N₁.nonMem x t ≤ α → N₂.nonMem (T x) t ≤ α) := by
  constructor
  · intro h α hα x t ht
    refine ⟨(h α hα x t ht).1, ?_⟩
    have h1a : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
    simpa [sub_sub_cancel] using (h (1 - α) h1a x t ht).2
  · intro h α hα x t ht
    refine ⟨(h α hα x t ht).1, ?_⟩
    have h1a : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
    exact (h (1 - α) h1a x t ht).2

/-- Uniform intuitionistic fuzzy boundedness (IFB) of `T : X → Y` with respect to the
corresponding ascending and descending `α`-pseudo-norms for all `α ∈ (0, 1)` (Definition 4.4 /
Theorem 4.5). -/
def IsUniformlyIFB (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X → Y) : Prop :=
  ∀ (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (x : X),
    N₂.alphaPseudoNorm hα (T x) ≤ N₁.alphaPseudoNorm hα x ∧
    N₂.coAlphaPseudoNorm hα (T x) ≤ N₁.coAlphaPseudoNorm hα x

end Definitions

section BoundednessRelations

variable {𝕜 : Type*} {X : Type*} {Y : Type*}
  [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]

/-- Every strongly IFB mapping is weakly IFB (Theorem 4.3). -/
theorem isWeaklyIFB_of_isStronglyIFB (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X → Y)
    (hT : IsStronglyIFB N₁ N₂ T) :
    IsWeaklyIFB N₁ N₂ T := by
  intro α _ x t ht
  exact ⟨fun hα ↦ hα.trans (hT x t ht).1, fun hα ↦ (hT x t ht).2.trans hα⟩

/-- A mapping between intuitionistic fuzzy pseudo-normed linear spaces is strongly IFB if and
only if it is uniformly IFB with respect to the corresponding `α`-pseudo-norms for all
`α ∈ (0, 1)` (Theorem 4.5). -/
theorem isStronglyIFB_iff_isUniformlyIFB (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X → Y) :
    IsStronglyIFB N₁ N₂ T ↔ IsUniformlyIFB N₁ N₂ T := by
  constructor
  · intro hT α hα x
    constructor
    · rw [N₂.alphaPseudoNorm_apply, N₁.alphaPseudoNorm_apply]
      refine csInf_le_csInf ⟨0, fun _ ht ↦ le_of_lt ht.1⟩ ?_ ?_
      · have hev := (N₁.tendsto_mem_atTop x).eventually (Ioi_mem_nhds hα.2)
        rw [Filter.eventually_atTop] at hev
        obtain ⟨M, hM⟩ := hev
        exact ⟨max M 1, by positivity, le_of_lt (hM _ (le_max_left M 1))⟩
      · rintro t ⟨ht, hαt⟩
        exact ⟨ht, hαt.trans (hT x t ht).1⟩
    · rw [N₂.coAlphaPseudoNorm_apply, N₁.coAlphaPseudoNorm_apply]
      refine csInf_le_csInf ⟨0, fun _ ht ↦ le_of_lt ht.1⟩ ?_ ?_
      · have hev := (N₁.tendsto_nonMem_atTop x).eventually (Iio_mem_nhds hα.1)
        rw [Filter.eventually_atTop] at hev
        obtain ⟨M, hM⟩ := hev
        exact ⟨max M 1, by positivity, le_of_lt (hM _ (le_max_left M 1))⟩
      · rintro t ⟨ht, hαt⟩
        exact ⟨ht, (hT x t ht).2.trans hαt⟩
  · intro hunif x t ht
    constructor
    · rcases eq_or_lt_of_le (N₁.mem_nonneg x t) with h0 | hpos
      · rw [← h0]
        exact N₂.mem_nonneg (T x) t
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        set a := max (N₁.mem x t / 2) (N₁.mem x t - ε)
        have ha0 : 0 < a := lt_of_lt_of_le (half_pos hpos) (le_max_left _ _)
        have ha_lt : a < N₁.mem x t := max_lt (half_lt_self hpos) (by linarith)
        have ha1 : a < 1 := ha_lt.trans_le (N₁.mem_le_one x t)
        have hlt1 : N₁.alphaPseudoNorm ⟨ha0, ha1⟩ x < t :=
          N₁.alphaPseudoNorm_lt_of_lt ⟨ha0, ha1⟩ x ht ha_lt
        have hlt2 : N₂.alphaPseudoNorm ⟨ha0, ha1⟩ (T x) < t :=
          (hunif a ⟨ha0, ha1⟩ x).1.trans_lt hlt1
        have hle2 : a ≤ N₂.mem (T x) t :=
          N₂.le_mem_of_alphaPseudoNorm_lt ⟨ha0, ha1⟩ (T x) hlt2
        have hsub : N₁.mem x t - ε ≤ a := le_max_right _ _
        linarith
    · rcases eq_or_lt_of_le (N₁.nonMem_le_one x t) with h1 | hlt1
      · rw [h1]
        exact N₂.nonMem_le_one (T x) t
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        set b := min ((N₁.nonMem x t + 1) / 2) (N₁.nonMem x t + ε)
        have hb_gt : N₁.nonMem x t < b := lt_min (by linarith) (by linarith)
        have hb0 : 0 < b := (N₁.nonMem_nonneg x t).trans_lt hb_gt
        have hb1 : b < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hlt1' : N₁.coAlphaPseudoNorm ⟨hb0, hb1⟩ x < t :=
          N₁.coAlphaPseudoNorm_lt_of_gt ⟨hb0, hb1⟩ x ht hb_gt
        have hlt2' : N₂.coAlphaPseudoNorm ⟨hb0, hb1⟩ (T x) < t :=
          (hunif b ⟨hb0, hb1⟩ x).2.trans_lt hlt1'
        have hle2' : N₂.nonMem (T x) t ≤ b :=
          N₂.nonMem_le_of_coAlphaPseudoNorm_lt ⟨hb0, hb1⟩ (T x) hlt2'
        have hadd : b ≤ N₁.nonMem x t + ε := min_le_right _ _
        linarith

/-- Every strongly IFB linear operator is strongly IFC (Theorem 4.6, forward direction). -/
theorem isStronglyIFC_of_isStronglyIFB (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X →ₗ[𝕜] Y)
    (hT : IsStronglyIFB N₁ N₂ T) :
    IsStronglyIFC N₁ N₂ T := by
  apply isStronglyIFC_of_at N₁ N₂ T (a₀ := 0)
  rw [isStronglyIFCAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun x ↦ ?_⟩
  simpa only [sub_zero, map_zero] using hT x ε hε

/-- Repaired converse of Theorem 4.6: if a linear operator `T` satisfies the strong IFC bound at
`0` with modulus `δ ≥ ε`, then `T` is strongly IFB. -/
theorem isStronglyIFB_of_isStronglyIFC_ge (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X →ₗ[𝕜] Y)
    (hT : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, ε ≤ δ ∧ ∀ x : X,
      N₁.mem x δ ≤ N₂.mem (T x) ε ∧ N₂.nonMem (T x) ε ≤ N₁.nonMem x δ) :
    IsStronglyIFB N₁ N₂ T := by
  intro x t ht
  obtain ⟨δ, hδ, hstep⟩ := hT t ht
  exact ⟨(N₁.mem_monotone x hδ).trans (hstep x).1,
    (hstep x).2.trans (N₁.nonMem_antitone x hδ)⟩

/-- Every strongly IFB linear operator is sequentially IFC (Corollary 4.7). -/
theorem isSequentiallyIFC_of_isStronglyIFB (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X →ₗ[𝕜] Y)
    (hT : IsStronglyIFB N₁ N₂ T) :
    IsSequentiallyIFC N₁ N₂ T :=
  isSequentiallyIFC_of_isStronglyIFC N₁ N₂ T (isStronglyIFC_of_isStronglyIFB N₁ N₂ T hT)

/-- Every strongly IFB linear operator is IFC (Corollary 4.8). -/
theorem isIFC_of_isStronglyIFB (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X →ₗ[𝕜] Y)
    (hT : IsStronglyIFB N₁ N₂ T) :
    IsIFC N₁ N₂ T :=
  isIFC_of_isStronglyIFC N₁ N₂ T (isStronglyIFC_of_isStronglyIFB N₁ N₂ T hT)

/-- Every weakly IFB linear operator is weakly IFC (Theorem 4.9, forward direction). -/
theorem isWeaklyIFC_of_isWeaklyIFB (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X →ₗ[𝕜] Y)
    (hT : IsWeaklyIFB N₁ N₂ T) :
    IsWeaklyIFC N₁ N₂ T := by
  apply isWeaklyIFC_of_at N₁ N₂ T (a₀ := 0)
  rw [isWeaklyIFCAt_iff]
  intro ε hε α hα
  refine ⟨ε, hε, fun x ↦ ?_⟩
  have hw := (isWeaklyIFB_iff N₁ N₂ T).mp hT α hα x ε hε
  simpa only [sub_zero, map_zero] using hw

/-- Repaired converse of Theorem 4.9: if a linear operator `T` satisfies the weak IFC bound at `0`
with modulus `δ ≥ ε`, then `T` is weakly IFB. -/
theorem isWeaklyIFB_of_isWeaklyIFC_ge (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X →ₗ[𝕜] Y)
    (hT : ∀ ε : ℝ, 0 < ε → ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∃ δ : ℝ, ε ≤ δ ∧ ∀ x : X,
      (α ≤ N₁.mem x δ → α ≤ N₂.mem (T x) ε) ∧
      (N₁.nonMem x δ ≤ α → N₂.nonMem (T x) ε ≤ α)) :
    IsWeaklyIFB N₁ N₂ T := by
  rw [isWeaklyIFB_iff]
  intro α hα x t ht
  obtain ⟨δ, hδ, hstep⟩ := hT t ht α hα
  exact ⟨fun hmem ↦ (hstep x).1 (hmem.trans (N₁.mem_monotone x hδ)),
    fun hnon ↦ (hstep x).2 ((N₁.nonMem_antitone x hδ).trans hnon)⟩

end BoundednessRelations

section BoundednessCounterexamples

private noncomputable def doubleLinearMap : ℝ →ₗ[ℝ] ℝ := (2 : ℝ) • LinearMap.id

private lemma doubleLinearMap_isStronglyIFC :
    let N := IntuitionisticFuzzyPseudoNorm.ofPseudoNorm (PseudoNorm.ofNorm ℝ ℝ)
    IsStronglyIFC N N doubleLinearMap := by
  dsimp only
  rw [isStronglyIFC_iff]
  intro x₀
  rw [isStronglyIFCAt_iff]
  intro ε hε
  refine ⟨ε / 2, half_pos hε, fun x ↦ ?_⟩
  simp only [doubleLinearMap, LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul,
    IntuitionisticFuzzyPseudoNorm.mem_ofPseudoNorm_of_pos _ _ hε,
    IntuitionisticFuzzyPseudoNorm.mem_ofPseudoNorm_of_pos _ _ (half_pos hε),
    IntuitionisticFuzzyPseudoNorm.nonMem_ofPseudoNorm_of_pos _ _ hε,
    IntuitionisticFuzzyPseudoNorm.nonMem_ofPseudoNorm_of_pos _ _ (half_pos hε),
    PseudoNorm.ofNorm_apply, Real.norm_eq_abs]
  have habs : |2 * x - 2 * x₀| = 2 * |x - x₀| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [habs]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- Counterexample to the unconditioned converse of Theorem 4.6: the linear operator `T(x) = 2x`
on `(ℝ, ofPseudoNorm |·|)` is strongly IFC, yet not strongly IFB. -/
theorem exists_linear_stronglyIFC_not_isStronglyIFB :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℝ X)
      (N : IntuitionisticFuzzyPseudoNorm ℝ X) (T : X →ₗ[ℝ] X),
      IsStronglyIFC N N T ∧ ¬ IsStronglyIFB N N T := by
  let N := IntuitionisticFuzzyPseudoNorm.ofPseudoNorm (PseudoNorm.ofNorm ℝ ℝ)
  refine ⟨ℝ, inferInstance, inferInstance, N, doubleLinearMap,
    doubleLinearMap_isStronglyIFC, ?_⟩
  intro hstr
  have h1 := (hstr 1 1 zero_lt_one).1
  simp only [doubleLinearMap, LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul,
    mul_one, N, IntuitionisticFuzzyPseudoNorm.mem_ofPseudoNorm_of_pos _ _ zero_lt_one,
    PseudoNorm.ofNorm_apply, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_one] at h1
  norm_num at h1

/-- Counterexample to the unconditioned converse of Theorem 4.9: the linear operator `T(x) = 2x`
on `(ℝ, ofPseudoNorm |·|)` is weakly IFC, yet not weakly IFB. -/
theorem exists_linear_weaklyIFC_not_isWeaklyIFB :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℝ X)
      (N : IntuitionisticFuzzyPseudoNorm ℝ X) (T : X →ₗ[ℝ] X),
      IsWeaklyIFC N N T ∧ ¬ IsWeaklyIFB N N T := by
  let N := IntuitionisticFuzzyPseudoNorm.ofPseudoNorm (PseudoNorm.ofNorm ℝ ℝ)
  refine ⟨ℝ, inferInstance, inferInstance, N, doubleLinearMap,
    isWeaklyIFC_of_isStronglyIFC N N doubleLinearMap doubleLinearMap_isStronglyIFC, ?_⟩
  intro hweak
  have h1 := (hweak (1 / 2) ⟨by norm_num, by norm_num⟩ 1 1 zero_lt_one).1
  simp only [doubleLinearMap, LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul,
    mul_one, N, IntuitionisticFuzzyPseudoNorm.mem_ofPseudoNorm_of_pos _ _ zero_lt_one,
    PseudoNorm.ofNorm_apply, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_one] at h1
  norm_num at h1

end BoundednessCounterexamples

end Papers.arxiv_2102_06519
