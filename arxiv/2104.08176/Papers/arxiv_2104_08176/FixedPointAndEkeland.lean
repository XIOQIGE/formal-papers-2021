module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lech Pasicki, "Istances and Br\o ndsted's
   variational principle", arXiv:2104.08176, https://arxiv.org/abs/2104.08176. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2104_08176.VariationalPrinciples

import Mathlib.Order.Zorn
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Multivalued Fixed-Point Theorems, Ekeland's Principle, and Counterexamples

Formalization of Theorems 8, 9, and 10 of Pasicki (`arXiv:2104.08176`), together with singleton and
non-singleton counterexamples on `ℝ` for the unguarded `≤ 0` inequality in Theorem 6(ii) and a
joint intended-domain witness on a non-complete uniform space with an asymmetric `𝓤`-istance.

## Main declarations

- `Papers.arxiv_2104_08176.multivalued_caristi_takahashi`: multivalued Caristi–Takahashi
  fixed-point and minimal-element theorem on maximal chains (Theorem 8).
- `Papers.arxiv_2104_08176.multivalued_fixed_point`: multivalued fixed-point theorem on uniform
  spaces equipped with a `𝓤`-istance (Theorem 9).
- `Papers.arxiv_2104_08176.ekeland_variational_principle`: generalized Ekeland variational
  principle for `𝓤`-istances on uniform spaces (Theorem 10).
- `Papers.arxiv_2104_08176.brondsted_variational_principle_ii_counterexample`: singleton-chain
  counterexample on `ℝ` showing that the `≤ 0` upper bound in Theorem 6(ii) can fail when `x₀`
  has no predecessor in `X` (`∃ y : X, istanceRel q ψ y x₀`).
- `Papers.arxiv_2104_08176.brondsted_variational_principle_ii_nontrivial_counterexample`:
  non-singleton maximal-chain counterexample on `ℝ` showing that the `≤ 0` upper bound in
  Theorem 6(ii) can fail even when `A` is nontrivial and both separation hypotheses hold.
- `Papers.arxiv_2104_08176.noncomplete_asymmetric_istance_witness`: non-vacuity witness on
  `Set.Ioi (0 : ℝ)` with an asymmetric `𝓤`-istance and complete sublevel sets.

## Source correspondence

- `main.tex` (`arXiv:2104.08176`):
  - ``: `multivalued_caristi_takahashi`
  - ``: `multivalued_fixed_point`
  - ``: `ekeland_variational_principle`

## Formalization Notes

- In Theorem 6(ii) (``, `arXiv:2104.08176`), the `≤ 0` upper bound holds if and only if
  `x₀` has a predecessor in `X` (`∃ y : X, istanceRel q ψ y x₀`). Both
  `brondsted_variational_principle_ii_counterexample` (with `ψ ≡ 0` and singleton maximal chain
  `A = {0}`) and `brondsted_variational_principle_ii_nontrivial_counterexample` (with
  `ψ z = 2 * |z|` and a nontrivial maximal chain `A ⊇ {0, 2}`) exhibit a `𝓤`-istance `q` and lower
  semicontinuous bounded-below `ψ` on `ℝ` with `x₀ = 0` satisfying all hypotheses of Theorem 6
  (``) while violating the claimed `≤ 0` inequality in Theorem 6(ii).
-/

public section

namespace Papers.arxiv_2104_08176

open Filter Set Topology
open scoped Uniformity

/-! ### Multivalued Fixed-Point Theorems (Theorems 8 and 9) -/

section FixedPointTheorems

/-- Multivalued Caristi–Takahashi variational fixed-point theorem on maximal chains
(Theorem 8 of `arXiv:2104.08176`). -/
theorem multivalued_caristi_takahashi {Y : Type*} {X : Set Y} [UniformSpace X]
    {q : X → X → ℝ} (hq : IsIstance q)
    (hq_sep : (∀ x y : X, q x y = 0 → x = y) ∨ T2Space X)
    {ψ : X → ℝ} (hψ_lsc : LowerSemicontinuous ψ) (hψ_bdd : BddBelow (Set.range ψ))
    (hψ_comp : ∀ α : ℝ, IsComplete (sublevelSet ψ α))
    (F : X → Set Y)
    (hF : ∀ x : X, ∃ y : X, (y : Y) ∈ F x ∧ istanceRel q ψ y x)
    (x₀ : X) :
    (∃ A : Set X, x₀ ∈ A ∧ IsMaxChain (istanceRel q ψ) A) ∧
    ∀ A : Set X, x₀ ∈ A → IsMaxChain (istanceRel q ψ) A →
      ∃ x : X, IsSmallestIn (istanceRel q ψ) A x ∧
        (∀ x' : X, IsSmallestIn (istanceRel q ψ) A x' → x' = x) ∧
        ψ x = sInf (ψ '' A) ∧
        (ψ x + q x x₀ - ψ x₀ = sInf ((fun z : X ↦ ψ z + q z x₀ - ψ x₀) '' A) ∧
          ψ x + q x x₀ - ψ x₀ ≤ 0) ∧
        (∀ y : X, y ≠ x → 0 < ψ y + q y x - ψ x) ∧
        q x x = 0 ∧ (x : Y) ∈ F x := by
  refine ⟨exists_isMaxChain_mem (istanceRel q ψ) x₀, fun A hx₀A hA_max ↦ ?_⟩
  obtain ⟨x, hx, huniq, hψ_inf, ⟨hg_inf, -⟩, hstrict, hdiag⟩ :=
    brondsted_variational_principle hq hq_sep hψ_lsc hψ_bdd hψ_comp hx₀A hA_max
  obtain ⟨y, hyF, hyx_rel⟩ := hF x
  have hyx : y = x := by
    by_contra hne
    rw [istanceRel_iff] at hyx_rel
    linarith [hstrict y hne]
  have hxF : (x : Y) ∈ F x := hyx ▸ hyF
  have hxx_rel : istanceRel q ψ x x := hyx ▸ hyx_rel
  have hxx_zero : q x x = 0 := hdiag hxx_rel
  have hxx₀ : ψ x + q x x₀ - ψ x₀ ≤ 0 := by
    rcases eq_or_ne x₀ x with rfl | hne
    · exact (istanceRel_iff q ψ x₀ x₀).mp hxx_rel
    · exact (istanceRel_iff q ψ x x₀).mp (hx.rel hx₀A hne)
  exact ⟨x, hx, huniq, hψ_inf, ⟨hg_inf, hxx₀⟩, hstrict, hxx_zero, hxF⟩

/-- Multivalued fixed-point theorem on uniform spaces equipped with a `𝓤`-istance
(Theorem 9 of `arXiv:2104.08176`). -/
theorem multivalued_fixed_point {Y : Type*} {X : Set Y} [UniformSpace X]
    (hX : X.Nonempty)
    {q : X → X → ℝ} (hq : IsIstance q)
    (hq_sep : (∀ x y : X, q x y = 0 → x = y) ∨ T2Space X)
    {ψ : X → ℝ} (hψ_lsc : LowerSemicontinuous ψ) (hψ_bdd : BddBelow (Set.range ψ))
    (hψ_comp : ∀ α : ℝ, IsComplete (sublevelSet ψ α))
    (F : X → Set Y)
    (hF : ∀ x : X, (x : Y) ∉ F x → ∃ y : X, y ≠ x ∧ istanceRel q ψ y x) :
    ∃ x : X, (x : Y) ∈ F x := by
  obtain ⟨y₀, hy₀⟩ := hX
  let x₀ : X := ⟨y₀, hy₀⟩
  obtain ⟨A, hx₀A, hA_max⟩ := exists_isMaxChain_mem (istanceRel q ψ) x₀
  obtain ⟨x, -, -, -, -, hstrict, -⟩ :=
    brondsted_variational_principle hq hq_sep hψ_lsc hψ_bdd hψ_comp hx₀A hA_max
  by_contra hxF
  push Not at hxF
  obtain ⟨y, hyx, hyx_rel⟩ := hF x (hxF x)
  rw [istanceRel_iff] at hyx_rel
  linarith [hstrict y hyx]

end FixedPointTheorems

/-! ### Generalized Ekeland Variational Principle (Theorem 10) -/

section EkelandPrinciple

/-- Generalized Ekeland variational principle for `𝓤`-istances on uniform spaces
(Theorem 10 of `arXiv:2104.08176`). -/
theorem ekeland_variational_principle {X : Type*} [UniformSpace X]
    {q : X → X → ℝ} (hq : IsIstance q)
    (hq_sep : (∀ x y : X, q x y = 0 → x = y) ∨ T2Space X)
    {ψ : X → ℝ} (hψ_lsc : LowerSemicontinuous ψ) (hψ_bdd : BddBelow (Set.range ψ))
    (hψ_comp : ∀ α : ℝ, IsComplete (sublevelSet ψ α)) :
    (∀ x₀ : X, ∃ x : X, ψ x ≤ ψ x₀ ∧ ∀ y : X, y ≠ x → ψ x - q y x < ψ y) ∧
    (∀ ε : ℝ, 0 < ε → ∀ x₀ : X, q x₀ x₀ = 0 → ψ x₀ ≤ ε + sInf (Set.range ψ) →
      ∃ x : X, ψ x ≤ ψ x₀ ∧ q x x₀ ≤ 1 ∧ ∀ y : X, y ≠ x → ψ x - ε * q y x < ψ y) := by
  refine ⟨fun x₀ ↦ ?_, fun ε hε x₀ hqx₀ hψx₀ ↦ ?_⟩
  · let S : Set X := sublevelSet ψ (ψ x₀)
    let qS : S → S → ℝ := fun u v ↦ q u v
    let ψS : S → ℝ := fun u ↦ ψ u
    have hqS : IsIstance qS := hq.restrict S
    have hqS_sep : (∀ u v : S, qS u v = 0 → u = v) ∨ T2Space S := by
      rcases hq_sep with hsep | ht2
      · exact Or.inl fun u v huv ↦ Subtype.ext (hsep u.1 v.1 huv)
      · exact Or.inr inferInstance
    have hψS_lsc : LowerSemicontinuous ψS := hψ_lsc.comp continuous_subtype_val
    have hψS_bdd : BddBelow (Set.range ψS) :=
      hψ_bdd.mono (Set.range_comp_subset_range Subtype.val ψ)
    have hψS_comp : ∀ α : ℝ, IsComplete (sublevelSet ψS α) := by
      intro α
      rw [Subtype.isComplete_iff]
      have himg : (Subtype.val : S → X) '' sublevelSet ψS α =
          sublevelSet ψ (min α (ψ x₀)) := by
        ext z
        simp only [mem_image, mem_sublevelSet_iff, Subtype.exists, exists_and_right,
          exists_eq_right, le_min_iff, S, ψS]
        tauto
      rw [himg]
      exact hψ_comp (min α (ψ x₀))
    let u₀ : S := ⟨x₀, (mem_sublevelSet_iff ψ (ψ x₀) x₀).mpr le_rfl⟩
    obtain ⟨A, hu₀A, hA_max⟩ := exists_isMaxChain_mem (istanceRel qS ψS) u₀
    obtain ⟨x, hx, -, -, -, hstrictS, -⟩ :=
      brondsted_variational_principle hqS hqS_sep hψS_lsc hψS_bdd hψS_comp hu₀A hA_max
    have hx_le : ψ x.1 ≤ ψ x₀ := (mem_sublevelSet_iff ψ (ψ x₀) x.1).mp x.2
    refine ⟨x.1, hx_le, fun y hyx ↦ ?_⟩
    by_cases hyS : y ∈ S
    · have hne : (⟨y, hyS⟩ : S) ≠ x := fun h ↦ hyx (congrArg Subtype.val h)
      linarith [hstrictS ⟨y, hyS⟩ hne]
    · have hlt : ψ x₀ < ψ y := lt_of_not_ge ((mem_sublevelSet_iff ψ (ψ x₀) y).not.mp hyS)
      linarith [hq.nonneg y x.1]
  · let qε : X → X → ℝ := fun u v ↦ ε * q u v
    have hqε : IsIstance qε := hq.const_mul hε
    have hqε_sep : (∀ u v : X, qε u v = 0 → u = v) ∨ T2Space X := by
      rcases hq_sep with hsep | ht2
      · exact Or.inl fun u v huv ↦ hsep u v ((mul_eq_zero.mp huv).resolve_left hε.ne')
      · exact Or.inr ht2
    obtain ⟨A, hx₀A, hA_max⟩ := exists_isMaxChain_mem (istanceRel qε ψ) x₀
    have hx₀_rel : istanceRel qε ψ x₀ x₀ := by
      rw [istanceRel_iff]
      dsimp only [qε]
      rw [hqx₀]
      linarith
    obtain ⟨x, -, -, -, ⟨-, hle⟩, hstrict, -⟩ :=
      brondsted_variational_principle_of_self_rel
        hqε hqε_sep hψ_lsc hψ_bdd hψ_comp hx₀A hA_max hx₀_rel
    have hq_nonneg : 0 ≤ q x x₀ := hq.nonneg x x₀
    have hεq_nonneg : 0 ≤ ε * q x x₀ := mul_nonneg hε.le hq_nonneg
    have hx_le : ψ x ≤ ψ x₀ := by linarith
    have hinf_le : sInf (Set.range ψ) ≤ ψ x := csInf_le hψ_bdd (mem_range_self x)
    have hεq_le : ε * q x x₀ ≤ ε * 1 := by linarith
    have hqx_le : q x x₀ ≤ 1 := le_of_mul_le_mul_left hεq_le hε
    refine ⟨x, hx_le, hqx_le, fun y hyx ↦ ?_⟩
    linarith [hstrict y hyx]

end EkelandPrinciple

/-! ### Source Discrepancy Counterexample and Intended-Domain Non-Vacuity Witness -/

section CounterexamplesAndWitnesses

private lemma isIstance_abs_add_one : IsIstance (fun y x : ℝ ↦ |y - x| + 1) := by
  rw [isIstance_iff]
  refine ⟨fun x y ↦ by positivity, fun x y z ↦ ?_, fun x ↦ ?_, fun u hu ↦ ?_⟩
  · have habs : |z - x| ≤ |z - y| + |y - x| := abs_sub_le z y x
    linarith
  · have hcont : Continuous (fun z : ℝ ↦ dist z x + 1) := by fun_prop
    simpa only [Real.dist_eq] using hcont.lowerSemicontinuous
  · exfalso
    obtain ⟨n₀, hn₀⟩ :=
      (isQCauchySeq_iff (fun y x : ℝ ↦ |y - x| + 1) u).mp hu (1 / 2) (by norm_num)
    have hlt := hn₀ (n₀ + 1) (n₀ + 2) (by omega) (by omega)
    linarith [abs_nonneg (u (n₀ + 2) - u (n₀ + 1))]

/-- Counterexample on `ℝ` showing that the `≤ 0` upper bound claimed in Theorem 6(ii) of
`arXiv:2104.08176` can fail when `x₀ ≼ x₀` (equivalently `q x₀ x₀ = 0`) is omitted:
for `q y x = |y - x| + 1` and `ψ ≡ 0` on `ℝ`, all hypotheses of Theorem 6 hold on the
maximal chain `A = {0}` containing `x₀ = 0`, yet every smallest element `x` of `A` satisfies
`ψ x + q x 0 - ψ 0 = 1 > 0`. -/
theorem brondsted_variational_principle_ii_counterexample :
    ∃ (q : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (A : Set ℝ) (x₀ : ℝ),
      IsIstance q ∧
      ((∀ x y : ℝ, q x y = 0 → x = y) ∨ T2Space ℝ) ∧
      LowerSemicontinuous ψ ∧
      BddBelow (Set.range ψ) ∧
      (∀ α : ℝ, IsComplete (sublevelSet ψ α)) ∧
      x₀ ∈ A ∧
      IsMaxChain (istanceRel q ψ) A ∧
      ¬ ∃ x : ℝ, IsSmallestIn (istanceRel q ψ) A x ∧ ψ x + q x x₀ - ψ x₀ ≤ 0 := by
  let q : ℝ → ℝ → ℝ := fun y x ↦ |y - x| + 1
  let ψ : ℝ → ℝ := fun _ ↦ 0
  let A : Set ℝ := {0}
  refine ⟨q, ψ, A, 0, isIstance_abs_add_one, Or.inr inferInstance,
    continuous_const.lowerSemicontinuous, ⟨0, fun _ ⟨_, hx⟩ ↦ hx ▸ le_rfl⟩, fun α ↦ ?_,
    mem_singleton 0, ?_, ?_⟩
  · by_cases hα : 0 ≤ α
    · have hsub : sublevelSet ψ α = Set.univ := by
        ext z
        simp [sublevelSet_def, ψ, hα]
      rw [hsub]
      exact isComplete_univ
    · have hsub : sublevelSet ψ α = ∅ := by
        ext z
        simp [sublevelSet_def, ψ, hα]
      rw [hsub]
      exact isCompact_empty.isComplete
  · refine ⟨IsChain.singleton, fun B hB_chain hAB ↦ ?_⟩
    ext y
    refine ⟨fun hyA ↦ hAB hyA, fun hyB ↦ ?_⟩
    by_contra hy0
    have h0B : (0 : ℝ) ∈ B := hAB (mem_singleton 0)
    rcases hB_chain h0B hyB (Ne.symm hy0) with h0y | hy0_rel
    · rw [istanceRel_iff] at h0y
      dsimp only [q, ψ] at h0y
      linarith [abs_nonneg ((0 : ℝ) - y)]
    · rw [istanceRel_iff] at hy0_rel
      dsimp only [q, ψ] at hy0_rel
      linarith [abs_nonneg (y - (0 : ℝ))]
  · rintro ⟨x, hx_min, hle⟩
    have hx0 : x = 0 := mem_singleton_iff.mp hx_min.mem
    subst hx0
    dsimp only [q, ψ] at hle
    norm_num at hle

/-- Non-singleton maximal-chain counterexample on `ℝ` showing that the `≤ 0` upper bound claimed
in Theorem 6(ii) of `arXiv:2104.08176` can fail when `x₀` has no predecessor in `X`
(`∃ y : X, istanceRel q ψ y x₀`), even when `A` is nontrivial and both separation hypotheses
hold: for `q y x = |y - x| + 1` and `ψ z = 2 * |z|` on `ℝ`, `0 ≼ 2` extends via Zorn's lemma to
a nontrivial maximal chain `A ⊇ {0, 2}` containing `x₀ = 0`, yet for every `x : ℝ`,
`ψ x + q x 0 - ψ 0 = 2 * |x| + |x| + 1 ≥ 1 > 0`. -/
theorem brondsted_variational_principle_ii_nontrivial_counterexample :
    ∃ (q : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (A : Set ℝ) (x₀ : ℝ),
      IsIstance q ∧
      (∀ x y : ℝ, q x y = 0 → x = y) ∧
      T2Space ℝ ∧
      LowerSemicontinuous ψ ∧
      BddBelow (Set.range ψ) ∧
      (∀ α : ℝ, IsComplete (sublevelSet ψ α)) ∧
      x₀ ∈ A ∧
      A.Nontrivial ∧
      IsMaxChain (istanceRel q ψ) A ∧
      ¬ ∃ x : ℝ, IsSmallestIn (istanceRel q ψ) A x ∧ ψ x + q x x₀ - ψ x₀ ≤ 0 := by
  let q : ℝ → ℝ → ℝ := fun y x ↦ |y - x| + 1
  let ψ : ℝ → ℝ := fun z ↦ 2 * |z|
  have hψ_cont : Continuous ψ := continuous_const.mul continuous_abs
  have hψ_lsc : LowerSemicontinuous ψ := hψ_cont.lowerSemicontinuous
  have h02 : istanceRel q ψ 0 2 := by
    rw [istanceRel_iff]
    dsimp only [q, ψ]
    norm_num
  let C₀ : Set ℝ := {0, 2}
  have hC₀_chain : IsChain (istanceRel q ψ) C₀ := by
    intro a ha b hb hab
    simp only [C₀, mem_insert_iff, mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact False.elim (hab rfl)
    · exact Or.inl h02
    · exact Or.inr h02
    · exact False.elim (hab rfl)
  let S : Set (Set ℝ) := {C : Set ℝ | IsChain (istanceRel q ψ) C}
  have hS_union : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hc_chain _
    refine ⟨⋃₀ c, fun a ⟨s₁, hs₁, ha⟩ b ⟨s₂, hs₂, hb⟩ hab ↦ ?_,
      fun s hs ↦ subset_sUnion_of_mem hs⟩
    rcases hc_chain.total hs₁ hs₂ with h12 | h21
    · exact hcS hs₂ (h12 ha) hb hab
    · exact hcS hs₁ ha (h21 hb) hab
  obtain ⟨A, hC₀A, hA_max⟩ := zorn_subset_nonempty S hS_union C₀ hC₀_chain
  have h0A : (0 : ℝ) ∈ A := hC₀A (by simp [C₀])
  have h2A : (2 : ℝ) ∈ A := hC₀A (by simp [C₀])
  refine ⟨q, ψ, A, 0, isIstance_abs_add_one, fun x y hxy ↦ ?_, inferInstance, hψ_lsc,
    ⟨0, fun _ ⟨z, hz⟩ ↦ hz ▸ mul_nonneg (by norm_num) (abs_nonneg z)⟩,
    fun α ↦ (sublevelSet_def ψ α).symm ▸ (hψ_lsc.isClosed_preimage α).isComplete,
    h0A, ⟨0, h0A, 2, h2A, by norm_num⟩, maximal_isChain_iff.mp hA_max, ?_⟩
  · exfalso
    dsimp only [q] at hxy
    linarith [abs_nonneg (x - y)]
  · rintro ⟨x, -, hle⟩
    dsimp only [q, ψ] at hle
    simp only [abs_zero] at hle
    linarith [abs_nonneg x, abs_nonneg (x - 0)]

/-- Joint intended-domain non-vacuity witness on the incomplete uniform space
`X = Set.Ioi (0 : ℝ)` with the asymmetric `𝓤`-istance `q y x = |y - x| + max 0 (y - x)`,
potential `ψ x = 4 * |x - 1| + x⁻¹`, and multivalued map `F x = {1}`. -/
theorem noncomplete_asymmetric_istance_witness :
    let X : Set ℝ := Set.Ioi (0 : ℝ)
    let q : X → X → ℝ := fun y x ↦ |(y : ℝ) - (x : ℝ)| + max 0 ((y : ℝ) - (x : ℝ))
    let ψ : X → ℝ := fun x ↦ 4 * |(x : ℝ) - 1| + (x : ℝ)⁻¹
    let F : X → Set ℝ := fun _ ↦ {1}
    ¬ CompleteSpace X ∧
    (∃ u v : X, q u v ≠ q v u) ∧
    IsIstance q ∧
    ((∀ u v : X, q u v = 0 → u = v) ∧ T2Space X) ∧
    LowerSemicontinuous ψ ∧
    BddBelow (Set.range ψ) ∧
    (∀ α : ℝ, IsComplete (sublevelSet ψ α)) ∧
    ((Set.univ \ minSet ψ).Nonempty ∧ (minSet ψ).Nonempty) ∧
    ((∀ x : X, ∃ y : X, (y : ℝ) ∈ F x ∧ istanceRel q ψ y x) ∧
      (∃ x : X, (x : ℝ) ∉ F x)) ∧
    (∃ x₀ : X, q x₀ x₀ = 0 ∧ ψ x₀ ≤ (1 / 2 : ℝ) + sInf (Set.range ψ)) := by
  let X : Set ℝ := Set.Ioi (0 : ℝ)
  let q : X → X → ℝ := fun y x ↦ |(y : ℝ) - (x : ℝ)| + max 0 ((y : ℝ) - (x : ℝ))
  let ψ : X → ℝ := fun x ↦ 4 * |(x : ℝ) - 1| + (x : ℝ)⁻¹
  let F : X → Set ℝ := fun _ ↦ {1}
  have hψ_cont : Continuous ψ := by
    have h1 : Continuous (fun x : X ↦ 4 * dist (x : ℝ) 1 + (x : ℝ)⁻¹) := by
      refine Continuous.add (by fun_prop)
        (continuous_subtype_val.inv₀ fun x ↦ ne_of_gt x.2)
    simpa only [Real.dist_eq] using h1
  have hψ_ge_one : ∀ x : X, (1 : ℝ) ≤ ψ x := by
    intro x
    have hx_pos : (0 : ℝ) < x.1 := x.2
    dsimp only [ψ]
    rcases le_total x.1 1 with hx1 | hx1
    · have habs : |x.1 - 1| = -(x.1 - 1) := abs_of_nonpos (sub_nonpos.mpr hx1)
      have hinv : (1 : ℝ) ≤ x.1⁻¹ := (one_le_inv₀ hx_pos).mpr hx1
      linarith
    · have habs : |x.1 - 1| = x.1 - 1 := abs_of_nonneg (sub_nonneg.mpr hx1)
      have hxinv_pos : (0 : ℝ) < x.1⁻¹ := inv_pos.mpr hx_pos
      have hstep : (1 : ℝ) = x.1 * x.1⁻¹ := (mul_inv_cancel₀ hx_pos.ne').symm
      nlinarith
  have hψ_bdd : BddBelow (Set.range ψ) := ⟨1, fun _ ⟨x, hx⟩ ↦ hx ▸ hψ_ge_one x⟩
  let x₁ : X := ⟨1, zero_lt_one⟩
  have hψ_x₁ : ψ x₁ = 1 := by
    dsimp only [ψ, x₁]
    norm_num
  have hψ_inf : sInf (Set.range ψ) = 1 :=
    le_antisymm (hψ_x₁ ▸ csInf_le hψ_bdd (mem_range_self x₁))
      (le_csInf (range_nonempty ψ) fun _ ⟨x, hx⟩ ↦ hx ▸ hψ_ge_one x)
  refine ⟨?_, ?_, ?_, ⟨?_, inferInstance⟩, hψ_cont.lowerSemicontinuous, hψ_bdd, ?_,
    ⟨?_, ⟨x₁, (mem_minSet_iff ψ x₁).mpr (hψ_x₁.trans hψ_inf.symm)⟩⟩, ⟨?_, ?_⟩, ?_⟩
  · intro hcomp
    have huniv : IsComplete (Set.univ : Set X) := completeSpace_iff_isComplete_univ.mp hcomp
    have himg : IsComplete (Set.Ioi (0 : ℝ)) := by
      simpa only [Subtype.coe_image_univ] using Subtype.isComplete_iff.mp huniv
    have hclosed : IsClosed (Set.Ioi (0 : ℝ)) := himg.isClosed
    have hzero : (0 : ℝ) ∈ Set.Ioi (0 : ℝ) :=
      hclosed.closure_subset (closure_Ioi (0 : ℝ) ▸ (le_rfl : (0 : ℝ) ≤ 0))
    exact lt_irrefl (0 : ℝ) hzero
  · refine ⟨⟨2, by simp⟩, x₁, ?_⟩
    dsimp only [q, x₁]
    norm_num
  · rw [isIstance_iff]
    refine ⟨fun u v ↦ add_nonneg (abs_nonneg _) (le_max_left _ _), fun u v w ↦ ?_,
      fun u ↦ ?_, fun u hu ↦ ?_⟩
    · have habs : |w.1 - u.1| ≤ |w.1 - v.1| + |v.1 - u.1| := abs_sub_le w.1 v.1 u.1
      have hmax : max 0 (w.1 - u.1) ≤ max 0 (w.1 - v.1) + max 0 (v.1 - u.1) := by
        refine max_le (add_nonneg (le_max_left _ _) (le_max_left _ _)) ?_
        linarith [le_max_right (0 : ℝ) (w.1 - v.1), le_max_right (0 : ℝ) (v.1 - u.1)]
      linarith
    · have hcont : Continuous (fun z : X ↦ dist (z : ℝ) u + max 0 ((z : ℝ) - u)) := by
        fun_prop
      simpa only [Real.dist_eq] using hcont.lowerSemicontinuous
    · rw [CauchySeq, ← isUniformEmbedding_subtype_val.isUniformInducing.cauchy_map_iff,
        Filter.map_map]
      refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
      obtain ⟨n₀, hn₀⟩ := (isQCauchySeq_iff q u).mp hu ε hε
      refine ⟨n₀ + 1, fun m hm n hn ↦ ?_⟩
      dsimp only [Function.comp_apply]
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · have hq_lt := hn₀ m n (by omega) hlt
        dsimp only [q] at hq_lt
        rw [Real.dist_eq, abs_sub_comm]
        linarith [le_max_left (0 : ℝ) ((u n).1 - (u m).1)]
      · simpa only [dist_self] using hε
      · have hq_lt := hn₀ n m (by omega) hgt
        dsimp only [q] at hq_lt
        rw [Real.dist_eq]
        linarith [le_max_left (0 : ℝ) ((u m).1 - (u n).1)]
  · intro u v huv
    have habs : |u.1 - v.1| ≤ 0 := by
      dsimp only [q] at huv
      linarith [le_max_left (0 : ℝ) (u.1 - v.1)]
    exact Subtype.ext (sub_eq_zero.mp (abs_nonpos_iff.mp habs))
  · intro α
    rw [Subtype.isComplete_iff]
    by_cases hα : 1 ≤ α
    · have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
      let K : Set ℝ := Set.Icc α⁻¹ (1 + α / 4) ∩ {t : ℝ | 4 * |t - 1| + t⁻¹ ≤ α}
      have himg : (Subtype.val : X → ℝ) '' sublevelSet ψ α = K := by
        ext t
        simp only [mem_image, mem_sublevelSet_iff, Subtype.exists, exists_and_right,
          exists_eq_right, mem_inter_iff, mem_Icc, mem_ofPred_eq, K, X, ψ]
        refine ⟨fun ⟨ht_pos, ht_le⟩ ↦ ⟨⟨?_, ?_⟩, ht_le⟩, fun ⟨⟨ht_ge, _⟩, ht_le⟩ ↦ ?_⟩
        · have ht_inv : t⁻¹ ≤ α := by linarith [abs_nonneg (t - 1)]
          exact (inv_le_comm₀ hα_pos ht_pos).mpr ht_inv
        · have habs_le : 4 * |t - 1| ≤ α := by linarith [inv_pos.mpr ht_pos]
          linarith [le_abs_self (t - 1)]
        · exact ⟨lt_of_lt_of_le (inv_pos.mpr hα_pos) ht_ge, ht_le⟩
      rw [himg]
      have hK_closed_in : IsClosed {t : Set.Icc α⁻¹ (1 + α / 4) |
          4 * |(t : ℝ) - 1| + (t : ℝ)⁻¹ ≤ α} := by
        have hcont : Continuous (fun t : Set.Icc α⁻¹ (1 + α / 4) ↦
            4 * dist (t : ℝ) 1 + (t : ℝ)⁻¹) := by
          refine Continuous.add (by fun_prop) (continuous_subtype_val.inv₀ fun t ↦ ?_)
          exact ne_of_gt (lt_of_lt_of_le (inv_pos.mpr hα_pos) t.2.1)
        have hclosed : IsClosed {t : Set.Icc α⁻¹ (1 + α / 4) |
            4 * dist (t : ℝ) 1 + (t : ℝ)⁻¹ ≤ α} := isClosed_Iic.preimage hcont
        simpa only [Real.dist_eq] using hclosed
      have hK_sub : K = Subtype.val '' {t : Set.Icc α⁻¹ (1 + α / 4) |
          4 * |(t : ℝ) - 1| + (t : ℝ)⁻¹ ≤ α} := by
        ext t
        simp only [K, mem_inter_iff, mem_ofPred_eq, mem_image, Subtype.exists,
          exists_and_right, exists_eq_right]
        tauto
      rw [hK_sub, ← Subtype.isComplete_iff]
      have : CompactSpace (Set.Icc α⁻¹ (1 + α / 4)) := isCompact_iff_compactSpace.mp isCompact_Icc
      exact hK_closed_in.isCompact.isComplete
    · have himg : (Subtype.val : X → ℝ) '' sublevelSet ψ α = ∅ := by
        ext t
        simp only [mem_image, mem_sublevelSet_iff, Subtype.exists, exists_and_right,
          exists_eq_right, mem_empty_iff_false, iff_false]
        rintro ⟨ht_pos, hle⟩
        exact hα (le_trans (hψ_ge_one ⟨t, ht_pos⟩) hle)
      rw [himg]
      exact isCompact_empty.isComplete
  · let x₂ : X := ⟨2, by simp [X]⟩
    refine ⟨x₂, mem_univ x₂, fun hmem ↦ ?_⟩
    rw [mem_minSet_iff, hψ_inf] at hmem
    dsimp only [ψ, x₂] at hmem
    norm_num at hmem
  · intro x
    refine ⟨x₁, mem_singleton 1, ?_⟩
    rw [istanceRel_iff]
    dsimp only [q, ψ, x₁]
    have hx_pos : (0 : ℝ) < x.1 := x.2
    rcases lt_trichotomy x.1 1 with hx1 | hx1 | hx1
    · rw [abs_sub_comm 1 x.1]
      have habs : |x.1 - 1| = -(x.1 - 1) := abs_of_nonpos (sub_nonpos.mpr hx1.le)
      have hmax : max 0 ((1 : ℝ) - x.1) = 1 - x.1 := max_eq_right (sub_nonneg.mpr hx1.le)
      have hinv : (1 : ℝ) ≤ x.1⁻¹ := (one_le_inv₀ hx_pos).mpr hx1.le
      linarith
    · rw [hx1]
      norm_num
    · rw [abs_sub_comm 1 x.1]
      have habs : |x.1 - 1| = x.1 - 1 := abs_of_pos (sub_pos.mpr hx1)
      have hmax : max 0 ((1 : ℝ) - x.1) = 0 := max_eq_left (sub_nonpos.mpr hx1.le)
      have hmul : (1 : ℝ) ≤ x.1 * x.1⁻¹ := by rw [mul_inv_cancel₀ hx_pos.ne']
      nlinarith
  · refine ⟨⟨2, by simp⟩, ?_⟩
    dsimp only [F]
    simp
  · refine ⟨x₁, ?_, ?_⟩
    · dsimp only [q, x₁]
      norm_num
    · change ψ x₁ ≤ 1 / 2 + sInf (Set.range ψ)
      rw [hψ_x₁, hψ_inf]
      norm_num

end CounterexamplesAndWitnesses

end Papers.arxiv_2104_08176
