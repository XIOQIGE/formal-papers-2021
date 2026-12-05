module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-yu Cheng, "Variation of Stratifications
   From Toric GIT", arXiv:2102.02686, https://arxiv.org/abs/2102.02686. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02686.SurfaceVSITExamples

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Blow-Up of $\mathbb{P}^2$ at a Point: Piecewise Cocharacters, Walls, and Table 1 (§5.4)

Formalization under standard Lean axioms of the second half of Section 5.4 (`Bl₁(ℙ²)`, lines
1417–1520, Table 1 `\label{strat_summary_blow_up_P2}`) of Chi-yu Cheng, *Variation of
Stratifications From Toric GIT* (`arXiv:2102.02686v1`), continuing `SurfaceVSITExamples.lean`.

## Main declarations

- **Piecewise worst cocharacters (§5.4.4)**: `bl1P2_worstCochar_empty`, `bl1P2_worstCochar_A`,
  `bl1P2_worstCochar_1`, `bl1P2_worstCochar_3`, `bl1P2_worstCochar_13`.
- **Exact wall enumeration (§5.4.4–5.4.5)**: `bl1P2Wall1`, `bl1P2Wall2`, `bl1P2Wall3`,
  `isTypeOneWall_bl1P2Fan_iff`, `isTypeTwoWall_bl1P2Fan_iff`.
- **6-Region classification (Table 1)**: `Bl1P2Area1`..`Bl1P2Area6`, `bl1P2_ampleCone_partition`,
  `bl1P2_areas_orders_and_equivalences`, `bl1P2_six_regions_classification`.

## Source correspondence

Source: `main.tex` (`arXiv:2102.02686v1`).
- Section 5.4 (lines 1417–1520): Table 1 (`\label{strat_summary_blow_up_P2}`).

## Formalization notes

None.
-/

public section

open AlgebraicGeometry Set Topology TauCeti TauCeti.Toric
open scoped Matrix Pointwise RealInnerProductSpace TensorProduct

namespace Papers.arxiv_2102_02686

section Bl1P2Classification

/-- Piecewise formula for `rAmpleStateWorstCochar` at `∅` on `Bl₁(ℙ²)` (§5.4.4). -/
theorem bl1P2_worstCochar_empty {a₀ a₁ : ℝ} (hD : bl1P2Divisor a₀ a₁ ∈ ampleCone bl1P2Fan)
    (hS : (∅ : Finset bl1P2Fan.Ray) ∈ unstableStateFinset bl1P2Fan) :
    rAmpleStateWorstCochar bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor a₀ a₁) hD hS =
      bl1P2VecEmpty a₀ a₁ :=
  eq_rAmpleStateWorstCochar_of_candidate isProjectiveToricFan_bl1P2Fan hD hS
    (mem_toricCandidateFinset_iff.mpr ⟨∅, Finset.Subset.rfl, bl1P2_proj_empty a₀ a₁,
      mem_toricStateCone_iff.mpr fun _ h ↦ (Finset.notMem_empty _ h).elim⟩)
    fun _ hv' ↦ by
      obtain ⟨Z, hZ, rfl, -⟩ := (mem_toricCandidateFinset_iff).mp hv'
      rw [Finset.subset_empty.mp hZ, bl1P2_proj_empty]

/-- Piecewise formula for `rAmpleStateWorstCochar` at `{0}`, `{2}`, `{0,2}` on `Bl₁(ℙ²)`
(§5.4.4). -/
theorem bl1P2_worstCochar_A {a₀ a₁ : ℝ} (hD : bl1P2Divisor a₀ a₁ ∈ ampleCone bl1P2Fan)
    {S : Finset bl1P2Fan.Ray}
    (hSA : S = {bl1P2Ray 0} ∨ S = {bl1P2Ray 2} ∨ S = {bl1P2Ray 0, bl1P2Ray 2})
    (hS : S ∈ unstableStateFinset bl1P2Fan) :
    rAmpleStateWorstCochar bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor a₀ a₁) hD hS =
      bl1P2VecA a₁ := by
  obtain ⟨ha01, ha1⟩ := (mem_ampleCone_bl1P2Fan_iff a₀ a₁).mp hD
  refine eq_rAmpleStateWorstCochar_of_candidate isProjectiveToricFan_bl1P2Fan hD hS ?_ ?_
  · rw [mem_toricCandidateFinset_iff]
    refine ⟨S, Finset.Subset.rfl, bl1P2_proj_A a₀ a₁ hSA, mem_toricStateCone_iff.mpr fun ρ hρ ↦ ?_⟩
    rcases hSA with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hρ
    · subst hρ; simp
    · subst hρ; simp
    · rcases hρ with rfl | rfl <;> simp
  · intro v' hv'; rw [mem_toricCandidateFinset_iff] at hv'
    obtain ⟨Z, hZS, rfl, hv'S⟩ := hv'
    have hZsub : Z ⊆ {bl1P2Ray 0, bl1P2Ray 2} := hZS.trans <| by
      rcases hSA with rfl | rfl | rfl
      · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
      · exact Finset.singleton_subset_iff.mpr
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact Finset.Subset.rfl
    rcases finset_subset_pair_cases hZsub with rfl | hZA | hZA | hZA
    · rw [bl1P2_proj_empty] at hv'S; have hm := mem_toricStateCone_iff.mp hv'S
      rcases hSA with rfl | rfl | rfl
      · have h0 := hm (bl1P2Ray 0) (Finset.mem_singleton_self _)
        simp only [bl1P2VecEmpty_zero] at h0; linarith
      · have h2 := hm (bl1P2Ray 2) (Finset.mem_singleton_self _)
        simp only [bl1P2VecEmpty_two] at h2; linarith
      · have h0 := hm (bl1P2Ray 0) (Finset.mem_insert_self _ _)
        simp only [bl1P2VecEmpty_zero] at h0; linarith
    · rw [bl1P2_proj_A a₀ a₁ (Or.inl hZA)]
    · rw [bl1P2_proj_A a₀ a₁ (Or.inr (Or.inl hZA))]
    · rw [bl1P2_proj_A a₀ a₁ (Or.inr (Or.inr hZA))]

/-- Piecewise formula for `rAmpleStateWorstCochar` at `{1}` on `Bl₁(ℙ²)` (§5.4.4). -/
theorem bl1P2_worstCochar_1 {a₀ a₁ : ℝ} (hD : bl1P2Divisor a₀ a₁ ∈ ampleCone bl1P2Fan)
    (hS : ({bl1P2Ray 1} : Finset bl1P2Fan.Ray) ∈ unstableStateFinset bl1P2Fan) :
    rAmpleStateWorstCochar bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor a₀ a₁) hD hS =
      if 3 * a₁ ≤ a₀ then bl1P2VecEmpty a₀ a₁ else bl1P2Vec1 a₀ := by
  by_cases h3 : 3 * a₁ ≤ a₀
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn h3).elim]
    refine eq_rAmpleStateWorstCochar_of_candidate isProjectiveToricFan_bl1P2Fan hD hS ?_ ?_
    · rw [mem_toricCandidateFinset_iff]
      exact ⟨∅, Finset.empty_subset _, bl1P2_proj_empty a₀ a₁, mem_toricStateCone_iff.mpr fun ρ hρ ↦
        by rw [Finset.mem_singleton.mp hρ]; simp; linarith⟩
    · intro v' hv'; obtain ⟨Z, hZS, rfl, -⟩ := (mem_toricCandidateFinset_iff).mp hv'
      rcases Finset.subset_singleton_iff.mp hZS with rfl | rfl
      · rw [bl1P2_proj_empty]
      · rw [bl1P2_proj_1, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), bl1P2Vec1_norm_sq,
          bl1P2VecEmpty_norm_sq]; nlinarith [sq_nonneg (a₀ - 3 * a₁)]
  · rw [ite_eq_right_iff.mpr fun hy ↦ (h3 hy).elim]
    refine eq_rAmpleStateWorstCochar_of_candidate isProjectiveToricFan_bl1P2Fan hD hS ?_ ?_
    · rw [mem_toricCandidateFinset_iff]
      exact ⟨{bl1P2Ray 1}, Finset.Subset.rfl, bl1P2_proj_1 a₀ a₁,
        mem_toricStateCone_iff.mpr fun ρ hρ ↦ by rw [Finset.mem_singleton.mp hρ]; simp⟩
    · intro v' hv'; obtain ⟨Z, hZS, rfl, hv'S⟩ := (mem_toricCandidateFinset_iff).mp hv'
      rcases Finset.subset_singleton_iff.mp hZS with rfl | rfl
      · rw [bl1P2_proj_empty] at hv'S
        have h1 := mem_toricStateCone_iff.mp hv'S (bl1P2Ray 1) (Finset.mem_singleton_self _)
        simp only [bl1P2VecEmpty_one] at h1; exact (h3 (by linarith)).elim
      · rw [bl1P2_proj_1]

/-- Piecewise formula for `rAmpleStateWorstCochar` at `{3}` on `Bl₁(ℙ²)` (§5.4.4). -/
theorem bl1P2_worstCochar_3 {a₀ a₁ : ℝ} (hD : bl1P2Divisor a₀ a₁ ∈ ampleCone bl1P2Fan)
    (hS : ({bl1P2Ray 3} : Finset bl1P2Fan.Ray) ∈ unstableStateFinset bl1P2Fan) :
    rAmpleStateWorstCochar bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor a₀ a₁) hD hS =
      bl1P2Vec3 a₀ a₁ := by
  obtain ⟨ha01, ha1⟩ := (mem_ampleCone_bl1P2Fan_iff a₀ a₁).mp hD
  refine eq_rAmpleStateWorstCochar_of_candidate isProjectiveToricFan_bl1P2Fan hD hS ?_ ?_
  · rw [mem_toricCandidateFinset_iff]
    exact ⟨{bl1P2Ray 3}, Finset.Subset.rfl, bl1P2_proj_3 a₀ a₁,
      mem_toricStateCone_iff.mpr fun ρ hρ ↦
        by rw [Finset.mem_singleton.mp hρ]; simp⟩
  · intro v' hv'; obtain ⟨Z, hZS, rfl, hv'S⟩ := (mem_toricCandidateFinset_iff).mp hv'
    rcases Finset.subset_singleton_iff.mp hZS with rfl | rfl
    · rw [bl1P2_proj_empty] at hv'S
      have h3 := mem_toricStateCone_iff.mp hv'S (bl1P2Ray 3) (Finset.mem_singleton_self _)
      simp only [bl1P2VecEmpty_three] at h3; linarith
    · rw [bl1P2_proj_3]

/-- Piecewise formula for `rAmpleStateWorstCochar` at `{1, 3}` on `Bl₁(ℙ²)` (§5.4.4). -/
theorem bl1P2_worstCochar_13 {a₀ a₁ : ℝ} (hD : bl1P2Divisor a₀ a₁ ∈ ampleCone bl1P2Fan)
    (hS : ({bl1P2Ray 1, bl1P2Ray 3} : Finset bl1P2Fan.Ray) ∈ unstableStateFinset bl1P2Fan) :
    rAmpleStateWorstCochar bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor a₀ a₁) hD hS =
      bl1P2Vec3 a₀ a₁ := by
  obtain ⟨ha01, ha1⟩ := (mem_ampleCone_bl1P2Fan_iff a₀ a₁).mp hD
  refine eq_rAmpleStateWorstCochar_of_candidate isProjectiveToricFan_bl1P2Fan hD hS ?_ ?_
  · rw [mem_toricCandidateFinset_iff]
    refine ⟨{bl1P2Ray 3}, Finset.singleton_subset_iff.mpr
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), bl1P2_proj_3 a₀ a₁,
      mem_toricStateCone_iff.mpr fun ρ hρ ↦ ?_⟩
    rcases Finset.mem_insert.mp hρ with rfl | hρ'
    · simp; linarith
    · rw [Finset.mem_singleton.mp hρ']; simp
  · intro v' hv'; obtain ⟨Z, hZS, rfl, hv'S⟩ := (mem_toricCandidateFinset_iff).mp hv'
    rcases finset_subset_pair_cases hZS with rfl | rfl | rfl | rfl
    · rw [bl1P2_proj_empty] at hv'S
      have h3m := mem_toricStateCone_iff.mp hv'S (bl1P2Ray 3)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simp only [bl1P2VecEmpty_three] at h3m; linarith
    · rw [bl1P2_proj_1] at hv'S
      have h3m := mem_toricStateCone_iff.mp hv'S (bl1P2Ray 3)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simp only [bl1P2Vec1_three] at h3m; linarith
    · rw [bl1P2_proj_3]
    · rw [bl1P2_proj_13, norm_zero]; exact norm_nonneg _

/-- The type-one wall `a₀ = 3 a₁` (`Z = ∅`, `ρ = 1`) in `ampleCone bl1P2Fan` (§5.4.4–5.4.5). -/
noncomputable def bl1P2Wall1 : Set (PicardReal bl1P2Fan) :=
  {D | ∃ a₀ a₁ : ℝ, D = bl1P2Divisor a₀ a₁ ∧ a₁ < a₀ ∧ 0 < a₁ ∧ a₀ = 3 * a₁}

/-- The first type-two wall `a₀ = (1 + √(3/2)) a₁` (`{0}`, `{3}`) in `ampleCone bl1P2Fan`. -/
noncomputable def bl1P2Wall2 : Set (PicardReal bl1P2Fan) :=
  {D | ∃ a₀ a₁ : ℝ, D = bl1P2Divisor a₀ a₁ ∧ a₁ < a₀ ∧ 0 < a₁ ∧
    a₀ = (1 + Real.sqrt (3 / 2)) * a₁}

/-- The second type-two wall `a₀ = √(3/2) a₁` (`{0}`, `{1}`) in `ampleCone bl1P2Fan`. -/
noncomputable def bl1P2Wall3 : Set (PicardReal bl1P2Fan) :=
  {D | ∃ a₀ a₁ : ℝ, D = bl1P2Divisor a₀ a₁ ∧ a₁ < a₀ ∧ 0 < a₁ ∧ a₀ = Real.sqrt (3 / 2) * a₁}

private theorem bl1P2_sqrt_bounds :
    1 < Real.sqrt (3 / 2) ∧ Real.sqrt (3 / 2) < 2 ∧ (Real.sqrt (3 / 2)) ^ 2 = 3 / 2 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num),
    Real.sq_sqrt (by norm_num)⟩

private theorem bl1P2_norm_lt_v3_vA_iff {a₀ a₁ : ℝ} (ha01 : a₁ < a₀) (ha1 : 0 < a₁) :
    (‖bl1P2Vec3 a₀ a₁‖ < ‖bl1P2VecA a₁‖ ↔ a₀ < (1 + Real.sqrt (3 / 2)) * a₁) ∧
    (‖bl1P2VecA a₁‖ < ‖bl1P2Vec3 a₀ a₁‖ ↔ (1 + Real.sqrt (3 / 2)) * a₁ < a₀) ∧
    (‖bl1P2Vec1 a₀‖ < ‖bl1P2VecA a₁‖ ↔ a₀ < Real.sqrt (3 / 2) * a₁) ∧
    (‖bl1P2VecA a₁‖ < ‖bl1P2Vec1 a₀‖ ↔ Real.sqrt (3 / 2) * a₁ < a₀) := by
  have hs := bl1P2_sqrt_bounds
  have hpos3A : 0 < a₀ - (1 - Real.sqrt (3 / 2)) * a₁ := by nlinarith
  have hpos1A : 0 < a₀ + Real.sqrt (3 / 2) * a₁ := by nlinarith
  have hid3A : ‖bl1P2Vec3 a₀ a₁‖ ^ 2 - ‖bl1P2VecA a₁‖ ^ 2 =
      (a₀ - (1 + Real.sqrt (3 / 2)) * a₁) * (a₀ - (1 - Real.sqrt (3 / 2)) * a₁) / 3 := by
    rw [bl1P2Vec3_norm_sq, bl1P2VecA_norm_sq]
    linear_combination (a₁ ^ 2 / 3) * hs.2.2
  have hid1A : ‖bl1P2Vec1 a₀‖ ^ 2 - ‖bl1P2VecA a₁‖ ^ 2 =
      (a₀ - Real.sqrt (3 / 2) * a₁) * (a₀ + Real.sqrt (3 / 2) * a₁) / 3 := by
    rw [bl1P2Vec1_norm_sq, bl1P2VecA_norm_sq]
    linear_combination (a₁ ^ 2 / 3) * hs.2.2
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← sub_lt_zero]
  · rw [hid3A]; exact ⟨fun h ↦ by nlinarith, fun h ↦ div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (sub_neg.mpr h) hpos3A) (by norm_num)⟩
  · rw [← neg_lt_neg_iff, neg_zero, neg_sub, hid3A]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ div_pos (mul_pos (sub_pos.mpr h) hpos3A) (by norm_num)⟩
  · rw [hid1A]; exact ⟨fun h ↦ by nlinarith, fun h ↦ div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (sub_neg.mpr h) hpos1A) (by norm_num)⟩
  · rw [← neg_lt_neg_iff, neg_zero, neg_sub, hid1A]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ div_pos (mul_pos (sub_pos.mpr h) hpos1A) (by norm_num)⟩

private theorem bl1P2_subspace_eq_A {Z : Finset bl1P2Fan.Ray}
    (hZ : Z = {bl1P2Ray 0} ∨ Z = {bl1P2Ray 2} ∨ Z = {bl1P2Ray 0, bl1P2Ray 2}) :
    toricStateSubspace bl1P2Fan Z = toricStateSubspace bl1P2Fan {bl1P2Ray 0} := by
  ext v; obtain ⟨⟨c, d⟩, rfl, -⟩ := exists_unique_bl1P2OneParamVec v
  rcases hZ with rfl | rfl | rfl <;>
    simp [mem_toricStateSubspace_iff, Finset.mem_insert, Finset.mem_singleton]

private theorem bl1P2_proj_neg_ne_zero {a₀ a₁ : ℝ} (ha01 : a₁ < a₀) (ha1 : 0 < a₁) :
    bl1P2VecA a₁ ≠ 0 ∧ bl1P2Vec1 a₀ ≠ 0 ∧ bl1P2Vec3 a₀ a₁ ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := congrArg (fun v : OneParamEuclidean bl1P2Fan ↦ v.1.ofLp (bl1P2Ray 1)) h
    simp at this; linarith
  · have := congrArg (fun v : OneParamEuclidean bl1P2Fan ↦ v.1.ofLp (bl1P2Ray 0)) h
    simp at this; linarith
  · have := congrArg (fun v : OneParamEuclidean bl1P2Fan ↦ v.1.ofLp (bl1P2Ray 1)) h
    simp at this; linarith

private theorem bl1P2_subspace_insert_eq_or_bot {Z : Finset bl1P2Fan.Ray}
    (hZ : Z ∈ unstableStateFinset bl1P2Fan) (hZne : Z ≠ ∅) (k : Fin 4) :
    toricStateSubspace bl1P2Fan (insert (bl1P2Ray k) Z) = toricStateSubspace bl1P2Fan Z ∨
      toricStateSubspace bl1P2Fan (insert (bl1P2Ray k) Z) = ⊥ := by
  rcases (bl1P2_unstableStateFinset_iff Z).mp hZ with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hZne rfl).elim
  · fin_cases k
    · left; simp
    · right; rw [eq_bot_iff]; intro v hv
      obtain ⟨⟨c, d⟩, rfl, -⟩ := exists_unique_bl1P2OneParamVec v
      have h0 := mem_toricStateSubspace_iff.mp hv (bl1P2Ray 0) (by simp)
      have h1 := mem_toricStateSubspace_iff.mp hv (bl1P2Ray 1) (by simp)
      rw [bl1P2OneParamVec_zero] at h0; rw [bl1P2OneParamVec_one] at h1
      subst h0 h1; ext ρ; obtain ⟨m, rfl⟩ := bl1P2Ray.surjective ρ; fin_cases m <;> simp
    · left; ext v; obtain ⟨⟨c, d⟩, rfl, -⟩ := exists_unique_bl1P2OneParamVec v
      simp [mem_toricStateSubspace_iff, Finset.mem_insert]
    · right; rw [eq_bot_iff]; intro v hv
      obtain ⟨⟨c, d⟩, rfl, -⟩ := exists_unique_bl1P2OneParamVec v
      have h0 := mem_toricStateSubspace_iff.mp hv (bl1P2Ray 0) (by simp)
      have h3 := mem_toricStateSubspace_iff.mp hv (bl1P2Ray 3) (by simp)
      rw [bl1P2OneParamVec_zero] at h0; rw [bl1P2OneParamVec_three] at h3
      have hd : d = 0 := by linarith
      subst h0 hd; ext ρ; obtain ⟨m, rfl⟩ := bl1P2Ray.surjective ρ; fin_cases m <;> simp
  · fin_cases k
    · left; ext v; obtain ⟨⟨c, d⟩, rfl, -⟩ := exists_unique_bl1P2OneParamVec v
      simp [mem_toricStateSubspace_iff, Finset.mem_insert]
    · right; rw [eq_bot_iff]; intro v hv
      obtain ⟨⟨c, d⟩, rfl, -⟩ := exists_unique_bl1P2OneParamVec v
      have h2 := mem_toricStateSubspace_iff.mp hv (bl1P2Ray 2) (by simp)
      have h1 := mem_toricStateSubspace_iff.mp hv (bl1P2Ray 1) (by simp)
      rw [bl1P2OneParamVec_two] at h2; rw [bl1P2OneParamVec_one] at h1
      subst h2 h1; ext ρ; obtain ⟨m, rfl⟩ := bl1P2Ray.surjective ρ; fin_cases m <;> simp
    · left; simp
    · right; rw [eq_bot_iff]; intro v hv
      obtain ⟨⟨c, d⟩, rfl, -⟩ := exists_unique_bl1P2OneParamVec v
      have h2 := mem_toricStateSubspace_iff.mp hv (bl1P2Ray 2) (by simp)
      have h3 := mem_toricStateSubspace_iff.mp hv (bl1P2Ray 3) (by simp)
      rw [bl1P2OneParamVec_two] at h2; rw [bl1P2OneParamVec_three] at h3
      have hd : d = 0 := by linarith
      subst h2 hd; ext ρ; obtain ⟨m, rfl⟩ := bl1P2Ray.surjective ρ; fin_cases m <;> simp
  · fin_cases k
    · left; simp
    · right; rw [eq_bot_iff]; intro v hv
      obtain ⟨⟨c, d⟩, rfl, -⟩ := exists_unique_bl1P2OneParamVec v
      have h0 := mem_toricStateSubspace_iff.mp hv (bl1P2Ray 0) (by simp)
      have h1 := mem_toricStateSubspace_iff.mp hv (bl1P2Ray 1) (by simp)
      rw [bl1P2OneParamVec_zero] at h0; rw [bl1P2OneParamVec_one] at h1
      subst h0 h1; ext ρ; obtain ⟨m, rfl⟩ := bl1P2Ray.surjective ρ; fin_cases m <;> simp
    · left; simp
    · right; rw [eq_bot_iff]; intro v hv
      obtain ⟨⟨c, d⟩, rfl, -⟩ := exists_unique_bl1P2OneParamVec v
      have h0 := mem_toricStateSubspace_iff.mp hv (bl1P2Ray 0) (by simp)
      have h3 := mem_toricStateSubspace_iff.mp hv (bl1P2Ray 3) (by simp)
      rw [bl1P2OneParamVec_zero] at h0; rw [bl1P2OneParamVec_three] at h3
      have hd : d = 0 := by linarith
      subst h0 hd; ext ρ; obtain ⟨m, rfl⟩ := bl1P2Ray.surjective ρ; fin_cases m <;> simp
  · fin_cases k
    · right; rw [eq_bot_iff]; intro v hv
      obtain ⟨⟨c, d⟩, rfl, -⟩ := exists_unique_bl1P2OneParamVec v
      have h0 := mem_toricStateSubspace_iff.mp hv (bl1P2Ray 0) (by simp)
      have h1 := mem_toricStateSubspace_iff.mp hv (bl1P2Ray 1) (by simp)
      rw [bl1P2OneParamVec_zero] at h0; rw [bl1P2OneParamVec_one] at h1
      subst h0 h1; ext ρ; obtain ⟨m, rfl⟩ := bl1P2Ray.surjective ρ; fin_cases m <;> simp
    · left; simp
    · right; rw [eq_bot_iff]; intro v hv
      obtain ⟨⟨c, d⟩, rfl, -⟩ := exists_unique_bl1P2OneParamVec v
      have h2 := mem_toricStateSubspace_iff.mp hv (bl1P2Ray 2) (by simp)
      have h1 := mem_toricStateSubspace_iff.mp hv (bl1P2Ray 1) (by simp)
      rw [bl1P2OneParamVec_two] at h2; rw [bl1P2OneParamVec_one] at h1
      subst h2 h1; ext ρ; obtain ⟨m, rfl⟩ := bl1P2Ray.surjective ρ; fin_cases m <;> simp
    · right; rw [eq_bot_iff]; intro v hv
      obtain ⟨⟨c, d⟩, rfl, -⟩ := exists_unique_bl1P2OneParamVec v
      have h1 := mem_toricStateSubspace_iff.mp hv (bl1P2Ray 1) (by simp)
      have h3 := mem_toricStateSubspace_iff.mp hv (bl1P2Ray 3) (by simp)
      rw [bl1P2OneParamVec_one] at h1; rw [bl1P2OneParamVec_three] at h3
      have hc : c = 0 := by linarith
      subst hc h1; ext ρ; obtain ⟨m, rfl⟩ := bl1P2Ray.surjective ρ; fin_cases m <;> simp
  · fin_cases k
    · right; rw [eq_bot_iff]; intro v hv
      obtain ⟨⟨c, d⟩, rfl, -⟩ := exists_unique_bl1P2OneParamVec v
      have h0 := mem_toricStateSubspace_iff.mp hv (bl1P2Ray 0) (by simp)
      have h3 := mem_toricStateSubspace_iff.mp hv (bl1P2Ray 3) (by simp)
      rw [bl1P2OneParamVec_zero] at h0; rw [bl1P2OneParamVec_three] at h3
      have hd : d = 0 := by linarith
      subst h0 hd; ext ρ; obtain ⟨m, rfl⟩ := bl1P2Ray.surjective ρ; fin_cases m <;> simp
    · right; rw [eq_bot_iff]; intro v hv
      obtain ⟨⟨c, d⟩, rfl, -⟩ := exists_unique_bl1P2OneParamVec v
      have h1 := mem_toricStateSubspace_iff.mp hv (bl1P2Ray 1) (by simp)
      have h3 := mem_toricStateSubspace_iff.mp hv (bl1P2Ray 3) (by simp)
      rw [bl1P2OneParamVec_one] at h1; rw [bl1P2OneParamVec_three] at h3
      have hc : c = 0 := by linarith
      subst hc h1; ext ρ; obtain ⟨m, rfl⟩ := bl1P2Ray.surjective ρ; fin_cases m <;> simp
    · right; rw [eq_bot_iff]; intro v hv
      obtain ⟨⟨c, d⟩, rfl, -⟩ := exists_unique_bl1P2OneParamVec v
      have h2 := mem_toricStateSubspace_iff.mp hv (bl1P2Ray 2) (by simp)
      have h3 := mem_toricStateSubspace_iff.mp hv (bl1P2Ray 3) (by simp)
      rw [bl1P2OneParamVec_two] at h2; rw [bl1P2OneParamVec_three] at h3
      have hd : d = 0 := by linarith
      subst h2 hd; ext ρ; obtain ⟨m, rfl⟩ := bl1P2Ray.surjective ρ; fin_cases m <;> simp
    · left; simp
  · left
    exact eq_bot_iff.mpr ((toricStateSubspace_antitone (Finset.subset_insert _ _)).trans
      bl1P2_subspace_13_eq_bot.le) |>.trans bl1P2_subspace_13_eq_bot.symm

private theorem bl1P2_locus_empty_one_eq :
    toricProjEqualLocus bl1P2Fan ∅ {bl1P2Ray 1} = bl1P2Wall1 := by
  ext D; rw [mem_toricProjEqualLocus_iff]
  constructor
  · rintro ⟨hDamp, hproj⟩
    obtain ⟨⟨a₀, a₁⟩, rfl⟩ := (exists_unique_bl1P2Divisor D).exists
    obtain ⟨ha01, ha1⟩ := (mem_ampleCone_bl1P2Fan_iff a₀ a₁).mp hDamp
    have hp' := congrArg (fun v : OneParamEuclidean bl1P2Fan ↦ v.1.ofLp (bl1P2Ray 1))
      (congrArg Neg.neg hproj)
    dsimp only at hp'
    rw [bl1P2_proj_empty, bl1P2_proj_1] at hp'
    simp at hp'
    exact ⟨a₀, a₁, rfl, ha01, ha1, by linarith⟩
  · rintro ⟨a₀, a₁, rfl, ha01, ha1, heq⟩
    refine ⟨(mem_ampleCone_bl1P2Fan_iff a₀ a₁).mpr ⟨ha01, ha1⟩, neg_injective ?_⟩
    rw [bl1P2_proj_empty, bl1P2_proj_1]
    apply oneParamEuclidean_ext; intro ν; obtain ⟨m, rfl⟩ := bl1P2Ray.surjective ν
    fin_cases m <;> simp <;> linarith

/-- `Bl₁(ℙ²)` has the unique type-one wall `a₀ = 3 a₁` (§5.4.4–5.4.5). -/
theorem isTypeOneWall_bl1P2Fan_iff (H : Set (PicardReal bl1P2Fan)) :
    IsTypeOneWall bl1P2Fan H ↔ H = bl1P2Wall1 := by
  rw [isTypeOneWall_def]; constructor
  · rintro ⟨⟨D₀, hD₀H⟩, hsub, Z, ρ, hZ, _, hcod, rfl⟩
    rw [finrank_toricStateSubspace_insert_add_one_iff] at hcod
    have hD₀amp : D₀ ∈ ampleCone bl1P2Fan := hsub.subset hD₀H
    obtain ⟨⟨b₀, b₁⟩, hbD⟩ := (exists_unique_bl1P2Divisor D₀).exists
    dsimp only at hbD; subst hbD
    obtain ⟨hb01, hb1⟩ := (mem_ampleCone_bl1P2Fan_iff b₀ b₁).mp hD₀amp
    obtain ⟨k, rfl⟩ := bl1P2Ray.surjective ρ
    by_cases hZe : Z = ∅
    · subst hZe
      have hp' := congrArg Neg.neg (mem_toricProjEqualLocus_iff.mp hD₀H).2
      change -orthProj _ _ = -orthProj _ _ at hp'
      rw [bl1P2_proj_empty] at hp'
      fin_cases k
      · change bl1P2VecEmpty b₀ b₁ = -orthProj (toricStateSubspace bl1P2Fan {bl1P2Ray 0})
            (picardRieszDual bl1P2Fan (bl1P2Divisor b₀ b₁)) at hp'
        rw [bl1P2_proj_A b₀ b₁ (Or.inl rfl)] at hp'
        have hc := congrArg (fun v : OneParamEuclidean bl1P2Fan ↦ v.1.ofLp (bl1P2Ray 0)) hp'
        simp at hc; linarith
      · exact bl1P2_locus_empty_one_eq
      · change bl1P2VecEmpty b₀ b₁ = -orthProj (toricStateSubspace bl1P2Fan {bl1P2Ray 2})
            (picardRieszDual bl1P2Fan (bl1P2Divisor b₀ b₁)) at hp'
        rw [bl1P2_proj_A b₀ b₁ (Or.inr (Or.inl rfl))] at hp'
        have hc := congrArg (fun v : OneParamEuclidean bl1P2Fan ↦ v.1.ofLp (bl1P2Ray 0)) hp'
        simp at hc; linarith
      · change bl1P2VecEmpty b₀ b₁ = -orthProj (toricStateSubspace bl1P2Fan {bl1P2Ray 3})
            (picardRieszDual bl1P2Fan (bl1P2Divisor b₀ b₁)) at hp'
        rw [bl1P2_proj_3] at hp'
        have hc := congrArg (fun v : OneParamEuclidean bl1P2Fan ↦ v.1.ofLp (bl1P2Ray 3)) hp'
        simp at hc; linarith
    · exfalso
      rcases bl1P2_subspace_insert_eq_or_bot hZ hZe k with heq | hbot
      · rw [heq] at hcod; exact lt_irrefl _ hcod
      · have heq := congrArg Neg.neg (mem_toricProjEqualLocus_iff.mp hD₀H).2
        change -orthProj _ _ = -orthProj _ _ at heq
        rw [hbot, orthProj_bot, neg_zero] at heq
        rcases (bl1P2_unstableStateFinset_iff Z).mp hZ with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hZe rfl
        · rw [bl1P2_proj_A b₀ b₁ (Or.inl rfl)] at heq
          exact (bl1P2_proj_neg_ne_zero hb01 hb1).1 heq
        · rw [bl1P2_proj_A b₀ b₁ (Or.inr (Or.inl rfl))] at heq
          exact (bl1P2_proj_neg_ne_zero hb01 hb1).1 heq
        · rw [bl1P2_proj_A b₀ b₁ (Or.inr (Or.inr rfl))] at heq
          exact (bl1P2_proj_neg_ne_zero hb01 hb1).1 heq
        · rw [bl1P2_proj_1] at heq; exact (bl1P2_proj_neg_ne_zero hb01 hb1).2.1 heq
        · rw [bl1P2_proj_3] at heq; exact (bl1P2_proj_neg_ne_zero hb01 hb1).2.2 heq
        · rw [bl1P2_subspace_13_eq_bot] at hcod; exact not_lt_of_ge bot_le hcod
  · rintro rfl
    refine ⟨⟨bl1P2Divisor 3 1, 3, 1, rfl, by norm_num, by norm_num, by norm_num⟩,
      ssubset_iff_subset_ne.mpr ⟨fun D ⟨a₀, a₁, hD, ha01, ha1, _⟩ ↦
        hD ▸ (mem_ampleCone_bl1P2Fan_iff a₀ a₁).mpr ⟨ha01, ha1⟩, fun hamp ↦ ?_⟩,
      ∅, bl1P2Ray 1, (bl1P2_unstableStateFinset_iff _).mpr (Or.inl rfl),
      (bl1P2_unstableStateFinset_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
      (finrank_toricStateSubspace_insert_add_one_iff _ _ _).mpr
        (lt_of_le_of_ne (toricStateSubspace_antitone (Finset.subset_insert _ _)) fun h ↦ by
          have hv : bl1P2OneParamVec 0 1 ∈
              toricStateSubspace bl1P2Fan (insert (bl1P2Ray 1) ∅) := by
            rw [h]
            exact mem_toricStateSubspace_iff.mpr fun _ h' ↦ (Finset.notMem_empty _ h').elim
          simpa using mem_toricStateSubspace_iff.mp hv (bl1P2Ray 1) (Finset.mem_insert_self _ _)),
      bl1P2_locus_empty_one_eq.symm⟩
    have h21 : bl1P2Divisor 2 1 ∈ ampleCone bl1P2Fan :=
      (mem_ampleCone_bl1P2Fan_iff 2 1).mpr ⟨by norm_num, by norm_num⟩
    rw [← hamp] at h21
    obtain ⟨a₀, a₁, heqD, _, _, ha3⟩ := h21
    obtain ⟨h2, h1⟩ := bl1P2Divisor_inj heqD
    linarith

private theorem bl1P2_normLocus_A3 {Z : Finset bl1P2Fan.Ray}
    (hZA : Z = {bl1P2Ray 0} ∨ Z = {bl1P2Ray 2} ∨ Z = {bl1P2Ray 0, bl1P2Ray 2}) :
    toricProjNormEqualLocus bl1P2Fan Z {bl1P2Ray 3} = bl1P2Wall2 := by
  have hs := bl1P2_sqrt_bounds
  ext D; rw [mem_toricProjNormEqualLocus_iff]
  obtain ⟨⟨a₀, a₁⟩, rfl⟩ := (exists_unique_bl1P2Divisor D).exists
  rw [mem_ampleCone_bl1P2Fan_iff, ← norm_neg (orthProj (toricStateSubspace bl1P2Fan Z) _),
    ← norm_neg (orthProj (toricStateSubspace bl1P2Fan {bl1P2Ray 3}) _),
    bl1P2_proj_A a₀ a₁ hZA, bl1P2_proj_3]
  constructor
  · rintro ⟨⟨ha01, ha1⟩, hnorm⟩
    have hn := bl1P2_norm_lt_v3_vA_iff ha01 ha1
    have hne1 : ¬ a₀ < (1 + Real.sqrt (3 / 2)) * a₁ := by rw [← hn.1, hnorm]; exact lt_irrefl _
    have hne2 : ¬ (1 + Real.sqrt (3 / 2)) * a₁ < a₀ := by rw [← hn.2.1, hnorm]; exact lt_irrefl _
    exact ⟨a₀, a₁, rfl, ha01, ha1, le_antisymm (not_lt.mp hne2) (not_lt.mp hne1)⟩
  · rintro ⟨b₀, b₁, heqD, hb01, hb1, hb⟩
    obtain ⟨rfl, rfl⟩ := bl1P2Divisor_inj heqD
    refine ⟨⟨hb01, hb1⟩, ?_⟩
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), bl1P2VecA_norm_sq, bl1P2Vec3_norm_sq, hb]
    linear_combination (-(a₁ ^ 2) / 3) * hs.2.2

private theorem bl1P2_normLocus_A1 {Z : Finset bl1P2Fan.Ray}
    (hZA : Z = {bl1P2Ray 0} ∨ Z = {bl1P2Ray 2} ∨ Z = {bl1P2Ray 0, bl1P2Ray 2}) :
    toricProjNormEqualLocus bl1P2Fan Z {bl1P2Ray 1} = bl1P2Wall3 := by
  have hs := bl1P2_sqrt_bounds
  ext D; rw [mem_toricProjNormEqualLocus_iff]
  obtain ⟨⟨a₀, a₁⟩, rfl⟩ := (exists_unique_bl1P2Divisor D).exists
  rw [mem_ampleCone_bl1P2Fan_iff, ← norm_neg (orthProj (toricStateSubspace bl1P2Fan Z) _),
    ← norm_neg (orthProj (toricStateSubspace bl1P2Fan {bl1P2Ray 1}) _),
    bl1P2_proj_A a₀ a₁ hZA, bl1P2_proj_1]
  constructor
  · rintro ⟨⟨ha01, ha1⟩, hnorm⟩
    have hn := bl1P2_norm_lt_v3_vA_iff ha01 ha1
    have hne1 : ¬ a₀ < Real.sqrt (3 / 2) * a₁ := by rw [← hn.2.2.1, hnorm]; exact lt_irrefl _
    have hne2 : ¬ Real.sqrt (3 / 2) * a₁ < a₀ := by rw [← hn.2.2.2, hnorm]; exact lt_irrefl _
    exact ⟨a₀, a₁, rfl, ha01, ha1, le_antisymm (not_lt.mp hne2) (not_lt.mp hne1)⟩
  · rintro ⟨b₀, b₁, heqD, hb01, hb1, hb⟩
    obtain ⟨rfl, rfl⟩ := bl1P2Divisor_inj heqD
    refine ⟨⟨hb01, hb1⟩, ?_⟩
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), bl1P2VecA_norm_sq, bl1P2Vec1_norm_sq, hb]
    linear_combination (-(a₁ ^ 2) / 3) * hs.2.2

/-- `Bl₁(ℙ²)` has exact two type-two walls: `a₀ = (1 + √(3/2))a₁` and `a₀ = √(3/2)a₁` (§5.4.5).
-/
theorem isTypeTwoWall_bl1P2Fan_iff (H : Set (PicardReal bl1P2Fan)) :
    IsTypeTwoWall bl1P2Fan H ↔ H = bl1P2Wall2 ∨ H = bl1P2Wall3 := by
  rw [isTypeTwoWall_def]; have hs := bl1P2_sqrt_bounds
  have h0_top : toricStateSubspace bl1P2Fan ∅ = ⊤ :=
    eq_top_iff.mpr fun v _ ↦ mem_toricStateSubspace_iff.mpr fun _ h ↦ (Finset.notMem_empty _ h).elim
  have hsymm (Z₁ Z₂ : Finset bl1P2Fan.Ray) :
      toricProjNormEqualLocus bl1P2Fan Z₁ Z₂ = toricProjNormEqualLocus bl1P2Fan Z₂ Z₁ := by
    ext D; simp only [mem_toricProjNormEqualLocus_iff]; rw [eq_comm]
  have h13_ne (D₀ : PicardReal bl1P2Fan)
      (h : D₀ ∈ toricProjNormEqualLocus bl1P2Fan {bl1P2Ray 1} {bl1P2Ray 3}) : False := by
    obtain ⟨⟨a₀, a₁⟩, rfl⟩ := (exists_unique_bl1P2Divisor D₀).exists
    rw [mem_toricProjNormEqualLocus_iff, mem_ampleCone_bl1P2Fan_iff] at h
    have hn := congrArg (· ^ 2) h.2
    rw [← norm_neg (orthProj (toricStateSubspace bl1P2Fan {bl1P2Ray 1}) _),
      ← norm_neg (orthProj (toricStateSubspace bl1P2Fan {bl1P2Ray 3}) _),
      bl1P2_proj_1, bl1P2_proj_3] at hn
    simp only [bl1P2Vec1_norm_sq, bl1P2Vec3_norm_sq] at hn
    nlinarith [h.1.1, h.1.2]
  constructor
  · rintro ⟨⟨D₀, hD₀H⟩, _, Z₁, Z₂, hZ₁, hZ₂, h12, h21, rfl⟩
    have hcase {S : Finset bl1P2Fan.Ray} (hS : S ∈ unstableStateFinset bl1P2Fan)
        (h_not_top : toricStateSubspace bl1P2Fan S ≠ ⊤)
        (h_not_bot : toricStateSubspace bl1P2Fan S ≠ ⊥) :
        (S = {bl1P2Ray 0} ∨ S = {bl1P2Ray 2} ∨ S = {bl1P2Ray 0, bl1P2Ray 2}) ∨
          S = {bl1P2Ray 1} ∨ S = {bl1P2Ray 3} := by
      rcases (bl1P2_unstableStateFinset_iff S).mp hS with rfl | h | h | h | h | h | rfl
      · exact (h_not_top h0_top).elim
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact (h_not_bot bl1P2_subspace_13_eq_bot).elim
    rcases hcase hZ₁ (fun h ↦ h21 (h ▸ le_top)) (fun h ↦ h12 (h ▸ bot_le)) with hA1 | rfl | rfl
    · rcases hcase hZ₂ (fun h ↦ h12 (h ▸ le_top)) (fun h ↦ h21 (h ▸ bot_le)) with hA2 | rfl | rfl
      · exact (h12 (by rw [bl1P2_subspace_eq_A hA1, bl1P2_subspace_eq_A hA2])).elim
      · exact Or.inr (bl1P2_normLocus_A1 hA1)
      · exact Or.inl (bl1P2_normLocus_A3 hA1)
    · rcases hcase hZ₂ (fun h ↦ h12 (h ▸ le_top)) (fun h ↦ h21 (h ▸ bot_le)) with hA2 | rfl | rfl
      · exact Or.inr (by rw [hsymm, bl1P2_normLocus_A1 hA2])
      · exact (h12 le_rfl).elim
      · exact (h13_ne D₀ hD₀H).elim
    · rcases hcase hZ₂ (fun h ↦ h12 (h ▸ le_top)) (fun h ↦ h21 (h ▸ bot_le)) with hA2 | rfl | rfl
      · exact Or.inl (by rw [hsymm, bl1P2_normLocus_A3 hA2])
      · exact (h13_ne D₀ (hsymm _ _ ▸ hD₀H)).elim
      · exact (h12 le_rfl).elim
  · rintro (rfl | rfl)
    · refine ⟨⟨bl1P2Divisor (1 + Real.sqrt (3 / 2)) 1, 1 + Real.sqrt (3 / 2), 1, rfl,
          by linarith, one_pos, by ring⟩,
        ssubset_iff_subset_ne.mpr ⟨fun D ⟨a₀, a₁, hD, ha01, ha1, _⟩ ↦
          hD ▸ (mem_ampleCone_bl1P2Fan_iff a₀ a₁).mpr ⟨ha01, ha1⟩, fun hamp ↦ ?_⟩,
        {bl1P2Ray 0}, {bl1P2Ray 3},
        (bl1P2_unstableStateFinset_iff _).mpr (Or.inr (Or.inl rfl)),
        (bl1P2_unstableStateFinset_iff _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
        fun h ↦ by
          have hv := mem_toricStateSubspace_iff.mp (h (by simp : bl1P2OneParamVec 0 1 ∈
            toricStateSubspace bl1P2Fan {bl1P2Ray 0})) (bl1P2Ray 3) (Finset.mem_singleton_self _)
          simp at hv,
        fun h ↦ by
          have hv := mem_toricStateSubspace_iff.mp (h (by simp : bl1P2OneParamVec 1 (-1) ∈
            toricStateSubspace bl1P2Fan {bl1P2Ray 3})) (bl1P2Ray 0) (Finset.mem_singleton_self _)
          simp at hv,
        (bl1P2_normLocus_A3 (Or.inl rfl)).symm⟩
      have h31 : bl1P2Divisor 3 1 ∈ ampleCone bl1P2Fan :=
        (mem_ampleCone_bl1P2Fan_iff 3 1).mpr ⟨by norm_num, by norm_num⟩
      rw [← hamp] at h31; obtain ⟨a₀, a₁, heqD, _, _, heq⟩ := h31
      obtain ⟨h2, h1⟩ := bl1P2Divisor_inj heqD
      rw [← h2, ← h1] at heq; nlinarith [hs.1, hs.2.1]
    · refine ⟨⟨bl1P2Divisor (Real.sqrt (3 / 2)) 1, Real.sqrt (3 / 2), 1, rfl,
          hs.1, one_pos, by ring⟩,
        ssubset_iff_subset_ne.mpr ⟨fun D ⟨a₀, a₁, hD, ha01, ha1, _⟩ ↦
          hD ▸ (mem_ampleCone_bl1P2Fan_iff a₀ a₁).mpr ⟨ha01, ha1⟩, fun hamp ↦ ?_⟩,
        {bl1P2Ray 0}, {bl1P2Ray 1},
        (bl1P2_unstableStateFinset_iff _).mpr (Or.inr (Or.inl rfl)),
        (bl1P2_unstableStateFinset_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
        fun h ↦ by
          have hv := mem_toricStateSubspace_iff.mp (h (by simp : bl1P2OneParamVec 0 1 ∈
            toricStateSubspace bl1P2Fan {bl1P2Ray 0})) (bl1P2Ray 1) (Finset.mem_singleton_self _)
          simp at hv,
        fun h ↦ by
          have hv := mem_toricStateSubspace_iff.mp (h (by simp : bl1P2OneParamVec 1 0 ∈
            toricStateSubspace bl1P2Fan {bl1P2Ray 1})) (bl1P2Ray 0) (Finset.mem_singleton_self _)
          simp at hv,
        (bl1P2_normLocus_A1 (Or.inl rfl)).symm⟩
      have h21 : bl1P2Divisor 2 1 ∈ ampleCone bl1P2Fan :=
        (mem_ampleCone_bl1P2Fan_iff 2 1).mpr ⟨by norm_num, by norm_num⟩
      rw [← hamp] at h21; obtain ⟨a₀, a₁, heqD, _, _, heq⟩ := h21
      obtain ⟨h2, h1⟩ := bl1P2Divisor_inj heqD
      rw [← h2, ← h1] at heq; nlinarith [hs.1, hs.2.1]

/-- Region 1 of `ampleCone bl1P2Fan`: `0 < a₁ ∧ 3 * a₁ ≤ a₀` (Table 1,
`\label{strat_summary_blow_up_P2}`). -/
def Bl1P2Area1 (a₀ a₁ : ℝ) : Prop := 0 < a₁ ∧ 3 * a₁ ≤ a₀

/-- Region 2 of `ampleCone bl1P2Fan`: `(1 + √(3/2)) * a₁ < a₀ < 3 * a₁` (Table 1). -/
def Bl1P2Area2 (a₀ a₁ : ℝ) : Prop :=
  0 < a₁ ∧ (1 + Real.sqrt (3 / 2)) * a₁ < a₀ ∧ a₀ < 3 * a₁

/-- Region 3 (Wall 2) of `ampleCone bl1P2Fan`: `a₀ = (1 + √(3/2)) * a₁` (Table 1). -/
def Bl1P2Area3 (a₀ a₁ : ℝ) : Prop := 0 < a₁ ∧ a₀ = (1 + Real.sqrt (3 / 2)) * a₁

/-- Region 4 of `ampleCone bl1P2Fan`: `√(3/2) * a₁ < a₀ < (1 + √(3/2)) * a₁` (Table 1). -/
def Bl1P2Area4 (a₀ a₁ : ℝ) : Prop :=
  0 < a₁ ∧ Real.sqrt (3 / 2) * a₁ < a₀ ∧ a₀ < (1 + Real.sqrt (3 / 2)) * a₁

/-- Region 5 (Wall 1) of `ampleCone bl1P2Fan`: `a₀ = √(3/2) * a₁` (Table 1). -/
def Bl1P2Area5 (a₀ a₁ : ℝ) : Prop := 0 < a₁ ∧ a₀ = Real.sqrt (3 / 2) * a₁

/-- Region 6 of `ampleCone bl1P2Fan`: `a₁ < a₀ < √(3/2) * a₁` (Table 1). -/
def Bl1P2Area6 (a₀ a₁ : ℝ) : Prop := 0 < a₁ ∧ a₁ < a₀ ∧ a₀ < Real.sqrt (3 / 2) * a₁

theorem bl1P2_ampleCone_partition (a₀ a₁ : ℝ) :
    bl1P2Divisor a₀ a₁ ∈ ampleCone bl1P2Fan ↔
      Bl1P2Area1 a₀ a₁ ∨ Bl1P2Area2 a₀ a₁ ∨ Bl1P2Area3 a₀ a₁ ∨
        Bl1P2Area4 a₀ a₁ ∨ Bl1P2Area5 a₀ a₁ ∨ Bl1P2Area6 a₀ a₁ := by
  have hs := bl1P2_sqrt_bounds
  rw [mem_ampleCone_bl1P2Fan_iff]
  constructor
  · rintro ⟨ha01, ha1⟩
    by_cases h3 : 3 * a₁ ≤ a₀
    · exact Or.inl ⟨ha1, h3⟩
    · rcases lt_trichotomy a₀ ((1 + Real.sqrt (3 / 2)) * a₁) with hlt2 | heq2 | hgt2
      · rcases lt_trichotomy a₀ (Real.sqrt (3 / 2) * a₁) with hlt1 | heq1 | hgt1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha1, ha01, hlt1⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha1, heq1⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha1, hgt1, hlt2⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨ha1, heq2⟩))
      · exact Or.inr (Or.inl ⟨ha1, hgt2, not_le.mp h3⟩)
  · rintro (⟨ha1, h⟩ | ⟨ha1, h1, _⟩ | ⟨ha1, rfl⟩ | ⟨ha1, h1, _⟩ | ⟨ha1, rfl⟩ | ⟨ha1, h1, _⟩)
    · exact ⟨by nlinarith, ha1⟩
    · exact ⟨by nlinarith [hs.1], ha1⟩
    · exact ⟨by nlinarith [hs.1], ha1⟩
    · exact ⟨by nlinarith [hs.1], ha1⟩
    · exact ⟨by nlinarith [hs.1], ha1⟩
    · exact ⟨h1, ha1⟩

private theorem bl1P2_worstVec_distinct {a₀ a₁ : ℝ} (ha01 : a₁ < a₀) (ha1 : 0 < a₁) :
    bl1P2VecEmpty a₀ a₁ ≠ bl1P2VecA a₁ ∧
    bl1P2VecEmpty a₀ a₁ ≠ bl1P2Vec3 a₀ a₁ ∧
    bl1P2VecA a₁ ≠ bl1P2Vec1 a₀ ∧
    bl1P2VecA a₁ ≠ bl1P2Vec3 a₀ a₁ ∧
    bl1P2Vec1 a₀ ≠ bl1P2Vec3 a₀ a₁ ∧
    (a₀ < 3 * a₁ → bl1P2VecEmpty a₀ a₁ ≠ bl1P2Vec1 a₀) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun hlt h ↦ ?_⟩
  · have := congrArg (fun v : OneParamEuclidean bl1P2Fan ↦ v.1.ofLp (bl1P2Ray 0)) h
    simp at this; linarith
  · have := congrArg (fun v : OneParamEuclidean bl1P2Fan ↦ v.1.ofLp (bl1P2Ray 3)) h
    simp at this; linarith
  · have := congrArg (fun v : OneParamEuclidean bl1P2Fan ↦ v.1.ofLp (bl1P2Ray 0)) h
    simp at this; linarith
  · have := congrArg (fun v : OneParamEuclidean bl1P2Fan ↦ v.1.ofLp (bl1P2Ray 3)) h
    simp at this; linarith
  · have := congrArg (fun v : OneParamEuclidean bl1P2Fan ↦ v.1.ofLp (bl1P2Ray 3)) h
    simp at this; linarith
  · have := congrArg (fun v : OneParamEuclidean bl1P2Fan ↦ v.1.ofLp (bl1P2Ray 1)) h
    simp at this; linarith

private theorem bl1P2_area1_strata {a₀ a₁ : ℝ} (hA : Bl1P2Area1 a₀ a₁) :
    let hD := (bl1P2_ampleCone_partition a₀ a₁).mpr (Or.inl hA)
    rAmpleFinset bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor a₀ a₁) hD =
      {bl1P2VecEmpty a₀ a₁, bl1P2Vec3 a₀ a₁, bl1P2VecA a₁} ∧
    rAmpleStratum bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor a₀ a₁) hD
        (bl1P2VecEmpty a₀ a₁) = coordZeroLocus {bl1P2Ray 0, bl1P2Ray 2, bl1P2Ray 3} ∧
    rAmpleStratum bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor a₀ a₁) hD
        (bl1P2Vec3 a₀ a₁) = coordZeroLocus {bl1P2Ray 0, bl1P2Ray 2} \ coordZeroLocus {bl1P2Ray 3} ∧
    rAmpleStratum bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor a₀ a₁) hD
        (bl1P2VecA a₁) = coordZeroLocus {bl1P2Ray 1, bl1P2Ray 3} \
          coordZeroLocus {bl1P2Ray 0, bl1P2Ray 2} ∧
    ‖bl1P2VecA a₁‖ < ‖bl1P2Vec3 a₀ a₁‖ ∧ ‖bl1P2Vec3 a₀ a₁‖ < ‖bl1P2VecEmpty a₀ a₁‖ := by
  let hD := (bl1P2_ampleCone_partition a₀ a₁).mpr (Or.inl hA)
  obtain ⟨ha01, ha1⟩ := (mem_ampleCone_bl1P2Fan_iff a₀ a₁).mp hD
  have hdis := bl1P2_worstVec_distinct ha01 ha1
  have hs := bl1P2_sqrt_bounds
  have hw1 : ∀ (hS : ({bl1P2Ray 1} : Finset bl1P2Fan.Ray) ∈ unstableStateFinset bl1P2Fan),
      rAmpleStateWorstCochar bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor a₀ a₁) hD hS =
        bl1P2VecEmpty a₀ a₁ := fun hS ↦ by
    rw [bl1P2_worstCochar_1 hD hS, ite_eq_left_iff.mpr fun h ↦ (h hA.2).elim]
  have hwA : ∀ S (hS : S ∈ unstableStateFinset bl1P2Fan),
      S = {bl1P2Ray 0} ∨ S = {bl1P2Ray 2} ∨ S = {bl1P2Ray 0, bl1P2Ray 2} →
      rAmpleStateWorstCochar bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor a₀ a₁) hD hS =
        bl1P2VecA a₁ := fun _ hS hSA ↦ bl1P2_worstCochar_A hD hSA hS
  have hw3 : ∀ S (hS : S ∈ unstableStateFinset bl1P2Fan),
      S = {bl1P2Ray 3} ∨ S = {bl1P2Ray 1, bl1P2Ray 3} →
      rAmpleStateWorstCochar bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor a₀ a₁) hD hS =
        bl1P2Vec3 a₀ a₁ := fun S hS h3 ↦ by
    rcases h3 with rfl | rfl; exacts [bl1P2_worstCochar_3 hD hS, bl1P2_worstCochar_13 hD hS]
  have hfin : rAmpleFinset bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor a₀ a₁) hD =
      {bl1P2VecEmpty a₀ a₁, bl1P2Vec3 a₀ a₁, bl1P2VecA a₁} := by
    rw [rAmpleFinset_fin4_eq isProjectiveToricFan_bl1P2Fan hD bl1P2Ray bl1P2_unstableStateFinset_iff
      (fun hS ↦ bl1P2_worstCochar_empty hD hS) hwA hw1 hw3]
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hmem := mem_rAmpleStratum_fin4_iff isProjectiveToricFan_bl1P2Fan hD bl1P2Ray
    bl1P2_unstableStateFinset_iff (fun hS ↦ bl1P2_worstCochar_empty hD hS) hwA hw1 hw3
  have hstr0 : rAmpleStratum bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor a₀ a₁) hD
      (bl1P2VecEmpty a₀ a₁) = coordZeroLocus {bl1P2Ray 0, bl1P2Ray 2, bl1P2Ray 3} := by
    ext x; rw [hmem, mem_coordZeroLocus_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, hdis.1.symm, hdis.2.1.symm, and_false,
      or_false]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro (⟨h0, h2, h3, -, -⟩ | ⟨h0, h2, h3, -, -⟩) ρ hρ <;>
        rcases hρ with rfl | rfl | rfl <;> assumption
    · by_cases h1 : x (bl1P2Ray 1) = 0
      · left
        exact ⟨h _ (Or.inl rfl), h _ (Or.inr (Or.inl rfl)),
          h _ (Or.inr (Or.inr rfl)), h1, trivial⟩
      · right
        exact ⟨h _ (Or.inl rfl), h _ (Or.inr (Or.inl rfl)),
          h _ (Or.inr (Or.inr rfl)), h1, trivial⟩
  have hstr3 : rAmpleStratum bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor a₀ a₁) hD
      (bl1P2Vec3 a₀ a₁) =
        coordZeroLocus {bl1P2Ray 0, bl1P2Ray 2} \ coordZeroLocus {bl1P2Ray 3} := by
    ext x; rw [hmem, Set.mem_sdiff, mem_coordZeroLocus_iff, mem_coordZeroLocus_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, hdis.2.1, hdis.2.2.2.1, and_false,
      false_or, forall_eq]
    exact ⟨fun ⟨h0, h2, h3, _⟩ ↦ ⟨fun ρ hρ ↦ by rcases hρ with rfl | rfl <;> assumption, h3⟩,
      fun ⟨h02, h3⟩ ↦ ⟨h02 _ (Or.inl rfl), h02 _ (Or.inr rfl), h3, trivial⟩⟩
  have hstrA : rAmpleStratum bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor a₀ a₁) hD
      (bl1P2VecA a₁) = coordZeroLocus {bl1P2Ray 1, bl1P2Ray 3} \
        coordZeroLocus {bl1P2Ray 0, bl1P2Ray 2} := by
    ext x; rw [hmem, Set.mem_sdiff, mem_coordZeroLocus_iff, mem_coordZeroLocus_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, hdis.1, hdis.2.2.2.1.symm, and_false,
      or_false, false_or]
    refine ⟨fun ⟨h1, h3, h02, _⟩ ↦ ⟨fun ρ hρ ↦ by rcases hρ with rfl | rfl <;> assumption,
        fun h ↦ h02.elim (· (h _ (Or.inl rfl))) (· (h _ (Or.inr rfl)))⟩,
      fun ⟨h13, h02⟩ ↦ ⟨h13 _ (Or.inl rfl), h13 _ (Or.inr rfl), ?_, trivial⟩⟩
    by_contra hnone; push Not at hnone
    exact h02 fun ρ hρ ↦ by rcases hρ with rfl | rfl <;> [exact hnone.1; exact hnone.2]
  refine ⟨hfin, hstr0, hstr3, hstrA,
    (bl1P2_norm_lt_v3_vA_iff ha01 ha1).2.1.mpr (by nlinarith [hA.1, hA.2, hs.2.1]), ?_⟩
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), bl1P2Vec3_norm_sq, bl1P2VecEmpty_norm_sq]
  nlinarith [sq_nonneg (a₀ + 2 * a₁), hA.1, ha01]

private theorem bl1P2_lt_3a1_strata {a₀ a₁ : ℝ} (ha1 : 0 < a₁) (ha01 : a₁ < a₀)
    (hlt : a₀ < 3 * a₁) :
    let hD := (mem_ampleCone_bl1P2Fan_iff a₀ a₁).mpr ⟨ha01, ha1⟩
    rAmpleFinset bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor a₀ a₁) hD =
      {bl1P2VecEmpty a₀ a₁, bl1P2Vec1 a₀, bl1P2Vec3 a₀ a₁, bl1P2VecA a₁} ∧
    rAmpleStratum bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor a₀ a₁) hD
        (bl1P2VecEmpty a₀ a₁) = coordZeroLocus Finset.univ ∧
    rAmpleStratum bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor a₀ a₁) hD
        (bl1P2Vec1 a₀) = coordZeroLocus {bl1P2Ray 0, bl1P2Ray 2, bl1P2Ray 3} \
          coordZeroLocus {bl1P2Ray 1} ∧
    rAmpleStratum bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor a₀ a₁) hD
        (bl1P2Vec3 a₀ a₁) = coordZeroLocus {bl1P2Ray 0, bl1P2Ray 2} \ coordZeroLocus {bl1P2Ray 3} ∧
    rAmpleStratum bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor a₀ a₁) hD
        (bl1P2VecA a₁) = coordZeroLocus {bl1P2Ray 1, bl1P2Ray 3} \
          coordZeroLocus {bl1P2Ray 0, bl1P2Ray 2} := by
  let hD := (mem_ampleCone_bl1P2Fan_iff a₀ a₁).mpr ⟨ha01, ha1⟩
  have hdis := bl1P2_worstVec_distinct ha01 ha1
  have h1ne : bl1P2VecEmpty a₀ a₁ ≠ bl1P2Vec1 a₀ := hdis.2.2.2.2.2 hlt
  have hw1 : ∀ (hS : ({bl1P2Ray 1} : Finset bl1P2Fan.Ray) ∈ unstableStateFinset bl1P2Fan),
      rAmpleStateWorstCochar bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor a₀ a₁) hD hS =
        bl1P2Vec1 a₀ := fun hS ↦ by
    rw [bl1P2_worstCochar_1 hD hS, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hlt h).elim]
  have hwA : ∀ S (hS : S ∈ unstableStateFinset bl1P2Fan),
      S = {bl1P2Ray 0} ∨ S = {bl1P2Ray 2} ∨ S = {bl1P2Ray 0, bl1P2Ray 2} →
      rAmpleStateWorstCochar bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor a₀ a₁) hD hS =
        bl1P2VecA a₁ := fun _ hS hSA ↦ bl1P2_worstCochar_A hD hSA hS
  have hw3 : ∀ S (hS : S ∈ unstableStateFinset bl1P2Fan),
      S = {bl1P2Ray 3} ∨ S = {bl1P2Ray 1, bl1P2Ray 3} →
      rAmpleStateWorstCochar bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor a₀ a₁) hD hS =
        bl1P2Vec3 a₀ a₁ := fun S hS h3 ↦ by
    rcases h3 with rfl | rfl; exacts [bl1P2_worstCochar_3 hD hS, bl1P2_worstCochar_13 hD hS]
  have hfin := rAmpleFinset_fin4_eq isProjectiveToricFan_bl1P2Fan hD bl1P2Ray
    bl1P2_unstableStateFinset_iff (fun hS ↦ bl1P2_worstCochar_empty hD hS) hwA hw1 hw3
  have hmem := mem_rAmpleStratum_fin4_iff isProjectiveToricFan_bl1P2Fan hD bl1P2Ray
    bl1P2_unstableStateFinset_iff (fun hS ↦ bl1P2_worstCochar_empty hD hS) hwA hw1 hw3
  refine ⟨hfin, ?_, ?_, ?_, ?_⟩
  · ext x; rw [hmem, mem_coordZeroLocus_iff]
    simp only [h1ne.symm, hdis.1.symm, hdis.2.1.symm, and_false, or_false, Finset.mem_univ,
      forall_true_left]
    exact ⟨fun ⟨h0, h2, h3, h1, _⟩ ρ ↦ by obtain ⟨k, rfl⟩ := bl1P2Ray.surjective ρ; fin_cases k <;>
        assumption,
      fun h ↦ ⟨h _, h _, h _, h _, trivial⟩⟩
  · ext x; rw [hmem, Set.mem_sdiff, mem_coordZeroLocus_iff, mem_coordZeroLocus_iff]
    simp only [h1ne, hdis.2.2.1, hdis.2.2.2.2.1.symm, Finset.mem_insert, Finset.mem_singleton,
      and_false, false_or, or_false, forall_eq]
    exact ⟨fun ⟨h0, h2, h3, h1, _⟩ ↦
        ⟨fun ρ hρ ↦ by rcases hρ with rfl | rfl | rfl <;> assumption, h1⟩,
      fun ⟨h, h1⟩ ↦ ⟨h _ (Or.inl rfl), h _ (Or.inr (Or.inl rfl)),
        h _ (Or.inr (Or.inr rfl)), h1, trivial⟩⟩
  · ext x; rw [hmem, Set.mem_sdiff, mem_coordZeroLocus_iff, mem_coordZeroLocus_iff]
    simp only [hdis.2.1, hdis.2.2.2.2.1, hdis.2.2.2.1, Finset.mem_insert, Finset.mem_singleton,
      and_false, false_or, forall_eq]
    exact ⟨fun ⟨h0, h2, h3, _⟩ ↦ ⟨fun ρ hρ ↦ by rcases hρ with rfl | rfl <;> assumption, h3⟩,
      fun ⟨h02, h3⟩ ↦ ⟨h02 _ (Or.inl rfl), h02 _ (Or.inr rfl), h3, trivial⟩⟩
  · ext x; rw [hmem, Set.mem_sdiff, mem_coordZeroLocus_iff, mem_coordZeroLocus_iff]
    simp only [hdis.1, hdis.2.2.1.symm, hdis.2.2.2.1.symm, Finset.mem_insert, Finset.mem_singleton,
      and_false, false_or, or_false]
    refine ⟨fun ⟨h1, h3, h02, _⟩ ↦ ⟨fun ρ hρ ↦ by rcases hρ with rfl | rfl <;> assumption,
        fun h ↦ h02.elim (· (h _ (Or.inl rfl))) (· (h _ (Or.inr rfl)))⟩,
      fun ⟨h13, h02⟩ ↦ ⟨h13 _ (Or.inl rfl), h13 _ (Or.inr rfl), ?_, trivial⟩⟩
    by_contra hnone; push Not at hnone
    exact h02 fun ρ hρ ↦ by rcases hρ with rfl | rfl <;> [exact hnone.1; exact hnone.2]

private noncomputable def bl1P2_finVec (a₀ a₁ : ℝ) : Fin 4 → OneParamEuclidean bl1P2Fan :=
  ![bl1P2VecEmpty a₀ a₁, bl1P2Vec1 a₀, bl1P2Vec3 a₀ a₁, bl1P2VecA a₁]

private theorem bl1P2_finVec_equiv {a₀ a₁ : ℝ} (ha1 : 0 < a₁) (ha01 : a₁ < a₀)
    (hlt : a₀ < 3 * a₁) :
    let hD := (mem_ampleCone_bl1P2Fan_iff a₀ a₁).mpr ⟨ha01, ha1⟩
    ∃ e : Fin 4 ≃ rAmpleFinset bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor a₀ a₁) hD,
      ∀ k, (e k : OneParamEuclidean bl1P2Fan) = bl1P2_finVec a₀ a₁ k := by
  let hD := (mem_ampleCone_bl1P2Fan_iff a₀ a₁).mpr ⟨ha01, ha1⟩
  have hdis := bl1P2_worstVec_distinct ha01 ha1
  have hinj : Function.Injective (bl1P2_finVec a₀ a₁) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [bl1P2_finVec] at hij ⊢
    · exact (hdis.2.2.2.2.2 hlt hij).elim
    · exact (hdis.2.1 hij).elim
    · exact (hdis.1 hij).elim
    · exact (hdis.2.2.2.2.2 hlt hij.symm).elim
    · exact (hdis.2.2.2.2.1 hij).elim
    · exact (hdis.2.2.1 hij.symm).elim
    · exact (hdis.2.1 hij.symm).elim
    · exact (hdis.2.2.2.2.1 hij.symm).elim
    · exact (hdis.2.2.2.1 hij.symm).elim
    · exact (hdis.1 hij.symm).elim
    · exact (hdis.2.2.1 hij).elim
    · exact (hdis.2.2.2.1 hij).elim
  have hfin := (bl1P2_lt_3a1_strata ha1 ha01 hlt).1
  refine ⟨rAmpleFinsetEquivFin isProjectiveToricFan_bl1P2Fan hD (bl1P2_finVec a₀ a₁) hinj
    (fun k ↦ by rw [hfin]; fin_cases k <;> simp [bl1P2_finVec])
    (fun v hv ↦ by
      rw [hfin] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩), fun _ ↦ coe_rAmpleFinsetEquivFin _ _ _ _ _ _ _⟩

private theorem bl1P2_lt3_common_norms {a₀ a₁ : ℝ} (ha1 : 0 < a₁) (ha01 : a₁ < a₀)
    (hlt : a₀ < 3 * a₁) :
    ‖bl1P2Vec3 a₀ a₁‖ < ‖bl1P2Vec1 a₀‖ ∧
    ‖bl1P2Vec1 a₀‖ < ‖bl1P2VecEmpty a₀ a₁‖ ∧
    ‖bl1P2Vec3 a₀ a₁‖ < ‖bl1P2VecEmpty a₀ a₁‖ ∧
    ‖bl1P2VecA a₁‖ < ‖bl1P2VecEmpty a₀ a₁‖ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  · rw [bl1P2Vec3_norm_sq, bl1P2Vec1_norm_sq]; nlinarith
  · rw [bl1P2Vec1_norm_sq, bl1P2VecEmpty_norm_sq]
    have : 0 < (a₀ - 3 * a₁) ^ 2 := sq_pos_of_ne_zero (by linarith); linarith
  · rw [bl1P2Vec3_norm_sq, bl1P2VecEmpty_norm_sq]; nlinarith [sq_nonneg (a₀ + 2 * a₁)]
  · rw [bl1P2VecA_norm_sq, bl1P2VecEmpty_norm_sq]; nlinarith [sq_nonneg (2 * a₀ - a₁)]

private theorem bl1P2_area1_equiv {a₀ a₁ b₀ b₁ : ℝ} (ha : Bl1P2Area1 a₀ a₁)
    (hb : Bl1P2Area1 b₀ b₁) :
    AreRampleSITEquivalent bl1P2Fan isProjectiveToricFan_bl1P2Fan
      ((bl1P2_ampleCone_partition a₀ a₁).mpr (Or.inl ha))
      ((bl1P2_ampleCone_partition b₀ b₁).mpr (Or.inl hb)) := by
  let hDa := (bl1P2_ampleCone_partition a₀ a₁).mpr (Or.inl ha)
  let hDb := (bl1P2_ampleCone_partition b₀ b₁).mpr (Or.inl hb)
  have ha_amp := (mem_ampleCone_bl1P2Fan_iff a₀ a₁).mp hDa
  have hb_amp := (mem_ampleCone_bl1P2Fan_iff b₀ b₁).mp hDb
  have hsa := bl1P2_area1_strata ha; have hsb := bl1P2_area1_strata hb
  let fa : Fin 3 → OneParamEuclidean bl1P2Fan :=
    ![bl1P2VecEmpty a₀ a₁, bl1P2Vec3 a₀ a₁, bl1P2VecA a₁]
  let fb : Fin 3 → OneParamEuclidean bl1P2Fan :=
    ![bl1P2VecEmpty b₀ b₁, bl1P2Vec3 b₀ b₁, bl1P2VecA b₁]
  have hinj {x₀ x₁ : ℝ} (hx : x₁ < x₀) (hx1 : 0 < x₁) :
      Function.Injective (![bl1P2VecEmpty x₀ x₁, bl1P2Vec3 x₀ x₁, bl1P2VecA x₁] :
        Fin 3 → OneParamEuclidean bl1P2Fan) := by
    have hd := bl1P2_worstVec_distinct hx hx1
    intro i j hij; fin_cases i <;> fin_cases j <;> try exact rfl
    · exact (hd.2.1 hij).elim
    · exact (hd.1 hij).elim
    · exact (hd.2.1 hij.symm).elim
    · exact (hd.2.2.2.1 hij.symm).elim
    · exact (hd.1 hij.symm).elim
    · exact (hd.2.2.2.1 hij).elim
  let ea := rAmpleFinsetEquivFin isProjectiveToricFan_bl1P2Fan hDa fa
    (hinj ha_amp.1 ha_amp.2) (fun k ↦ by rw [hsa.1]; fin_cases k <;> simp [fa])
    (fun v hv ↦ by
      rw [hsa.1] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩])
  let eb := rAmpleFinsetEquivFin isProjectiveToricFan_bl1P2Fan hDb fb
    (hinj hb_amp.1 hb_amp.2) (fun k ↦ by rw [hsb.1]; fin_cases k <;> simp [fb])
    (fun v hv ↦ by
      rw [hsb.1] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩])
  refine areRampleSITEquivalent_of_fin isProjectiveToricFan_bl1P2Fan hDa hDb fa fb ea eb
    (fun _ ↦ coe_rAmpleFinsetEquivFin _ _ _ _ _ _ _)
    (fun _ ↦ coe_rAmpleFinsetEquivFin _ _ _ _ _ _ _) (fun k ↦ ?_) (fun j k ↦ ?_)
  · fin_cases k <;> simp [fa, fb, hsa.2.1, hsa.2.2.1, hsa.2.2.2.1, hsb.2.1, hsb.2.2.1, hsb.2.2.2.1]
  · obtain ⟨ha12, ha23⟩ := hsa.2.2.2.2
    obtain ⟨hb12, hb23⟩ := hsb.2.2.2.2
    have ha13 := lt_trans ha12 ha23
    have hb13 := lt_trans hb12 hb23
    fin_cases j <;> fin_cases k
    · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    · exact iff_of_false (not_lt.mpr hb23.le) (not_lt.mpr ha23.le)
    · exact iff_of_false (not_lt.mpr hb13.le) (not_lt.mpr ha13.le)
    · exact iff_of_true hb23 ha23
    · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    · exact iff_of_false (not_lt.mpr hb12.le) (not_lt.mpr ha12.le)
    · exact iff_of_true hb13 ha13
    · exact iff_of_true hb12 ha12
    · exact iff_of_false (lt_irrefl _) (lt_irrefl _)

private theorem bl1P2_lt3_same_strata {a₀ a₁ b₀ b₁ : ℝ} (ha1 : 0 < a₁) (ha01 : a₁ < a₀)
    (halt : a₀ < 3 * a₁) (hb1 : 0 < b₁) (hb01 : b₁ < b₀) (hblt : b₀ < 3 * b₁) :
    let hDa := (mem_ampleCone_bl1P2Fan_iff a₀ a₁).mpr ⟨ha01, ha1⟩
    let hDb := (mem_ampleCone_bl1P2Fan_iff b₀ b₁).mpr ⟨hb01, hb1⟩
    ∀ k : Fin 4,
      rAmpleStratum bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor a₀ a₁) hDa
          (bl1P2_finVec a₀ a₁ k) =
        rAmpleStratum bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor b₀ b₁) hDb
          (bl1P2_finVec b₀ b₁ k) := by
  have ha := bl1P2_lt_3a1_strata ha1 ha01 halt; have hb := bl1P2_lt_3a1_strata hb1 hb01 hblt
  intro hDa hDb k; fin_cases k <;> simp [bl1P2_finVec, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2,
    hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2]

private theorem bl1P2_lt3_equiv {a₀ a₁ b₀ b₁ : ℝ} (ha1 : 0 < a₁) (ha01 : a₁ < a₀)
    (halt : a₀ < 3 * a₁) (hb1 : 0 < b₁) (hb01 : b₁ < b₀) (hblt : b₀ < 3 * b₁)
    (hord : ∀ j k : Fin 4,
      ‖bl1P2_finVec b₀ b₁ j‖ < ‖bl1P2_finVec b₀ b₁ k‖ ↔
        ‖bl1P2_finVec a₀ a₁ j‖ < ‖bl1P2_finVec a₀ a₁ k‖) :
    AreRampleSITEquivalent bl1P2Fan isProjectiveToricFan_bl1P2Fan
      ((mem_ampleCone_bl1P2Fan_iff a₀ a₁).mpr ⟨ha01, ha1⟩)
      ((mem_ampleCone_bl1P2Fan_iff b₀ b₁).mpr ⟨hb01, hb1⟩) := by
  obtain ⟨ea, hea⟩ := bl1P2_finVec_equiv ha1 ha01 halt
  obtain ⟨eb, heb⟩ := bl1P2_finVec_equiv hb1 hb01 hblt
  exact areRampleSITEquivalent_of_fin isProjectiveToricFan_bl1P2Fan _ _
    (bl1P2_finVec a₀ a₁) (bl1P2_finVec b₀ b₁) ea eb hea heb
    (bl1P2_lt3_same_strata ha1 ha01 halt hb1 hb01 hblt) hord

private theorem bl1P2_lt3_equiv_of_chains {a₀ a₁ b₀ b₁ : ℝ} (ha1 : 0 < a₁) (ha01 : a₁ < a₀)
    (halt : a₀ < 3 * a₁) (hb1 : 0 < b₁) (hb01 : b₁ < b₀) (hblt : b₀ < 3 * b₁)
    (h23 : (‖bl1P2Vec3 b₀ b₁‖ < ‖bl1P2VecA b₁‖ ↔ ‖bl1P2Vec3 a₀ a₁‖ < ‖bl1P2VecA a₁‖) ∧
           (‖bl1P2VecA b₁‖ < ‖bl1P2Vec3 b₀ b₁‖ ↔ ‖bl1P2VecA a₁‖ < ‖bl1P2Vec3 a₀ a₁‖))
    (h13 : (‖bl1P2Vec1 b₀‖ < ‖bl1P2VecA b₁‖ ↔ ‖bl1P2Vec1 a₀‖ < ‖bl1P2VecA a₁‖) ∧
           (‖bl1P2VecA b₁‖ < ‖bl1P2Vec1 b₀‖ ↔ ‖bl1P2VecA a₁‖ < ‖bl1P2Vec1 a₀‖)) :
    AreRampleSITEquivalent bl1P2Fan isProjectiveToricFan_bl1P2Fan
      ((mem_ampleCone_bl1P2Fan_iff a₀ a₁).mpr ⟨ha01, ha1⟩)
      ((mem_ampleCone_bl1P2Fan_iff b₀ b₁).mpr ⟨hb01, hb1⟩) := by
  have ha := bl1P2_lt3_common_norms ha1 ha01 halt
  have hb := bl1P2_lt3_common_norms hb1 hb01 hblt
  refine bl1P2_lt3_equiv ha1 ha01 halt hb1 hb01 hblt fun j k ↦ ?_
  fin_cases j <;> fin_cases k
  · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  · exact iff_of_false (not_lt.mpr hb.2.1.le) (not_lt.mpr ha.2.1.le)
  · exact iff_of_false (not_lt.mpr hb.2.2.1.le) (not_lt.mpr ha.2.2.1.le)
  · exact iff_of_false (not_lt.mpr hb.2.2.2.le) (not_lt.mpr ha.2.2.2.le)
  · exact iff_of_true hb.2.1 ha.2.1
  · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  · exact iff_of_false (not_lt.mpr hb.1.le) (not_lt.mpr ha.1.le)
  · exact h13.1
  · exact iff_of_true hb.2.2.1 ha.2.2.1
  · exact iff_of_true hb.1 ha.1
  · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  · exact h23.1
  · exact iff_of_true hb.2.2.2 ha.2.2.2
  · exact h13.2
  · exact h23.2
  · exact iff_of_false (lt_irrefl _) (lt_irrefl _)

private theorem bl1P2_lt3_typeOne_area1 {a₀ a₁ b₀ b₁ : ℝ} (ha : Bl1P2Area1 a₀ a₁)
    (hb1 : 0 < b₁) (hb01 : b₁ < b₀) (hblt : b₀ < 3 * b₁) :
    let hDa := (bl1P2_ampleCone_partition a₀ a₁).mpr (Or.inl ha)
    let hDb := (mem_ampleCone_bl1P2Fan_iff b₀ b₁).mpr ⟨hb01, hb1⟩
    @Stratification.HasTypeOneVariation (bl1P2Fan.Ray → ℂ)
      (AlgebraicGeometry.affineZariskiTopology ℂ bl1P2Fan.Ray) _ _
      (rAmpleHesselinkStratification bl1P2Fan isProjectiveToricFan_bl1P2Fan
        (bl1P2Divisor a₀ a₁) hDa)
      (rAmpleHesselinkStratification bl1P2Fan isProjectiveToricFan_bl1P2Fan
        (bl1P2Divisor b₀ b₁) hDb) := by
  intro hDa hDb
  let _ : TopologicalSpace (bl1P2Fan.Ray → ℂ) :=
    AlgebraicGeometry.affineZariskiTopology ℂ bl1P2Fan.Ray
  have hsa := bl1P2_area1_strata ha; have hsb := bl1P2_lt_3a1_strata hb1 hb01 hblt
  rintro ⟨Ψ, hΨ⟩
  have h1a : stateIndicator {bl1P2Ray 1} ∈ rAmpleStratum bl1P2Fan isProjectiveToricFan_bl1P2Fan
      (bl1P2Divisor a₀ a₁) hDa (bl1P2VecEmpty a₀ a₁) := by
    rw [hsa.2.1, mem_coordZeroLocus_iff]; intro ρ hρ
    refine stateIndicator_apply_of_notMem fun hm ↦ ?_
    rw [Finset.mem_singleton] at hm; subst hm
    rcases Finset.mem_insert.mp hρ with h | h'
    · exact (by decide : (1 : Fin 4) ≠ 0) (bl1P2Ray.injective h)
    · rcases Finset.mem_insert.mp h' with h | h''
      · exact (by decide : (1 : Fin 4) ≠ 2) (bl1P2Ray.injective h)
      · exact (by decide : (1 : Fin 4) ≠ 3) (bl1P2Ray.injective (Finset.mem_singleton.mp h''))
  have h1b : stateIndicator {bl1P2Ray 1} ∈ rAmpleStratum bl1P2Fan isProjectiveToricFan_bl1P2Fan
      (bl1P2Divisor b₀ b₁) hDb (bl1P2Vec1 b₀) := by
    rw [hsb.2.2.1, Set.mem_sdiff, mem_coordZeroLocus_iff, mem_coordZeroLocus_iff]
    refine ⟨fun ρ hρ ↦ stateIndicator_apply_of_notMem fun hm ↦ ?_,
      fun hz ↦ (one_ne_zero : (1 : ℂ) ≠ 0) ?_⟩
    · rw [Finset.mem_singleton] at hm; subst hm
      rcases Finset.mem_insert.mp hρ with h | h'
      · exact (by decide : (1 : Fin 4) ≠ 0) (bl1P2Ray.injective h)
      · rcases Finset.mem_insert.mp h' with h | h''
        · exact (by decide : (1 : Fin 4) ≠ 2) (bl1P2Ray.injective h)
        · exact (by decide : (1 : Fin 4) ≠ 3) (bl1P2Ray.injective (Finset.mem_singleton.mp h''))
    · have h1 := hz (bl1P2Ray 1) (Finset.mem_singleton_self _)
      rwa [stateIndicator_apply_of_mem (Finset.mem_singleton_self _)] at h1
  let idx_a : rAmpleFinset bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor a₀ a₁) hDa :=
    ⟨bl1P2VecEmpty a₀ a₁, hsa.1 ▸ Finset.mem_insert_self _ _⟩
  let idx_b0 : rAmpleFinset bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor b₀ b₁) hDb :=
    ⟨bl1P2VecEmpty b₀ b₁, hsb.1 ▸ Finset.mem_insert_self _ _⟩
  let idx_b1 : rAmpleFinset bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor b₀ b₁) hDb :=
    ⟨bl1P2Vec1 b₀, hsb.1 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  have h0a : (0 : bl1P2Fan.Ray → ℂ) ∈ (rAmpleHesselinkStratification bl1P2Fan
      isProjectiveToricFan_bl1P2Fan (bl1P2Divisor b₀ b₁) hDb).stratum (Ψ (some idx_a)) := by
    rw [hΨ (some idx_a), rAmpleHesselinkStratification_stratum_some, hsa.2.1,
      mem_coordZeroLocus_iff]
    intro _ _; rfl
  have h0b : (0 : bl1P2Fan.Ray → ℂ) ∈ (rAmpleHesselinkStratification bl1P2Fan
      isProjectiveToricFan_bl1P2Fan (bl1P2Divisor b₀ b₁) hDb).stratum (some idx_b0) := by
    rw [rAmpleHesselinkStratification_stratum_some, hsb.2.1, mem_coordZeroLocus_iff]
    intro _ _; rfl
  have heq0 := (rAmpleHesselinkStratification bl1P2Fan isProjectiveToricFan_bl1P2Fan
    (bl1P2Divisor b₀ b₁) hDb).eq_of_mem_stratum h0a h0b
  have h1a' : stateIndicator {bl1P2Ray 1} ∈ (rAmpleHesselinkStratification bl1P2Fan
      isProjectiveToricFan_bl1P2Fan (bl1P2Divisor b₀ b₁) hDb).stratum (Ψ (some idx_a)) := by
    rw [hΨ (some idx_a), rAmpleHesselinkStratification_stratum_some]; exact h1a
  have h1b' : stateIndicator {bl1P2Ray 1} ∈ (rAmpleHesselinkStratification bl1P2Fan
      isProjectiveToricFan_bl1P2Fan (bl1P2Divisor b₀ b₁) hDb).stratum (some idx_b1) := by
    rw [rAmpleHesselinkStratification_stratum_some]; exact h1b
  have heq1 := (rAmpleHesselinkStratification bl1P2Fan isProjectiveToricFan_bl1P2Fan
    (bl1P2Divisor b₀ b₁) hDb).eq_of_mem_stratum h1a' h1b'
  exact (bl1P2_worstVec_distinct hb01 hb1).2.2.2.2.2 hblt
    (congrArg Subtype.val (Option.some.inj (heq0.symm.trans heq1)))

private theorem bl1P2_lt3_typeTwo {a₀ a₁ b₀ b₁ : ℝ} (ha1 : 0 < a₁) (ha01 : a₁ < a₀)
    (halt : a₀ < 3 * a₁) (hb1 : 0 < b₁) (hb01 : b₁ < b₀) (hblt : b₀ < 3 * b₁)
    (hdiff : ∃ j k : Fin 4,
      ¬ (‖bl1P2_finVec b₀ b₁ j‖ < ‖bl1P2_finVec b₀ b₁ k‖ ↔
        ‖bl1P2_finVec a₀ a₁ j‖ < ‖bl1P2_finVec a₀ a₁ k‖)) :
    let hDa := (mem_ampleCone_bl1P2Fan_iff a₀ a₁).mpr ⟨ha01, ha1⟩
    let hDb := (mem_ampleCone_bl1P2Fan_iff b₀ b₁).mpr ⟨hb01, hb1⟩
    @Stratification.HasTypeTwoVariation (bl1P2Fan.Ray → ℂ)
      (AlgebraicGeometry.affineZariskiTopology ℂ bl1P2Fan.Ray) _ _
      (rAmpleHesselinkStratification bl1P2Fan isProjectiveToricFan_bl1P2Fan
        (bl1P2Divisor a₀ a₁) hDa)
      (rAmpleHesselinkStratification bl1P2Fan isProjectiveToricFan_bl1P2Fan
        (bl1P2Divisor b₀ b₁) hDb) := by
  intro hDa hDb
  obtain ⟨ea, hea⟩ := bl1P2_finVec_equiv ha1 ha01 halt
  obtain ⟨eb, heb⟩ := bl1P2_finVec_equiv hb1 hb01 hblt
  have hst := bl1P2_lt_3a1_strata ha1 ha01 halt
  have hne_un : ∀ k : Fin 4, (rAmpleStratum bl1P2Fan isProjectiveToricFan_bl1P2Fan
      (bl1P2Divisor a₀ a₁) hDa (bl1P2_finVec a₀ a₁ k)).Nonempty := fun k ↦ by
    fin_cases k
    · exact ⟨0, by
        change (0 : bl1P2Fan.Ray → ℂ) ∈ rAmpleStratum _ _ _ hDa (bl1P2VecEmpty a₀ a₁)
        rw [hst.2.1, mem_coordZeroLocus_iff]; intro _ _; rfl⟩
    · change (rAmpleStratum _ _ _ hDa (bl1P2Vec1 a₀)).Nonempty
      rw [hst.2.2.1]
      exact fin4_coordZeroLocus_sdiff_nonempty _ _ (Finset.mem_singleton_self _)
        (by simp [bl1P2Ray.injective.eq_iff])
    · change (rAmpleStratum _ _ _ hDa (bl1P2Vec3 a₀ a₁)).Nonempty
      rw [hst.2.2.2.1]
      exact fin4_coordZeroLocus_sdiff_nonempty _ _ (Finset.mem_singleton_self _)
        (by simp [bl1P2Ray.injective.eq_iff])
    · change (rAmpleStratum _ _ _ hDa (bl1P2VecA a₁)).Nonempty
      rw [hst.2.2.2.2]
      exact fin4_coordZeroLocus_sdiff_nonempty _ _ (Finset.mem_insert_self _ _)
        (by simp [bl1P2Ray.injective.eq_iff])
  exact hasTypeTwoVariation_of_fin isProjectiveToricFan_bl1P2Fan _ _
    (bl1P2_finVec a₀ a₁) (bl1P2_finVec b₀ b₁) ea eb hea heb
    (bl1P2_lt3_same_strata ha1 ha01 halt hb1 hb01 hblt)
    (fin4_compl_coxIrrelevantLocus_nonempty bl1P2Ray bl1P2_unstableStateFinset_iff) hne_un hdiff

/-- Exact strata, Hasse poset orderings, and intra-region SIT equivalences for all 6 regions of
`Bl₁(ℙ²)` (Table 1, `\label{strat_summary_blow_up_P2}`). -/
theorem bl1P2_areas_orders_and_equivalences :
    (∀ a₀ a₁ (hA : Bl1P2Area1 a₀ a₁),
      let hD := (bl1P2_ampleCone_partition a₀ a₁).mpr (Or.inl hA)
      rAmpleFinset bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor a₀ a₁) hD =
        {bl1P2VecEmpty a₀ a₁, bl1P2Vec3 a₀ a₁, bl1P2VecA a₁} ∧
      ‖bl1P2VecA a₁‖ < ‖bl1P2Vec3 a₀ a₁‖ ∧ ‖bl1P2Vec3 a₀ a₁‖ < ‖bl1P2VecEmpty a₀ a₁‖) ∧
    (∀ a₀ a₁ (hA : Bl1P2Area2 a₀ a₁),
      let hD := (bl1P2_ampleCone_partition a₀ a₁).mpr (Or.inr (Or.inl hA))
      rAmpleFinset bl1P2Fan isProjectiveToricFan_bl1P2Fan (bl1P2Divisor a₀ a₁) hD =
        {bl1P2VecEmpty a₀ a₁, bl1P2Vec1 a₀, bl1P2Vec3 a₀ a₁, bl1P2VecA a₁} ∧
      ‖bl1P2VecA a₁‖ < ‖bl1P2Vec3 a₀ a₁‖ ∧ ‖bl1P2Vec3 a₀ a₁‖ < ‖bl1P2Vec1 a₀‖ ∧
      ‖bl1P2Vec1 a₀‖ < ‖bl1P2VecEmpty a₀ a₁‖) ∧
    (∀ a₀ a₁, Bl1P2Area3 a₀ a₁ →
      ‖bl1P2VecA a₁‖ = ‖bl1P2Vec3 a₀ a₁‖ ∧ ‖bl1P2Vec3 a₀ a₁‖ < ‖bl1P2Vec1 a₀‖ ∧
      ‖bl1P2Vec1 a₀‖ < ‖bl1P2VecEmpty a₀ a₁‖) ∧
    (∀ a₀ a₁, Bl1P2Area4 a₀ a₁ →
      ‖bl1P2Vec3 a₀ a₁‖ < ‖bl1P2VecA a₁‖ ∧ ‖bl1P2VecA a₁‖ < ‖bl1P2Vec1 a₀‖ ∧
      ‖bl1P2Vec1 a₀‖ < ‖bl1P2VecEmpty a₀ a₁‖) ∧
    (∀ a₀ a₁, Bl1P2Area5 a₀ a₁ →
      ‖bl1P2Vec3 a₀ a₁‖ < ‖bl1P2VecA a₁‖ ∧ ‖bl1P2VecA a₁‖ = ‖bl1P2Vec1 a₀‖ ∧
      ‖bl1P2Vec1 a₀‖ < ‖bl1P2VecEmpty a₀ a₁‖) ∧
    (∀ a₀ a₁, Bl1P2Area6 a₀ a₁ →
      ‖bl1P2Vec3 a₀ a₁‖ < ‖bl1P2Vec1 a₀‖ ∧ ‖bl1P2Vec1 a₀‖ < ‖bl1P2VecA a₁‖ ∧
      ‖bl1P2VecA a₁‖ < ‖bl1P2VecEmpty a₀ a₁‖) := by
  have hs := bl1P2_sqrt_bounds
  refine ⟨fun a₀ a₁ hA ↦ ?_, fun a₀ a₁ hA ↦ ?_, fun a₀ a₁ hA ↦ ?_,
      fun a₀ a₁ hA ↦ ?_, fun a₀ a₁ hA ↦ ?_, fun a₀ a₁ hA ↦ ?_⟩
  · have h := bl1P2_area1_strata hA; exact ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · have ha01 : a₁ < a₀ := by nlinarith [hA.1, hA.2.1, hs.1]
    have hst := bl1P2_lt_3a1_strata hA.1 ha01 hA.2.2
    have hc := bl1P2_lt3_common_norms hA.1 ha01 hA.2.2
    exact ⟨hst.1, (bl1P2_norm_lt_v3_vA_iff ha01 hA.1).2.1.mpr hA.2.1, hc.1, hc.2.1⟩
  · have ha01 : a₁ < a₀ := by nlinarith [hA.1, hA.2, hs.1]
    have hlt : a₀ < 3 * a₁ := by nlinarith [hA.1, hA.2, hs.2.1]
    have hc := bl1P2_lt3_common_norms hA.1 ha01 hlt
    refine ⟨?_, hc.1, hc.2.1⟩
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), bl1P2VecA_norm_sq, bl1P2Vec3_norm_sq, hA.2]
    linear_combination (-(a₁ ^ 2) / 3) * hs.2.2
  · have ha01 : a₁ < a₀ := by nlinarith [hA.1, hA.2.1, hs.1]
    have hlt : a₀ < 3 * a₁ := by nlinarith [hA.1, hA.2.2, hs.2.1]
    have hc := bl1P2_lt3_common_norms hA.1 ha01 hlt
    exact ⟨(bl1P2_norm_lt_v3_vA_iff ha01 hA.1).1.mpr hA.2.2,
      (bl1P2_norm_lt_v3_vA_iff ha01 hA.1).2.2.2.mpr hA.2.1, hc.2.1⟩
  · have ha01 : a₁ < a₀ := by nlinarith [hA.1, hA.2, hs.1]
    have hlt : a₀ < 3 * a₁ := by nlinarith [hA.1, hA.2, hs.2.1]
    have hc := bl1P2_lt3_common_norms hA.1 ha01 hlt
    refine ⟨(bl1P2_norm_lt_v3_vA_iff ha01 hA.1).1.mpr (by nlinarith [hA.1, hA.2]), ?_, hc.2.1⟩
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), bl1P2VecA_norm_sq, bl1P2Vec1_norm_sq, hA.2]
    linear_combination (-(a₁ ^ 2) / 3) * hs.2.2
  · have hlt : a₀ < 3 * a₁ := by nlinarith [hA.1, hA.2.2, hs.2.1]
    have hc := bl1P2_lt3_common_norms hA.1 hA.2.1 hlt
    exact ⟨hc.1, (bl1P2_norm_lt_v3_vA_iff hA.2.1 hA.1).2.2.1.mpr hA.2.2, hc.2.2.2⟩

private theorem bl1P2_area2_equiv {a₀ a₁ b₀ b₁ : ℝ} (ha : Bl1P2Area2 a₀ a₁)
    (hb : Bl1P2Area2 b₀ b₁) :
    AreRampleSITEquivalent bl1P2Fan isProjectiveToricFan_bl1P2Fan
      ((bl1P2_ampleCone_partition a₀ a₁).mpr (Or.inr (Or.inl ha)))
      ((bl1P2_ampleCone_partition b₀ b₁).mpr (Or.inr (Or.inl hb))) := by
  have hs := bl1P2_sqrt_bounds
  have hord := bl1P2_areas_orders_and_equivalences
  obtain ⟨_, oa1, oa2, _⟩ := hord.2.1 _ _ ha
  obtain ⟨_, ob1, ob2, _⟩ := hord.2.1 _ _ hb
  exact bl1P2_lt3_equiv_of_chains ha.1 (by nlinarith [ha.1, ha.2.1, hs.1]) ha.2.2
    hb.1 (by nlinarith [hb.1, hb.2.1, hs.1]) hb.2.2
    ⟨iff_of_false (not_lt.mpr ob1.le) (not_lt.mpr oa1.le), iff_of_true ob1 oa1⟩
    ⟨iff_of_false (not_lt.mpr (lt_trans ob1 ob2).le) (not_lt.mpr (lt_trans oa1 oa2).le),
      iff_of_true (lt_trans ob1 ob2) (lt_trans oa1 oa2)⟩

private theorem bl1P2_area3_equiv {a₀ a₁ b₀ b₁ : ℝ} (ha : Bl1P2Area3 a₀ a₁)
    (hb : Bl1P2Area3 b₀ b₁) :
    AreRampleSITEquivalent bl1P2Fan isProjectiveToricFan_bl1P2Fan
      ((bl1P2_ampleCone_partition a₀ a₁).mpr (Or.inr (Or.inr (Or.inl ha))))
      ((bl1P2_ampleCone_partition b₀ b₁).mpr (Or.inr (Or.inr (Or.inl hb)))) := by
  have hs := bl1P2_sqrt_bounds
  have hord := bl1P2_areas_orders_and_equivalences
  obtain ⟨oa1, oa2, _⟩ := hord.2.2.1 _ _ ha
  obtain ⟨ob1, ob2, _⟩ := hord.2.2.1 _ _ hb
  exact bl1P2_lt3_equiv_of_chains ha.1 (by nlinarith [ha.1, ha.2, hs.1])
    (by nlinarith [ha.1, ha.2, hs.2.1]) hb.1 (by nlinarith [hb.1, hb.2, hs.1])
    (by nlinarith [hb.1, hb.2, hs.2.1])
    ⟨iff_of_false (fun h ↦ lt_irrefl _ (ob1 ▸ h)) (fun h ↦ lt_irrefl _ (oa1 ▸ h)),
      iff_of_false (fun h ↦ lt_irrefl _ (ob1 ▸ h)) (fun h ↦ lt_irrefl _ (oa1 ▸ h))⟩
    ⟨iff_of_false (not_lt.mpr (ob1.symm ▸ ob2).le) (not_lt.mpr (oa1.symm ▸ oa2).le),
      iff_of_true (ob1.symm ▸ ob2) (oa1.symm ▸ oa2)⟩

private theorem bl1P2_area4_equiv {a₀ a₁ b₀ b₁ : ℝ} (ha : Bl1P2Area4 a₀ a₁)
    (hb : Bl1P2Area4 b₀ b₁) :
    AreRampleSITEquivalent bl1P2Fan isProjectiveToricFan_bl1P2Fan
      ((bl1P2_ampleCone_partition a₀ a₁).mpr (Or.inr (Or.inr (Or.inr (Or.inl ha)))))
      ((bl1P2_ampleCone_partition b₀ b₁).mpr (Or.inr (Or.inr (Or.inr (Or.inl hb))))) := by
  have hs := bl1P2_sqrt_bounds
  have hord := bl1P2_areas_orders_and_equivalences
  obtain ⟨oa1, oa2, _⟩ := hord.2.2.2.1 _ _ ha
  obtain ⟨ob1, ob2, _⟩ := hord.2.2.2.1 _ _ hb
  exact bl1P2_lt3_equiv_of_chains ha.1 (by nlinarith [ha.1, ha.2.1, hs.1])
    (by nlinarith [ha.1, ha.2.2, hs.2.1]) hb.1 (by nlinarith [hb.1, hb.2.1, hs.1])
    (by nlinarith [hb.1, hb.2.2, hs.2.1])
    ⟨iff_of_true ob1 oa1, iff_of_false (not_lt.mpr ob1.le) (not_lt.mpr oa1.le)⟩
    ⟨iff_of_false (not_lt.mpr ob2.le) (not_lt.mpr oa2.le), iff_of_true ob2 oa2⟩

private theorem bl1P2_area5_equiv {a₀ a₁ b₀ b₁ : ℝ} (ha : Bl1P2Area5 a₀ a₁)
    (hb : Bl1P2Area5 b₀ b₁) :
    AreRampleSITEquivalent bl1P2Fan isProjectiveToricFan_bl1P2Fan
      ((bl1P2_ampleCone_partition a₀ a₁).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha))))))
      ((bl1P2_ampleCone_partition b₀ b₁).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb)))))) := by
  have hs := bl1P2_sqrt_bounds
  have hord := bl1P2_areas_orders_and_equivalences
  obtain ⟨oa1, oa2, _⟩ := hord.2.2.2.2.1 _ _ ha
  obtain ⟨ob1, ob2, _⟩ := hord.2.2.2.2.1 _ _ hb
  exact bl1P2_lt3_equiv_of_chains ha.1 (by nlinarith [ha.1, ha.2, hs.1])
    (by nlinarith [ha.1, ha.2, hs.2.1]) hb.1 (by nlinarith [hb.1, hb.2, hs.1])
    (by nlinarith [hb.1, hb.2, hs.2.1])
    ⟨iff_of_true ob1 oa1, iff_of_false (not_lt.mpr ob1.le) (not_lt.mpr oa1.le)⟩
    ⟨iff_of_false (fun h ↦ lt_irrefl _ (ob2 ▸ h)) (fun h ↦ lt_irrefl _ (oa2 ▸ h)),
      iff_of_false (fun h ↦ lt_irrefl _ (ob2 ▸ h)) (fun h ↦ lt_irrefl _ (oa2 ▸ h))⟩

private theorem bl1P2_area6_equiv {a₀ a₁ b₀ b₁ : ℝ} (ha : Bl1P2Area6 a₀ a₁)
    (hb : Bl1P2Area6 b₀ b₁) :
    AreRampleSITEquivalent bl1P2Fan isProjectiveToricFan_bl1P2Fan
      ((bl1P2_ampleCone_partition a₀ a₁).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ha))))))
      ((bl1P2_ampleCone_partition b₀ b₁).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hb)))))) := by
  have hs := bl1P2_sqrt_bounds
  have hord := bl1P2_areas_orders_and_equivalences
  obtain ⟨oa1, oa2, _⟩ := hord.2.2.2.2.2 _ _ ha
  obtain ⟨ob1, ob2, _⟩ := hord.2.2.2.2.2 _ _ hb
  exact bl1P2_lt3_equiv_of_chains ha.1 ha.2.1 (by nlinarith [ha.1, ha.2.2, hs.2.1])
    hb.1 hb.2.1 (by nlinarith [hb.1, hb.2.2, hs.2.1])
    ⟨iff_of_true (lt_trans ob1 ob2) (lt_trans oa1 oa2),
      iff_of_false (not_lt.mpr (lt_trans ob1 ob2).le) (not_lt.mpr (lt_trans oa1 oa2).le)⟩
    ⟨iff_of_true ob2 oa2, iff_of_false (not_lt.mpr ob2.le) (not_lt.mpr oa2.le)⟩

/-- Complete 6-region VSIT classification of `Bl₁(ℙ²)` (§5.4.5, Table 1): intra-region SIT
equivalence across all 6 regions, type-one variation across `a₀ = 3a₁`, and type-two variations
across `a₀ = (1 + √(3/2))a₁` and `a₀ = √(3/2)a₁`, making all 6 regions pairwise non-equivalent. -/
theorem bl1P2_six_regions_classification :
    let reps : Fin 6 → ℝ × ℝ :=
      ![(3, 1), (5 / 2, 1), (1 + Real.sqrt (3 / 2), 1), (2, 1), (Real.sqrt (3 / 2), 1),
        (11 / 10, 1)]
    have hrep_amp : ∀ i : Fin 6, bl1P2Divisor (reps i).1 (reps i).2 ∈ ampleCone bl1P2Fan := by
      have hs := bl1P2_sqrt_bounds
      intro i; fin_cases i
      · exact (mem_ampleCone_bl1P2Fan_iff 3 1).mpr ⟨by norm_num, one_pos⟩
      · exact (mem_ampleCone_bl1P2Fan_iff (5 / 2) 1).mpr ⟨by norm_num, one_pos⟩
      · exact (mem_ampleCone_bl1P2Fan_iff (1 + Real.sqrt (3 / 2)) 1).mpr
          ⟨by linarith [hs.1], one_pos⟩
      · exact (mem_ampleCone_bl1P2Fan_iff 2 1).mpr ⟨by norm_num, one_pos⟩
      · exact (mem_ampleCone_bl1P2Fan_iff (Real.sqrt (3 / 2)) 1).mpr ⟨hs.1, one_pos⟩
      · exact (mem_ampleCone_bl1P2Fan_iff (11 / 10) 1).mpr ⟨by norm_num, one_pos⟩
    (∀ a₀ a₁ b₀ b₁ (ha : Bl1P2Area1 a₀ a₁) (hb : Bl1P2Area1 b₀ b₁),
      AreRampleSITEquivalent bl1P2Fan isProjectiveToricFan_bl1P2Fan
        ((bl1P2_ampleCone_partition a₀ a₁).mpr (Or.inl ha))
        ((bl1P2_ampleCone_partition b₀ b₁).mpr (Or.inl hb))) ∧
    (∀ a₀ a₁ b₀ b₁ (ha : Bl1P2Area2 a₀ a₁) (hb : Bl1P2Area2 b₀ b₁),
      AreRampleSITEquivalent bl1P2Fan isProjectiveToricFan_bl1P2Fan
        ((bl1P2_ampleCone_partition a₀ a₁).mpr (Or.inr (Or.inl ha)))
        ((bl1P2_ampleCone_partition b₀ b₁).mpr (Or.inr (Or.inl hb)))) ∧
    (∀ a₀ a₁ b₀ b₁ (ha : Bl1P2Area3 a₀ a₁) (hb : Bl1P2Area3 b₀ b₁),
      AreRampleSITEquivalent bl1P2Fan isProjectiveToricFan_bl1P2Fan
        ((bl1P2_ampleCone_partition a₀ a₁).mpr (Or.inr (Or.inr (Or.inl ha))))
        ((bl1P2_ampleCone_partition b₀ b₁).mpr (Or.inr (Or.inr (Or.inl hb))))) ∧
    (∀ a₀ a₁ b₀ b₁ (ha : Bl1P2Area4 a₀ a₁) (hb : Bl1P2Area4 b₀ b₁),
      AreRampleSITEquivalent bl1P2Fan isProjectiveToricFan_bl1P2Fan
        ((bl1P2_ampleCone_partition a₀ a₁).mpr (Or.inr (Or.inr (Or.inr (Or.inl ha)))))
        ((bl1P2_ampleCone_partition b₀ b₁).mpr (Or.inr (Or.inr (Or.inr (Or.inl hb)))))) ∧
    (∀ a₀ a₁ b₀ b₁ (ha : Bl1P2Area5 a₀ a₁) (hb : Bl1P2Area5 b₀ b₁),
      AreRampleSITEquivalent bl1P2Fan isProjectiveToricFan_bl1P2Fan
        ((bl1P2_ampleCone_partition a₀ a₁).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha))))))
        ((bl1P2_ampleCone_partition b₀ b₁).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hb))))))) ∧
    (∀ a₀ a₁ b₀ b₁ (ha : Bl1P2Area6 a₀ a₁) (hb : Bl1P2Area6 b₀ b₁),
      AreRampleSITEquivalent bl1P2Fan isProjectiveToricFan_bl1P2Fan
        ((bl1P2_ampleCone_partition a₀ a₁).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ha))))))
        ((bl1P2_ampleCone_partition b₀ b₁).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hb))))))) ∧
    (∀ i : Fin 6, i ≠ 0 →
      @Stratification.HasTypeOneVariation (bl1P2Fan.Ray → ℂ)
        (AlgebraicGeometry.affineZariskiTopology ℂ bl1P2Fan.Ray) _ _
        (rAmpleHesselinkStratification bl1P2Fan isProjectiveToricFan_bl1P2Fan
          (bl1P2Divisor (reps 0).1 (reps 0).2) (hrep_amp 0))
        (rAmpleHesselinkStratification bl1P2Fan isProjectiveToricFan_bl1P2Fan
          (bl1P2Divisor (reps i).1 (reps i).2) (hrep_amp i))) ∧
    (∀ i j : Fin 6, i ≠ 0 → j ≠ 0 → i < j →
      @Stratification.HasTypeTwoVariation (bl1P2Fan.Ray → ℂ)
        (AlgebraicGeometry.affineZariskiTopology ℂ bl1P2Fan.Ray) _ _
        (rAmpleHesselinkStratification bl1P2Fan isProjectiveToricFan_bl1P2Fan
          (bl1P2Divisor (reps i).1 (reps i).2) (hrep_amp i))
        (rAmpleHesselinkStratification bl1P2Fan isProjectiveToricFan_bl1P2Fan
          (bl1P2Divisor (reps j).1 (reps j).2) (hrep_amp j))) ∧
    (∀ i j : Fin 6, i ≠ j →
      ¬ AreRampleSITEquivalent bl1P2Fan isProjectiveToricFan_bl1P2Fan
        (hrep_amp i) (hrep_amp j)) := by
  let _ : TopologicalSpace (bl1P2Fan.Ray → ℂ) :=
    AlgebraicGeometry.affineZariskiTopology ℂ bl1P2Fan.Ray
  let reps : Fin 6 → ℝ × ℝ :=
    ![(3, 1), (5 / 2, 1), (1 + Real.sqrt (3 / 2), 1), (2, 1), (Real.sqrt (3 / 2), 1),
      (11 / 10, 1)]
  have hs := bl1P2_sqrt_bounds
  have hrep_amp : ∀ i : Fin 6, bl1P2Divisor (reps i).1 (reps i).2 ∈ ampleCone bl1P2Fan := by
    intro i; fin_cases i
    · exact (mem_ampleCone_bl1P2Fan_iff 3 1).mpr ⟨by norm_num, one_pos⟩
    · exact (mem_ampleCone_bl1P2Fan_iff (5 / 2) 1).mpr ⟨by norm_num, one_pos⟩
    · exact (mem_ampleCone_bl1P2Fan_iff (1 + Real.sqrt (3 / 2)) 1).mpr ⟨by linarith [hs.1], one_pos⟩
    · exact (mem_ampleCone_bl1P2Fan_iff 2 1).mpr ⟨by norm_num, one_pos⟩
    · exact (mem_ampleCone_bl1P2Fan_iff (Real.sqrt (3 / 2)) 1).mpr ⟨hs.1, one_pos⟩
    · exact (mem_ampleCone_bl1P2Fan_iff (11 / 10) 1).mpr ⟨by norm_num, one_pos⟩
  have hlt_sq : Real.sqrt (3 / 2) < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hgt_11 : (11 / 10 : ℝ) < Real.sqrt (3 / 2) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hr1 : Bl1P2Area1 (reps 0).1 (reps 0).2 := show Bl1P2Area1 3 1 from ⟨one_pos, by norm_num⟩
  have hr2 : Bl1P2Area2 (reps 1).1 (reps 1).2 :=
    show Bl1P2Area2 (5 / 2) 1 from ⟨one_pos, by linarith [hlt_sq], by norm_num⟩
  have hr3 : Bl1P2Area3 (reps 2).1 (reps 2).2 :=
    show Bl1P2Area3 (1 + Real.sqrt (3 / 2)) 1 from ⟨one_pos, by ring⟩
  have hr4 : Bl1P2Area4 (reps 3).1 (reps 3).2 :=
    show Bl1P2Area4 2 1 from ⟨one_pos, by linarith [hs.2.1], by linarith [hs.1]⟩
  have hr5 : Bl1P2Area5 (reps 4).1 (reps 4).2 :=
    show Bl1P2Area5 (Real.sqrt (3 / 2)) 1 from ⟨one_pos, by ring⟩
  have hr6 : Bl1P2Area6 (reps 5).1 (reps 5).2 :=
    show Bl1P2Area6 (11 / 10) 1 from ⟨one_pos, by norm_num, by linarith [hgt_11]⟩
  have hord := bl1P2_areas_orders_and_equivalences
  have ho2 : ‖bl1P2VecA 1‖ < ‖bl1P2Vec3 (5 / 2) 1‖ ∧
      ‖bl1P2Vec3 (5 / 2) 1‖ < ‖bl1P2Vec1 (5 / 2)‖ ∧
      ‖bl1P2Vec1 (5 / 2)‖ < ‖bl1P2VecEmpty (5 / 2) 1‖ := (hord.2.1 _ _ hr2).2
  have ho3 : ‖bl1P2VecA 1‖ = ‖bl1P2Vec3 (1 + Real.sqrt (3 / 2)) 1‖ ∧
      ‖bl1P2Vec3 (1 + Real.sqrt (3 / 2)) 1‖ < ‖bl1P2Vec1 (1 + Real.sqrt (3 / 2))‖ ∧
      ‖bl1P2Vec1 (1 + Real.sqrt (3 / 2))‖ < ‖bl1P2VecEmpty (1 + Real.sqrt (3 / 2)) 1‖ :=
    hord.2.2.1 _ _ hr3
  have ho4 : ‖bl1P2Vec3 2 1‖ < ‖bl1P2VecA 1‖ ∧
      ‖bl1P2VecA 1‖ < ‖bl1P2Vec1 2‖ ∧ ‖bl1P2Vec1 2‖ < ‖bl1P2VecEmpty 2 1‖ :=
    hord.2.2.2.1 _ _ hr4
  have ho5 : ‖bl1P2Vec3 (Real.sqrt (3 / 2)) 1‖ < ‖bl1P2VecA 1‖ ∧
      ‖bl1P2VecA 1‖ = ‖bl1P2Vec1 (Real.sqrt (3 / 2))‖ ∧
      ‖bl1P2Vec1 (Real.sqrt (3 / 2))‖ < ‖bl1P2VecEmpty (Real.sqrt (3 / 2)) 1‖ :=
    hord.2.2.2.2.1 _ _ hr5
  have ho6 : ‖bl1P2Vec3 (11 / 10) 1‖ < ‖bl1P2Vec1 (11 / 10)‖ ∧
      ‖bl1P2Vec1 (11 / 10)‖ < ‖bl1P2VecA 1‖ ∧
      ‖bl1P2VecA 1‖ < ‖bl1P2VecEmpty (11 / 10) 1‖ :=
    hord.2.2.2.2.2 _ _ hr6
  have htype1 : ∀ i : Fin 6, i ≠ 0 →
      @Stratification.HasTypeOneVariation (bl1P2Fan.Ray → ℂ)
        (AlgebraicGeometry.affineZariskiTopology ℂ bl1P2Fan.Ray) _ _
        (rAmpleHesselinkStratification bl1P2Fan isProjectiveToricFan_bl1P2Fan
          (bl1P2Divisor (reps 0).1 (reps 0).2) (hrep_amp 0))
        (rAmpleHesselinkStratification bl1P2Fan isProjectiveToricFan_bl1P2Fan
          (bl1P2Divisor (reps i).1 (reps i).2) (hrep_amp i)) := by
    intro i hi; fin_cases i
    · exact (hi rfl).elim
    · exact bl1P2_lt3_typeOne_area1 hr1 one_pos (show (1 : ℝ) < 5 / 2 by norm_num)
        (show (5 / 2 : ℝ) < 3 * 1 by norm_num)
    · exact bl1P2_lt3_typeOne_area1 hr1 one_pos (show (1 : ℝ) < 1 + Real.sqrt (3 / 2) by
        linarith [hs.1]) (show 1 + Real.sqrt (3 / 2) < 3 * 1 by linarith [hs.2.1])
    · exact bl1P2_lt3_typeOne_area1 hr1 one_pos (show (1 : ℝ) < 2 by norm_num)
        (show (2 : ℝ) < 3 * 1 by norm_num)
    · exact bl1P2_lt3_typeOne_area1 hr1 one_pos (show (1 : ℝ) < Real.sqrt (3 / 2) from hs.1)
        (show Real.sqrt (3 / 2) < 3 * 1 by linarith [hs.2.1])
    · exact bl1P2_lt3_typeOne_area1 hr1 one_pos (show (1 : ℝ) < 11 / 10 by norm_num)
        (show (11 / 10 : ℝ) < 3 * 1 by norm_num)
  have htype2 : ∀ i j : Fin 6, i ≠ 0 → j ≠ 0 → i < j →
      @Stratification.HasTypeTwoVariation (bl1P2Fan.Ray → ℂ)
        (AlgebraicGeometry.affineZariskiTopology ℂ bl1P2Fan.Ray) _ _
        (rAmpleHesselinkStratification bl1P2Fan isProjectiveToricFan_bl1P2Fan
          (bl1P2Divisor (reps i).1 (reps i).2) (hrep_amp i))
        (rAmpleHesselinkStratification bl1P2Fan isProjectiveToricFan_bl1P2Fan
          (bl1P2Divisor (reps j).1 (reps j).2) (hrep_amp j)) := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> try first
      | exact (hi rfl).elim
      | exact (hj rfl).elim
      | exact (absurd hij (of_decide_eq_false rfl))
    · exact bl1P2_lt3_typeTwo one_pos (show (1 : ℝ) < 5 / 2 by norm_num)
        (show (5 / 2 : ℝ) < 3 * 1 by norm_num) one_pos
        (show (1 : ℝ) < 1 + Real.sqrt (3 / 2) by linarith [hs.1])
        (show 1 + Real.sqrt (3 / 2) < 3 * 1 by linarith [hs.2.1])
        ⟨3, 2, fun h ↦ by
          change (‖bl1P2VecA 1‖ < ‖bl1P2Vec3 (1 + Real.sqrt (3 / 2)) 1‖ ↔
            ‖bl1P2VecA 1‖ < ‖bl1P2Vec3 (5 / 2) 1‖) at h
          have hlt := h.mpr ho2.1; rw [ho3.1] at hlt; exact lt_irrefl _ hlt⟩
    · exact bl1P2_lt3_typeTwo one_pos (show (1 : ℝ) < 5 / 2 by norm_num)
        (show (5 / 2 : ℝ) < 3 * 1 by norm_num) one_pos (show (1 : ℝ) < 2 by norm_num)
        (show (2 : ℝ) < 3 * 1 by norm_num)
        ⟨3, 2, fun h ↦ by
          change (‖bl1P2VecA 1‖ < ‖bl1P2Vec3 2 1‖ ↔
            ‖bl1P2VecA 1‖ < ‖bl1P2Vec3 (5 / 2) 1‖) at h
          exact lt_trans (h.mpr ho2.1) ho4.1 |>.false⟩
    · exact bl1P2_lt3_typeTwo one_pos (show (1 : ℝ) < 5 / 2 by norm_num)
        (show (5 / 2 : ℝ) < 3 * 1 by norm_num) one_pos hs.1
        (show Real.sqrt (3 / 2) < 3 * 1 by linarith [hs.2.1])
        ⟨3, 2, fun h ↦ by
          change (‖bl1P2VecA 1‖ < ‖bl1P2Vec3 (Real.sqrt (3 / 2)) 1‖ ↔
            ‖bl1P2VecA 1‖ < ‖bl1P2Vec3 (5 / 2) 1‖) at h
          exact lt_trans (h.mpr ho2.1) ho5.1 |>.false⟩
    · exact bl1P2_lt3_typeTwo one_pos (show (1 : ℝ) < 5 / 2 by norm_num)
        (show (5 / 2 : ℝ) < 3 * 1 by norm_num) one_pos (show (1 : ℝ) < 11 / 10 by norm_num)
        (show (11 / 10 : ℝ) < 3 * 1 by norm_num)
        ⟨3, 2, fun h ↦ by
          change (‖bl1P2VecA 1‖ < ‖bl1P2Vec3 (11 / 10) 1‖ ↔
            ‖bl1P2VecA 1‖ < ‖bl1P2Vec3 (5 / 2) 1‖) at h
          exact lt_trans (h.mpr ho2.1) (lt_trans ho6.1 ho6.2.1) |>.false⟩
    · exact bl1P2_lt3_typeTwo one_pos (show (1 : ℝ) < 1 + Real.sqrt (3 / 2) by linarith [hs.1])
        (show 1 + Real.sqrt (3 / 2) < 3 * 1 by linarith [hs.2.1]) one_pos
        (show (1 : ℝ) < 2 by norm_num) (show (2 : ℝ) < 3 * 1 by norm_num)
        ⟨2, 3, fun h ↦ by
          change (‖bl1P2Vec3 2 1‖ < ‖bl1P2VecA 1‖ ↔
            ‖bl1P2Vec3 (1 + Real.sqrt (3 / 2)) 1‖ < ‖bl1P2VecA 1‖) at h
          have hlt := h.mp ho4.1; rw [ho3.1] at hlt; exact lt_irrefl _ hlt⟩
    · exact bl1P2_lt3_typeTwo one_pos (show (1 : ℝ) < 1 + Real.sqrt (3 / 2) by linarith [hs.1])
        (show 1 + Real.sqrt (3 / 2) < 3 * 1 by linarith [hs.2.1]) one_pos
        hs.1 (show Real.sqrt (3 / 2) < 3 * 1 by linarith [hs.2.1])
        ⟨2, 3, fun h ↦ by
          change (‖bl1P2Vec3 (Real.sqrt (3 / 2)) 1‖ < ‖bl1P2VecA 1‖ ↔
            ‖bl1P2Vec3 (1 + Real.sqrt (3 / 2)) 1‖ < ‖bl1P2VecA 1‖) at h
          have hlt := h.mp ho5.1; rw [ho3.1] at hlt; exact lt_irrefl _ hlt⟩
    · exact bl1P2_lt3_typeTwo one_pos (show (1 : ℝ) < 1 + Real.sqrt (3 / 2) by linarith [hs.1])
        (show 1 + Real.sqrt (3 / 2) < 3 * 1 by linarith [hs.2.1]) one_pos
        (show (1 : ℝ) < 11 / 10 by norm_num) (show (11 / 10 : ℝ) < 3 * 1 by norm_num)
        ⟨2, 3, fun h ↦ by
          change (‖bl1P2Vec3 (11 / 10) 1‖ < ‖bl1P2VecA 1‖ ↔
            ‖bl1P2Vec3 (1 + Real.sqrt (3 / 2)) 1‖ < ‖bl1P2VecA 1‖) at h
          have hlt := h.mp (lt_trans ho6.1 ho6.2.1); rw [ho3.1] at hlt; exact lt_irrefl _ hlt⟩
    · exact bl1P2_lt3_typeTwo one_pos (show (1 : ℝ) < 2 by norm_num)
        (show (2 : ℝ) < 3 * 1 by norm_num) one_pos hs.1
        (show Real.sqrt (3 / 2) < 3 * 1 by linarith [hs.2.1])
        ⟨3, 1, fun h ↦ by
          change (‖bl1P2VecA 1‖ < ‖bl1P2Vec1 (Real.sqrt (3 / 2))‖ ↔
            ‖bl1P2VecA 1‖ < ‖bl1P2Vec1 2‖) at h
          have hlt := h.mpr ho4.2.1; rw [ho5.2.1] at hlt; exact lt_irrefl _ hlt⟩
    · exact bl1P2_lt3_typeTwo one_pos (show (1 : ℝ) < 2 by norm_num)
        (show (2 : ℝ) < 3 * 1 by norm_num) one_pos (show (1 : ℝ) < 11 / 10 by norm_num)
        (show (11 / 10 : ℝ) < 3 * 1 by norm_num)
        ⟨3, 1, fun h ↦ by
          change (‖bl1P2VecA 1‖ < ‖bl1P2Vec1 (11 / 10)‖ ↔
            ‖bl1P2VecA 1‖ < ‖bl1P2Vec1 2‖) at h
          exact lt_trans (h.mpr ho4.2.1) ho6.2.1 |>.false⟩
    · exact bl1P2_lt3_typeTwo one_pos hs.1 (show Real.sqrt (3 / 2) < 3 * 1 by linarith [hs.2.1])
        one_pos (show (1 : ℝ) < 11 / 10 by norm_num) (show (11 / 10 : ℝ) < 3 * 1 by norm_num)
        ⟨1, 3, fun h ↦ by
          change (‖bl1P2Vec1 (11 / 10)‖ < ‖bl1P2VecA 1‖ ↔
            ‖bl1P2Vec1 (Real.sqrt (3 / 2))‖ < ‖bl1P2VecA 1‖) at h
          have hlt := h.mp ho6.2.1; rw [ho5.2.1] at hlt; exact lt_irrefl _ hlt⟩
  refine ⟨fun _ _ _ _ ha hb ↦ bl1P2_area1_equiv ha hb,
    fun _ _ _ _ ha hb ↦ bl1P2_area2_equiv ha hb,
    fun _ _ _ _ ha hb ↦ bl1P2_area3_equiv ha hb,
    fun _ _ _ _ ha hb ↦ bl1P2_area4_equiv ha hb,
    fun _ _ _ _ ha hb ↦ bl1P2_area5_equiv ha hb,
    fun _ _ _ _ ha hb ↦ bl1P2_area6_equiv ha hb,
    htype1, htype2, fun i j hij heq ↦ ?_⟩
  · rcases eq_or_ne i 0 with rfl | hi
    · exact @Stratification.not_hasTypeOneVariation_of_equivalent (bl1P2Fan.Ray → ℂ)
        (AlgebraicGeometry.affineZariskiTopology ℂ bl1P2Fan.Ray) _ _ _ _
        (areRampleSITEquivalent_iff.mp heq) (htype1 j hij.symm)
    · rcases eq_or_ne j 0 with rfl | hj
      · exact @Stratification.not_hasTypeOneVariation_of_equivalent (bl1P2Fan.Ray → ℂ)
          (AlgebraicGeometry.affineZariskiTopology ℂ bl1P2Fan.Ray) _ _ _ _
          (areRampleSITEquivalent_iff.mp (areRampleSITEquivalent_symm heq)) (htype1 i hi)
      · rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact @Stratification.not_hasTypeTwoVariation_of_equivalent (bl1P2Fan.Ray → ℂ)
            (AlgebraicGeometry.affineZariskiTopology ℂ bl1P2Fan.Ray) _ _ _ _
            (areRampleSITEquivalent_iff.mp heq) (htype2 i j hi hj hlt)
        · exact @Stratification.not_hasTypeTwoVariation_of_equivalent (bl1P2Fan.Ray → ℂ)
            (AlgebraicGeometry.affineZariskiTopology ℂ bl1P2Fan.Ray) _ _ _ _
            (areRampleSITEquivalent_iff.mp (areRampleSITEquivalent_symm heq))
            (htype2 j i hj hi hgt)

end Bl1P2Classification

end Papers.arxiv_2102_02686
