module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihang Liu, Wilfredo O. Urbina, "On the
   Cantor set and the Cantor-Lebesgue functions", arXiv:2108.13791 (v1),
   https://arxiv.org/abs/2108.13791. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13791.TernaryCharacterization
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lebesgue's Space-Filling Curves $F^2_l$ and $F^3_l$

Formalization of Lebesgue's space-filling maps $F^2 : \mathcal{C} \to [0, 1]^2$ and
$F^3 : \mathcal{C} \to [0, 1]^3$ and their piecewise-linear extensions
$F^2_l : [0, 1] \to [0, 1]^2$ and $F^3_l : [0, 1] \to [0, 1]^3$ across the removed middle-third
open intervals.

## Main declarations

- `unitCubeSet`, `unitCubeSet_def`, `mem_unitCubeSet_iff`, `convex_unitCubeSet`
- `lebesgueMap2`, `lebesgueMap2_def`, `lebesgueMap2_apply`, `lebesgueMap2_ofDigits_zero_two`
- `lebesgueMap3`, `lebesgueMap3_def`, `lebesgueMap3_apply`, `lebesgueMap3_ofDigits_zero_two`
- `lebesgueMap2_mem_unitCubeSet`, `lebesgueMap3_mem_unitCubeSet`,
  `lebesgueMap2_not_injOn_cantorSet`, `lebesgueMap3_not_injOn_cantorSet`,
  `lebesgueMap2_surjOn_cantorSet`, `lebesgueMap3_surjOn_cantorSet`
- `norm_lebesgueMap2_sub_le`, `lebesgueMap2_uniformContinuousOn_cantorSet`,
  `lebesgueMap2_continuousOn_cantorSet`,
  `norm_lebesgueMap3_sub_le`, `lebesgueMap3_uniformContinuousOn_cantorSet`,
  `lebesgueMap3_continuousOn_cantorSet`
- `lebesgueMap2_not_differentiableAt_of_mem_cantorSet`,
  `lebesgueMap2_not_differentiableWithinAt_cantorSet`,
  `lebesgueMap2_not_differentiableWithinAt_Icc`,
  `lebesgueMap3_not_differentiableAt_of_mem_cantorSet`,
  `lebesgueMap3_not_differentiableWithinAt_cantorSet`,
  `lebesgueMap3_not_differentiableWithinAt_Icc`
- `cantorLinearExtension`, `cantorLinearExtension_eq_on_cantorSet`,
  `cantorLinearExtension_eq_of_mem_Icc_removedInterval`,
  `mapsTo_cantorLinearExtension_Icc_of_convex`, `continuousOn_cantorLinearExtension_Icc`,
  `continuous_cantorLinearExtension`
- `lebesgueCurve2`, `lebesgueCurve2_continuousOn_Icc`, `lebesgueCurve2_continuous`,
  `lebesgueCurve2_image_Icc`,
  `lebesgueCurve3`, `lebesgueCurve3_continuousOn_Icc`, `lebesgueCurve3_continuous`,
  `lebesgueCurve3_image_Icc`

## Source correspondence

- `CantorSet_CantorLebesgueFunction2.tex` (`arXiv:2108.13791v1`,
  Section 3, lines 429–526).
-/

@[expose] public section

open Filter Metric Real Set
open scoped Topology

namespace Papers.arxiv_2108_13791

/-! ### Unit Cube $[0, 1]^d$ -/

section UnitCube

/-- The $d$-dimensional unit cube $[0, 1]^d$ in Euclidean space $\mathbb{R}^d$. -/
def unitCubeSet (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `unitCubeSet`. -/
theorem unitCubeSet_def (d : ℕ) :
    unitCubeSet d = {y | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1} := rfl

@[simp, grind =]
theorem mem_unitCubeSet_iff {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    y ∈ unitCubeSet d ↔ ∀ i, y i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- The unit cube $[0, 1]^d$ is convex in $\mathbb{R}^d$. -/
theorem convex_unitCubeSet (d : ℕ) : Convex ℝ (unitCubeSet d) := by
  intro x hx y hy a b ha hb hab i
  exact convex_Icc (0 : ℝ) 1 (hx i) (hy i) ha hb hab

end UnitCube

/-! ### Lebesgue's Space-Filling Maps $F^2$ and $F^3$ on $\mathcal{C}$ -/

section LebesgueMaps

private def halfTernaryDigit (d : Fin 3) : Fin 2 :=
  ⟨d.1 / 2, by omega⟩

private noncomputable def lebesgueMap (d : ℕ) (x : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦
    Real.ofDigits fun k ↦ halfTernaryDigit (cantorTernarySeq x (d * k + i.1))

private lemma lebesgueMap_apply (d : ℕ) (x : ℝ) (i : Fin d) :
    lebesgueMap d x i =
      Real.ofDigits fun k ↦ halfTernaryDigit (cantorTernarySeq x (d * k + i.1)) := rfl

private lemma lebesgueMap_ofDigits_zero_two (d : ℕ) {ε : ℕ → Fin 3}
    (h02 : ∀ k, ε k = 0 ∨ ε k = 2) (i : Fin d) :
    lebesgueMap d (Real.ofDigits ε) i =
      Real.ofDigits fun k ↦ halfTernaryDigit (ε (d * k + i.1)) := by
  rw [lebesgueMap_apply, cantorTernarySeq_eq_of_ofDigits h02 rfl]

private lemma lebesgueMap_mem_unitCubeSet (d : ℕ) (x : ℝ) :
    lebesgueMap d x ∈ unitCubeSet d := fun i ↦ by
  rw [lebesgueMap_apply]
  exact ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩

private def twoMulFin2 (b : Fin 2) : Fin 3 :=
  ⟨2 * b.1, by omega⟩

private lemma twoMulFin2_zero_or_two (b : Fin 2) :
    twoMulFin2 b = 0 ∨ twoMulFin2 b = 2 := by
  fin_cases b <;> simp [twoMulFin2]

private lemma halfTernaryDigit_twoMulFin2 (b : Fin 2) :
    halfTernaryDigit (twoMulFin2 b) = b := by
  fin_cases b <;> rfl

private lemma lebesgueMap_not_injOn_cantorSet {d : ℕ} [NeZero d] :
    ¬ Set.InjOn (lebesgueMap d) cantorSet := by
  classical
  intro hinj
  let ε₁ : ℕ → Fin 3 := fun k ↦ if k = 0 then 2 else 0
  let ε₂ : ℕ → Fin 3 := fun k ↦ if k ≠ 0 ∧ d ∣ k then 2 else 0
  have hε₁ : ∀ k, ε₁ k = 0 ∨ ε₁ k = 2 := fun k ↦ by
    dsimp only [ε₁]
    split_ifs <;> simp
  have hε₂ : ∀ k, ε₂ k = 0 ∨ ε₂ k = 2 := fun k ↦ by
    dsimp only [ε₂]
    split_ifs <;> simp
  have hx₁ : Real.ofDigits ε₁ ∈ cantorSet :=
    mem_cantorSet_iff_exists_zero_two_ternary.mpr
      ⟨⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩, ε₁, hε₁, rfl⟩
  have hx₂ : Real.ofDigits ε₂ ∈ cantorSet :=
    mem_cantorSet_iff_exists_zero_two_ternary.mpr
      ⟨⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩, ε₂, hε₂, rfl⟩
  have hmap : lebesgueMap d (Real.ofDigits ε₁) = lebesgueMap d (Real.ofDigits ε₂) := by
    ext i
    rw [lebesgueMap_ofDigits_zero_two d hε₁ i, lebesgueMap_ofDigits_zero_two d hε₂ i]
    rcases eq_or_ne i 0 with rfl | hi
    · have hbin1 : (fun k : ℕ ↦ halfTernaryDigit (ε₁ (d * k + (0 : Fin d).1))) =
          binaryTerminating 1 1 := by
        ext k
        rcases eq_or_ne k 0 with rfl | hk
        · rw [binaryTerminating_lt (by omega)]
          simp [ε₁, halfTernaryDigit]
        · have hkge : 1 ≤ k := Nat.pos_of_ne_zero hk
          simp [ε₁, hk, NeZero.ne d, halfTernaryDigit, binaryTerminating_ge hkge]
      have hbin2 : (fun k : ℕ ↦ halfTernaryDigit (ε₂ (d * k + (0 : Fin d).1))) =
          binaryTrailingOnes 1 1 := by
        ext k
        rcases eq_or_ne k 0 with rfl | hk
        · rw [binaryTrailingOnes_lt (by omega)]
          simp [ε₂, halfTernaryDigit]
        · have hkge : 1 ≤ k := Nat.pos_of_ne_zero hk
          simp [ε₂, hk, NeZero.ne d, halfTernaryDigit, binaryTrailingOnes_ge hkge]
      rw [hbin1, hbin2]
      exact ofDigits_binaryTerminating_eq_binaryTrailingOnes le_rfl one_lt_two
    · have hipos : 0 < i.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)
      have h1 : (fun k : ℕ ↦ halfTernaryDigit (ε₁ (d * k + i.1))) = fun _ ↦ 0 := by
        ext k
        simp [ε₁, hi, halfTernaryDigit]
      have h2 : (fun k : ℕ ↦ halfTernaryDigit (ε₂ (d * k + i.1))) = fun _ ↦ 0 := by
        ext k
        have hndvd : ¬ (d ∣ d * k + i.1) := by
          intro hdvd
          have hdi : d ∣ i.1 := (Nat.dvd_add_right ⟨k, rfl⟩).mp hdvd
          exact Nat.not_dvd_of_pos_of_lt hipos i.2 hdi
        simp [ε₂, hndvd, halfTernaryDigit]
      rw [h1, h2]
  have hof := hinj hx₁ hx₂ hmap
  have hseq := zero_two_ternary_unique hε₁ hε₂ hof
  have h0 := congrFun hseq 0
  simp [ε₁, ε₂] at h0

private lemma lebesgueMap_surjOn_cantorSet {d : ℕ} (hd : 0 < d) :
    Set.SurjOn (lebesgueMap d) cantorSet (unitCubeSet d) := by
  classical
  intro y hy
  let η : Fin d → ℕ → Fin 2 := fun i ↦ Classical.choose (exists_binaryDigits_Icc (hy i))
  have hη : ∀ i, Real.ofDigits (η i) = y i :=
    fun i ↦ (Classical.choose_spec (exists_binaryDigits_Icc (hy i))).1
  let ε : ℕ → Fin 3 := fun m ↦ twoMulFin2 (η ⟨m % d, Nat.mod_lt m hd⟩ (m / d))
  have hε : ∀ m, ε m = 0 ∨ ε m = 2 := fun m ↦ twoMulFin2_zero_or_two _
  refine ⟨Real.ofDigits ε, mem_cantorSet_iff_exists_zero_two_ternary.mpr
    ⟨⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩, ε, hε, rfl⟩, ?_⟩
  ext i
  rw [lebesgueMap_ofDigits_zero_two d hε i, ← hη i]
  congr 1
  ext k
  have hdiv : (d * k + i.1) / d = k := by
    rw [add_comm, Nat.add_mul_div_left i.1 k hd, Nat.div_eq_of_lt i.2, zero_add]
  have hmod : (⟨(d * k + i.1) % d, Nat.mod_lt (d * k + i.1) hd⟩ : Fin d) = i := by
    ext
    dsimp only
    rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
  simp only [ε, hdiv, hmod]
  exact congrArg Fin.val (halfTernaryDigit_twoMulFin2 (η i k))

private lemma cantorTernarySeq_eq_on_prefix_of_abs_sub_lt {x x₀ : ℝ}
    (hx : x ∈ cantorSet) (hx₀ : x₀ ∈ cantorSet) {N : ℕ}
    (hdist : |x - x₀| < ((3 : ℝ) ^ N)⁻¹) :
    ∀ m < N, cantorTernarySeq x m = cantorTernarySeq x₀ m := by
  classical
  by_contra! hex
  set m := Nat.find hex
  obtain ⟨hmN, hmne⟩ := Nat.find_spec hex
  have hmmin : ∀ j < m, cantorTernarySeq x j = cantorTernarySeq x₀ j :=
    fun j hj ↦ not_not.mp fun hne ↦ Nat.find_min hex hj ⟨hj.trans hmN, hne⟩
  have hlower : ((3 : ℝ) ^ (m + 1))⁻¹ ≤ |x - x₀| := by
    rcases cantorTernarySeq_zero_or_two x m with h1 | h1 <;>
      rcases cantorTernarySeq_zero_or_two x₀ m with h2 | h2
    · exact absurd (h1.trans h2.symm) hmne
    · have hle := Real.ofDigits_add_le_ofDigits hmmin
      rw [ofDigits_cantorTernarySeq hx, ofDigits_cantorTernarySeq hx₀, h1, h2] at hle
      norm_num at hle
      rw [abs_sub_comm]
      exact (by linarith : ((3 : ℝ) ^ (m + 1))⁻¹ ≤ x₀ - x).trans (le_abs_self _)
    · have hle := Real.ofDigits_add_le_ofDigits (fun j hj ↦ (hmmin j hj).symm)
      rw [ofDigits_cantorTernarySeq hx, ofDigits_cantorTernarySeq hx₀, h1, h2] at hle
      norm_num at hle
      exact (by linarith : ((3 : ℝ) ^ (m + 1))⁻¹ ≤ x - x₀).trans (le_abs_self _)
    · exact absurd (h1.trans h2.symm) hmne
  have hpow : ((3 : ℝ) ^ N)⁻¹ ≤ ((3 : ℝ) ^ (m + 1))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hmN)
  linarith

private lemma norm_lebesgueMap_sub_le (d : ℕ) {x x₀ : ℝ}
    (hx : x ∈ cantorSet) (hx₀ : x₀ ∈ cantorSet) (n : ℕ)
    (hdist : |x - x₀| < ((3 : ℝ) ^ (d * n))⁻¹) :
    ‖lebesgueMap d x - lebesgueMap d x₀‖ ≤ Real.sqrt d * ((2 : ℝ) ^ n)⁻¹ := by
  have hpre := cantorTernarySeq_eq_on_prefix_of_abs_sub_lt hx hx₀ hdist
  have hcoord : ∀ i : Fin d, ‖(lebesgueMap d x - lebesgueMap d x₀) i‖ ^ 2 ≤
      (((2 : ℝ) ^ n)⁻¹) ^ 2 := fun i ↦ by
    rw [PiLp.sub_apply, Real.norm_eq_abs, lebesgueMap_apply, lebesgueMap_apply]
    have hbin : ∀ k < n,
        halfTernaryDigit (cantorTernarySeq x (d * k + i.1)) =
          halfTernaryDigit (cantorTernarySeq x₀ (d * k + i.1)) := fun k hk ↦ by
      have hidx : d * k + i.1 < d * n := by nlinarith [i.2]
      rw [hpre (d * k + i.1) hidx]
    have habs := Real.abs_ofDigits_sub_ofDigits_le hbin
    exact sq_le_sq' (by linarith [abs_nonneg (Real.ofDigits
      (fun k ↦ halfTernaryDigit (cantorTernarySeq x (d * k + i.1))) -
      Real.ofDigits
      (fun k ↦ halfTernaryDigit (cantorTernarySeq x₀ (d * k + i.1))))]) habs
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin d, ‖(lebesgueMap d x - lebesgueMap d x₀) i‖ ^ 2 ≤
      (d : ℝ) * (((2 : ℝ) ^ n)⁻¹) ^ 2 := by
    refine (Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ ↦ hcoord i).trans_eq ?_
    simp [nsmul_eq_mul]
  calc √(∑ i : Fin d, ‖(lebesgueMap d x - lebesgueMap d x₀) i‖ ^ 2)
      ≤ √((d : ℝ) * (((2 : ℝ) ^ n)⁻¹) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √(d : ℝ) * √((((2 : ℝ) ^ n)⁻¹) ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) _
    _ = √(d : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by rw [Real.sqrt_sq (by positivity)]

private lemma lebesgueMap_uniformContinuousOn_cantorSet (d : ℕ) :
    UniformContinuousOn (lebesgueMap d) cantorSet := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  have hpos : 0 < ε / (√(d : ℝ) + 1) := div_pos hε (by positivity)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨((3 : ℝ) ^ (d * n))⁻¹, by positivity, fun x hx x₀ hx₀ hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist
  rw [dist_eq_norm]
  have hle := norm_lebesgueMap_sub_le d hx hx₀ n hdist
  have hpow : √(d : ℝ) * ((2 : ℝ) ^ n)⁻¹ < ε := by
    have hn' : ((2 : ℝ) ^ n)⁻¹ < ε / (√(d : ℝ) + 1) := by
      simpa [one_div, inv_pow] using hn
    have hmul : √(d : ℝ) * ((2 : ℝ) ^ n)⁻¹ ≤ (√(d : ℝ) + 1) * ((2 : ℝ) ^ n)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hlt : (√(d : ℝ) + 1) * ((2 : ℝ) ^ n)⁻¹ < ε :=
      (mul_lt_mul_of_pos_left hn' (by positivity)).trans_eq
        (mul_div_cancel₀ ε (by positivity))
    exact hmul.trans_lt hlt
  exact hle.trans_lt hpow

private lemma exists_lebesgueMap_diff_quotient_ge {d : ℕ} [NeZero d]
    {x : ℝ} (hx : x ∈ cantorSet) (n : ℕ) :
    ∃ xₙ ∈ cantorSet,
      |x - xₙ| = 2 / (3 : ℝ) ^ (d * n + 1) ∧
      |(lebesgueMap d x) 0 - (lebesgueMap d xₙ) 0| = ((2 : ℝ) ^ (n + 1))⁻¹ ∧
      (3 / 4 : ℝ) * (((3 : ℝ) ^ d) / 2) ^ n ≤
        ‖lebesgueMap d x - lebesgueMap d xₙ‖ / |x - xₙ| := by
  classical
  let ε := cantorTernarySeq x
  let εₙ : ℕ → Fin 3 := fun k ↦ if k = d * n then (if ε (d * n) = 0 then 2 else 0) else ε k
  have hεₙ : ∀ k, εₙ k = 0 ∨ εₙ k = 2 := fun k ↦ by
    by_cases hk : k = d * n
    · simp only [εₙ, hk, ↓reduceIte]
      split_ifs <;> simp
    · simp only [εₙ, hk, ↓reduceIte]
      exact cantorTernarySeq_zero_or_two x k
  let xₙ := Real.ofDigits εₙ
  have hxₙ : xₙ ∈ cantorSet :=
    mem_cantorSet_iff_exists_zero_two_ternary.mpr
      ⟨⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩, εₙ, hεₙ, rfl⟩
  have hdx : |x - xₙ| = 2 / (3 : ℝ) ^ (d * n + 1) := by
    have hsub : x - xₙ = Real.ofDigitsTerm ε (d * n) - Real.ofDigitsTerm εₙ (d * n) := by
      calc x - xₙ
          = Real.ofDigits ε - Real.ofDigits εₙ := by rw [ofDigits_cantorTernarySeq hx]
        _ = ∑' k : ℕ, (Real.ofDigitsTerm ε k - Real.ofDigitsTerm εₙ k) :=
            (Real.summable_ofDigitsTerm.tsum_sub Real.summable_ofDigitsTerm).symm
        _ = Real.ofDigitsTerm ε (d * n) - Real.ofDigitsTerm εₙ (d * n) := by
            refine tsum_eq_single (d * n) fun k hk ↦ ?_
            simp [Real.ofDigitsTerm, εₙ, hk]
    rw [hsub]
    simp only [Real.ofDigitsTerm, εₙ, ↓reduceIte]
    rcases cantorTernarySeq_zero_or_two x (d * n) with h0 | h2
    · have h0' : ε (d * n) = 0 := h0
      rw [h0']
      norm_num [abs_mul, abs_of_pos, div_eq_mul_inv]
    · have h2' : ε (d * n) = 2 := h2
      rw [h2']
      norm_num [abs_mul, abs_of_pos, div_eq_mul_inv]
  have hd0 : |(lebesgueMap d x) 0 - (lebesgueMap d xₙ) 0| = ((2 : ℝ) ^ (n + 1))⁻¹ := by
    let η : ℕ → Fin 2 := fun k ↦ halfTernaryDigit (ε (d * k))
    let ηₙ : ℕ → Fin 2 := fun k ↦ halfTernaryDigit (εₙ (d * k))
    have hx0 : (lebesgueMap d x) 0 = Real.ofDigits η := by
      simp [lebesgueMap_apply, η, ε]
    have hxₙ0 : (lebesgueMap d xₙ) 0 = Real.ofDigits ηₙ := by
      rw [lebesgueMap_ofDigits_zero_two d hεₙ 0]
      simp [ηₙ]
    have hsub : (lebesgueMap d x) 0 - (lebesgueMap d xₙ) 0 =
        Real.ofDigitsTerm η n - Real.ofDigitsTerm ηₙ n := by
      calc (lebesgueMap d x) 0 - (lebesgueMap d xₙ) 0
          = Real.ofDigits η - Real.ofDigits ηₙ := by rw [hx0, hxₙ0]
        _ = ∑' k : ℕ, (Real.ofDigitsTerm η k - Real.ofDigitsTerm ηₙ k) :=
            (Real.summable_ofDigitsTerm.tsum_sub Real.summable_ofDigitsTerm).symm
        _ = Real.ofDigitsTerm η n - Real.ofDigitsTerm ηₙ n := by
            refine tsum_eq_single n fun k hk ↦ ?_
            simp [Real.ofDigitsTerm, η, ηₙ, εₙ, hk, NeZero.ne d]
    rw [hsub]
    simp only [Real.ofDigitsTerm, η, ηₙ, εₙ, ↓reduceIte]
    rcases cantorTernarySeq_zero_or_two x (d * n) with h0 | h2
    · have h0' : ε (d * n) = 0 := h0
      rw [h0']
      norm_num [halfTernaryDigit, abs_mul, abs_of_pos]
    · have h2' : ε (d * n) = 2 := h2
      rw [h2']
      norm_num [halfTernaryDigit, abs_mul, abs_of_pos]
  refine ⟨xₙ, hxₙ, hdx, hd0, ?_⟩
  have hratio : ((2 : ℝ) ^ (n + 1))⁻¹ / (2 / (3 : ℝ) ^ (d * n + 1)) =
      (3 / 4 : ℝ) * (((3 : ℝ) ^ d) / 2) ^ n := by
    rw [pow_succ', pow_succ', pow_mul, div_pow]
    field_simp
    ring
  have hnorm : |(lebesgueMap d x) 0 - (lebesgueMap d xₙ) 0| ≤
      ‖lebesgueMap d x - lebesgueMap d xₙ‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (lebesgueMap d x - lebesgueMap d xₙ) 0
  rw [← hratio, ← hd0, ← hdx]
  exact div_le_div_of_nonneg_right hnorm (abs_nonneg _)

private lemma lebesgueMap_not_differentiableWithinAt_cantorSet {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {x : ℝ} (hx : x ∈ cantorSet) :
    ¬ DifferentiableWithinAt ℝ (lebesgueMap d) cantorSet x := by
  intro hdiff
  obtain ⟨C, hC⟩ := hdiff.isBigO_sub.bound
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC
  obtain ⟨δ, hδ, hball⟩ := hC
  have htend1 : Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) * ((1 / 3 : ℝ) ^ d) ^ n) atTop (𝓝 0) := by
    have hlt : (1 / 3 : ℝ) ^ d < 1 := pow_lt_one₀ (by positivity) (by norm_num) (by omega)
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt)
  have htend2 : Tendsto (fun n : ℕ ↦ (3 / 4 : ℝ) * (((3 : ℝ) ^ d) / 2) ^ n) atTop atTop := by
    have h3d : (3 : ℝ) ^ 2 ≤ (3 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
    have hgt : 1 < ((3 : ℝ) ^ d) / 2 := by linarith
    exact Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop_atTop_of_one_lt hgt)
  obtain ⟨n, hn1, hn2⟩ :=
    ((htend1.eventually (gt_mem_nhds hδ)).and (htend2.eventually (eventually_gt_atTop C))).exists
  obtain ⟨xₙ, hxₙ, hdx, _, hquot⟩ := exists_lebesgueMap_diff_quotient_ge (d := d) hx n
  have hdx_eq : 2 / (3 : ℝ) ^ (d * n + 1) = (2 / 3 : ℝ) * ((1 / 3 : ℝ) ^ d) ^ n := by
    rw [pow_succ', pow_mul, one_div, inv_pow]
    ring
  have hdist : dist xₙ x < δ := by
    rw [Real.dist_eq, abs_sub_comm, hdx, hdx_eq]
    exact hn1
  have hdx_pos : 0 < |x - xₙ| := by
    rw [hdx]
    positivity
  have hlip : ‖lebesgueMap d x - lebesgueMap d xₙ‖ ≤ C * |x - xₙ| := by
    simpa [norm_sub_rev, Real.norm_eq_abs, abs_sub_comm] using hball hdist hxₙ
  have hle : ‖lebesgueMap d x - lebesgueMap d xₙ‖ / |x - xₙ| ≤ C :=
    (div_le_iff₀ hdx_pos).mpr hlip
  linarith

/-- Lebesgue's two-dimensional space-filling map $F^2 : \mathbb{R} \to \mathbb{R}^2$, sending
$0._3 \varepsilon_0 \varepsilon_1 \varepsilon_2 \dots$ to
$(0._2 (\varepsilon_0/2)(\varepsilon_2/2)\dots,\, 0._2 (\varepsilon_1/2)(\varepsilon_3/2)\dots)$. -/
noncomputable def lebesgueMap2 (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm fun i ↦
    Real.ofDigits fun k ↦ (⟨(cantorTernarySeq x (2 * k + i.1)).1 / 2, by omega⟩ : Fin 2)

private lemma lebesgueMap2_eq : lebesgueMap2 = lebesgueMap 2 := by
  ext x i
  rfl

/-- Definitional unfolding of `lebesgueMap2`. -/
theorem lebesgueMap2_def (x : ℝ) :
    lebesgueMap2 x = (EuclideanSpace.equiv (Fin 2) ℝ).symm fun i ↦
      Real.ofDigits fun k ↦ (⟨(cantorTernarySeq x (2 * k + i.1)).1 / 2, by omega⟩ : Fin 2) := rfl

@[simp, grind =]
theorem lebesgueMap2_apply (x : ℝ) (i : Fin 2) :
    lebesgueMap2 x i =
      Real.ofDigits fun k ↦ (⟨(cantorTernarySeq x (2 * k + i.1)).1 / 2, by omega⟩ : Fin 2) := rfl

/-- Coordinate evaluation of `lebesgueMap2` on a `{0, 2}`-ternary sequence. -/
theorem lebesgueMap2_ofDigits_zero_two {ε : ℕ → Fin 3} (h02 : ∀ k, ε k = 0 ∨ ε k = 2)
    (i : Fin 2) :
    lebesgueMap2 (Real.ofDigits ε) i =
      Real.ofDigits fun k ↦ (⟨(ε (2 * k + i.1)).1 / 2, by omega⟩ : Fin 2) :=
  lebesgueMap_ofDigits_zero_two 2 h02 i

/-- Vector evaluation of `lebesgueMap2` on a `{0, 2}`-ternary sequence. -/
theorem lebesgueMap2_ofDigits_zero_two_eq {ε : ℕ → Fin 3} (h02 : ∀ k, ε k = 0 ∨ ε k = 2) :
    lebesgueMap2 (Real.ofDigits ε) =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm fun i ↦
        Real.ofDigits fun k ↦ (⟨(ε (2 * k + i.1)).1 / 2, by omega⟩ : Fin 2) := by
  ext i
  exact lebesgueMap2_ofDigits_zero_two h02 i

/-- Lebesgue's three-dimensional space-filling map $F^3 : \mathbb{R} \to \mathbb{R}^3$, sending
$0._3 \varepsilon_0 \varepsilon_1 \varepsilon_2 \dots$ to
$(0._2 (\varepsilon_0/2)(\varepsilon_3/2)\dots,\, 0._2 (\varepsilon_1/2)(\varepsilon_4/2)\dots,\,
0._2 (\varepsilon_2/2)(\varepsilon_5/2)\dots)$. -/
noncomputable def lebesgueMap3 (x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦
    Real.ofDigits fun k ↦ (⟨(cantorTernarySeq x (3 * k + i.1)).1 / 2, by omega⟩ : Fin 2)

private lemma lebesgueMap3_eq : lebesgueMap3 = lebesgueMap 3 := by
  ext x i
  rfl

/-- Definitional unfolding of `lebesgueMap3`. -/
theorem lebesgueMap3_def (x : ℝ) :
    lebesgueMap3 x = (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦
      Real.ofDigits fun k ↦ (⟨(cantorTernarySeq x (3 * k + i.1)).1 / 2, by omega⟩ : Fin 2) := rfl

@[simp, grind =]
theorem lebesgueMap3_apply (x : ℝ) (i : Fin 3) :
    lebesgueMap3 x i =
      Real.ofDigits fun k ↦ (⟨(cantorTernarySeq x (3 * k + i.1)).1 / 2, by omega⟩ : Fin 2) := rfl

/-- Coordinate evaluation of `lebesgueMap3` on a `{0, 2}`-ternary sequence. -/
theorem lebesgueMap3_ofDigits_zero_two {ε : ℕ → Fin 3} (h02 : ∀ k, ε k = 0 ∨ ε k = 2)
    (i : Fin 3) :
    lebesgueMap3 (Real.ofDigits ε) i =
      Real.ofDigits fun k ↦ (⟨(ε (3 * k + i.1)).1 / 2, by omega⟩ : Fin 2) :=
  lebesgueMap_ofDigits_zero_two 3 h02 i

/-- Vector evaluation of `lebesgueMap3` on a `{0, 2}`-ternary sequence. -/
theorem lebesgueMap3_ofDigits_zero_two_eq {ε : ℕ → Fin 3} (h02 : ∀ k, ε k = 0 ∨ ε k = 2) :
    lebesgueMap3 (Real.ofDigits ε) =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦
        Real.ofDigits fun k ↦ (⟨(ε (3 * k + i.1)).1 / 2, by omega⟩ : Fin 2) := by
  ext i
  exact lebesgueMap3_ofDigits_zero_two h02 i

/-- Every value of `lebesgueMap2` lies in the unit square $[0, 1]^2$. -/
theorem lebesgueMap2_mem_unitCubeSet (x : ℝ) : lebesgueMap2 x ∈ unitCubeSet 2 := by
  rw [lebesgueMap2_eq]
  exact lebesgueMap_mem_unitCubeSet 2 x

/-- Every value of `lebesgueMap3` lies in the unit cube $[0, 1]^3$. -/
theorem lebesgueMap3_mem_unitCubeSet (x : ℝ) : lebesgueMap3 x ∈ unitCubeSet 3 := by
  rw [lebesgueMap3_eq]
  exact lebesgueMap_mem_unitCubeSet 3 x

/-- `lebesgueMap2` is not injective on `cantorSet`. -/
theorem lebesgueMap2_not_injOn_cantorSet : ¬ Set.InjOn lebesgueMap2 cantorSet := by
  rw [lebesgueMap2_eq]
  exact lebesgueMap_not_injOn_cantorSet (d := 2)

/-- `lebesgueMap3` is not injective on `cantorSet`. -/
theorem lebesgueMap3_not_injOn_cantorSet : ¬ Set.InjOn lebesgueMap3 cantorSet := by
  rw [lebesgueMap3_eq]
  exact lebesgueMap_not_injOn_cantorSet (d := 3)

/-- `lebesgueMap2` maps `cantorSet` surjectively onto $[0, 1]^2$. -/
theorem lebesgueMap2_surjOn_cantorSet : Set.SurjOn lebesgueMap2 cantorSet (unitCubeSet 2) := by
  rw [lebesgueMap2_eq]
  exact lebesgueMap_surjOn_cantorSet zero_lt_two

/-- `lebesgueMap3` maps `cantorSet` surjectively onto $[0, 1]^3$. -/
theorem lebesgueMap3_surjOn_cantorSet : Set.SurjOn lebesgueMap3 cantorSet (unitCubeSet 3) := by
  rw [lebesgueMap3_eq]
  exact lebesgueMap_surjOn_cantorSet (by decide)

/-- Quantitative modulus of continuity for `lebesgueMap2` on `cantorSet`: if
$|x - x_0| < 3^{-2n}$ with $x, x_0 \in \mathcal{C}$, then
$\|F^2(x) - F^2(x_0)\| \le \sqrt{2}\, 2^{-n}$. -/
theorem norm_lebesgueMap2_sub_le {x x₀ : ℝ} (hx : x ∈ cantorSet) (hx₀ : x₀ ∈ cantorSet) (n : ℕ)
    (hdist : |x - x₀| < ((3 : ℝ) ^ (2 * n))⁻¹) :
    ‖lebesgueMap2 x - lebesgueMap2 x₀‖ ≤ Real.sqrt 2 * ((2 : ℝ) ^ n)⁻¹ := by
  rw [lebesgueMap2_eq]
  simpa using norm_lebesgueMap_sub_le 2 hx hx₀ n hdist

/-- `lebesgueMap2` is uniformly continuous on `cantorSet`. -/
theorem lebesgueMap2_uniformContinuousOn_cantorSet :
    UniformContinuousOn lebesgueMap2 cantorSet := by
  rw [lebesgueMap2_eq]
  exact lebesgueMap_uniformContinuousOn_cantorSet 2

/-- `lebesgueMap2` is continuous on `cantorSet`. -/
theorem lebesgueMap2_continuousOn_cantorSet : ContinuousOn lebesgueMap2 cantorSet :=
  lebesgueMap2_uniformContinuousOn_cantorSet.continuousOn

/-- Quantitative modulus of continuity for `lebesgueMap3` on `cantorSet`: if
$|x - x_0| < 3^{-3n}$ with $x, x_0 \in \mathcal{C}$, then
$\|F^3(x) - F^3(x_0)\| \le \sqrt{3}\, 2^{-n}$. -/
theorem norm_lebesgueMap3_sub_le {x x₀ : ℝ} (hx : x ∈ cantorSet) (hx₀ : x₀ ∈ cantorSet) (n : ℕ)
    (hdist : |x - x₀| < ((3 : ℝ) ^ (3 * n))⁻¹) :
    ‖lebesgueMap3 x - lebesgueMap3 x₀‖ ≤ Real.sqrt 3 * ((2 : ℝ) ^ n)⁻¹ := by
  rw [lebesgueMap3_eq]
  simpa using norm_lebesgueMap_sub_le 3 hx hx₀ n hdist

/-- `lebesgueMap3` is uniformly continuous on `cantorSet`. -/
theorem lebesgueMap3_uniformContinuousOn_cantorSet :
    UniformContinuousOn lebesgueMap3 cantorSet := by
  rw [lebesgueMap3_eq]
  exact lebesgueMap_uniformContinuousOn_cantorSet 3

/-- `lebesgueMap3` is continuous on `cantorSet`. -/
theorem lebesgueMap3_continuousOn_cantorSet : ContinuousOn lebesgueMap3 cantorSet :=
  lebesgueMap3_uniformContinuousOn_cantorSet.continuousOn

/-- Exact coordinate difference quotient lower bound for `lebesgueMap2`: flipping ternary digit
$2n$ produces $x_n \in \mathcal{C}$ with $|x - x_n| = 2 / 3^{2n+1}$,
$|(F^2(x))_0 - (F^2(x_n))_0| = 2^{-(n+1)}$, and difference quotient at least
$\frac{3}{4} (9/2)^n$. -/
theorem exists_lebesgueMap2_diff_quotient_ge {x : ℝ} (hx : x ∈ cantorSet) (n : ℕ) :
    ∃ xₙ ∈ cantorSet,
      |x - xₙ| = 2 / (3 : ℝ) ^ (2 * n + 1) ∧
      |(lebesgueMap2 x) 0 - (lebesgueMap2 xₙ) 0| = ((2 : ℝ) ^ (n + 1))⁻¹ ∧
      (3 / 4 : ℝ) * (9 / 2 : ℝ) ^ n ≤ ‖lebesgueMap2 x - lebesgueMap2 xₙ‖ / |x - xₙ| := by
  rw [lebesgueMap2_eq]
  have h := exists_lebesgueMap_diff_quotient_ge (d := 2) hx n
  norm_num at h
  exact h

/-- Exact coordinate difference quotient lower bound for `lebesgueMap3`: flipping ternary digit
$3n$ produces $x_n \in \mathcal{C}$ with $|x - x_n| = 2 / 3^{3n+1}$,
$|(F^3(x))_0 - (F^3(x_n))_0| = 2^{-(n+1)}$, and difference quotient at least
$\frac{3}{4} (27/2)^n$. -/
theorem exists_lebesgueMap3_diff_quotient_ge {x : ℝ} (hx : x ∈ cantorSet) (n : ℕ) :
    ∃ xₙ ∈ cantorSet,
      |x - xₙ| = 2 / (3 : ℝ) ^ (3 * n + 1) ∧
      |(lebesgueMap3 x) 0 - (lebesgueMap3 xₙ) 0| = ((2 : ℝ) ^ (n + 1))⁻¹ ∧
      (3 / 4 : ℝ) * (27 / 2 : ℝ) ^ n ≤ ‖lebesgueMap3 x - lebesgueMap3 xₙ‖ / |x - xₙ| := by
  rw [lebesgueMap3_eq]
  have h := exists_lebesgueMap_diff_quotient_ge (d := 3) hx n
  norm_num at h
  exact h

/-- `lebesgueMap2` is nowhere differentiable within `cantorSet`. -/
theorem lebesgueMap2_not_differentiableWithinAt_cantorSet {x : ℝ} (hx : x ∈ cantorSet) :
    ¬ DifferentiableWithinAt ℝ lebesgueMap2 cantorSet x := by
  rw [lebesgueMap2_eq]
  exact lebesgueMap_not_differentiableWithinAt_cantorSet (d := 2) le_rfl hx

/-- `lebesgueMap2` is nowhere differentiable within $[0, 1]$ at any point of `cantorSet`. -/
theorem lebesgueMap2_not_differentiableWithinAt_Icc {x : ℝ} (hx : x ∈ cantorSet) :
    ¬ DifferentiableWithinAt ℝ lebesgueMap2 (Set.Icc 0 1) x :=
  fun h ↦ lebesgueMap2_not_differentiableWithinAt_cantorSet hx
    (h.mono cantorSet_subset_unitInterval)

/-- `lebesgueMap2` is nowhere differentiable at any point of `cantorSet`. -/
theorem lebesgueMap2_not_differentiableAt_of_mem_cantorSet {x : ℝ} (hx : x ∈ cantorSet) :
    ¬ DifferentiableAt ℝ lebesgueMap2 x :=
  fun h ↦ lebesgueMap2_not_differentiableWithinAt_cantorSet hx h.differentiableWithinAt

/-- `lebesgueMap3` is nowhere differentiable within `cantorSet`. -/
theorem lebesgueMap3_not_differentiableWithinAt_cantorSet {x : ℝ} (hx : x ∈ cantorSet) :
    ¬ DifferentiableWithinAt ℝ lebesgueMap3 cantorSet x := by
  rw [lebesgueMap3_eq]
  exact lebesgueMap_not_differentiableWithinAt_cantorSet (d := 3) (by decide) hx

/-- `lebesgueMap3` is nowhere differentiable within $[0, 1]$ at any point of `cantorSet`. -/
theorem lebesgueMap3_not_differentiableWithinAt_Icc {x : ℝ} (hx : x ∈ cantorSet) :
    ¬ DifferentiableWithinAt ℝ lebesgueMap3 (Set.Icc 0 1) x :=
  fun h ↦ lebesgueMap3_not_differentiableWithinAt_cantorSet hx
    (h.mono cantorSet_subset_unitInterval)

/-- `lebesgueMap3` is nowhere differentiable at any point of `cantorSet`. -/
theorem lebesgueMap3_not_differentiableAt_of_mem_cantorSet {x : ℝ} (hx : x ∈ cantorSet) :
    ¬ DifferentiableAt ℝ lebesgueMap3 x :=
  fun h ↦ lebesgueMap3_not_differentiableWithinAt_cantorSet hx h.differentiableWithinAt

end LebesgueMaps

/-! ### Linear Interpolation Extension Across Removed Intervals -/

section LinearExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linear-interpolation extension of a function $g : \mathbb{R} \to E$ from `cantorSet` to
$\mathbb{R}$, interpolating linearly across every removed open middle-third interval $(a_w, b_w)$
and extending constantly by $g(0)$ on $(-\infty, 0]$ and by $g(1)$ on $[1, \infty)$. -/
noncomputable def cantorLinearExtension (g : ℝ → E) (x : ℝ) : E := by
  classical
  exact if h : ∃ p : Σ n : ℕ, Fin n → Bool, x ∈ removedInterval p.2 then
    let w := (Classical.choose h).2
    ((removedRightEndpoint w - x) / (removedRightEndpoint w - removedLeftEndpoint w)) •
      g (removedLeftEndpoint w) +
    ((x - removedLeftEndpoint w) / (removedRightEndpoint w - removedLeftEndpoint w)) •
      g (removedRightEndpoint w)
  else if x < 0 then g 0
  else if 1 < x then g 1
  else g x

private lemma removedEndpoints_eq_of_mem_removedInterval {m n : ℕ} {u : Fin m → Bool}
    {v : Fin n → Bool} {x : ℝ} (hu : x ∈ removedInterval u) (hv : x ∈ removedInterval v) :
    removedLeftEndpoint u = removedLeftEndpoint v ∧
      removedRightEndpoint u = removedRightEndpoint v := by
  have hp : (⟨m, u⟩ : Σ k : ℕ, Fin k → Bool) = ⟨n, v⟩ := by
    by_contra hne
    exact Set.disjoint_left.mp (pairwise_disjoint_removedInterval hne) hu hv
  cases hp
  exact ⟨rfl, rfl⟩

/-- On any removed open middle-third interval $(a_w, b_w)$, `cantorLinearExtension g` is given
by the linear interpolation between $g(a_w)$ and $g(b_w)$. -/
theorem cantorLinearExtension_eq_of_mem_removedInterval (g : ℝ → E) {n : ℕ} (w : Fin n → Bool)
    {x : ℝ} (hx : x ∈ removedInterval w) :
    cantorLinearExtension g x =
      ((removedRightEndpoint w - x) / (removedRightEndpoint w - removedLeftEndpoint w)) •
        g (removedLeftEndpoint w) +
      ((x - removedLeftEndpoint w) / (removedRightEndpoint w - removedLeftEndpoint w)) •
        g (removedRightEndpoint w) := by
  classical
  have hex : ∃ p : Σ k : ℕ, Fin k → Bool, x ∈ removedInterval p.2 := ⟨⟨n, w⟩, hx⟩
  dsimp only [cantorLinearExtension]
  split_ifs
  obtain ⟨ha, hb⟩ :=
    removedEndpoints_eq_of_mem_removedInterval (Classical.choose_spec hex) hx
  rw [ha, hb]

/-- On `cantorSet`, `cantorLinearExtension g` agrees identically with `g`. -/
theorem cantorLinearExtension_eq_on_cantorSet (g : ℝ → E) {x : ℝ} (hx : x ∈ cantorSet) :
    cantorLinearExtension g x = g x := by
  classical
  have hnot : ¬ ∃ p : Σ n : ℕ, Fin n → Bool, x ∈ removedInterval p.2 := by
    rintro ⟨⟨n, w⟩, hxw⟩
    exact Set.disjoint_left.mp (removedInterval_disjoint_cantorSet w) hxw hx
  have hxI := cantorSet_subset_unitInterval hx
  have h1 : ¬ x < 0 := not_lt.mpr hxI.1
  have h2 : ¬ 1 < x := not_lt.mpr hxI.2
  dsimp only [cantorLinearExtension]
  split_ifs
  rfl

/-- On $(-\infty, 0]$, `cantorLinearExtension g` equals $g(0)$. -/
theorem cantorLinearExtension_of_nonpos (g : ℝ → E) {x : ℝ} (hx : x ≤ 0) :
    cantorLinearExtension g x = g 0 := by
  classical
  rcases eq_or_lt_of_le hx with rfl | hxlt
  · exact cantorLinearExtension_eq_on_cantorSet g zero_mem_cantorSet
  · have hnot : ¬ ∃ p : Σ n : ℕ, Fin n → Bool, x ∈ removedInterval p.2 := by
      rintro ⟨⟨n, w⟩, hxw⟩
      linarith [(removedInterval_subset_Icc w hxw).1]
    dsimp only [cantorLinearExtension]
    split_ifs
    rfl

/-- On $[1, \infty)$, `cantorLinearExtension g` equals $g(1)$. -/
theorem cantorLinearExtension_of_one_le (g : ℝ → E) {x : ℝ} (hx : 1 ≤ x) :
    cantorLinearExtension g x = g 1 := by
  classical
  rcases eq_or_lt_of_le hx with rfl | hxgt
  · exact cantorLinearExtension_eq_on_cantorSet g MeasureTheory.one_mem_cantorSet
  · have hnot : ¬ ∃ p : Σ n : ℕ, Fin n → Bool, x ∈ removedInterval p.2 := by
      rintro ⟨⟨n, w⟩, hxw⟩
      linarith [(removedInterval_subset_Icc w hxw).2]
    have h1 : ¬ x < 0 := by linarith
    dsimp only [cantorLinearExtension]
    split_ifs
    rfl

/-- On the closed removed middle-third interval $[a_w, b_w]$, `cantorLinearExtension g` is
given by the linear interpolation formula between $g(a_w)$ and $g(b_w)$. -/
theorem cantorLinearExtension_eq_of_mem_Icc_removedInterval (g : ℝ → E) {n : ℕ}
    (w : Fin n → Bool) {x : ℝ}
    (hx : x ∈ Set.Icc (removedLeftEndpoint w) (removedRightEndpoint w)) :
    cantorLinearExtension g x =
      ((removedRightEndpoint w - x) / (removedRightEndpoint w - removedLeftEndpoint w)) •
        g (removedLeftEndpoint w) +
      ((x - removedLeftEndpoint w) / (removedRightEndpoint w - removedLeftEndpoint w)) •
        g (removedRightEndpoint w) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hlt1
  · rw [cantorLinearExtension_eq_on_cantorSet g (removedLeftEndpoint_mem_cantorSet w)]
    have hne : removedRightEndpoint w - removedLeftEndpoint w ≠ 0 :=
      sub_ne_zero.mpr (removedLeftEndpoint_lt_removedRightEndpoint w).ne'
    rw [div_self hne, sub_self, zero_div, one_smul, zero_smul, add_zero]
  · rcases eq_or_lt_of_le hx.2 with rfl | hlt2
    · rw [cantorLinearExtension_eq_on_cantorSet g (removedRightEndpoint_mem_cantorSet w)]
      have hne : removedRightEndpoint w - removedLeftEndpoint w ≠ 0 :=
        sub_ne_zero.mpr (removedLeftEndpoint_lt_removedRightEndpoint w).ne'
      rw [sub_self, zero_div, div_self hne, zero_smul, one_smul, zero_add]
    · exact cantorLinearExtension_eq_of_mem_removedInterval g w ⟨hlt1, hlt2⟩

/-- If $g$ maps `cantorSet` into a convex set $K \subseteq E$, then `cantorLinearExtension g`
maps $[0, 1]$ into $K$. -/
theorem mapsTo_cantorLinearExtension_Icc_of_convex {g : ℝ → E} {K : Set E}
    (hK : Convex ℝ K) (hg : Set.MapsTo g cantorSet K) :
    Set.MapsTo (cantorLinearExtension g) (Set.Icc 0 1) K := by
  intro x hx
  by_cases hxC : x ∈ cantorSet
  · rw [cantorLinearExtension_eq_on_cantorSet g hxC]
    exact hg hxC
  · have hmem : x ∈ Set.Icc (0 : ℝ) 1 \ cantorSet := ⟨hx, hxC⟩
    rw [Icc_sdiff_cantorSet_eq_iUnion_removedInterval, Set.mem_iUnion] at hmem
    obtain ⟨n, hn⟩ := hmem
    rw [Set.mem_iUnion] at hn
    obtain ⟨w, hxw⟩ := hn
    rw [cantorLinearExtension_eq_of_mem_removedInterval g w hxw]
    set a := removedLeftEndpoint w
    set b := removedRightEndpoint w
    have hab : 0 < b - a := sub_pos.mpr (removedLeftEndpoint_lt_removedRightEndpoint w)
    have ht₁ : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.mpr hxw.2.le) hab.le
    have ht₂ : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hxw.1.le) hab.le
    have ht₁₂ : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
      field_simp
      ring
    exact hK (hg (removedLeftEndpoint_mem_cantorSet w))
      (hg (removedRightEndpoint_mem_cantorSet w)) ht₁ ht₂ ht₁₂

private lemma exists_pos_le_of_finite {α : Type*} [Finite α] (f : α → ℝ)
    (hf : ∀ a, 0 < f a) : ∃ δ : ℝ, 0 < δ ∧ ∀ a, δ ≤ f a := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  suffices h : ∀ s : Finset (Fin n), ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, δ ≤ f (e.symm i) by
    obtain ⟨δ, hδ, hs⟩ := h Finset.univ
    exact ⟨δ, hδ, fun a ↦ by simpa using hs (e a) (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨1, zero_lt_one, fun _ ha ↦ absurd ha (Finset.notMem_empty _)⟩
  | insert i s _ ih =>
    obtain ⟨δ, hδ, hs⟩ := ih
    refine ⟨min δ (f (e.symm i)), lt_min hδ (hf _), fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hs j hj')

private lemma interp_sub_eq {a b y : ℝ} (hab : a ≠ b) (u v w₀ : E) :
    ((b - y) / (b - a)) • u + ((y - a) / (b - a)) • v - w₀ =
      ((b - y) / (b - a)) • (u - w₀) + ((y - a) / (b - a)) • (v - w₀) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hsum : (b - y) / (b - a) + (y - a) / (b - a) = 1 := by
    field_simp
    ring
  calc ((b - y) / (b - a)) • u + ((y - a) / (b - a)) • v - w₀
      = ((b - y) / (b - a)) • u + ((y - a) / (b - a)) • v -
          (((b - y) / (b - a) + (y - a) / (b - a)) • w₀) := by rw [hsum, one_smul]
    _ = ((b - y) / (b - a)) • (u - w₀) + ((y - a) / (b - a)) • (v - w₀) := by
        rw [add_smul, smul_sub, smul_sub]
        abel

omit [NormedSpace ℝ E] in
private lemma div_mul_norm_lt_of_lt {t len ε : ℝ} (ht : 0 ≤ t) (hlen : 0 < len)
    (v : E) (hlt : t < len * (ε / (‖v‖ + 1))) :
    (t / len) * ‖v‖ < ε := by
  have hdiv : t / len < ε / (‖v‖ + 1) := (div_lt_iff₀ hlen).mpr (by linarith)
  calc (t / len) * ‖v‖
      ≤ (t / len) * (‖v‖ + 1) :=
        mul_le_mul_of_nonneg_left (lt_add_one _).le (div_nonneg ht hlen.le)
    _ < (ε / (‖v‖ + 1)) * (‖v‖ + 1) := mul_lt_mul_of_pos_right hdiv (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

private lemma dist_endpoints_lt_of_notMem_Ioo {a b x₀ y δ : ℝ}
    (hy : y ∈ Set.Ioo a b) (hx₀ : x₀ ∉ Set.Ioo a b)
    (hyx : |y - x₀| < δ / 2) (hba : b - a < δ / 2) :
    dist a x₀ < δ ∧ dist b x₀ < δ := by
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx₀
  rw [Real.dist_eq, Real.dist_eq]
  rcases hx₀ with hx₀a | hbx₀
  · have hay : a - x₀ < |y - x₀| :=
      (by linarith [hy.1] : a - x₀ < y - x₀).trans_le (le_abs_self _)
    exact ⟨abs_sub_lt_iff.mpr ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩,
      abs_sub_lt_iff.mpr ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩⟩
  · have hxy : x₀ - b < |y - x₀| := by
      rw [abs_sub_comm]
      exact (by linarith [hy.2] : x₀ - b < x₀ - y).trans_le (le_abs_self _)
    exact ⟨abs_sub_lt_iff.mpr ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩,
      abs_sub_lt_iff.mpr ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩⟩

private lemma continuousAt_cantorLinearExtension_of_mem_cantorSet {g : ℝ → E}
    (hg : ContinuousOn g cantorSet) {x₀ : ℝ} (hx₀ : x₀ ∈ cantorSet) :
    ContinuousAt (cantorLinearExtension g) x₀ := by
  classical
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousWithinAt_iff.mp (hg x₀ hx₀) ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hδ₁) (by norm_num : (1 / 3 : ℝ) < 1)
  have hN' : ((3 : ℝ) ^ N)⁻¹ < δ₁ / 2 := by simpa [one_div, inv_pow] using hN
  let r : (Σ n : Fin N, Fin n.1 → Bool) → ℝ := fun ⟨_, w⟩ ↦
    if x₀ = removedLeftEndpoint w then
      (removedRightEndpoint w - removedLeftEndpoint w) *
        (ε / (‖g (removedRightEndpoint w) - g (removedLeftEndpoint w)‖ + 1))
    else if x₀ = removedRightEndpoint w then
      (removedRightEndpoint w - removedLeftEndpoint w) *
        (ε / (‖g (removedLeftEndpoint w) - g (removedRightEndpoint w)‖ + 1))
    else if x₀ < removedLeftEndpoint w then
      removedLeftEndpoint w - x₀
    else
      x₀ - removedRightEndpoint w
  have hr : ∀ p, 0 < r p := by
    rintro ⟨_, w⟩
    dsimp only [r]
    have hlen : 0 < removedRightEndpoint w - removedLeftEndpoint w :=
      sub_pos.mpr (removedLeftEndpoint_lt_removedRightEndpoint w)
    split_ifs with h1 h2 h3
    · exact mul_pos hlen (div_pos hε (by positivity))
    · exact mul_pos hlen (div_pos hε (by positivity))
    · exact sub_pos.mpr h3
    · have hnot : x₀ ∉ removedInterval w :=
        Set.disjoint_right.mp (removedInterval_disjoint_cantorSet w) hx₀
      rw [removedInterval_def, Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot
      rcases hnot with hle | hge
      · exact absurd (lt_of_le_of_ne hle h1) h3
      · exact sub_pos.mpr (lt_of_le_of_ne hge (Ne.symm h2))
  obtain ⟨δ₂, hδ₂, hrle⟩ := exists_pos_le_of_finite r hr
  refine ⟨min (δ₁ / 2) δ₂, lt_min (half_pos hδ₁) hδ₂, fun {y} hy ↦ ?_⟩
  rw [Real.dist_eq] at hy
  rw [dist_eq_norm, cantorLinearExtension_eq_on_cantorSet g hx₀]
  have hx₀I := cantorSet_subset_unitInterval hx₀
  have hy_half : |y - x₀| < δ₁ / 2 := hy.trans_le (min_le_left _ _)
  by_cases hy0 : y < 0
  · rw [cantorLinearExtension_of_nonpos g hy0.le]
    have hdist0 : dist (0 : ℝ) x₀ < δ₁ := by
      rw [Real.dist_eq]
      exact abs_sub_lt_iff.mpr ⟨by linarith [hx₀I.1], by
        rw [abs_of_neg (by linarith [hx₀I.1])] at hy_half
        linarith⟩
    simpa [dist_eq_norm] using hball zero_mem_cantorSet hdist0
  · by_cases hy1 : 1 < y
    · rw [cantorLinearExtension_of_one_le g hy1.le]
      have hdist1 : dist (1 : ℝ) x₀ < δ₁ := by
        rw [Real.dist_eq]
        exact abs_sub_lt_iff.mpr ⟨by
          rw [abs_of_pos (by linarith [hx₀I.2])] at hy_half
          linarith, by linarith [hx₀I.2]⟩
      simpa [dist_eq_norm] using hball MeasureTheory.one_mem_cantorSet hdist1
    · have hyI : y ∈ Set.Icc (0 : ℝ) 1 := ⟨not_lt.mp hy0, not_lt.mp hy1⟩
      by_cases hyC : y ∈ cantorSet
      · rw [cantorLinearExtension_eq_on_cantorSet g hyC]
        simpa [dist_eq_norm] using hball hyC (by rw [Real.dist_eq]; linarith)
      · have hmem : y ∈ Set.Icc (0 : ℝ) 1 \ cantorSet := ⟨hyI, hyC⟩
        rw [Icc_sdiff_cantorSet_eq_iUnion_removedInterval, Set.mem_iUnion] at hmem
        obtain ⟨n, hn⟩ := hmem
        rw [Set.mem_iUnion] at hn
        obtain ⟨w, hyw⟩ := hn
        rw [cantorLinearExtension_eq_of_mem_removedInterval g w hyw]
        have hab_ne : removedLeftEndpoint w ≠ removedRightEndpoint w :=
          (removedLeftEndpoint_lt_removedRightEndpoint w).ne
        have hba : 0 < removedRightEndpoint w - removedLeftEndpoint w :=
          sub_pos.mpr (removedLeftEndpoint_lt_removedRightEndpoint w)
        set a := removedLeftEndpoint w
        set b := removedRightEndpoint w
        by_cases hnN : n < N
        · have hyr : |y - x₀| < r ⟨⟨n, hnN⟩, w⟩ :=
            hy.trans_le ((min_le_right _ _).trans (hrle ⟨⟨n, hnN⟩, w⟩))
          dsimp only [r] at hyr
          split_ifs at hyr with h1 h2 h3
          · rw [h1, interp_sub_eq hab_ne (g a) (g b) (g a), sub_self, smul_zero, zero_add,
              norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hyw.1.le) hba.le)]
            have hya : y - a < (b - a) * (ε / (‖g b - g a‖ + 1)) := by
              rwa [h1, abs_of_pos (sub_pos.mpr hyw.1)] at hyr
            exact div_mul_norm_lt_of_lt (sub_nonneg.mpr hyw.1.le) hba (g b - g a) hya
          · rw [h2, interp_sub_eq hab_ne (g a) (g b) (g b), sub_self, smul_zero, add_zero,
              norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hyw.2.le) hba.le)]
            have hby : b - y < (b - a) * (ε / (‖g a - g b‖ + 1)) := by
              rwa [h2, abs_sub_comm, abs_of_pos (sub_pos.mpr hyw.2)] at hyr
            exact div_mul_norm_lt_of_lt (sub_nonneg.mpr hyw.2.le) hba (g a - g b) hby
          · have habs : a - x₀ ≤ |y - x₀| :=
              (by linarith [hyw.1] : a - x₀ ≤ y - x₀).trans (le_abs_self _)
            linarith
          · have habs : x₀ - b ≤ |y - x₀| := by
              rw [abs_sub_comm]
              exact (by linarith [hyw.2] : x₀ - b ≤ x₀ - y).trans (le_abs_self _)
            linarith
        · have hNle : N ≤ n := not_lt.mp hnN
          have hlen_le : b - a < δ₁ / 2 := by
            have hlen_eq : b - a = ((3 : ℝ) ^ (n + 1))⁻¹ :=
              removedRightEndpoint_sub_removedLeftEndpoint w
            have hpow_le : ((3 : ℝ) ^ (n + 1))⁻¹ ≤ ((3 : ℝ) ^ N)⁻¹ :=
              inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
            linarith
          have hx₀_not : x₀ ∉ removedInterval w :=
            Set.disjoint_right.mp (removedInterval_disjoint_cantorSet w) hx₀
          obtain ⟨ha_dist, hb_dist⟩ :=
            dist_endpoints_lt_of_notMem_Ioo hyw hx₀_not hy_half hlen_le
          have hga := hball (removedLeftEndpoint_mem_cantorSet w) ha_dist
          have hgb := hball (removedRightEndpoint_mem_cantorSet w) hb_dist
          rw [dist_eq_norm] at hga hgb
          have wt1_pos : 0 < (b - y) / (b - a) := div_pos (sub_pos.mpr hyw.2) hba
          have wt2_pos : 0 < (y - a) / (b - a) := div_pos (sub_pos.mpr hyw.1) hba
          have hsum : (b - y) / (b - a) + (y - a) / (b - a) = 1 := by
            field_simp
            ring
          rw [interp_sub_eq hab_ne (g a) (g b) (g x₀)]
          calc ‖((b - y) / (b - a)) • (g a - g x₀) + ((y - a) / (b - a)) • (g b - g x₀)‖
              ≤ ‖((b - y) / (b - a)) • (g a - g x₀)‖ +
                  ‖((y - a) / (b - a)) • (g b - g x₀)‖ := norm_add_le _ _
            _ = (b - y) / (b - a) * ‖g a - g x₀‖ + (y - a) / (b - a) * ‖g b - g x₀‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg wt1_pos.le,
                  Real.norm_of_nonneg wt2_pos.le]
            _ < (b - y) / (b - a) * ε + (y - a) / (b - a) * ε :=
                add_lt_add (mul_lt_mul_of_pos_left hga wt1_pos)
                  (mul_lt_mul_of_pos_left hgb wt2_pos)
            _ = ((b - y) / (b - a) + (y - a) / (b - a)) * ε := by ring
            _ = ε := by rw [hsum, one_mul]

/-- If $g : \mathbb{R} \to E$ is continuous on `cantorSet`, then `cantorLinearExtension g` is
continuous on all of $\mathbb{R}$. -/
theorem continuous_cantorLinearExtension {g : ℝ → E} (hg : ContinuousOn g cantorSet) :
    Continuous (cantorLinearExtension g) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rcases lt_or_ge x₀ 0 with hx0 | hx0
  · refine ContinuousAt.congr_of_eventuallyEq (continuousAt_const (y := g 0)) ?_
    filter_upwards [Iio_mem_nhds hx0] with y hy
    exact cantorLinearExtension_of_nonpos g (le_of_lt hy)
  · rcases lt_or_ge 1 x₀ with hx1 | hx1
    · refine ContinuousAt.congr_of_eventuallyEq (continuousAt_const (y := g 1)) ?_
      filter_upwards [Ioi_mem_nhds hx1] with y hy
      exact cantorLinearExtension_of_one_le g (le_of_lt hy)
    · by_cases hxC : x₀ ∈ cantorSet
      · exact continuousAt_cantorLinearExtension_of_mem_cantorSet hg hxC
      · have hmem : x₀ ∈ Set.Icc (0 : ℝ) 1 \ cantorSet := ⟨⟨hx0, hx1⟩, hxC⟩
        rw [Icc_sdiff_cantorSet_eq_iUnion_removedInterval, Set.mem_iUnion] at hmem
        obtain ⟨n, hn⟩ := hmem
        rw [Set.mem_iUnion] at hn
        obtain ⟨w, hxw⟩ := hn
        have hcont_lin : ContinuousAt (fun y : ℝ ↦
            ((removedRightEndpoint w - y) / (removedRightEndpoint w - removedLeftEndpoint w)) •
              g (removedLeftEndpoint w) +
            ((y - removedLeftEndpoint w) / (removedRightEndpoint w - removedLeftEndpoint w)) •
              g (removedRightEndpoint w)) x₀ := by
          fun_prop
        refine hcont_lin.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds hxw] with y hy
        exact cantorLinearExtension_eq_of_mem_removedInterval g w hy

/-- If $g : \mathbb{R} \to E$ is continuous on `cantorSet`, then `cantorLinearExtension g` is
continuous on $[0, 1]$. -/
theorem continuousOn_cantorLinearExtension_Icc {g : ℝ → E} (hg : ContinuousOn g cantorSet) :
    ContinuousOn (cantorLinearExtension g) (Set.Icc 0 1) :=
  (continuous_cantorLinearExtension hg).continuousOn

end LinearExtension

/-! ### Lebesgue's Space-Filling Curves $F^2_l$ and $F^3_l$ -/

section LebesgueCurves

/-- Lebesgue's two-dimensional space-filling curve $F^2_l : \mathbb{R} \to \mathbb{R}^2$,
obtained by linear interpolation of `lebesgueMap2` across the removed middle-third intervals. -/
noncomputable def lebesgueCurve2 : ℝ → EuclideanSpace ℝ (Fin 2) :=
  cantorLinearExtension lebesgueMap2

/-- Definitional unfolding of `lebesgueCurve2`. -/
theorem lebesgueCurve2_def : lebesgueCurve2 = cantorLinearExtension lebesgueMap2 := rfl

/-- Lebesgue's three-dimensional space-filling curve $F^3_l : \mathbb{R} \to \mathbb{R}^3$,
obtained by linear interpolation of `lebesgueMap3` across the removed middle-third intervals. -/
noncomputable def lebesgueCurve3 : ℝ → EuclideanSpace ℝ (Fin 3) :=
  cantorLinearExtension lebesgueMap3

/-- Definitional unfolding of `lebesgueCurve3`. -/
theorem lebesgueCurve3_def : lebesgueCurve3 = cantorLinearExtension lebesgueMap3 := rfl

/-- On `cantorSet`, `lebesgueCurve2` agrees identically with `lebesgueMap2`. -/
theorem lebesgueCurve2_eq_lebesgueMap2_on_cantorSet {x : ℝ} (hx : x ∈ cantorSet) :
    lebesgueCurve2 x = lebesgueMap2 x :=
  cantorLinearExtension_eq_on_cantorSet lebesgueMap2 hx

/-- On `cantorSet`, `lebesgueCurve3` agrees identically with `lebesgueMap3`. -/
theorem lebesgueCurve3_eq_lebesgueMap3_on_cantorSet {x : ℝ} (hx : x ∈ cantorSet) :
    lebesgueCurve3 x = lebesgueMap3 x :=
  cantorLinearExtension_eq_on_cantorSet lebesgueMap3 hx

/-- On the closed removed middle-third interval $[a_w, b_w]$, `lebesgueCurve2` is given by
linear interpolation between $F^2(a_w)$ and $F^2(b_w)$. -/
theorem lebesgueCurve2_eq_of_mem_Icc_removedInterval {n : ℕ} (w : Fin n → Bool) {x : ℝ}
    (hx : x ∈ Set.Icc (removedLeftEndpoint w) (removedRightEndpoint w)) :
    lebesgueCurve2 x =
      ((removedRightEndpoint w - x) / (removedRightEndpoint w - removedLeftEndpoint w)) •
        lebesgueMap2 (removedLeftEndpoint w) +
      ((x - removedLeftEndpoint w) / (removedRightEndpoint w - removedLeftEndpoint w)) •
        lebesgueMap2 (removedRightEndpoint w) :=
  cantorLinearExtension_eq_of_mem_Icc_removedInterval lebesgueMap2 w hx

/-- On the closed removed middle-third interval $[a_w, b_w]$, `lebesgueCurve3` is given by
linear interpolation between $F^3(a_w)$ and $F^3(b_w)$. -/
theorem lebesgueCurve3_eq_of_mem_Icc_removedInterval {n : ℕ} (w : Fin n → Bool) {x : ℝ}
    (hx : x ∈ Set.Icc (removedLeftEndpoint w) (removedRightEndpoint w)) :
    lebesgueCurve3 x =
      ((removedRightEndpoint w - x) / (removedRightEndpoint w - removedLeftEndpoint w)) •
        lebesgueMap3 (removedLeftEndpoint w) +
      ((x - removedLeftEndpoint w) / (removedRightEndpoint w - removedLeftEndpoint w)) •
        lebesgueMap3 (removedRightEndpoint w) :=
  cantorLinearExtension_eq_of_mem_Icc_removedInterval lebesgueMap3 w hx

/-- Theorem (Lebesgue): `lebesgueCurve2` is continuous on $\mathbb{R}$. -/
@[continuity, fun_prop]
theorem lebesgueCurve2_continuous : Continuous lebesgueCurve2 :=
  continuous_cantorLinearExtension lebesgueMap2_continuousOn_cantorSet

/-- Theorem (Lebesgue): `lebesgueCurve2` is continuous on $[0, 1]$. -/
theorem lebesgueCurve2_continuousOn_Icc : ContinuousOn lebesgueCurve2 (Set.Icc 0 1) :=
  continuousOn_cantorLinearExtension_Icc lebesgueMap2_continuousOn_cantorSet

/-- Theorem (Lebesgue): `lebesgueCurve2` maps $[0, 1]$ continuously onto $[0, 1]^2$. -/
theorem lebesgueCurve2_image_Icc : lebesgueCurve2 '' Set.Icc 0 1 = unitCubeSet 2 := by
  refine subset_antisymm (Set.image_subset_iff.mpr ?_) fun y hy ↦ ?_
  · exact mapsTo_cantorLinearExtension_Icc_of_convex (convex_unitCubeSet 2)
      fun x _ ↦ lebesgueMap2_mem_unitCubeSet x
  · obtain ⟨x, hx, rfl⟩ := lebesgueMap2_surjOn_cantorSet hy
    exact ⟨x, cantorSet_subset_unitInterval hx, lebesgueCurve2_eq_lebesgueMap2_on_cantorSet hx⟩

/-- Theorem (Lebesgue): `lebesgueCurve3` is continuous on $\mathbb{R}$. -/
@[continuity, fun_prop]
theorem lebesgueCurve3_continuous : Continuous lebesgueCurve3 :=
  continuous_cantorLinearExtension lebesgueMap3_continuousOn_cantorSet

/-- Theorem (Lebesgue): `lebesgueCurve3` is continuous on $[0, 1]$. -/
theorem lebesgueCurve3_continuousOn_Icc : ContinuousOn lebesgueCurve3 (Set.Icc 0 1) :=
  continuousOn_cantorLinearExtension_Icc lebesgueMap3_continuousOn_cantorSet

/-- Theorem (Lebesgue): `lebesgueCurve3` maps $[0, 1]$ continuously onto $[0, 1]^3$. -/
theorem lebesgueCurve3_image_Icc : lebesgueCurve3 '' Set.Icc 0 1 = unitCubeSet 3 := by
  refine subset_antisymm (Set.image_subset_iff.mpr ?_) fun y hy ↦ ?_
  · exact mapsTo_cantorLinearExtension_Icc_of_convex (convex_unitCubeSet 3)
      fun x _ ↦ lebesgueMap3_mem_unitCubeSet x
  · obtain ⟨x, hx, rfl⟩ := lebesgueMap3_surjOn_cantorSet hy
    exact ⟨x, cantorSet_subset_unitInterval hx, lebesgueCurve3_eq_lebesgueMap3_on_cantorSet hx⟩

/-- `lebesgueCurve2` is not injective on `cantorSet` (hence not injective on $[0, 1]$). -/
theorem lebesgueCurve2_not_injOn_cantorSet : ¬ Set.InjOn lebesgueCurve2 cantorSet := by
  intro hinj
  exact lebesgueMap2_not_injOn_cantorSet fun x hx y hy hxy ↦
    hinj hx hy (by rwa [lebesgueCurve2_eq_lebesgueMap2_on_cantorSet hx,
      lebesgueCurve2_eq_lebesgueMap2_on_cantorSet hy])

/-- `lebesgueCurve3` is not injective on `cantorSet` (hence not injective on $[0, 1]$). -/
theorem lebesgueCurve3_not_injOn_cantorSet : ¬ Set.InjOn lebesgueCurve3 cantorSet := by
  intro hinj
  exact lebesgueMap3_not_injOn_cantorSet fun x hx y hy hxy ↦
    hinj hx hy (by rwa [lebesgueCurve3_eq_lebesgueMap3_on_cantorSet hx,
      lebesgueCurve3_eq_lebesgueMap3_on_cantorSet hy])

/-- `lebesgueCurve2` is nowhere differentiable within `cantorSet`. -/
theorem lebesgueCurve2_not_differentiableWithinAt_cantorSet {x : ℝ} (hx : x ∈ cantorSet) :
    ¬ DifferentiableWithinAt ℝ lebesgueCurve2 cantorSet x := by
  intro h
  exact lebesgueMap2_not_differentiableWithinAt_cantorSet hx
    (h.congr (fun _ hy ↦ (lebesgueCurve2_eq_lebesgueMap2_on_cantorSet hy).symm)
      (lebesgueCurve2_eq_lebesgueMap2_on_cantorSet hx).symm)

/-- `lebesgueCurve2` is nowhere differentiable within $[0, 1]$ at any point of `cantorSet`. -/
theorem lebesgueCurve2_not_differentiableWithinAt_Icc {x : ℝ} (hx : x ∈ cantorSet) :
    ¬ DifferentiableWithinAt ℝ lebesgueCurve2 (Set.Icc 0 1) x :=
  fun h ↦ lebesgueCurve2_not_differentiableWithinAt_cantorSet hx
    (h.mono cantorSet_subset_unitInterval)

/-- `lebesgueCurve2` is nowhere differentiable at any point of `cantorSet`. -/
theorem lebesgueCurve2_not_differentiableAt_of_mem_cantorSet {x : ℝ} (hx : x ∈ cantorSet) :
    ¬ DifferentiableAt ℝ lebesgueCurve2 x :=
  fun h ↦ lebesgueCurve2_not_differentiableWithinAt_cantorSet hx h.differentiableWithinAt

/-- `lebesgueCurve3` is nowhere differentiable within `cantorSet`. -/
theorem lebesgueCurve3_not_differentiableWithinAt_cantorSet {x : ℝ} (hx : x ∈ cantorSet) :
    ¬ DifferentiableWithinAt ℝ lebesgueCurve3 cantorSet x := by
  intro h
  exact lebesgueMap3_not_differentiableWithinAt_cantorSet hx
    (h.congr (fun _ hy ↦ (lebesgueCurve3_eq_lebesgueMap3_on_cantorSet hy).symm)
      (lebesgueCurve3_eq_lebesgueMap3_on_cantorSet hx).symm)

/-- `lebesgueCurve3` is nowhere differentiable within $[0, 1]$ at any point of `cantorSet`. -/
theorem lebesgueCurve3_not_differentiableWithinAt_Icc {x : ℝ} (hx : x ∈ cantorSet) :
    ¬ DifferentiableWithinAt ℝ lebesgueCurve3 (Set.Icc 0 1) x :=
  fun h ↦ lebesgueCurve3_not_differentiableWithinAt_cantorSet hx
    (h.mono cantorSet_subset_unitInterval)

/-- `lebesgueCurve3` is nowhere differentiable at any point of `cantorSet`. -/
theorem lebesgueCurve3_not_differentiableAt_of_mem_cantorSet {x : ℝ} (hx : x ∈ cantorSet) :
    ¬ DifferentiableAt ℝ lebesgueCurve3 x :=
  fun h ↦ lebesgueCurve3_not_differentiableWithinAt_cantorSet hx h.differentiableWithinAt

end LebesgueCurves

end Papers.arxiv_2108_13791
