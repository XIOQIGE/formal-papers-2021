/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weibo Fu, Guanyang Wang, Jun Yan, "On the
   minimax spherical designs", arXiv:2102.04599, https://arxiv.org/abs/2102.04599, DOI:
   https://doi.org/10.1002/rsa.21087. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_04599.Defs
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Minimax Spherical Designs: Planar Case ($p = 2$)

Cyclic cosine-sum optimization on the pairwise-bounded angle simplex and the complete resolution of
minimax spherical designs on the unit circle $S^1$ (`UnitSphere 2`) for arbitrary point counts
$n \ge 1$.

## Main declarations

- `Papers.«arxiv-2102.04599».angleSimplex`, `Papers.«arxiv-2102.04599».cosSum`,
  `Papers.«arxiv-2102.04599».angleSimplex_nonempty_iff`,
  `Papers.«arxiv-2102.04599».cosSum_nonneg_of_mem_angleSimplex`,
  `Papers.«arxiv-2102.04599».cosSum_le_of_mem_angleSimplex`,
  `Papers.«arxiv-2102.04599».isMaxOn_cosSum_angleSimplex`,
  `Papers.«arxiv-2102.04599».eq_const_of_mem_angleSimplex_of_cosSum_eq`: cyclic angle simplex
  $A_k^\theta \subseteq [0, \pi]^k$, cosine sum $C(\alpha) = \sum_{i=1}^k \cos(\alpha_i)$,
  nonemptiness characterization $\theta \le k\pi / 2$, global maximum $k \cos(\theta / k)$ at the
  constant tuple $(\theta / k, \dots, \theta / k)$, and strict uniqueness when $\theta < k\pi / 2$.
- `Papers.«arxiv-2102.04599».planarUnitVec`, `Papers.«arxiv-2102.04599».planarRotation`,
  `Papers.«arxiv-2102.04599».mem_so2_iff_exists_planarRotation`,
  `Papers.«arxiv-2102.04599».standardPlanarConfig`, `Papers.«arxiv-2102.04599».antipodalSet`,
  `Papers.«arxiv-2102.04599».standardCircleRoots`: angle parametrization
  $(\cos\varphi, \sin\varphi)$ of $S^1$, rotations in $\mathrm{SO}_2(\mathbb{R})$, standard
  upper-semicircle configuration, antipodal point set $\{\pm v_1, \dots, \pm v_n\}$, and
  $2n$-th roots of unity on $S^1$.
- `Papers.«arxiv-2102.04599».maxEnergy_standardPlanarConfig`,
  `Papers.«arxiv-2102.04599».discreteEnergySq_standardPlanarConfig`,
  `Papers.«arxiv-2102.04599».minimalEnergy_two_right`,
  `Papers.«arxiv-2102.04599».isMinimaxSphericalDesign_standardPlanarConfig`,
  `Papers.«arxiv-2102.04599».isMinimaxSphericalDesign_two_iff_exists_planarRotation`,
  `Papers.«arxiv-2102.04599».isMinimaxSphericalDesign_two_iff_so2`,
  `Papers.«arxiv-2102.04599».strictAntiOn_minimalEnergy_two_div`: exact minimal energy
  $\mathcal{E}_{n,2} = (\sin(\pi / (2n)))^{-1}$, complete $\mathrm{SO}_2(\mathbb{R})$ and indexed
  characterizations of planar minimax spherical designs, and strict decrease of the planar average
  energy $\mathcal{E}_{n,2} / n$ for $n \ge 1$.

## Source correspondence

References `journal_submission.tex` (`arXiv:2102.04599`):
- Section 2.2 (`\label{subsec: case 2}`), Lemma `\label{lem: cos global max}`: `angleSimplex`,
  `cosSum`, `const_mem_angleSimplex`, `angleSimplex_nonempty_iff`, `cosSum_const`,
  `cosSum_nonneg_of_mem_angleSimplex`, `cosSum_le_of_mem_angleSimplex`,
  `isMaxOn_cosSum_angleSimplex`, `eq_const_of_mem_angleSimplex_of_cosSum_eq`,
  `mem_angleSimplex_and_isMaxOn_cosSum_iff`.
- Section 2.2 (`\label{subsec: case 2}`), Proposition `\label{prop:case2}` and
  `\eqref{eqn:energy, p=2}`: `planarUnitVec`, `planarRotation`,
  `mem_so2_iff_exists_planarRotation`, `standardPlanarConfig`, `antipodalSet`,
  `standardCircleRoots`, `maxEnergy_standardPlanarConfig`, `discreteEnergySq_standardPlanarConfig`,
  `inv_sin_le_maxEnergy_two`, `minimalEnergy_two_right`,
  `isMinimaxSphericalDesign_standardPlanarConfig`,
  `isMinimaxSphericalDesign_two_iff_exists_planarRotation`, `isMinimaxSphericalDesign_two_iff_so2`.
- Section 3 (`\label{conj: average energy}` discussion, line 1121):
  `strictAntiOn_minimalEnergy_two_div`, `antitoneOn_minimalEnergy_two_div`.

## Formalization notes

None.
-/

public section

noncomputable section

open Metric
open scoped InnerProductSpace

namespace Papers.arxiv_2102_04599

/-! ### Cyclic Angle Simplex and Cosine-Sum Global Maximum -/

/-- The cyclic pairwise-bounded angle simplex
$A_k^\theta = \{\alpha \in [0, \pi]^k \mid \sum_i \alpha_i = \theta \text{ and }
\alpha_i + \alpha_{i+1 \bmod k} \le \pi\}$. -/
def angleSimplex (k : ℕ) (θ : ℝ) : Set (Fin k → ℝ) :=
  { α : Fin k → ℝ | (∀ i, α i ∈ Set.Icc 0 Real.pi) ∧ (∑ i, α i = θ) ∧
    ∀ i j : Fin k, (i.1 + 1) % k = j.1 → α i + α j ≤ Real.pi }

/-- Explicit set-builder formula for `angleSimplex`. -/
theorem angleSimplex_def (k : ℕ) (θ : ℝ) :
    angleSimplex k θ =
      { α : Fin k → ℝ | (∀ i, α i ∈ Set.Icc 0 Real.pi) ∧ (∑ i, α i = θ) ∧
        ∀ i j : Fin k, (i.1 + 1) % k = j.1 → α i + α j ≤ Real.pi } :=
  (rfl)

@[simp, grind =]
theorem mem_angleSimplex_iff {k : ℕ} {θ : ℝ} {α : Fin k → ℝ} :
    α ∈ angleSimplex k θ ↔
      (∀ i, α i ∈ Set.Icc 0 Real.pi) ∧ (∑ i, α i = θ) ∧
        ∀ i j : Fin k, (i.1 + 1) % k = j.1 → α i + α j ≤ Real.pi :=
  Iff.rfl

/-- Sum of cosines $C(\alpha) = \sum_{i=1}^k \cos(\alpha_i)$ on `Fin k → ℝ`. -/
def cosSum {k : ℕ} (α : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, Real.cos (α i)

/-- Explicit sum formula for `cosSum`. -/
theorem cosSum_def {k : ℕ} (α : Fin k → ℝ) :
    cosSum α = ∑ i : Fin k, Real.cos (α i) :=
  (rfl)

/-- Value of `cosSum` at the constant tuple `fun _ ↦ θ / k`. -/
@[simp]
theorem cosSum_const (k : ℕ) (θ : ℝ) :
    cosSum (fun _ : Fin k ↦ θ / k) = (k : ℝ) * Real.cos (θ / k) := by
  simp [cosSum]

private def cyclicSucc {k : ℕ} (hk : 1 ≤ k) : Equiv.Perm (Fin k) where
  toFun i := ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩
  invFun i := if i.1 = 0 then ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ else ⟨i.1 - 1, by omega⟩
  left_inv i := by
    ext; dsimp only
    by_cases h : i.1 + 1 = k
    · simp [h]; omega
    · have hmod : (i.1 + 1) % k = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      simp [hmod]
  right_inv i := by
    ext; dsimp only
    split_ifs with h
    · have hk1 : k - 1 + 1 = k := by omega
      rw [hk1, Nat.mod_self, h]
    · have hi : i.1 - 1 + 1 = i.1 := by omega
      rw [hi, Nat.mod_eq_of_lt i.2]

/-- For `1 ≤ k` and `0 ≤ θ ≤ k * π / 2`, the constant tuple `fun _ ↦ θ / k` belongs to
`angleSimplex k θ`. -/
theorem const_mem_angleSimplex {k : ℕ} {θ : ℝ} (hk : 1 ≤ k) (hθ₀ : 0 ≤ θ)
    (hθ : θ ≤ (k : ℝ) * Real.pi / 2) :
    (fun _ : Fin k ↦ θ / k) ∈ angleSimplex k θ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hdiv_le : θ / k ≤ Real.pi / 2 := by
    rw [div_le_iff₀ hk_pos]
    linarith
  refine ⟨fun _ ↦ ⟨div_nonneg hθ₀ hk_pos.le, by linarith [Real.pi_pos]⟩, ?_,
    fun _ _ _ ↦ by linarith⟩
  simp [mul_div_cancel₀ _ hk_pos.ne']

/-- For `1 ≤ k` and `0 ≤ θ`, `angleSimplex k θ` is nonempty iff `θ ≤ k * π / 2`. -/
theorem angleSimplex_nonempty_iff {k : ℕ} {θ : ℝ} (hk : 1 ≤ k) (hθ : 0 ≤ θ) :
    (angleSimplex k θ).Nonempty ↔ θ ≤ (k : ℝ) * Real.pi / 2 := by
  constructor
  · rintro ⟨α, -, hsum, hpair⟩
    let σ := cyclicSucc hk
    have h2 : 2 * θ ≤ (k : ℝ) * Real.pi := by
      calc
        2 * θ = ∑ i : Fin k, α i + ∑ i : Fin k, α (σ i) := by
          rw [Equiv.sum_comp σ α, hsum]; ring
        _ = ∑ i : Fin k, (α i + α (σ i)) := (Finset.sum_add_distrib).symm
        _ ≤ ∑ _i : Fin k, Real.pi := Finset.sum_le_sum fun i _ ↦ hpair i (σ i) rfl
        _ = (k : ℝ) * Real.pi := by simp
    linarith
  · exact fun hle ↦ ⟨fun _ ↦ θ / k, const_mem_angleSimplex hk hθ hle⟩

private lemma cos_pair_identity {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} {α : Fin k → ℝ}
    (hα : α ∈ angleSimplex k θ) (i : Fin k) :
    let σ := cyclicSucc hk
    Real.cos (α i) + Real.cos (α (σ i)) =
      2 * Real.cos ((α i + α (σ i)) / 2) * Real.cos ((α i - α (σ i)) / 2) ∧
    (α i + α (σ i)) / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
    (α i - α (σ i)) / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  let σ := cyclicSucc hk
  have hi := hα.1 i
  have hσi := hα.1 (σ i)
  have hpair := hα.2.2 i (σ i) rfl
  refine ⟨Real.cos_add_cos (α i) (α (σ i)), ?_, ?_⟩
  · exact ⟨by linarith [hi.1, hσi.1, Real.pi_pos], by linarith⟩
  · exact ⟨by linarith [hi.1, hσi.2], by linarith [hi.2, hσi.1]⟩

/-- For every `α ∈ angleSimplex k θ`, `0 ≤ cosSum α`. -/
theorem cosSum_nonneg_of_mem_angleSimplex {k : ℕ} {θ : ℝ} {α : Fin k → ℝ}
    (hα : α ∈ angleSimplex k θ) :
    0 ≤ cosSum α := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [cosSum]
  · let σ := cyclicSucc hk
    have h2 : 0 ≤ 2 * cosSum α := by
      calc
        (0 : ℝ) ≤ ∑ i : Fin k, (Real.cos (α i) + Real.cos (α (σ i))) := by
          refine Finset.sum_nonneg fun i _ ↦ ?_
          obtain ⟨heq, hβ, hγ⟩ := cos_pair_identity hk hα i
          rw [heq]
          exact mul_nonneg (mul_nonneg zero_le_two (Real.cos_nonneg_of_mem_Icc hβ))
            (Real.cos_nonneg_of_mem_Icc hγ)
        _ = ∑ i : Fin k, Real.cos (α i) + ∑ i : Fin k, Real.cos (α (σ i)) :=
          Finset.sum_add_distrib
        _ = 2 * cosSum α := by rw [Equiv.sum_comp σ fun j ↦ Real.cos (α j), cosSum_def]; ring
    linarith

private lemma cosSum_le_sum_mid_and_jensen {k : ℕ} {θ : ℝ} (hk : 1 ≤ k) {α : Fin k → ℝ}
    (hα : α ∈ angleSimplex k θ) :
    let σ := cyclicSucc hk
    let β : Fin k → ℝ := fun i ↦ (α i + α (σ i)) / 2
    cosSum α ≤ ∑ i : Fin k, Real.cos (β i) ∧
      ∑ i : Fin k, Real.cos (β i) ≤ (k : ℝ) * Real.cos (θ / k) := by
  let σ := cyclicSucc hk
  let β : Fin k → ℝ := fun i ↦ (α i + α (σ i)) / 2
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hterm : ∀ i : Fin k,
      Real.cos (α i) + Real.cos (α (σ i)) ≤ 2 * Real.cos (β i) := fun i ↦ by
    obtain ⟨heq, hβ, -⟩ := cos_pair_identity hk hα i
    have hcos_nonneg : 0 ≤ Real.cos (β i) := Real.cos_nonneg_of_mem_Icc hβ
    have hcos_le : Real.cos ((α i - α (σ i)) / 2) ≤ 1 := Real.cos_le_one _
    rw [heq]
    nlinarith
  have h1 : cosSum α ≤ ∑ i : Fin k, Real.cos (β i) := by
    have h2 : 2 * cosSum α ≤ 2 * ∑ i : Fin k, Real.cos (β i) := by
      calc
        2 * cosSum α = ∑ i : Fin k, (Real.cos (α i) + Real.cos (α (σ i))) := by
          rw [Finset.sum_add_distrib, Equiv.sum_comp σ fun j ↦ Real.cos (α j), cosSum_def]; ring
        _ ≤ ∑ i : Fin k, 2 * Real.cos (β i) := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = 2 * ∑ i : Fin k, Real.cos (β i) := (Finset.mul_sum _ _ _).symm
    linarith
  have hβ_sum : ∑ i : Fin k, β i = θ := by
    calc
      ∑ i : Fin k, (α i + α (σ i)) / 2
        = (∑ i : Fin k, α i + ∑ i : Fin k, α (σ i)) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ = θ := by rw [Equiv.sum_comp σ α, hα.2.1]; ring
  have hw_nonneg : ∀ _i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ (k : ℝ)⁻¹ :=
    fun _ _ ↦ inv_nonneg.mpr hk_pos.le
  have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin k)), (k : ℝ)⁻¹ = 1 := by
    simp [hk_pos.ne']
  have hβ_mem : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      β i ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    fun i _ ↦ (cos_pair_identity hk hα i).2.1
  have hjensen :=
    strictConcaveOn_cos_Icc.concaveOn.le_map_sum hw_nonneg hw_sum hβ_mem
  simp only [smul_eq_mul, inv_mul_eq_div, ← Finset.sum_div, hβ_sum] at hjensen
  exact ⟨h1, (div_le_iff₀' hk_pos).mp hjensen⟩

/-- For `1 ≤ k`, every `α ∈ angleSimplex k θ` satisfies `cosSum α ≤ k * cos (θ / k)`. -/
theorem cosSum_le_of_mem_angleSimplex {k : ℕ} {θ : ℝ} (hk : 1 ≤ k) {α : Fin k → ℝ}
    (hα : α ∈ angleSimplex k θ) :
    cosSum α ≤ (k : ℝ) * Real.cos (θ / k) := by
  obtain ⟨h1, h2⟩ := cosSum_le_sum_mid_and_jensen hk hα
  exact h1.trans h2

/-- For `1 ≤ k`, `cosSum` attains its maximum on `angleSimplex k θ` at `fun _ ↦ θ / k`. -/
theorem isMaxOn_cosSum_angleSimplex {k : ℕ} {θ : ℝ} (hk : 1 ≤ k) :
    IsMaxOn cosSum (angleSimplex k θ) (fun _ : Fin k ↦ θ / k) := fun α hα ↦ by
  rw [cosSum_const]
  exact cosSum_le_of_mem_angleSimplex hk hα

/-- Uniqueness of the cosine-sum maximizer on `angleSimplex k θ` when `θ < k * π / 2`: if
`1 ≤ k`, `θ < k * π / 2`, `α ∈ angleSimplex k θ`, and `cosSum α = k * cos (θ / k)`, then
`α = fun _ ↦ θ / k`. -/
theorem eq_const_of_mem_angleSimplex_of_cosSum_eq {k : ℕ} {θ : ℝ} (hk : 1 ≤ k)
    (hθ : θ < (k : ℝ) * Real.pi / 2) {α : Fin k → ℝ} (hα : α ∈ angleSimplex k θ)
    (hmax : cosSum α = (k : ℝ) * Real.cos (θ / k)) :
    α = fun _ : Fin k ↦ θ / k := by
  let σ := cyclicSucc hk
  let β : Fin k → ℝ := fun i ↦ (α i + α (σ i)) / 2
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  obtain ⟨h1, h2⟩ := cosSum_le_sum_mid_and_jensen hk hα
  have hsum_β_cos : ∑ i : Fin k, Real.cos (β i) = (k : ℝ) * Real.cos (θ / k) := by
    linarith [hmax]
  have hsum_α_eq_β : cosSum α = ∑ i : Fin k, Real.cos (β i) := by
    linarith [hmax]
  have hβ_sum : ∑ i : Fin k, β i = θ := by
    calc
      ∑ i : Fin k, (α i + α (σ i)) / 2
        = (∑ i : Fin k, α i + ∑ i : Fin k, α (σ i)) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ = θ := by rw [Equiv.sum_comp σ α, hα.2.1]; ring
  have hw_pos : ∀ _i ∈ (Finset.univ : Finset (Fin k)), 0 < (k : ℝ)⁻¹ :=
    fun _ _ ↦ inv_pos.mpr hk_pos
  have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin k)), (k : ℝ)⁻¹ = 1 := by
    simp [hk_pos.ne']
  have hβ_mem : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      β i ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    fun i _ ↦ (cos_pair_identity hk hα i).2.1
  have hjensen_eq :
      Real.cos (∑ i ∈ (Finset.univ : Finset (Fin k)), (k : ℝ)⁻¹ • β i) =
        ∑ i ∈ (Finset.univ : Finset (Fin k)), (k : ℝ)⁻¹ • Real.cos (β i) := by
    simp only [smul_eq_mul, inv_mul_eq_div, ← Finset.sum_div, hβ_sum, hsum_β_cos]
    rw [mul_div_cancel_left₀ _ hk_pos.ne']
  have hβ_const : ∀ i : Fin k, β i = θ / k := fun i ↦ by
    have hi :=
      (strictConcaveOn_cos_Icc.map_sum_eq_iff hw_pos hw_sum hβ_mem).mp hjensen_eq i
        (Finset.mem_univ i)
    simpa only [smul_eq_mul, inv_mul_eq_div, ← Finset.sum_div, hβ_sum] using hi
  have hθ₀ : 0 ≤ θ := (Finset.sum_nonneg fun i _ ↦ (hα.1 i).1).trans_eq hα.2.1
  have hdiv_lt : θ / k < Real.pi / 2 := by
    rw [div_lt_iff₀ hk_pos]; linarith
  have hcos_pos : 0 < Real.cos (θ / k) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [div_nonneg hθ₀ hk_pos.le, Real.pi_pos], hdiv_lt⟩
  have hdiff_zero :
      ∑ i : Fin k, (2 * Real.cos (β i) - (Real.cos (α i) + Real.cos (α (σ i)))) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      Equiv.sum_comp σ fun j ↦ Real.cos (α j), ← two_mul]
    linarith [hsum_α_eq_β, cosSum_def α]
  have hterm_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      0 ≤ 2 * Real.cos (β i) - (Real.cos (α i) + Real.cos (α (σ i))) := fun i _ ↦ by
    obtain ⟨heq, hβ_i, -⟩ := cos_pair_identity hk hα i
    rw [heq]
    nlinarith [Real.cos_nonneg_of_mem_Icc hβ_i, Real.cos_le_one ((α i - α (σ i)) / 2)]
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hdiff_zero
  ext i
  have hi0 := hall_zero i (Finset.mem_univ i)
  obtain ⟨heq, -, hγ⟩ := cos_pair_identity hk hα i
  have hβ_i : β i = θ / k := hβ_const i
  have hcos_γ_eq : Real.cos ((α i - α (σ i)) / 2) = 1 := by
    change 2 * Real.cos (β i) - (Real.cos (α i) + Real.cos (α (σ i))) = 0 at hi0
    rw [heq, hβ_i] at hi0
    have hmul : 2 * Real.cos (θ / k) * (1 - Real.cos ((α i - α (σ i)) / 2)) = 0 := by
      have : (α i + α (σ i)) / 2 = θ / k := hβ_i
      rw [this] at hi0
      linarith
    have hzero := (mul_eq_zero.mp hmul).resolve_left (by linarith)
    linarith
  have habs_mem : |(α i - α (σ i)) / 2| ∈ Set.Icc 0 Real.pi :=
    ⟨abs_nonneg _, (abs_le.mpr hγ).trans (by linarith [Real.pi_pos])⟩
  have hγ_zero : (α i - α (σ i)) / 2 = 0 := by
    refine abs_eq_zero.mp <| Real.injOn_cos habs_mem ⟨le_rfl, Real.pi_pos.le⟩ ?_
    rw [Real.cos_abs, hcos_γ_eq, Real.cos_zero]
  have hβ_val : (α i + α (σ i)) / 2 = θ / k := hβ_i
  linarith

/-- For `1 ≤ k` and `0 ≤ θ < k * π / 2`, a tuple `α` belongs to `angleSimplex k θ` and maximizes
`cosSum` on `angleSimplex k θ` iff `α = fun _ ↦ θ / k`. -/
theorem mem_angleSimplex_and_isMaxOn_cosSum_iff {k : ℕ} {θ : ℝ} (hk : 1 ≤ k) (hθ₀ : 0 ≤ θ)
    (hθ : θ < (k : ℝ) * Real.pi / 2) {α : Fin k → ℝ} :
    α ∈ angleSimplex k θ ∧ IsMaxOn cosSum (angleSimplex k θ) α ↔
      α = fun _ : Fin k ↦ θ / k := by
  constructor
  · rintro ⟨hα, hmax⟩
    have hconst_mem := const_mem_angleSimplex hk hθ₀ hθ.le
    have hge : (k : ℝ) * Real.cos (θ / k) ≤ cosSum α := by
      simpa [cosSum_const] using hmax hconst_mem
    exact eq_const_of_mem_angleSimplex_of_cosSum_eq hk hθ hα
      (le_antisymm (cosSum_le_of_mem_angleSimplex hk hα) hge)
  · rintro rfl
    exact ⟨const_mem_angleSimplex hk hθ₀ hθ.le, isMaxOn_cosSum_angleSimplex hk⟩

/-! ### Planar Unit Vectors, $\mathrm{SO}_2(\mathbb{R})$ Rotations, and Antipodal Sets -/

/-- Unit vector $(\cos\varphi, \sin\varphi) \in S^1$ (`UnitSphere 2`) at angle `φ`. -/
def planarUnitVec (φ : ℝ) : UnitSphere 2 :=
  ⟨WithLp.toLp 2 ![Real.cos φ, Real.sin φ], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.cos_sq_add_sin_sq]⟩

/-- Explicit subtype formula for `planarUnitVec`. -/
theorem planarUnitVec_def (φ : ℝ) :
    planarUnitVec φ =
      ⟨WithLp.toLp 2 ![Real.cos φ, Real.sin φ], by
        rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.cos_sq_add_sin_sq]⟩ :=
  (rfl)

@[simp, grind =]
theorem coe_planarUnitVec_zero (φ : ℝ) :
    (planarUnitVec φ : EuclideanSpace ℝ (Fin 2)) 0 = Real.cos φ :=
  (rfl)

@[simp, grind =]
theorem coe_planarUnitVec_one (φ : ℝ) :
    (planarUnitVec φ : EuclideanSpace ℝ (Fin 2)) 1 = Real.sin φ :=
  (rfl)

@[simp, grind =]
theorem planarUnitVec_add_pi (φ : ℝ) :
    planarUnitVec (φ + Real.pi) = -planarUnitVec φ := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

@[simp, grind =]
theorem planarUnitVec_add_two_pi (φ : ℝ) :
    planarUnitVec (φ + 2 * Real.pi) = planarUnitVec φ := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Inner product of two planar unit vectors:
$\langle (\cos\varphi, \sin\varphi), (\cos\psi, \sin\psi) \rangle = \cos(\varphi - \psi)$. -/
@[simp, grind =]
theorem inner_planarUnitVec (φ ψ : ℝ) :
    ⟪(planarUnitVec φ : EuclideanSpace ℝ (Fin 2)),
      (planarUnitVec ψ : EuclideanSpace ℝ (Fin 2))⟫_ℝ = Real.cos (φ - ψ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub]
  simp only [coe_planarUnitVec_zero, coe_planarUnitVec_one, RCLike.inner_apply, conj_trivial]
  ring

/-- Euclidean chord length between two planar unit vectors:
$\|(\cos\varphi, \sin\varphi) - (\cos\psi, \sin\psi)\| = 2 |\sin((\varphi - \psi) / 2)|$. -/
theorem norm_planarUnitVec_sub (φ ψ : ℝ) :
    ‖(planarUnitVec φ : EuclideanSpace ℝ (Fin 2)) -
      (planarUnitVec ψ : EuclideanSpace ℝ (Fin 2))‖ =
      2 * |Real.sin ((φ - ψ) / 2)| := by
  have hsq :
      ‖(planarUnitVec φ).1 - (planarUnitVec ψ).1‖ ^ 2 =
        (2 * |Real.sin ((φ - ψ) / 2)|) ^ 2 := by
    rw [norm_sub_sq_real, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, inner_planarUnitVec,
      mul_pow, sq_abs, Real.sin_sq]
    have h2 : 2 * ((φ - ψ) / 2) = φ - ψ := by ring
    conv_lhs => rw [← h2, Real.cos_two_mul]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- `planarUnitVec` is injective on `[0, 2π)`. -/
theorem injOn_planarUnitVec_Ico : Set.InjOn planarUnitVec (Set.Ico 0 (2 * Real.pi)) := by
  intro φ hφ ψ hψ heq
  have hnorm : ‖(planarUnitVec φ).1 - (planarUnitVec ψ).1‖ = 0 := by simp [heq]
  rw [norm_planarUnitVec_sub] at hnorm
  have hsin : Real.sin ((φ - ψ) / 2) = 0 := by
    have h0 : |Real.sin ((φ - ψ) / 2)| = 0 := by linarith
    exact abs_eq_zero.mp h0
  have habs_lt : |(φ - ψ) / 2| < Real.pi := by
    rw [abs_lt]
    exact ⟨by linarith [hφ.1, hψ.2], by linarith [hφ.2, hψ.1]⟩
  have hsin_abs : Real.sin |(φ - ψ) / 2| = 0 := by
    rcases le_or_gt 0 ((φ - ψ) / 2) with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_neg h, Real.sin_neg, hsin, neg_zero]
  by_contra hne
  have hpos : 0 < |(φ - ψ) / 2| := abs_pos.mpr (by intro h0; apply hne; linarith)
  exact (Real.sin_pos_of_pos_of_lt_pi hpos habs_lt).ne' hsin_abs

private lemma coord_sq_sum_of_unitSphere_two (u : UnitSphere 2) :
    (u : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 + (u : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 = 1 := by
  have h := norm_eq_of_mem_sphere u
  have hsq : ‖(u : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by rw [h, one_pow]
  rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs] at hsq

/-- Every point on `UnitSphere 2` has the form `planarUnitVec φ` for some angle `φ ∈ [0, 2π)`. -/
theorem exists_planarUnitVec_Ico_two_pi (u : UnitSphere 2) :
    ∃ φ ∈ Set.Ico 0 (2 * Real.pi), u = planarUnitVec φ := by
  set x := (u : EuclideanSpace ℝ (Fin 2)) 0
  set y := (u : EuclideanSpace ℝ (Fin 2)) 1
  have hxy : x ^ 2 + y ^ 2 = 1 := coord_sq_sum_of_unitSphere_two u
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y, sq_nonneg (x + 1)]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg (x - 1)]
  have hy_abs : Real.sqrt (1 - x ^ 2) = |y| := by
    rw [show 1 - x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 y with hy | hy
  · refine ⟨Real.arccos x, ⟨Real.arccos_nonneg x, ?_⟩, ?_⟩
    · linarith [Real.arccos_le_pi x, Real.pi_pos]
    · apply Subtype.ext; ext i; fin_cases i
      · exact (Real.cos_arccos hx1 hx2).symm
      · simp [Real.sin_arccos, hy_abs, abs_of_nonneg hy, y]
  · have hx_lt : x < 1 := by
      by_contra hge; have hx_eq : x = 1 := by linarith
      nlinarith [hx_eq]
    have hpos_arccos : 0 < Real.arccos x := Real.arccos_pos.mpr hx_lt
    refine ⟨2 * Real.pi - Real.arccos x,
      ⟨by linarith [Real.arccos_le_pi x, Real.pi_pos], by linarith⟩, ?_⟩
    apply Subtype.ext; ext i; fin_cases i
    · simp only [Fin.zero_eta, coe_planarUnitVec_zero]
      rw [show 2 * Real.pi - Real.arccos x = -Real.arccos x + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_neg, Real.cos_arccos hx1 hx2]
    · simp only [Fin.mk_one, coe_planarUnitVec_one]
      rw [show 2 * Real.pi - Real.arccos x = -Real.arccos x + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_neg, Real.sin_arccos, hy_abs, abs_of_neg hy, neg_neg]

/-- Every point on `UnitSphere 2` can be reflected by a sign `s ∈ {1, -1}` into the upper-semicircle
parametrization `planarUnitVec φ` with `φ ∈ [0, π)`. -/
theorem exists_sign_planarUnitVec_Ico_pi (u : UnitSphere 2) :
    ∃ (s : ℝ) (φ : ℝ), (s = 1 ∨ s = -1) ∧ φ ∈ Set.Ico 0 Real.pi ∧
      s • (u : EuclideanSpace ℝ (Fin 2)) = planarUnitVec φ := by
  obtain ⟨ψ, hψ, hu⟩ := exists_planarUnitVec_Ico_two_pi u
  rcases lt_or_ge ψ Real.pi with hlt | hge
  · exact ⟨1, ψ, Or.inl rfl, ⟨hψ.1, hlt⟩, by simp [hu]⟩
  · refine ⟨-1, ψ - Real.pi, Or.inr rfl, ⟨by linarith, by linarith [hψ.2]⟩, ?_⟩
    have hpi : planarUnitVec ψ = -planarUnitVec (ψ - Real.pi) := by
      conv_lhs => rw [show ψ = (ψ - Real.pi) + Real.pi by ring]
      exact planarUnitVec_add_pi (ψ - Real.pi)
    simp [hu, hpi]

private def planarRotLinearMap (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![Real.cos θ * x 0 - Real.sin θ * x 1,
    Real.sin θ * x 0 + Real.cos θ * x 1]
  map_add' x y := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp <;> ring

private lemma planarRotLinearMap_comp (θ₁ θ₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarRotLinearMap θ₂ (planarRotLinearMap θ₁ x) = planarRotLinearMap (θ₂ + θ₁) x := by
  ext i; fin_cases i <;>
    simp [planarRotLinearMap, Real.cos_add, Real.sin_add] <;> ring

/-- Counterclockwise rotation by angle `θ` on `EuclideanSpace ℝ (Fin 2)` as a linear isometry
equivalence. -/
def planarRotation (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearEquiv :=
    { toLinearMap := planarRotLinearMap θ
      invFun := planarRotLinearMap (-θ)
      left_inv := fun x ↦ by
        change planarRotLinearMap (-θ) (planarRotLinearMap θ x) = x
        rw [planarRotLinearMap_comp, neg_add_cancel]
        ext i; fin_cases i <;> simp [planarRotLinearMap]
      right_inv := fun x ↦ by
        change planarRotLinearMap θ (planarRotLinearMap (-θ) x) = x
        rw [planarRotLinearMap_comp, add_neg_cancel]
        ext i; fin_cases i <;> simp [planarRotLinearMap] }
  norm_map' x := by
    have hsq : ‖planarRotLinearMap θ x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [planarRotLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      calc
        (Real.cos θ * x 0 - Real.sin θ * x 1) ^ 2 +
            (Real.sin θ * x 0 + Real.cos θ * x 1) ^ 2
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by ring
        _ = x 0 ^ 2 + x 1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Explicit coordinate formula for `planarRotation`. -/
theorem planarRotation_def (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarRotation θ x =
      WithLp.toLp 2 ![Real.cos θ * x 0 - Real.sin θ * x 1,
        Real.sin θ * x 0 + Real.cos θ * x 1] :=
  (rfl)

@[simp, grind =]
theorem planarRotation_apply_zero (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (planarRotation θ x) 0 = Real.cos θ * x 0 - Real.sin θ * x 1 :=
  (rfl)

@[simp, grind =]
theorem planarRotation_apply_one (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (planarRotation θ x) 1 = Real.sin θ * x 0 + Real.cos θ * x 1 :=
  (rfl)

@[simp, grind =]
theorem planarRotation_zero :
    planarRotation 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext x i; fin_cases i <;> simp [planarRotation_def]

@[simp, grind =]
theorem planarRotation_symm (θ : ℝ) :
    (planarRotation θ).symm = planarRotation (-θ) :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

@[simp, grind =]
theorem planarRotation_trans (θ₁ θ₂ : ℝ) :
    (planarRotation θ₁).trans (planarRotation θ₂) = planarRotation (θ₂ + θ₁) := by
  ext x i
  exact congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) (planarRotLinearMap_comp θ₁ θ₂ x)

@[simp, grind =]
theorem unitSphereEquiv_planarRotation_planarUnitVec (θ φ : ℝ) :
    (planarRotation θ).unitSphereEquiv (planarUnitVec φ) = planarUnitVec (θ + φ) := by
  apply Subtype.ext; ext i; fin_cases i <;>
    simp [Real.cos_add, Real.sin_add]

private lemma det_fin_two_euclidean (f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    LinearMap.det f = (f e₀) 0 * (f e₁) 1 - (f e₁) 0 * (f e₀) 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b f, Matrix.det_fin_two]
  have hb0 : b 0 = EuclideanSpace.single 0 1 := by simp [b]
  have hb1 : b 1 = EuclideanSpace.single 1 1 := by simp [b]
  have hrepr : ∀ (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), b.repr x i = x i := fun x i ↦ by
    simp [b]
  simp only [LinearMap.toMatrix_apply, hb0, hb1, hrepr]

/-- Every `planarRotation θ` has determinant `1`. -/
@[simp, grind =]
theorem det_planarRotation (θ : ℝ) :
    LinearMap.det (planarRotation θ).toLinearMap = 1 := by
  rw [det_fin_two_euclidean]
  have h00 : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by simp
  have h01 : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by simp
  have h10 : (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by simp
  have h11 : (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 = 1 := by simp
  change (planarRotation θ (EuclideanSpace.single 0 1)) 0 *
      (planarRotation θ (EuclideanSpace.single 1 1)) 1 -
      (planarRotation θ (EuclideanSpace.single 1 1)) 0 *
      (planarRotation θ (EuclideanSpace.single 0 1)) 1 = 1
  simp only [planarRotation_apply_zero, planarRotation_apply_one, h00, h01, h10, h11]
  linarith [Real.cos_sq_add_sin_sq θ]

/-- Classification of $\mathrm{SO}_2(\mathbb{R})$: a linear isometry equivalence of
`EuclideanSpace ℝ (Fin 2)` has determinant `1` iff it is `planarRotation θ` for some `θ : ℝ`. -/
theorem mem_so2_iff_exists_planarRotation
    (U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    U ∈ { g : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) |
        LinearMap.det g.toLinearMap = 1 } ↔
      ∃ θ : ℝ, U = planarRotation θ := by
  rw [Set.mem_ofPred_eq]
  constructor
  · intro hdet
    obtain ⟨θ, -, hθ⟩ := exists_planarUnitVec_Ico_two_pi (U.unitSphereEquiv (planarUnitVec 0))
    refine ⟨θ, ?_⟩
    let V := U.trans (planarRotation (-θ))
    have he0_eq : (planarUnitVec 0 : EuclideanSpace ℝ (Fin 2)) = EuclideanSpace.single 0 1 := by
      ext i; fin_cases i <;> simp
    have hVe0 : V (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
      rw [← he0_eq]
      have hUe0 : U (planarUnitVec 0).1 = (planarUnitVec θ).1 := by
        simpa [LinearIsometryEquiv.coe_unitSphereEquiv_apply] using congrArg Subtype.val hθ
      change planarRotation (-θ) (U (planarUnitVec 0).1) = (planarUnitVec 0).1
      rw [hUe0]
      have hrot := congrArg Subtype.val (unitSphereEquiv_planarRotation_planarUnitVec (-θ) θ)
      simp only [LinearIsometryEquiv.coe_unitSphereEquiv_apply, neg_add_cancel] at hrot
      exact hrot
    have hortho : ⟪V (EuclideanSpace.single 0 1), V (EuclideanSpace.single 1 1)⟫_ℝ = 0 := by
      rw [V.inner_map_map]
      simp [EuclideanSpace.inner_single_right]
    rw [hVe0, EuclideanSpace.inner_single_left] at hortho
    have hVe1_0 : (V (EuclideanSpace.single 1 1)) 0 = 0 := by simpa using hortho
    have hVdet : LinearMap.det V.toLinearMap = 1 := by
      have hcomp : V.toLinearMap = (planarRotation (-θ)).toLinearMap.comp U.toLinearMap := rfl
      rw [hcomp, LinearMap.det_comp, det_planarRotation, hdet, mul_one]
    rw [det_fin_two_euclidean] at hVdet
    have hVe0' : V.toLinearMap (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := hVe0
    have hVe1_0' : (V.toLinearMap (EuclideanSpace.single 1 1)) 0 = 0 := hVe1_0
    have hVe1_1 : (V (EuclideanSpace.single 1 1)) 1 = 1 := by
      have h00 : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by simp
      have h01 : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by simp
      rw [hVe0', hVe1_0', h00, h01] at hVdet
      change (V.toLinearMap (EuclideanSpace.single 1 1)) 1 = 1
      linarith
    have hVe1 : V (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 := by
      ext i; fin_cases i
      · simpa using hVe1_0
      · simpa using hVe1_1
    have hV_id : ∀ x : EuclideanSpace ℝ (Fin 2), V x = x := fun x ↦ by
      have hx : x = x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1 := by
        ext i; fin_cases i <;> simp
      conv_lhs => rw [hx]
      rw [map_add, map_smul, map_smul, hVe0, hVe1, ← hx]
    ext x i
    have hUx : planarRotation θ (V x) = U x := by
      change ((planarRotation (-θ)).trans (planarRotation θ)) (U x) = U x
      rw [planarRotation_trans, add_neg_cancel, planarRotation_zero]
      rfl
    rw [← hUx, hV_id x]
  · rintro ⟨θ, rfl⟩
    exact det_planarRotation θ

@[grind =]
theorem det_toLinearMap_eq_one_iff_exists_planarRotation
    (U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det U.toLinearMap = 1 ↔ ∃ θ : ℝ, U = planarRotation θ :=
  mem_so2_iff_exists_planarRotation U

/-- Standard upper-semicircle configuration
$u_j = (\cos(j\pi / n), \sin(j\pi / n))$ for $j \in \{0, \dots, n - 1\}$. -/
def standardPlanarConfig (n : ℕ) : Fin n → UnitSphere 2 :=
  fun i ↦ planarUnitVec ((i : ℝ) * Real.pi / n)

/-- Explicit formula for `standardPlanarConfig`. -/
theorem standardPlanarConfig_def (n : ℕ) :
    standardPlanarConfig n = fun i : Fin n ↦ planarUnitVec ((i : ℝ) * Real.pi / n) :=
  (rfl)

@[simp, grind =]
theorem standardPlanarConfig_apply (n : ℕ) (i : Fin n) :
    standardPlanarConfig n i = planarUnitVec ((i : ℝ) * Real.pi / n) :=
  (rfl)

/-- Unordered antipodal set $\{\pm v_1, \dots, \pm v_n\} \subseteq S^{p-1}$ associated to a
configuration `v : Fin n → UnitSphere p`. -/
def antipodalSet {n p : ℕ} (v : Fin n → UnitSphere p) : Set (UnitSphere p) :=
  { u : UnitSphere p | ∃ i : Fin n, u = v i ∨ u = -v i }

/-- Explicit set-builder formula for `antipodalSet`. -/
theorem antipodalSet_def {n p : ℕ} (v : Fin n → UnitSphere p) :
    antipodalSet v = { u : UnitSphere p | ∃ i : Fin n, u = v i ∨ u = -v i } :=
  (rfl)

@[simp, grind =]
theorem mem_antipodalSet_iff {n p : ℕ} {v : Fin n → UnitSphere p} {u : UnitSphere p} :
    u ∈ antipodalSet v ↔ ∃ i : Fin n, u = v i ∨ u = -v i :=
  Iff.rfl

@[simp, grind =]
theorem antipodalSet_signFlip {n p : ℕ} (δ : SignVec n) (v : Fin n → UnitSphere p) :
    antipodalSet (signFlip δ v) = antipodalSet v := by
  ext u; simp only [mem_antipodalSet_iff]
  refine exists_congr fun i ↦ ?_
  rcases δ.2 i with h | h
  · have heq : signFlip δ v i = v i := Subtype.ext (by simp [h])
    rw [heq]
  · have heq : signFlip δ v i = -v i := Subtype.ext (by simp [h])
    rw [heq, neg_neg, or_comm]

@[simp, grind =]
theorem antipodalSet_comp_perm {n p : ℕ} (v : Fin n → UnitSphere p) (σ : Equiv.Perm (Fin n)) :
    antipodalSet (v ∘ σ) = antipodalSet v := by
  ext u; exact σ.exists_congr fun _ ↦ Iff.rfl

@[simp, grind =]
theorem antipodalSet_comp_unitSphereEquiv {n p : ℕ}
    (U : EuclideanSpace ℝ (Fin p) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p))
    (v : Fin n → UnitSphere p) :
    antipodalSet (U.unitSphereEquiv ∘ v) = U.unitSphereEquiv '' antipodalSet v := by
  ext u; constructor
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨v i, ⟨i, Or.inl rfl⟩, rfl⟩
    · refine ⟨-v i, ⟨i, Or.inr rfl⟩, ?_⟩
      exact Subtype.ext (by simp)
  · rintro ⟨w, ⟨i, rfl | rfl⟩, rfl⟩
    · exact ⟨i, Or.inl rfl⟩
    · refine ⟨i, Or.inr ?_⟩
      exact Subtype.ext (by simp)

/-- The set $\{(\cos(j\pi / n), \sin(j\pi / n)) \mid 0 \le j < 2n\}$ of $2n$-th roots of unity on
`UnitSphere 2`. -/
def standardCircleRoots (n : ℕ) : Set (UnitSphere 2) :=
  { u : UnitSphere 2 | ∃ j < 2 * n, u = planarUnitVec ((j : ℝ) * Real.pi / n) }

/-- Explicit set-builder formula for `standardCircleRoots`. -/
theorem standardCircleRoots_def (n : ℕ) :
    standardCircleRoots n =
      { u : UnitSphere 2 | ∃ j < 2 * n, u = planarUnitVec ((j : ℝ) * Real.pi / n) } :=
  (rfl)

@[simp, grind =]
theorem mem_standardCircleRoots_iff {n : ℕ} {u : UnitSphere 2} :
    u ∈ standardCircleRoots n ↔ ∃ j < 2 * n, u = planarUnitVec ((j : ℝ) * Real.pi / n) :=
  Iff.rfl

/-- The antipodal set of `standardPlanarConfig n` equals `standardCircleRoots n`. -/
@[simp, grind =]
theorem antipodalSet_standardPlanarConfig (n : ℕ) :
    antipodalSet (standardPlanarConfig n) = standardCircleRoots n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext u; simp
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    ext u; constructor
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨i.1, by omega, rfl⟩
      · refine ⟨i.1 + n, by omega, ?_⟩
        rw [Nat.cast_add, show ((i.1 : ℝ) + n) * Real.pi / n =
          (i.1 : ℝ) * Real.pi / n + Real.pi by field_simp, planarUnitVec_add_pi]
        rfl
    · rintro ⟨j, hj, rfl⟩
      rcases lt_or_ge j n with hlt | hge
      · exact ⟨⟨j, hlt⟩, Or.inl rfl⟩
      · refine ⟨⟨j - n, by omega⟩, Or.inr ?_⟩
        have hjn : (j : ℝ) = ((j - n : ℕ) : ℝ) + n := by
          exact_mod_cast (Nat.sub_add_cancel hge).symm
        rw [hjn, show (((j - n : ℕ) : ℝ) + n) * Real.pi / n =
          ((j - n : ℕ) : ℝ) * Real.pi / n + Real.pi by field_simp, planarUnitVec_add_pi]
        rfl

/-! ### Exact Energy and Characterization of Planar Minimax Spherical Designs -/

private lemma abs_cos_add_int_mul_pi (x : ℝ) (q : ℤ) :
    |Real.cos (x + (q : ℝ) * Real.pi)| = |Real.cos x| := by
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, Real.cos_add_pi, abs_neg, ih]
  | pred k ih =>
    rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← add_sub_assoc, Real.cos_sub_pi, abs_neg, ih]

private lemma sum_cos_arith_prog {n : ℕ} (hn : 1 ≤ n) (φ₀ : ℝ) :
    2 * Real.sin (Real.pi / (2 * n)) *
        ∑ j : Fin n, Real.cos (φ₀ + (j : ℝ) * (Real.pi / n)) =
      2 * Real.sin (Real.pi / (2 * n) - φ₀) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set h := Real.pi / (2 * n)
  let g (k : ℕ) : ℝ := Real.sin (φ₀ + (2 * (k : ℝ) - 1) * h)
  have hstep : ∀ k : ℕ,
      2 * Real.sin h * Real.cos (φ₀ + (k : ℝ) * (Real.pi / n)) = g (k + 1) - g k := fun k ↦ by
    have ha : φ₀ + (2 * ((k + 1 : ℕ) : ℝ) - 1) * h =
        (φ₀ + (k : ℝ) * (Real.pi / n)) + h := by
      simp only [Nat.cast_add, Nat.cast_one, h]; field_simp; ring
    have hb : φ₀ + (2 * (k : ℝ) - 1) * h =
        (φ₀ + (k : ℝ) * (Real.pi / n)) - h := by
      simp only [h]; field_simp; ring
    dsimp only [g]
    rw [ha, hb, Real.sin_add, Real.sin_sub]
    ring
  rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range
    (fun k : ℕ ↦ 2 * Real.sin h * Real.cos (φ₀ + (k : ℝ) * (Real.pi / n))) n]
  simp_rw [hstep]
  rw [Finset.sum_range_sub g n]
  have hgn : g n = -Real.sin (φ₀ - h) := by
    dsimp only [g]
    have harg : φ₀ + (2 * (n : ℝ) - 1) * h = (φ₀ - h) + Real.pi := by
      simp only [h]; field_simp; ring
    rw [harg, Real.sin_add_pi]
  have hg0 : g 0 = Real.sin (φ₀ - h) := by
    dsimp only [g]; congr 1; ring
  rw [hgn, hg0, show -Real.sin (φ₀ - h) - Real.sin (φ₀ - h) =
    2 * (-Real.sin (φ₀ - h)) by ring, ← Real.sin_neg, show -(φ₀ - h) = h - φ₀ by ring]

private lemma sin_pi_div_two_mul_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < Real.sin (Real.pi / (2 * n)) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by
      have hle : (2 : ℝ) ≤ 2 * (n : ℝ) := by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
      calc
        Real.pi / (2 * n) ≤ Real.pi / 2 :=
          div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two hle
        _ < Real.pi := by linarith [Real.pi_pos])

/-- Exact worst-direction energy of `standardPlanarConfig n`: for `1 ≤ n`,
`maxEnergy (standardPlanarConfig n) = (Real.sin (Real.pi / (2 * n)))⁻¹`. -/
theorem maxEnergy_standardPlanarConfig {n : ℕ} (hn : 1 ≤ n) :
    maxEnergy (standardPlanarConfig n) = (Real.sin (Real.pi / (2 * n)))⁻¹ := by
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * n)) := sin_pi_div_two_mul_pos hn
  apply le_antisymm
  · rw [maxEnergy_le_iff (by decide : 1 ≤ 2)]
    intro w
    obtain ⟨ψ, -, rfl⟩ := exists_planarUnitVec_Ico_two_pi w
    set step := Real.pi / n
    have hstep_pos : 0 < step := div_pos Real.pi_pos (Nat.cast_pos.mpr hn)
    let m₀ : ℤ := ⌈(ψ - Real.pi / 2) / step⌉
    have hmod_lt : ∀ j : Fin n, ((m₀ + j.1) % (n : ℤ)).toNat < n := fun j ↦ by
      have hn_int : (0 : ℤ) < n := by exact_mod_cast hn
      have hnonneg := Int.emod_nonneg (m₀ + j.1) hn_int.ne'
      have hlt := Int.emod_lt_of_pos (m₀ + j.1) hn_int
      omega
    let f : Fin n → Fin n := fun j ↦ ⟨((m₀ + j.1) % (n : ℤ)).toNat, hmod_lt j⟩
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ hfj
      have hn_int : (0 : ℤ) < n := by exact_mod_cast hn
      have hmod_eq : (m₀ + j₁.1) % (n : ℤ) = (m₀ + j₂.1) % (n : ℤ) := by
        have h1 := Int.toNat_of_nonneg (Int.emod_nonneg (m₀ + j₁.1) hn_int.ne')
        have h2 := Int.toNat_of_nonneg (Int.emod_nonneg (m₀ + j₂.1) hn_int.ne')
        have hnat : ((m₀ + j₁.1) % (n : ℤ)).toNat = ((m₀ + j₂.1) % (n : ℤ)).toNat :=
          Fin.mk.inj hfj
        omega
      obtain ⟨d, hd⟩ := Int.ModEq.dvd hmod_eq.symm
      have hdiff : (j₁.1 : ℤ) - j₂.1 = (n : ℤ) * d := by linarith
      have hj1 : (j₁.1 : ℤ) < n := by exact_mod_cast j₁.2
      have hj2 : (j₂.1 : ℤ) < n := by exact_mod_cast j₂.2
      have hd0 : d = 0 := by nlinarith
      rw [hd0, mul_zero] at hdiff
      ext; omega
    let τ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hterm_eq : ∀ j : Fin n,
        |Real.cos (((τ j : ℕ) : ℝ) * step - ψ)| =
          Real.cos (((m₀ : ℝ) * step - ψ) + (j : ℝ) * step) := fun j ↦ by
      have hn_int : (0 : ℤ) < n := by exact_mod_cast hn
      have hn_real_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      set z : ℤ := m₀ + j.1
      set q : ℤ := z / (n : ℤ)
      have hz_div : (n : ℤ) * q + ((τ j : ℕ) : ℤ) = z := by
        have htoNat := Int.toNat_of_nonneg (Int.emod_nonneg z hn_int.ne')
        have hediv := Int.mul_ediv_add_emod z (n : ℤ)
        change (n : ℤ) * (z / n) + ((z % n).toNat : ℤ) = z
        omega
      have hz_real : (m₀ : ℝ) + (j : ℝ) = (n : ℝ) * (q : ℝ) + ((τ j : ℕ) : ℝ) := by
        exact_mod_cast hz_div.symm
      have hstep_n : (n : ℝ) * step = Real.pi := mul_div_cancel₀ _ hn_real_ne
      have harg : ((m₀ : ℝ) * step - ψ) + (j : ℝ) * step =
          (((τ j : ℕ) : ℝ) * step - ψ) + (q : ℝ) * Real.pi := by
        calc
          ((m₀ : ℝ) * step - ψ) + (j : ℝ) * step
            = ((m₀ : ℝ) + (j : ℝ)) * step - ψ := by ring
          _ = ((n : ℝ) * (q : ℝ) + ((τ j : ℕ) : ℝ)) * step - ψ := by rw [hz_real]
          _ = (((τ j : ℕ) : ℝ) * step - ψ) + (q : ℝ) * ((n : ℝ) * step) := by ring
          _ = (((τ j : ℕ) : ℝ) * step - ψ) + (q : ℝ) * Real.pi := by rw [hstep_n]
      have hmem : ((m₀ : ℝ) * step - ψ) + (j : ℝ) * step ∈
          Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
        have hlow_ceil : (ψ - Real.pi / 2) / step ≤ (m₀ : ℝ) := Int.le_ceil _
        have hhigh_ceil : (m₀ : ℝ) < (ψ - Real.pi / 2) / step + 1 := Int.ceil_lt_add_one _
        have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j.1
        have hj_le : (j : ℝ) ≤ (n : ℝ) - 1 := by
          have : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.2
          linarith
        have hlow1 : ψ - Real.pi / 2 ≤ (m₀ : ℝ) * step := (div_le_iff₀ hstep_pos).mp hlow_ceil
        have hlow : ψ - Real.pi / 2 ≤ ((m₀ : ℝ) + (j : ℝ)) * step := by
          nlinarith [mul_nonneg hj_nonneg hstep_pos.le]
        have hhigh : ((m₀ : ℝ) + (j : ℝ)) * step ≤ ψ + Real.pi / 2 := by
          have hlt_sum : (m₀ : ℝ) + (j : ℝ) < (ψ - Real.pi / 2) / step + (n : ℝ) := by linarith
          have hmul := mul_lt_mul_of_pos_right hlt_sum hstep_pos
          rw [add_mul, add_mul, div_mul_cancel₀ _ hstep_pos.ne', hstep_n] at hmul
          linarith
        exact ⟨by linarith, by linarith⟩
      rw [← abs_cos_add_int_mul_pi (((τ j : ℕ) : ℝ) * step - ψ) q, ← harg,
        abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hmem)]
    have hdir : directionalEnergy (standardPlanarConfig n) (planarUnitVec ψ) =
        ∑ j : Fin n, Real.cos (((m₀ : ℝ) * step - ψ) + (j : ℝ) * step) := by
      rw [directionalEnergy_def, ← Equiv.sum_comp τ]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [standardPlanarConfig_apply, inner_planarUnitVec]
      simpa [step, mul_div_assoc] using hterm_eq j
    rw [hdir]
    set S := ∑ j : Fin n, Real.cos (((m₀ : ℝ) * step - ψ) + (j : ℝ) * step)
    have hle2 : 2 * Real.sin (Real.pi / (2 * n)) * S ≤ 2 := by
      rw [sum_cos_arith_prog hn ((m₀ : ℝ) * step - ψ)]
      linarith [Real.sin_le_one (Real.pi / (2 * n) - ((m₀ : ℝ) * step - ψ))]
    calc
      S = ((Real.sin (Real.pi / (2 * n)))⁻¹ / 2) * (2 * Real.sin (Real.pi / (2 * n)) * S) := by
        field_simp
      _ ≤ ((Real.sin (Real.pi / (2 * n)))⁻¹ / 2) * 2 :=
        mul_le_mul_of_nonneg_left hle2 (by positivity)
      _ = (Real.sin (Real.pi / (2 * n)))⁻¹ := by ring
  · let ψ₀ : ℝ := ((n : ℝ) - 1) * Real.pi / (2 * n)
    refine (directionalEnergy_le_maxEnergy (standardPlanarConfig n) (planarUnitVec ψ₀)).trans' ?_
    have hψ₀_le : ψ₀ ≤ Real.pi / 2 := by
      dsimp only [ψ₀]
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]
      nlinarith [Real.pi_pos]
    have hdir : directionalEnergy (standardPlanarConfig n) (planarUnitVec ψ₀) =
        ∑ j : Fin n, Real.cos (-ψ₀ + (j : ℝ) * (Real.pi / n)) := by
      rw [directionalEnergy_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [standardPlanarConfig_apply, inner_planarUnitVec]
      have harg_eq : (j : ℝ) * Real.pi / n - ψ₀ = -ψ₀ + (j : ℝ) * (Real.pi / n) := by ring
      rw [harg_eq]
      refine abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
      · have hpos : 0 ≤ (j : ℝ) * (Real.pi / n) := by positivity
        linarith
      · have hj_le : (j : ℝ) ≤ (n : ℝ) - 1 := by
          have : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.2
          linarith
        have hmul : (j : ℝ) * (Real.pi / n) ≤ ((n : ℝ) - 1) * (Real.pi / n) :=
          mul_le_mul_of_nonneg_right hj_le (by positivity)
        have hhalf : -ψ₀ + ((n : ℝ) - 1) * (Real.pi / n) = ψ₀ := by
          dsimp only [ψ₀]; field_simp; ring
        linarith
    rw [hdir]
    have hprod := sum_cos_arith_prog hn (-ψ₀)
    have harg_pi2 : Real.pi / (2 * n) - (-ψ₀) = Real.pi / 2 := by
      dsimp only [ψ₀]; field_simp; ring
    rw [harg_pi2, Real.sin_pi_div_two, mul_one] at hprod
    have h_eq : ∑ j : Fin n, Real.cos (-ψ₀ + (j : ℝ) * (Real.pi / n)) =
        (Real.sin (Real.pi / (2 * n)))⁻¹ := by
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hsin_pos.ne')
      rw [hprod, mul_assoc, mul_inv_cancel₀ hsin_pos.ne', mul_one]
    exact h_eq.ge

/-- Squared discrete energy of `standardPlanarConfig n` for `1 ≤ n`. -/
theorem discreteEnergySq_standardPlanarConfig {n : ℕ} (hn : 1 ≤ n) :
    discreteEnergySq (standardPlanarConfig n) = (Real.sin (Real.pi / (2 * n)))⁻¹ ^ 2 := by
  rw [← maxEnergy_sq_eq_discreteEnergySq (by decide : 1 ≤ 2), maxEnergy_standardPlanarConfig hn]

private lemma sorted_planar_abel_bound {n : ℕ} (hn : 1 ≤ n) {φ : Fin n → ℝ}
    (hmono : Monotone φ) (hφ : ∀ i : Fin n, φ i ∈ Set.Ico 0 Real.pi) :
    let u : Fin n → UnitSphere 2 := fun i ↦ planarUnitVec (φ i)
    let ψ : ℕ → ℝ := fun k ↦ φ ⟨k % n, Nat.mod_lt k hn⟩ + ((k / n : ℕ) : ℝ) * Real.pi
    (∀ k : ℕ, (ψ (k + 1) - ψ k) / 2 ∈ Set.Icc 0 Real.pi) ∧
    (∑ k ∈ Finset.range (2 * n), (ψ (k + 1) - ψ k) / 2 = Real.pi) ∧
    (4 * (n : ℝ) ≤
      2 * maxEnergy u * ∑ k ∈ Finset.range (2 * n), Real.sin ((ψ (k + 1) - ψ k) / 2)) ∧
    (2 * maxEnergy u * ∑ k ∈ Finset.range (2 * n), Real.sin ((ψ (k + 1) - ψ k) / 2) ≤
      4 * (n : ℝ) * Real.sin (Real.pi / (2 * n)) * maxEnergy u) := by
  let u : Fin n → UnitSphere 2 := fun i ↦ planarUnitVec (φ i)
  let ψ : ℕ → ℝ := fun k ↦ φ ⟨k % n, Nat.mod_lt k hn⟩ + ((k / n : ℕ) : ℝ) * Real.pi
  have hψ_shift : ∀ k : ℕ, ψ (k + n) = ψ k + Real.pi := fun k ↦ by
    simp only [ψ, Nat.add_mod_right, Nat.add_div_right k hn, Nat.cast_add, Nat.cast_one]
    ring
  have hψ_diff : ∀ k : ℕ, (ψ (k + 1) - ψ k) / 2 ∈ Set.Icc 0 Real.pi := fun k ↦ by
    set r := k % n
    set q := k / n
    have hk_eq : k = n * q + r := (Nat.div_add_mod k n).symm
    have hr_lt : r < n := Nat.mod_lt k hn
    by_cases hr1 : r + 1 < n
    · have hk1_mod : (k + 1) % n = r + 1 := by
        rw [hk_eq, show n * q + r + 1 = r + 1 + q * n by ring, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hr1]
      have hk1_div : (k + 1) / n = q := by
        rw [hk_eq, show n * q + r + 1 = r + 1 + q * n by ring, Nat.add_mul_div_right _ _ hn,
          Nat.div_eq_of_lt hr1, zero_add]
      have hsub : ψ (k + 1) - ψ k = φ ⟨r + 1, hr1⟩ - φ ⟨r, hr_lt⟩ := by
        dsimp only [ψ]; simp [hk1_mod, hk1_div, r, q]
      have hle : φ ⟨r, hr_lt⟩ ≤ φ ⟨r + 1, hr1⟩ := hmono (Fin.mk_le_mk.mpr (Nat.le_succ r))
      rw [hsub]
      exact ⟨by linarith, by linarith [(hφ ⟨r + 1, hr1⟩).2, (hφ ⟨r, hr_lt⟩).1, Real.pi_pos]⟩
    · have hk1_eq : k + 1 = (q + 1) * n := by
        have hr_eq : r + 1 = n := by omega
        rw [hk_eq]; nlinarith
      have hk1_mod : (k + 1) % n = 0 := by rw [hk1_eq, Nat.mul_mod_left]
      have hk1_div : (k + 1) / n = q + 1 := by rw [hk1_eq, Nat.mul_div_cancel _ hn]
      have hsub : ψ (k + 1) - ψ k = φ ⟨0, hn⟩ + Real.pi - φ ⟨r, hr_lt⟩ := by
        dsimp only [ψ]; simp [hk1_mod, hk1_div, r, q, Nat.cast_add]; ring
      have h0_le_r : φ ⟨0, hn⟩ ≤ φ ⟨r, hr_lt⟩ := hmono (Fin.mk_le_mk.mpr (Nat.zero_le r))
      rw [hsub]
      exact ⟨by linarith [(hφ ⟨0, hn⟩).1, (hφ ⟨r, hr_lt⟩).2], by linarith [Real.pi_pos]⟩
  have hψ_sum : ∑ k ∈ Finset.range (2 * n), (ψ (k + 1) - ψ k) / 2 = Real.pi := by
    rw [← Finset.sum_div, Finset.sum_range_sub ψ (2 * n)]
    have h2n : ψ (2 * n) = ψ 0 + 2 * Real.pi := by
      calc
        ψ (2 * n) = ψ (n + n) := by rw [two_mul]
        _ = ψ n + Real.pi := hψ_shift n
        _ = ψ (0 + n) + Real.pi := by rw [zero_add]
        _ = ψ 0 + 2 * Real.pi := by rw [hψ_shift 0]; ring
    linarith
  let w : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (planarUnitVec (ψ k)).1
  have hw_fin : ∀ i : Fin n, w i.1 = (u i).1 := fun i ↦ by
    dsimp only [w, ψ, u]
    simp [Nat.mod_eq_of_lt i.2, Nat.div_eq_of_lt i.2]
  have hw_shift : ∀ k : ℕ, w (k + n) = -w k := fun k ↦ by
    dsimp only [w]
    rw [hψ_shift k, planarUnitVec_add_pi]
    rfl
  have hw_two : ∀ k : ℕ, w (k + 2 * n) = w k := fun k ↦ by
    rw [show k + 2 * n = (k + n) + n by omega, hw_shift, hw_shift, neg_neg]
  have hw_norm_sub : ∀ k : ℕ,
      ‖w (k + 1) - w k‖ = 2 * Real.sin ((ψ (k + 1) - ψ k) / 2) := fun k ↦ by
    dsimp only [w]
    rw [norm_planarUnitVec_sub, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc (hψ_diff k))]
  let T : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ ∑ m ∈ Finset.Ico k (k + n), w m
  have hT_step : ∀ k : ℕ, T k - T (k + 1) = (2 : ℝ) • w k := fun k ↦ by
    dsimp only [T]
    have hbot : ∑ m ∈ Finset.Ico k (k + n), w m =
        w k + ∑ m ∈ Finset.Ico (k + 1) (k + n), w m := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : k < k + n)]
    have htop : ∑ m ∈ Finset.Ico (k + 1) (k + 1 + n), w m =
        (∑ m ∈ Finset.Ico (k + 1) (k + n), w m) + w (k + n) := by
      rw [show k + 1 + n = (k + n) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega : k + 1 ≤ k + n)]
    rw [hbot, htop, hw_shift k, two_smul]
    abel
  have hT_shift : ∀ k : ℕ, T (k + n) = -T k := fun k ↦ by
    dsimp only [T]
    have hmap : ∑ m ∈ Finset.Ico (k + n) (k + n + n), w m =
        ∑ m ∈ Finset.Ico k (k + n), w (m + n) := by
      simpa [Nat.add_assoc, Nat.add_comm] using
        (Finset.sum_Ico_add (fun m ↦ w m) k (k + n) n).symm
    rw [hmap]
    simp_rw [hw_shift, Finset.sum_neg_distrib]
  have hT_two : ∀ k : ℕ, T (k + 2 * n) = T k := fun k ↦ by
    rw [show k + 2 * n = (k + n) + n by omega, hT_shift, hT_shift, neg_neg]
  have hT_norm_lt : ∀ r < n, ‖T r‖ ≤ maxEnergy u := fun r hr ↦ by
    let δ : SignVec n := ⟨fun i ↦ if r ≤ i.1 then 1 else -1, fun i ↦ by
      dsimp only; split_ifs <;> simp⟩
    let idx (i : Fin n) : ℕ := if r ≤ i.1 then i.1 else i.1 + n
    have hidx_inj : Set.InjOn idx ↑(Finset.univ : Finset (Fin n)) := by
      intro i _ j _ hij
      dsimp only [idx] at hij
      ext; split_ifs at hij <;> omega
    have hidx_img : (Finset.univ : Finset (Fin n)).image idx = Finset.Ico r (r + n) := by
      ext m; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Ico]
      constructor
      · rintro ⟨i, rfl⟩
        dsimp only [idx]; split_ifs <;> omega
      · rintro ⟨hm1, hm2⟩
        rcases lt_or_ge m n with hlt | hge
        · refine ⟨⟨m, hlt⟩, ?_⟩; dsimp only [idx]; split_ifs <;> omega
        · refine ⟨⟨m - n, by omega⟩, ?_⟩; dsimp only [idx]; split_ifs <;> omega
    have hTr_eq : T r = signedSum u δ := by
      dsimp only [T]
      rw [← hidx_img, Finset.sum_image hidx_inj, signedSum_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [idx, δ]
      split_ifs with hri
      · rw [hw_fin i, one_smul]
      · rw [hw_shift i.1, hw_fin i, neg_one_smul]
    rw [hTr_eq, maxEnergy_eq_discreteEnergy (by decide : 1 ≤ 2)]
    exact norm_signedSum_le_discreteEnergy u δ
  have hT_norm_mul : ∀ (q r : ℕ), ‖T (r + q * n)‖ = ‖T r‖ := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      intro r
      rw [show r + (q + 1) * n = (r + q * n) + n by ring, hT_shift, norm_neg, ih]
  have hT_norm : ∀ k : ℕ, ‖T k‖ ≤ maxEnergy u := fun k ↦ by
    have hk_decomp : k = k % n + (k / n) * n := (Nat.mod_add_div' k n).symm
    rw [hk_decomp, hT_norm_mul]
    exact hT_norm_lt (k % n) (Nat.mod_lt k hn)
  have habel : 4 * (n : ℝ) = ∑ k ∈ Finset.range (2 * n), ⟪T (k + 1), w (k + 1) - w k⟫_ℝ := by
    have h4n : 4 * (n : ℝ) =
        ∑ k ∈ Finset.range (2 * n), ⟪T (k + 1) - T (k + 2), w (k + 1)⟫_ℝ := by
      have hterm : ∀ k : ℕ, ⟪T (k + 1) - T (k + 2), w (k + 1)⟫_ℝ = 2 := fun k ↦ by
        rw [hT_step (k + 1), inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere (planarUnitVec (ψ (k + 1))), one_pow, mul_one]
      simp_rw [hterm]
      simp [Nat.cast_mul]; ring
    let g (m : ℕ) : ℝ := ⟪T (m + 1), w m⟫_ℝ
    have hg_per : g (2 * n) = g 0 := by
      dsimp only [g]
      rw [show 2 * n + 1 = 1 + 2 * n by omega, hT_two 1, show (2 * n : ℕ) = 0 + 2 * n by omega,
        hw_two 0]
    have hsum_shift : ∑ k ∈ Finset.range (2 * n), g (k + 1) =
        ∑ k ∈ Finset.range (2 * n), g k := by
      have h1 := Finset.sum_range_succ g (2 * n)
      have h2 := Finset.sum_range_succ' g (2 * n)
      linarith [hg_per]
    rw [h4n]
    simp_rw [inner_sub_left, Finset.sum_sub_distrib]
    change (∑ x ∈ Finset.range (2 * n), ⟪T (x + 1), w (x + 1)⟫_ℝ) -
        ∑ x ∈ Finset.range (2 * n), g (x + 1) = _
    rw [hsum_shift]
    simp_rw [g, ← Finset.sum_sub_distrib, ← inner_sub_right]
  have hlow : 4 * (n : ℝ) ≤
      2 * maxEnergy u * ∑ k ∈ Finset.range (2 * n), Real.sin ((ψ (k + 1) - ψ k) / 2) := by
    calc
      4 * (n : ℝ) = ∑ k ∈ Finset.range (2 * n), ⟪T (k + 1), w (k + 1) - w k⟫_ℝ := habel
      _ ≤ ∑ k ∈ Finset.range (2 * n), ‖T (k + 1)‖ * ‖w (k + 1) - w k‖ :=
          Finset.sum_le_sum fun _ _ ↦ real_inner_le_norm _ _
      _ ≤ ∑ k ∈ Finset.range (2 * n),
            maxEnergy u * (2 * Real.sin ((ψ (k + 1) - ψ k) / 2)) :=
          Finset.sum_le_sum fun k _ ↦ by
            rw [← hw_norm_sub k]
            exact mul_le_mul_of_nonneg_right (hT_norm (k + 1)) (norm_nonneg _)
      _ = 2 * maxEnergy u * ∑ k ∈ Finset.range (2 * n), Real.sin ((ψ (k + 1) - ψ k) / 2) := by
          simp_rw [show ∀ a : ℝ, maxEnergy u * (2 * a) = (2 * maxEnergy u) * a
            from fun _ ↦ by ring]
          rw [← Finset.mul_sum]
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hw_nonneg : ∀ _k ∈ Finset.range (2 * n), 0 ≤ (2 * (n : ℝ))⁻¹ :=
    fun _ _ ↦ inv_nonneg.mpr h2n_pos.le
  have hw_sum : ∑ _k ∈ Finset.range (2 * n), (2 * (n : ℝ))⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat,
      mul_inv_cancel₀ h2n_pos.ne']
  have hα_mem : ∀ k ∈ Finset.range (2 * n), (ψ (k + 1) - ψ k) / 2 ∈ Set.Icc 0 Real.pi :=
    fun k _ ↦ hψ_diff k
  have hjensen := strictConcaveOn_sin_Icc.concaveOn.le_map_sum hw_nonneg hw_sum hα_mem
  simp only [smul_eq_mul, inv_mul_eq_div, ← Finset.sum_div, hψ_sum] at hjensen
  have hsin_sum_le : ∑ k ∈ Finset.range (2 * n), Real.sin ((ψ (k + 1) - ψ k) / 2) ≤
      2 * (n : ℝ) * Real.sin (Real.pi / (2 * n)) :=
    (div_le_iff₀' h2n_pos).mp hjensen
  have hhigh :
      2 * maxEnergy u * ∑ k ∈ Finset.range (2 * n), Real.sin ((ψ (k + 1) - ψ k) / 2) ≤
        4 * (n : ℝ) * Real.sin (Real.pi / (2 * n)) * maxEnergy u := by
    have hmul := mul_le_mul_of_nonneg_left hsin_sum_le
      (mul_nonneg zero_le_two (maxEnergy_nonneg u))
    linarith
  exact ⟨hψ_diff, hψ_sum, hlow, hhigh⟩

private lemma exists_sorted_hemisphere_Angles {n : ℕ} (v : Fin n → UnitSphere 2) :
    ∃ (σ : Equiv.Perm (Fin n)) (δ : SignVec n) (φ : Fin n → ℝ),
      Monotone φ ∧ (∀ i : Fin n, φ i ∈ Set.Ico 0 Real.pi) ∧
        ∀ i : Fin n, signFlip δ (v ∘ σ) i = planarUnitVec (φ i) := by
  choose s φ₀ hs hφ₀ heq using fun i : Fin n ↦ exists_sign_planarUnitVec_Ico_pi (v i)
  let σ : Equiv.Perm (Fin n) := Tuple.sort φ₀
  let δ : SignVec n := ⟨s ∘ σ, fun i ↦ hs (σ i)⟩
  refine ⟨σ, δ, φ₀ ∘ σ, Tuple.monotone_sort φ₀, fun i ↦ hφ₀ (σ i), fun i ↦ ?_⟩
  apply Subtype.ext
  rw [coe_signFlip_apply, Function.comp_apply]
  exact heq (σ i)

/-- Universal planar lower bound: for `1 ≤ n` and every `v : Fin n → UnitSphere 2`,
`(Real.sin (Real.pi / (2 * n)))⁻¹ ≤ maxEnergy v`. -/
theorem inv_sin_le_maxEnergy_two {n : ℕ} (hn : 1 ≤ n) (v : Fin n → UnitSphere 2) :
    (Real.sin (Real.pi / (2 * n)))⁻¹ ≤ maxEnergy v := by
  obtain ⟨σ, δ, φ, hmono, hφ, hu_eq⟩ := exists_sorted_hemisphere_Angles v
  have hv_eq : maxEnergy v = maxEnergy (fun i ↦ planarUnitVec (φ i)) := by
    rw [← funext hu_eq, maxEnergy_signFlip, maxEnergy_comp_perm]
  obtain ⟨-, -, hlow, hhigh⟩ := sorted_planar_abel_bound hn hmono hφ
  have h4n_le : 4 * (n : ℝ) ≤
      4 * (n : ℝ) * Real.sin (Real.pi / (2 * n)) * maxEnergy v := by
    rw [hv_eq]; exact hlow.trans hhigh
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * n)) := sin_pi_div_two_mul_pos hn
  have h1_le : 1 ≤ Real.sin (Real.pi / (2 * n)) * maxEnergy v := by nlinarith
  calc
    (Real.sin (Real.pi / (2 * n)))⁻¹
      = (Real.sin (Real.pi / (2 * n)))⁻¹ * 1 := (mul_one _).symm
    _ ≤ (Real.sin (Real.pi / (2 * n)))⁻¹ * (Real.sin (Real.pi / (2 * n)) * maxEnergy v) :=
      mul_le_mul_of_nonneg_left h1_le (inv_nonneg.mpr hsin_pos.le)
    _ = maxEnergy v := by field_simp

/-- Exact minimal worst-case spherical energy in dimension `p = 2`: for `1 ≤ n`,
$\mathcal{E}_{n,2} = (\sin(\pi / (2n)))^{-1}$. -/
theorem minimalEnergy_two_right {n : ℕ} (hn : 1 ≤ n) :
    minimalEnergy n 2 = (Real.sin (Real.pi / (2 * n)))⁻¹ :=
  le_antisymm
    ((minimalEnergy_le_maxEnergy (standardPlanarConfig n)).trans_eq
      (maxEnergy_standardPlanarConfig hn))
    ((le_minimalEnergy_iff (by decide : 1 ≤ 2)).mpr (inv_sin_le_maxEnergy_two hn))

/-- `standardPlanarConfig n` is a minimax spherical design on `UnitSphere 2` for every `1 ≤ n`. -/
theorem isMinimaxSphericalDesign_standardPlanarConfig {n : ℕ} (hn : 1 ≤ n) :
    IsMinimaxSphericalDesign (standardPlanarConfig n) := by
  rw [isMinimaxSphericalDesign_def, maxEnergy_standardPlanarConfig hn, minimalEnergy_two_right hn]

/-- Indexed characterization of planar minimax spherical designs: for `1 ≤ n`,
`IsMinimaxSphericalDesign v` holds iff up to a permutation `σ` and sign vector `δ`, the vectors
form the rotated evenly spaced upper-semicircle configuration
`planarUnitVec (θ + i * π / n)`. -/
theorem isMinimaxSphericalDesign_two_iff_exists_planarRotation {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → UnitSphere 2) :
    IsMinimaxSphericalDesign v ↔
      ∃ (θ : ℝ) (σ : Equiv.Perm (Fin n)) (δ : SignVec n),
        ∀ i : Fin n, signFlip δ (v ∘ σ) i = planarUnitVec (θ + (i : ℝ) * Real.pi / n) := by
  rw [isMinimaxSphericalDesign_def, minimalEnergy_two_right hn]
  constructor
  · intro hmin
    obtain ⟨σ, δ, φ, hmono, hφ, hu_eq⟩ := exists_sorted_hemisphere_Angles v
    let u : Fin n → UnitSphere 2 := fun i ↦ planarUnitVec (φ i)
    let ψ : ℕ → ℝ := fun k ↦ φ ⟨k % n, Nat.mod_lt k hn⟩ + ((k / n : ℕ) : ℝ) * Real.pi
    have hu_energy : maxEnergy u = (Real.sin (Real.pi / (2 * n)))⁻¹ := by
      rw [show u = signFlip δ (v ∘ σ) from (funext hu_eq).symm, maxEnergy_signFlip,
        maxEnergy_comp_perm, hmin]
    have hsin_pos : 0 < Real.sin (Real.pi / (2 * n)) := sin_pi_div_two_mul_pos hn
    have hu_pos : 0 < maxEnergy u := hu_energy.symm ▸ inv_pos.mpr hsin_pos
    obtain ⟨hψ_diff, hψ_sum, hlow, hhigh⟩ := sorted_planar_abel_bound hn hmono hφ
    have hrhs_eq : 4 * (n : ℝ) * Real.sin (Real.pi / (2 * n)) * maxEnergy u = 4 * (n : ℝ) := by
      rw [hu_energy, mul_assoc, mul_inv_cancel₀ hsin_pos.ne', mul_one]
    have hprod_eq :
        2 * maxEnergy u * ∑ k ∈ Finset.range (2 * n), Real.sin ((ψ (k + 1) - ψ k) / 2) =
          2 * maxEnergy u * (2 * (n : ℝ) * Real.sin (Real.pi / (2 * n))) := by
      linarith [hrhs_eq]
    have hsum_sin_eq :
        ∑ k ∈ Finset.range (2 * n), Real.sin ((ψ (k + 1) - ψ k) / 2) =
          2 * (n : ℝ) * Real.sin (Real.pi / (2 * n)) :=
      mul_left_cancel₀ (mul_ne_zero two_ne_zero hu_pos.ne') hprod_eq
    have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    have hw_pos : ∀ _k ∈ Finset.range (2 * n), 0 < (2 * (n : ℝ))⁻¹ :=
      fun _ _ ↦ inv_pos.mpr h2n_pos
    have hw_sum : ∑ _k ∈ Finset.range (2 * n), (2 * (n : ℝ))⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat,
        mul_inv_cancel₀ h2n_pos.ne']
    have hα_mem : ∀ k ∈ Finset.range (2 * n), (ψ (k + 1) - ψ k) / 2 ∈ Set.Icc 0 Real.pi :=
      fun k _ ↦ hψ_diff k
    have hjensen_eq :
        Real.sin (∑ k ∈ Finset.range (2 * n), (2 * (n : ℝ))⁻¹ • ((ψ (k + 1) - ψ k) / 2)) =
          ∑ k ∈ Finset.range (2 * n), (2 * (n : ℝ))⁻¹ • Real.sin ((ψ (k + 1) - ψ k) / 2) := by
      rw [← Finset.smul_sum, ← Finset.smul_sum, hψ_sum, hsum_sin_eq, smul_eq_mul, smul_eq_mul,
        inv_mul_eq_div]
      field_simp [h2n_pos.ne']
    have hstep_eq : ∀ k < 2 * n, ψ (k + 1) - ψ k = Real.pi / n := fun k hk ↦ by
      have hk_j :=
        (strictConcaveOn_sin_Icc.map_sum_eq_iff hw_pos hw_sum hα_mem).mp hjensen_eq k
          (Finset.mem_range.mpr hk)
      rw [← Finset.smul_sum, hψ_sum, smul_eq_mul, inv_mul_eq_div] at hk_j
      linarith [show 2 * (Real.pi / (2 * (n : ℝ))) = Real.pi / n by ring]
    refine ⟨φ ⟨0, hn⟩, σ, δ, fun i ↦ ?_⟩
    have hi_tele : ψ i.1 - ψ 0 = (i : ℝ) * Real.pi / n := by
      rw [← Finset.sum_range_sub ψ i.1,
        Finset.sum_congr rfl fun k hk ↦
          hstep_eq k ((Finset.mem_range.mp hk).trans (by omega : i.1 < 2 * n))]
      simp [mul_div_assoc]
    have hψ0 : ψ 0 = φ ⟨0, hn⟩ := by dsimp only [ψ]; simp
    have hψi : ψ i.1 = φ i := by
      dsimp only [ψ]; simp [Nat.mod_eq_of_lt i.2, Nat.div_eq_of_lt i.2]
    have hφi : φ i = φ ⟨0, hn⟩ + (i : ℝ) * Real.pi / n := by linarith
    rw [hu_eq i, hφi]
  · rintro ⟨θ, σ, δ, hconfig⟩
    have hrot : signFlip δ (v ∘ σ) =
        (planarRotation θ).unitSphereEquiv ∘ standardPlanarConfig n := by
      ext i : 1
      rw [hconfig i, Function.comp_apply, standardPlanarConfig_apply,
        unitSphereEquiv_planarRotation_planarUnitVec]
    calc
      maxEnergy v = maxEnergy (signFlip δ (v ∘ σ)) := by
        rw [maxEnergy_signFlip, maxEnergy_comp_perm]
      _ = maxEnergy ((planarRotation θ).unitSphereEquiv ∘ standardPlanarConfig n) := by rw [hrot]
      _ = (Real.sin (Real.pi / (2 * n)))⁻¹ := by
        rw [maxEnergy_comp_linearIsometryEquiv, maxEnergy_standardPlanarConfig hn]

/-- Complete $\mathrm{SO}_2(\mathbb{R})$ characterization of planar minimax spherical designs:
for `1 ≤ n` and `v : Fin n → UnitSphere 2`, `IsMinimaxSphericalDesign v` holds iff the antipodal
set `antipodalSet v` is the image of `standardCircleRoots n` under a rotation
`U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)` with determinant `1`. -/
theorem isMinimaxSphericalDesign_two_iff_so2 {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → UnitSphere 2) :
    IsMinimaxSphericalDesign v ↔
      ∃ U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
        LinearMap.det U.toLinearMap = 1 ∧
          antipodalSet v = U.unitSphereEquiv '' standardCircleRoots n := by
  rw [isMinimaxSphericalDesign_two_iff_exists_planarRotation hn]
  constructor
  · rintro ⟨θ, σ, δ, hconfig⟩
    refine ⟨planarRotation θ, det_planarRotation θ, ?_⟩
    have hrot : signFlip δ (v ∘ σ) =
        (planarRotation θ).unitSphereEquiv ∘ standardPlanarConfig n := by
      ext i : 1
      rw [hconfig i, Function.comp_apply, standardPlanarConfig_apply,
        unitSphereEquiv_planarRotation_planarUnitVec]
    calc
      antipodalSet v = antipodalSet (signFlip δ (v ∘ σ)) := by
        rw [antipodalSet_signFlip, antipodalSet_comp_perm]
      _ = (planarRotation θ).unitSphereEquiv '' antipodalSet (standardPlanarConfig n) := by
        rw [hrot, antipodalSet_comp_unitSphereEquiv]
      _ = (planarRotation θ).unitSphereEquiv '' standardCircleRoots n := by
        rw [antipodalSet_standardPlanarConfig]
  · rintro ⟨U, hdet, hantip⟩
    obtain ⟨θ, rfl⟩ := (det_toLinearMap_eq_one_iff_exists_planarRotation U).mp hdet
    let v' : Fin n → UnitSphere 2 := (planarRotation (-θ)).unitSphereEquiv ∘ v
    have hv'_antip : antipodalSet v' = standardCircleRoots n := by
      rw [antipodalSet_comp_unitSphereEquiv, hantip, ← Set.image_comp]
      have hcomp_id :
          (planarRotation (-θ)).unitSphereEquiv ∘ (planarRotation θ).unitSphereEquiv = id := by
        ext u : 1
        apply Subtype.ext
        simp only [Function.comp_apply, id_eq, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
        change ((planarRotation θ).trans (planarRotation (-θ))) u.1 = u.1
        rw [planarRotation_trans, neg_add_cancel, planarRotation_zero]
        rfl
      rw [hcomp_id, Set.image_id]
    have hex : ∀ i : Fin n, ∃ (j : Fin n) (s : ℝ),
        (s = 1 ∨ s = -1) ∧ (standardPlanarConfig n i).1 = s • (v' j).1 := fun i ↦ by
      have hi : standardPlanarConfig n i ∈ antipodalSet v' := by
        rw [hv'_antip, ← antipodalSet_standardPlanarConfig]
        exact ⟨i, Or.inl rfl⟩
      obtain ⟨j, hj | hj⟩ := hi
      · exact ⟨j, 1, Or.inl rfl, by rw [hj, one_smul]⟩
      · exact ⟨j, -1, Or.inr rfl, by rw [hj]; simp⟩
    choose f s hs hfs using hex
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ hfi
      have hrel : (standardPlanarConfig n i₁).1 =
          (s i₁ * s i₂) • (standardPlanarConfig n i₂).1 := by
        have h2 : s i₂ • (standardPlanarConfig n i₂).1 = (v' (f i₂)).1 := by
          rw [hfs i₂, smul_smul]; rcases hs i₂ with h | h <;> simp [h]
        rw [hfs i₁, hfi, ← h2, smul_smul]
      have hmem1 : (i₁ : ℝ) * Real.pi / n ∈ Set.Ico 0 (2 * Real.pi) := by
        refine ⟨by positivity, ?_⟩
        have hi1 : (i₁ : ℝ) < n := by exact_mod_cast i₁.2
        have hlt_pi : (i₁ : ℝ) * Real.pi / n < Real.pi :=
          (div_lt_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos])
        linarith [Real.pi_pos]
      have hprod_cases : s i₁ * s i₂ = 1 ∨ s i₁ * s i₂ = -1 := by
        rcases hs i₁ with h1 | h1 <;> rcases hs i₂ with h2 | h2 <;> norm_num [h1, h2]
      rcases hprod_cases with hp | hn1
      · rw [hp, one_smul] at hrel
        have hmem2 : (i₂ : ℝ) * Real.pi / n ∈ Set.Ico 0 (2 * Real.pi) := by
          refine ⟨by positivity, ?_⟩
          have hi2 : (i₂ : ℝ) < n := by exact_mod_cast i₂.2
          have hlt_pi : (i₂ : ℝ) * Real.pi / n < Real.pi :=
            (div_lt_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos])
          linarith [Real.pi_pos]
        have heq_ang := injOn_planarUnitVec_Ico hmem1 hmem2 (Subtype.ext hrel)
        have hi_eq : (i₁ : ℝ) = (i₂ : ℝ) := by
          have := congrArg (· * (n : ℝ) / Real.pi) heq_ang
          change (i₁ : ℝ) * Real.pi / n * (n : ℝ) / Real.pi =
            (i₂ : ℝ) * Real.pi / n * (n : ℝ) / Real.pi at this
          field_simp [hn_pos.ne', Real.pi_pos.ne'] at this
          exact this
        ext; exact_mod_cast hi_eq
      · rw [hn1, neg_one_smul] at hrel
        have hneg_eq : planarUnitVec ((i₁ : ℝ) * Real.pi / n) =
            planarUnitVec (((i₂.1 + n : ℕ) : ℝ) * Real.pi / n) := by
          rw [Nat.cast_add, show ((i₂.1 : ℝ) + n) * Real.pi / n =
            (i₂ : ℝ) * Real.pi / n + Real.pi by field_simp, planarUnitVec_add_pi]
          exact Subtype.ext hrel
        have hmem2 : ((i₂.1 + n : ℕ) : ℝ) * Real.pi / n ∈ Set.Ico 0 (2 * Real.pi) := by
          refine ⟨by positivity, ?_⟩
          have hi2 : ((i₂.1 + n : ℕ) : ℝ) < 2 * (n : ℝ) := by
            have : i₂.1 + n < 2 * n := by omega
            exact_mod_cast this
          exact (div_lt_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos])
        have heq_ang := injOn_planarUnitVec_Ico hmem1 hmem2 hneg_eq
        have hi_eq : (i₁.1 : ℝ) = ((i₂.1 + n : ℕ) : ℝ) := by
          have := congrArg (· * (n : ℝ) / Real.pi) heq_ang
          change (i₁ : ℝ) * Real.pi / n * (n : ℝ) / Real.pi =
            ((i₂.1 + n : ℕ) : ℝ) * Real.pi / n * (n : ℝ) / Real.pi at this
          field_simp [hn_pos.ne', Real.pi_pos.ne'] at this
          exact this
        have hnat_eq : i₁.1 = i₂.1 + n := by exact_mod_cast hi_eq
        omega
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    let δ : SignVec n := ⟨s, hs⟩
    refine ⟨θ, σ, δ, fun i ↦ ?_⟩
    apply Subtype.ext
    have hv'i : s i • (v' (σ i)).1 = (standardPlanarConfig n i).1 := (hfs i).symm
    have hrot_v' : planarRotation θ (v' (σ i)).1 = (v (σ i)).1 := by
      have hv'def : (v' (σ i)).1 = planarRotation (-θ) (v (σ i)).1 := by
        simp only [v', Function.comp_apply, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
      rw [hv'def]
      change ((planarRotation (-θ)).trans (planarRotation θ)) (v (σ i)).1 = (v (σ i)).1
      rw [planarRotation_trans, add_neg_cancel, planarRotation_zero]
      rfl
    calc
      (signFlip δ (v ∘ σ) i : EuclideanSpace ℝ (Fin 2))
        = s i • planarRotation θ (v' (σ i)).1 := by rw [coe_signFlip_apply, hrot_v']; rfl
      _ = planarRotation θ (s i • (v' (σ i)).1) := (map_smul _ _ _).symm
      _ = planarRotation θ (standardPlanarConfig n i).1 := by rw [hv'i]
      _ = ((planarRotation θ).unitSphereEquiv (standardPlanarConfig n i)).1 :=
        (LinearIsometryEquiv.coe_unitSphereEquiv_apply _ _).symm
      _ = (planarUnitVec (θ + (i : ℝ) * Real.pi / n)).1 := by
        rw [standardPlanarConfig_apply, unitSphereEquiv_planarRotation_planarUnitVec]

/-- Strict decrease of the planar average minimal energy: for `1 ≤ m < n`,
$\mathcal{E}_{n,2} / n < \mathcal{E}_{m,2} / m$. -/
theorem strictAntiOn_minimalEnergy_two_div :
    StrictAntiOn (fun n : ℕ ↦ minimalEnergy n 2 / n) (Set.Ici 1) := by
  intro m hm n hn hmn
  have hm1 : 1 ≤ m := hm
  have hn1 : 1 ≤ n := hn
  dsimp only
  rw [minimalEnergy_two_right hm1, minimalEnergy_two_right hn1]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hmn_real : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
  have ht_pos : 0 < (m : ℝ) / (n : ℝ) := div_pos hm_pos hn_pos
  have ht_sub_pos : 0 < 1 - (m : ℝ) / (n : ℝ) :=
    sub_pos.mpr ((div_lt_one hn_pos).mpr hmn_real)
  have hx_pos : 0 < Real.pi / (2 * (m : ℝ)) := by positivity
  have hx_mem : Real.pi / (2 * (m : ℝ)) ∈ Set.Icc 0 Real.pi := by
    refine ⟨hx_pos.le, ?_⟩
    have h2 : (2 : ℝ) ≤ 2 * (m : ℝ) := by linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm1]
    exact (div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two h2).trans
      (by linarith [Real.pi_pos])
  have hconc := strictConcaveOn_sin_Icc.2 hx_mem ⟨le_rfl, Real.pi_pos.le⟩ hx_pos.ne'
    ht_pos ht_sub_pos (add_sub_cancel _ _)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.sin_zero] at hconc
  have harg : (m : ℝ) / (n : ℝ) * (Real.pi / (2 * (m : ℝ))) = Real.pi / (2 * (n : ℝ)) := by
    field_simp
  rw [harg] at hconc
  have hmul_lt : (m : ℝ) * Real.sin (Real.pi / (2 * m)) <
      (n : ℝ) * Real.sin (Real.pi / (2 * n)) := by
    have := mul_lt_mul_of_pos_left hconc hn_pos
    rwa [← mul_assoc, mul_div_cancel₀ _ hn_pos.ne'] at this
  have hsin_m_pos : 0 < Real.sin (Real.pi / (2 * m)) := sin_pi_div_two_mul_pos hm1
  have hsin_n_pos : 0 < Real.sin (Real.pi / (2 * n)) := sin_pi_div_two_mul_pos hn1
  calc
    (Real.sin (Real.pi / (2 * n)))⁻¹ / n
      = ((n : ℝ) * Real.sin (Real.pi / (2 * n)))⁻¹ := by field_simp [hn_pos.ne', hsin_n_pos.ne']
    _ < ((m : ℝ) * Real.sin (Real.pi / (2 * m)))⁻¹ :=
      inv_strictAnti₀ (mul_pos hm_pos hsin_m_pos) hmul_lt
    _ = (Real.sin (Real.pi / (2 * m)))⁻¹ / m := by field_simp [hm_pos.ne', hsin_m_pos.ne']

/-- Antitonicity of the planar average minimal energy $\mathcal{E}_{n,2} / n$ on `{n | 1 ≤ n}`. -/
theorem antitoneOn_minimalEnergy_two_div :
    AntitoneOn (fun n : ℕ ↦ minimalEnergy n 2 / n) (Set.Ici 1) :=
  strictAntiOn_minimalEnergy_two_div.antitoneOn

end Papers.arxiv_2102_04599
