module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxin Dai, Yuanyuan Wang, Cunhua Pan,
   Kangda Zhi, Hong Ren, Kezhi Wang, "Reconfigurable Intelligent Surface aided Massive MIMO
   Systems with Low-Resolution DACs", arXiv:2103.08871 (v2), https://arxiv.org/abs/2103.08871.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08871.PhaseOptimization.Defs
public import Mathlib.Analysis.Normed.Group.Constructions

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Order.Compact

/-!
# RIS Phase-Shift Feasible Sets, Discrete Quantization, and Bit-Width Monotonicity

This module develops the geometric properties of continuous and discrete reconfigurable intelligent
surface (RIS) phase-shift feasible sets, nearest-point Euclidean and unit-circle phase
quantization, optimizer equivalence for `psoFitness`, and bit-width monotonicity from Section IV
(Eq. (24)) of Dai, Wang, Pan, Zhi, Ren, and Wang (`arXiv:2103.08871v2`).

## Main definitions

* `Papers.arxiv_2103_08871.nearestDiscreteAngle` and
  `Papers.arxiv_2103_08871.nearestDiscretePhase`: nearest-point Euclidean quantization onto the
  uniform `B`-bit phase constellation `discretePhasePoints B` and `discretePhaseSet N B`.
* `Papers.arxiv_2103_08871.nearestCircleDiscreteAngle` and
  `Papers.arxiv_2103_08871.nearestCircleDiscretePhase`: wrapped unit-circle chordal
  quantization onto `discretePhasePoints B` and `discretePhaseSet N B`.

## Main results

* `Papers.arxiv_2103_08871.card_discretePhasePoints`,
  `Papers.arxiv_2103_08871.discretePhasePoints_subset_Ico`,
  `Papers.arxiv_2103_08871.isCompact_continuousPhaseSet`,
  `Papers.arxiv_2103_08871.convex_continuousPhaseSet`,
  `Papers.arxiv_2103_08871.isCompact_discretePhaseSet`,
  `Papers.arxiv_2103_08871.risPhaseMatrix_periodic_two_pi`, and
  `Papers.arxiv_2103_08871.image_risPhaseMatrix_halfOpenPhaseSet`.
* `Papers.arxiv_2103_08871.discretePhasePoints_subset_succ`,
  `Papers.arxiv_2103_08871.discretePhasePoints_mono`,
  `Papers.arxiv_2103_08871.discretePhaseSet_mono`,
  `Papers.arxiv_2103_08871.isMaxOn_discretePhaseSet_le_of_le`, and
  `Papers.arxiv_2103_08871.isMaxOn_discretePhaseSet_le_continuousPhaseSet`.
* `Papers.arxiv_2103_08871.abs_nearestDiscreteAngle_sub_le_of_le`,
  `Papers.arxiv_2103_08871.abs_nearestDiscreteAngle_sub_le`,
  `Papers.arxiv_2103_08871.norm_nearestDiscretePhase_sub_le`,
  `Papers.arxiv_2103_08871.exists_discretePhasePoint_wrap_abs_le`,
  `Papers.arxiv_2103_08871.norm_exp_nearestCircleDiscreteAngle_sub_le`,
  `Papers.arxiv_2103_08871.norm_risPhaseMatrix_nearestCircleDiscretePhase_sub_apply_le`, and
  `Papers.arxiv_2103_08871.exists_discretePhaseSet_risPhaseMatrix_entry_norm_le`.
* `Papers.arxiv_2103_08871.isMaxOn_iff_isMinOn_psoFitness`,
  `Papers.arxiv_2103_08871.exists_isMaxOn_continuousPhaseSet`, and
  `Papers.arxiv_2103_08871.exists_isMaxOn_discretePhaseSet`.

## References

* Jianxin Dai, Yuanyuan Wang, Cunhua Pan, Kangda Zhi, Hong Ren, and Kezhi Wang,
  "Reconfigurable Intelligent Surface aided Massive MIMO Systems with Low-Resolution DACs",
  `arXiv:2103.08871v2`, Section IV, Eq. (24).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08871

private lemma two_pow_real_pos (B : ℕ) : (0 : ℝ) < (2 ^ B : ℝ) :=
  pow_pos (by norm_num : (0 : ℝ) < 2) B

/-! ### Continuous and Discrete RIS Phase-Shift Feasible Sets -/

/-- `0` belongs to `discretePhasePoints B` for every bit-width `B`. -/
theorem zero_mem_discretePhasePoints (B : ℕ) : (0 : ℝ) ∈ discretePhasePoints B := by
  rw [discretePhasePoints_def]
  exact PaperLib.InformationTheory.zero_mem_quantizedPhaseSet B

/-- `discretePhasePoints B` is nonempty for every bit-width `B`. -/
theorem discretePhasePoints_nonempty (B : ℕ) : (discretePhasePoints B).Nonempty := by
  rw [discretePhasePoints_def]
  exact PaperLib.InformationTheory.quantizedPhaseSet_nonempty B

/-- `discretePhasePoints B` has exact cardinality `2 ^ B`. -/
theorem card_discretePhasePoints (B : ℕ) : (discretePhasePoints B).card = 2 ^ B := by
  rw [discretePhasePoints_def, PaperLib.InformationTheory.quantizedPhaseSet_def,
    Finset.card_image_of_injective _ ?_, Finset.card_range]
  intro m₁ m₂ h
  have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  have hpow : (2 ^ B : ℝ) ≠ 0 := (two_pow_real_pos B).ne'
  exact Nat.cast_injective (mul_left_cancel₀ hpi ((div_left_inj₀ hpow).mp h))

/-- Every point of `discretePhasePoints B` lies in `[0, 2π)`. -/
theorem discretePhasePoints_subset_Ico (B : ℕ) :
    (discretePhasePoints B : Set ℝ) ⊆ Set.Ico 0 (2 * Real.pi) := by
  intro x hx
  rcases mem_discretePhasePoints_iff.mp (Finset.mem_coe.mp hx) with ⟨m, hm, rfl⟩
  have hpow : (0 : ℝ) < (2 ^ B : ℝ) := two_pow_real_pos B
  refine ⟨div_nonneg (mul_nonneg Real.two_pi_pos.le (Nat.cast_nonneg m)) hpow.le, ?_⟩
  have hm_lt : (m : ℝ) < (2 ^ B : ℝ) := by exact_mod_cast hm
  rw [div_lt_iff₀ hpow]
  exact mul_lt_mul_of_pos_left hm_lt Real.two_pi_pos

/-- Doubling the constellation splits each grid interval in half, so `discretePhasePoints B`
is contained in `discretePhasePoints (B + 1)`. -/
theorem discretePhasePoints_subset_succ (B : ℕ) :
    discretePhasePoints B ⊆ discretePhasePoints (B + 1) := by
  intro φ hφ
  rcases mem_discretePhasePoints_iff.mp hφ with ⟨m, hm, rfl⟩
  refine mem_discretePhasePoints_iff.mpr ⟨2 * m, ?_, ?_⟩
  · rw [pow_succ]
    omega
  · have hpow : (2 ^ B : ℝ) ≠ 0 := (two_pow_real_pos B).ne'
    push_cast
    rw [pow_succ]
    field_simp [hpow]

/-- The discrete phase constellation `discretePhasePoints B` is monotone in the bit-width `B`. -/
theorem discretePhasePoints_mono {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) :
    discretePhasePoints B₁ ⊆ discretePhasePoints B₂ := by
  induction hB with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (discretePhasePoints_subset_succ _)

/-- `continuousPhaseSet N` is nonempty. -/
theorem continuousPhaseSet_nonempty (N : ℕ) : (continuousPhaseSet N).Nonempty :=
  ⟨fun _ ↦ 0, mem_continuousPhaseSet_iff.mpr fun _ ↦ ⟨le_rfl, Real.two_pi_pos.le⟩⟩

/-- `halfOpenPhaseSet N` is nonempty. -/
theorem halfOpenPhaseSet_nonempty (N : ℕ) : (halfOpenPhaseSet N).Nonempty :=
  ⟨fun _ ↦ 0, mem_halfOpenPhaseSet_iff.mpr fun _ ↦ ⟨le_rfl, Real.two_pi_pos⟩⟩

/-- `continuousPhaseSet N` is compact in `Fin N → ℝ`. -/
theorem isCompact_continuousPhaseSet (N : ℕ) : IsCompact (continuousPhaseSet N) := by
  have heq : continuousPhaseSet N = Set.pi Set.univ fun _ : Fin N ↦ Set.Icc 0 (2 * Real.pi) := by
    ext θ
    simp only [mem_continuousPhaseSet_iff, Set.mem_pi, Set.mem_univ, forall_true_left]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- `continuousPhaseSet N` is closed in `Fin N → ℝ`. -/
theorem isClosed_continuousPhaseSet (N : ℕ) : IsClosed (continuousPhaseSet N) :=
  (isCompact_continuousPhaseSet N).isClosed

/-- `continuousPhaseSet N` is convex. -/
theorem convex_continuousPhaseSet (N : ℕ) : Convex ℝ (continuousPhaseSet N) :=
  fun _ hx _ hy _ _ ha hb hab ↦ mem_continuousPhaseSet_iff.mpr fun n ↦
    convex_Icc 0 (2 * Real.pi) (mem_continuousPhaseSet_iff.mp hx n)
      (mem_continuousPhaseSet_iff.mp hy n) ha hb hab

/-- `halfOpenPhaseSet N` is convex. -/
theorem convex_halfOpenPhaseSet (N : ℕ) : Convex ℝ (halfOpenPhaseSet N) :=
  fun _ hx _ hy _ _ ha hb hab ↦ mem_halfOpenPhaseSet_iff.mpr fun n ↦
    convex_Ico 0 (2 * Real.pi) (mem_halfOpenPhaseSet_iff.mp hx n)
      (mem_halfOpenPhaseSet_iff.mp hy n) ha hb hab

/-- Every discrete RIS phase vector lies in the half-open feasible set `[0, 2π)^N`. -/
theorem discretePhaseSet_subset_halfOpenPhaseSet (N B : ℕ) :
    discretePhaseSet N B ⊆ halfOpenPhaseSet N :=
  fun _ hθ ↦ mem_halfOpenPhaseSet_iff.mpr fun n ↦
    discretePhasePoints_subset_Ico B (Finset.mem_coe.mpr (mem_discretePhaseSet_iff.mp hθ n))

/-- The half-open phase set `[0, 2π)^N` is contained in `[0, 2π]^N`. -/
theorem halfOpenPhaseSet_subset_continuousPhaseSet (N : ℕ) :
    halfOpenPhaseSet N ⊆ continuousPhaseSet N :=
  fun _ hθ ↦ mem_continuousPhaseSet_iff.mpr fun n ↦
    Set.Ico_subset_Icc_self (mem_halfOpenPhaseSet_iff.mp hθ n)

/-- Every discrete RIS phase vector lies in the continuous feasible set `[0, 2π]^N`. -/
theorem discretePhaseSet_subset_continuousPhaseSet (N B : ℕ) :
    discretePhaseSet N B ⊆ continuousPhaseSet N :=
  (discretePhaseSet_subset_halfOpenPhaseSet N B).trans
    (halfOpenPhaseSet_subset_continuousPhaseSet N)

/-- The discrete RIS phase-shift feasible set `discretePhaseSet N B` is monotone in the
bit-width `B`. -/
theorem discretePhaseSet_mono {N B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) :
    discretePhaseSet N B₁ ⊆ discretePhaseSet N B₂ :=
  fun _ hθ ↦ mem_discretePhaseSet_iff.mpr fun n ↦
    discretePhasePoints_mono hB (mem_discretePhaseSet_iff.mp hθ n)

/-- `discretePhaseSet N B` is nonempty for all `N` and `B`. -/
theorem discretePhaseSet_nonempty (N B : ℕ) : (discretePhaseSet N B).Nonempty :=
  ⟨fun _ ↦ 0, mem_discretePhaseSet_iff.mpr fun _ ↦ zero_mem_discretePhasePoints B⟩

/-- `discretePhaseSet N B` is compact in `Fin N → ℝ`. -/
theorem isCompact_discretePhaseSet (N B : ℕ) : IsCompact (discretePhaseSet N B) := by
  have heq : discretePhaseSet N B =
      Set.pi Set.univ fun _ : Fin N ↦ (discretePhasePoints B : Set ℝ) := by
    ext θ
    simp only [mem_discretePhaseSet_iff, Set.mem_pi, Set.mem_univ, Finset.mem_coe,
      forall_true_left]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ (discretePhasePoints B).finite_toSet.isCompact

/-- `risPhaseMatrix` is invariant under adding integer multiples of `2π` to each phase shift. -/
theorem risPhaseMatrix_periodic_two_pi {N : ℕ} (θ : Fin N → ℝ) (k : Fin N → ℤ) :
    risPhaseMatrix (fun n ↦ θ n + 2 * Real.pi * (k n : ℝ)) = risPhaseMatrix θ := by
  ext i j
  simp only [risPhaseMatrix_apply]
  split_ifs with h
  · have hexp : ((θ i + 2 * Real.pi * (k i : ℝ) : ℝ) : ℂ) * Complex.I =
        (θ i : ℂ) * Complex.I + (k i : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rfl

/-- The half-open set `[0, 2π)^N` and closed set `[0, 2π]^N` induce the exact same family of RIS
phase matrices. -/
theorem image_risPhaseMatrix_halfOpenPhaseSet (N : ℕ) :
    risPhaseMatrix '' halfOpenPhaseSet N = risPhaseMatrix '' continuousPhaseSet N := by
  classical
  refine Set.Subset.antisymm (Set.image_mono (halfOpenPhaseSet_subset_continuousPhaseSet N)) ?_
  rintro _ ⟨θ, hθ, rfl⟩
  let θ' : Fin N → ℝ := fun n ↦ if θ n = 2 * Real.pi then 0 else θ n
  let k : Fin N → ℤ := fun n ↦ if θ n = 2 * Real.pi then 1 else 0
  refine ⟨θ', mem_halfOpenPhaseSet_iff.mpr fun n ↦ ?_, ?_⟩
  · dsimp only [θ']
    split_ifs with h
    · exact ⟨le_rfl, Real.two_pi_pos⟩
    · exact ⟨(mem_continuousPhaseSet_iff.mp hθ n).1,
        lt_of_le_of_ne (mem_continuousPhaseSet_iff.mp hθ n).2 h⟩
  · have hθ_eq : θ = fun n ↦ θ' n + 2 * Real.pi * (k n : ℝ) := by
      ext n
      dsimp only [θ', k]
      split_ifs with h
      · simp [h]
      · simp
    conv_rhs => rw [hθ_eq]
    exact (risPhaseMatrix_periodic_two_pi θ' k).symm

/-! ### Nearest-Point Discrete Phase Quantization -/

/-- Nearest-point Euclidean quantization of a phase angle `ϑ : ℝ` onto `discretePhasePoints B`. -/
noncomputable def nearestDiscreteAngle (B : ℕ) (ϑ : ℝ) : ℝ :=
  (Finset.exists_min_image (discretePhasePoints B) (fun φ ↦ |ϑ - φ|)
    (discretePhasePoints_nonempty B)).choose

/-- Entrywise nearest-point Euclidean quantization of a phase vector `θ : Fin N → ℝ` onto
`discretePhaseSet N B`. -/
noncomputable def nearestDiscretePhase (N B : ℕ) (θ : Fin N → ℝ) : Fin N → ℝ :=
  fun n ↦ nearestDiscreteAngle B (θ n)

/-- Pointwise evaluation of `nearestDiscretePhase`. -/
@[simp, grind =]
lemma nearestDiscretePhase_apply (N B : ℕ) (θ : Fin N → ℝ) (n : Fin N) :
    nearestDiscretePhase N B θ n = nearestDiscreteAngle B (θ n) := by
  rfl

/-- `nearestDiscreteAngle B ϑ` always belongs to `discretePhasePoints B`. -/
theorem nearestDiscreteAngle_mem (B : ℕ) (ϑ : ℝ) :
    nearestDiscreteAngle B ϑ ∈ discretePhasePoints B :=
  (Finset.exists_min_image (discretePhasePoints B) (fun φ ↦ |ϑ - φ|)
    (discretePhasePoints_nonempty B)).choose_spec.1

/-- `nearestDiscreteAngle B ϑ` minimizes `|ϑ - φ|` over `φ ∈ discretePhasePoints B`. -/
theorem abs_sub_nearestDiscreteAngle_le_of_mem (B : ℕ) (ϑ : ℝ) {φ : ℝ}
    (hφ : φ ∈ discretePhasePoints B) :
    |ϑ - nearestDiscreteAngle B ϑ| ≤ |ϑ - φ| :=
  (Finset.exists_min_image (discretePhasePoints B) (fun ψ ↦ |ϑ - ψ|)
    (discretePhasePoints_nonempty B)).choose_spec.2 φ hφ

/-- `nearestDiscretePhase N B θ` always belongs to `discretePhaseSet N B`. -/
theorem nearestDiscretePhase_mem (N B : ℕ) (θ : Fin N → ℝ) :
    nearestDiscretePhase N B θ ∈ discretePhaseSet N B :=
  mem_discretePhaseSet_iff.mpr fun n ↦ nearestDiscreteAngle_mem B (θ n)

private lemma gridPoint_mem_discretePhasePoints (B m : ℕ) (hm : m < 2 ^ B) :
    (2 * Real.pi * (m : ℝ)) / (2 ^ B : ℝ) ∈ discretePhasePoints B :=
  mem_discretePhasePoints_iff.mpr ⟨m, hm, rfl⟩

/-- On `[0, 2π - π / 2^B]`, Euclidean nearest-point quantization has error at most `π / 2^B`. -/
theorem abs_nearestDiscreteAngle_sub_le_of_le (B : ℕ) {ϑ : ℝ} (h0 : 0 ≤ ϑ)
    (h1 : ϑ ≤ 2 * Real.pi - Real.pi / (2 ^ B : ℝ)) :
    |nearestDiscreteAngle B ϑ - ϑ| ≤ Real.pi / (2 ^ B : ℝ) := by
  have hpow : (0 : ℝ) < (2 ^ B : ℝ) := two_pow_real_pos B
  let step : ℝ := (2 * Real.pi) / (2 ^ B : ℝ)
  have hstep : 0 < step := div_pos Real.two_pi_pos hpow
  have hhalf : 0 < Real.pi / (2 ^ B : ℝ) := div_pos Real.pi_pos hpow
  have hdiv_lt : ϑ / step < (2 ^ B : ℕ) := by
    rw [div_lt_iff₀ hstep]
    have hmul : ((2 ^ B : ℕ) : ℝ) * step = 2 * Real.pi := by
      dsimp only [step]
      rw [Nat.cast_pow, Nat.cast_ofNat]
      field_simp [hpow.ne']
    linarith
  let m : ℕ := ⌊ϑ / step⌋₊
  have hm_lt : m < 2 ^ B := (Nat.floor_lt (div_nonneg h0 hstep.le)).mpr hdiv_lt
  have hm_le : (m : ℝ) * step ≤ ϑ := by
    have := Nat.floor_le (div_nonneg h0 hstep.le)
    exact (le_div_iff₀ hstep).mp this
  have hlt_succ : ϑ < ((m : ℝ) + 1) * step := by
    have := Nat.lt_floor_add_one (ϑ / step)
    exact (div_lt_iff₀ hstep).mp this
  let φ₁ : ℝ := (2 * Real.pi * (m : ℝ)) / (2 ^ B : ℝ)
  have hφ₁_mem : φ₁ ∈ discretePhasePoints B := gridPoint_mem_discretePhasePoints B m hm_lt
  have hφ₁_eq : φ₁ = (m : ℝ) * step := by
    dsimp only [φ₁, step]
    ring
  rw [abs_sub_comm]
  by_cases hsucc : m + 1 < 2 ^ B
  · let φ₂ : ℝ := (2 * Real.pi * ((m + 1 : ℕ) : ℝ)) / (2 ^ B : ℝ)
    have hφ₂_mem : φ₂ ∈ discretePhasePoints B :=
      gridPoint_mem_discretePhasePoints B (m + 1) hsucc
    have hφ₂_eq : φ₂ = ((m : ℝ) + 1) * step := by
      dsimp only [φ₂, step]
      push_cast
      ring
    have hlo : φ₁ ≤ ϑ := by linarith
    have hhi : ϑ ≤ φ₂ := by linarith
    have hgap : (ϑ - φ₁) + (φ₂ - ϑ) = 2 * (Real.pi / (2 ^ B : ℝ)) := by
      rw [hφ₁_eq, hφ₂_eq]
      dsimp only [step]
      ring
    rcases le_total (ϑ - φ₁) (φ₂ - ϑ) with hleft | hright
    · refine (abs_sub_nearestDiscreteAngle_le_of_mem B ϑ hφ₁_mem).trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
      linarith
    · refine (abs_sub_nearestDiscreteAngle_le_of_mem B ϑ hφ₂_mem).trans ?_
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hhi)]
      linarith
  · have hm_eq : m + 1 = 2 ^ B := by omega
    have hφ₁_val : φ₁ = 2 * Real.pi - 2 * (Real.pi / (2 ^ B : ℝ)) := by
      have hm_cast : (m : ℝ) + 1 = (2 ^ B : ℝ) := by exact_mod_cast hm_eq
      rw [hφ₁_eq]
      have hm_sub : (m : ℝ) = (2 ^ B : ℝ) - 1 := by linarith
      rw [hm_sub]
      dsimp only [step]
      field_simp [hpow.ne']
    have hlo : φ₁ ≤ ϑ := by linarith
    refine (abs_sub_nearestDiscreteAngle_le_of_mem B ϑ hφ₁_mem).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    linarith

/-- On `[0, 2π(2^B - 1)/2^B]`, Euclidean nearest-point quantization has error at most `π / 2^B`. -/
theorem abs_nearestDiscreteAngle_sub_le_of_mem_Icc_pred (B : ℕ) {ϑ : ℝ}
    (hϑ : ϑ ∈ Set.Icc 0 (2 * Real.pi * ((2 ^ B - 1 : ℕ) : ℝ) / (2 ^ B : ℝ))) :
    |nearestDiscreteAngle B ϑ - ϑ| ≤ Real.pi / (2 ^ B : ℝ) := by
  refine abs_nearestDiscreteAngle_sub_le_of_le B hϑ.1 (hϑ.2.trans ?_)
  have hpow : (0 : ℝ) < (2 ^ B : ℝ) := two_pow_real_pos B
  have hpred : ((2 ^ B - 1 : ℕ) : ℝ) = (2 ^ B : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_two_pow)]
    simp
  rw [hpred]
  have hid : 2 * Real.pi * ((2 ^ B : ℝ) - 1) / (2 ^ B : ℝ) =
      2 * Real.pi - 2 * (Real.pi / (2 ^ B : ℝ)) := by
    field_simp [hpow.ne']
  have hhalf : 0 ≤ Real.pi / (2 ^ B : ℝ) := div_nonneg Real.pi_pos.le hpow.le
  linarith

/-- On the full closed interval `[0, 2π]`, Euclidean nearest-point quantization has error at
most `2π / 2^B`. -/
theorem abs_nearestDiscreteAngle_sub_le (B : ℕ) {ϑ : ℝ} (hϑ : ϑ ∈ Set.Icc 0 (2 * Real.pi)) :
    |nearestDiscreteAngle B ϑ - ϑ| ≤ 2 * Real.pi / (2 ^ B : ℝ) := by
  have hpow : (0 : ℝ) < (2 ^ B : ℝ) := two_pow_real_pos B
  by_cases hle : ϑ ≤ 2 * Real.pi - Real.pi / (2 ^ B : ℝ)
  · refine (abs_nearestDiscreteAngle_sub_le_of_le B hϑ.1 hle).trans ?_
    have hhalf : 0 ≤ Real.pi / (2 ^ B : ℝ) := div_nonneg Real.pi_pos.le hpow.le
    linarith [show 2 * Real.pi / (2 ^ B : ℝ) = 2 * (Real.pi / (2 ^ B : ℝ)) by ring]
  · push Not at hle
    let m₀ : ℕ := 2 ^ B - 1
    have hm₀_lt : m₀ < 2 ^ B := Nat.sub_lt (Nat.two_pow_pos B) Nat.one_pos
    let φ₁ : ℝ := (2 * Real.pi * (m₀ : ℝ)) / (2 ^ B : ℝ)
    have hφ₁_mem : φ₁ ∈ discretePhasePoints B := gridPoint_mem_discretePhasePoints B m₀ hm₀_lt
    have hm₀_cast : (m₀ : ℝ) = (2 ^ B : ℝ) - 1 := by
      dsimp only [m₀]
      rw [Nat.cast_sub Nat.one_le_two_pow]
      simp
    have hφ₁_val : φ₁ = 2 * Real.pi - 2 * (Real.pi / (2 ^ B : ℝ)) := by
      dsimp only [φ₁]
      rw [hm₀_cast]
      field_simp [hpow.ne']
    have hhalf : 0 < Real.pi / (2 ^ B : ℝ) := div_pos Real.pi_pos hpow
    have hlo : φ₁ ≤ ϑ := by linarith
    rw [abs_sub_comm]
    refine (abs_sub_nearestDiscreteAngle_le_of_mem B ϑ hφ₁_mem).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    have h2 : 2 * Real.pi / (2 ^ B : ℝ) = 2 * (Real.pi / (2 ^ B : ℝ)) := by ring
    linarith [hϑ.2, hφ₁_val, h2]

/-- Sup-norm quantization bound `≤ π / 2^B` on `[0, 2π - π / 2^B]^N`. -/
theorem norm_nearestDiscretePhase_sub_le_of_le (N B : ℕ) {θ : Fin N → ℝ}
    (h0 : ∀ n : Fin N, 0 ≤ θ n) (h1 : ∀ n : Fin N, θ n ≤ 2 * Real.pi - Real.pi / (2 ^ B : ℝ)) :
    ‖nearestDiscretePhase N B θ - θ‖ ≤ Real.pi / (2 ^ B : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (div_nonneg Real.pi_pos.le (two_pow_real_pos B).le)]
  intro n
  rw [Pi.sub_apply, Real.norm_eq_abs, nearestDiscretePhase_apply]
  exact abs_nearestDiscreteAngle_sub_le_of_le B (h0 n) (h1 n)

/-- Sup-norm quantization bound `≤ 2π / 2^B` on `continuousPhaseSet N`. -/
theorem norm_nearestDiscretePhase_sub_le (N B : ℕ) {θ : Fin N → ℝ}
    (hθ : θ ∈ continuousPhaseSet N) :
    ‖nearestDiscretePhase N B θ - θ‖ ≤ 2 * Real.pi / (2 ^ B : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (div_nonneg Real.two_pi_pos.le (two_pow_real_pos B).le)]
  intro n
  rw [Pi.sub_apply, Real.norm_eq_abs, nearestDiscretePhase_apply]
  exact abs_nearestDiscreteAngle_sub_le B (mem_continuousPhaseSet_iff.mp hθ n)

/-- Modulo `2π`, every real phase angle lies within `π / 2^B` of some point of
`discretePhasePoints B`. -/
theorem exists_discretePhasePoint_wrap_abs_le (B : ℕ) (ϑ : ℝ) :
    ∃ φ ∈ discretePhasePoints B, ∃ k : ℤ,
      |φ + 2 * Real.pi * (k : ℝ) - ϑ| ≤ Real.pi / (2 ^ B : ℝ) := by
  have htwopi : 0 < 2 * Real.pi := Real.two_pi_pos
  let k₀ : ℤ := ⌊ϑ / (2 * Real.pi)⌋
  let ϑ' : ℝ := ϑ - 2 * Real.pi * (k₀ : ℝ)
  have hϑ'_nonneg : 0 ≤ ϑ' := by
    have := Int.floor_le (ϑ / (2 * Real.pi))
    have hmul : (k₀ : ℝ) * (2 * Real.pi) ≤ ϑ := (le_div_iff₀ htwopi).mp this
    dsimp only [ϑ']
    linarith
  have hϑ'_le : ϑ' ≤ 2 * Real.pi := by
    have := Int.lt_floor_add_one (ϑ / (2 * Real.pi))
    have hmul : ϑ < ((k₀ : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ htwopi).mp this
    dsimp only [ϑ']
    linarith
  by_cases hle : ϑ' ≤ 2 * Real.pi - Real.pi / (2 ^ B : ℝ)
  · refine ⟨nearestDiscreteAngle B ϑ', nearestDiscreteAngle_mem B ϑ', k₀, ?_⟩
    have hring : nearestDiscreteAngle B ϑ' + 2 * Real.pi * (k₀ : ℝ) - ϑ =
        nearestDiscreteAngle B ϑ' - ϑ' := by
      dsimp only [ϑ']
      ring
    rw [hring]
    exact abs_nearestDiscreteAngle_sub_le_of_le B hϑ'_nonneg hle
  · push Not at hle
    refine ⟨0, zero_mem_discretePhasePoints B, k₀ + 1, ?_⟩
    have hring : (0 : ℝ) + 2 * Real.pi * ((k₀ + 1 : ℤ) : ℝ) - ϑ = 2 * Real.pi - ϑ' := by
      dsimp only [ϑ']
      push_cast
      ring
    rw [hring, abs_of_nonneg (sub_nonneg.mpr hϑ'_le)]
    linarith

/-- Complex exponential chordal distance is bounded above by angular separation. -/
theorem norm_exp_sub_exp_le_abs (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ |x - y| := by
  let t : ℝ := x - y
  have hfactor : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp ((y : ℂ) * Complex.I) * (Complex.exp ((t : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    dsimp only [t]
    push_cast
    ring
  rw [hfactor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hdecomp : Complex.exp ((t : ℂ) * Complex.I) - 1 =
      ((Real.cos t - 1 : ℝ) : ℂ) + ((Real.sin t : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I]
    push_cast
    ring
  have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin (t / 2)|) ^ 2 := by
    rw [hdecomp, Complex.sq_norm, Complex.normSq_add_mul_I]
    have hpyth := Real.cos_sq_add_sin_sq t
    have hpyth_half := Real.cos_sq_add_sin_sq (t / 2)
    have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h2
      linarith
    calc
      (Real.cos t - 1) ^ 2 + Real.sin t ^ 2
        = (Real.cos t ^ 2 + Real.sin t ^ 2) - 2 * Real.cos t + 1 := by ring
      _ = 2 - 2 * Real.cos t := by rw [hpyth]; ring
      _ = 4 * Real.sin (t / 2) ^ 2 := by rw [hcos]; ring
      _ = (2 * |Real.sin (t / 2)|) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
  have hnorm_eq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (t / 2)| := by
    nlinarith [norm_nonneg (Complex.exp ((t : ℂ) * Complex.I) - 1), abs_nonneg (Real.sin (t / 2))]
  rw [hnorm_eq]
  have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
  dsimp only [t] at hsin ⊢
  linarith

/-- Circle-metric nearest-point quantization of a phase angle `ϑ : ℝ` onto
`discretePhasePoints B`, minimizing chordal distance on the unit circle. -/
noncomputable def nearestCircleDiscreteAngle (B : ℕ) (ϑ : ℝ) : ℝ :=
  (Finset.exists_min_image (discretePhasePoints B)
    (fun φ ↦ ‖Complex.exp ((ϑ : ℂ) * Complex.I) - Complex.exp ((φ : ℂ) * Complex.I)‖)
    (discretePhasePoints_nonempty B)).choose

/-- Entrywise circle-metric quantization of a phase vector `θ : Fin N → ℝ` onto
`discretePhaseSet N B`. -/
noncomputable def nearestCircleDiscretePhase (N B : ℕ) (θ : Fin N → ℝ) : Fin N → ℝ :=
  fun n ↦ nearestCircleDiscreteAngle B (θ n)

/-- Pointwise evaluation of `nearestCircleDiscretePhase`. -/
@[simp, grind =]
lemma nearestCircleDiscretePhase_apply (N B : ℕ) (θ : Fin N → ℝ) (n : Fin N) :
    nearestCircleDiscretePhase N B θ n = nearestCircleDiscreteAngle B (θ n) := by
  rfl

/-- `nearestCircleDiscreteAngle B ϑ` always belongs to `discretePhasePoints B`. -/
theorem nearestCircleDiscreteAngle_mem (B : ℕ) (ϑ : ℝ) :
    nearestCircleDiscreteAngle B ϑ ∈ discretePhasePoints B :=
  (Finset.exists_min_image (discretePhasePoints B)
    (fun φ ↦ ‖Complex.exp ((ϑ : ℂ) * Complex.I) - Complex.exp ((φ : ℂ) * Complex.I)‖)
    (discretePhasePoints_nonempty B)).choose_spec.1

/-- `nearestCircleDiscretePhase N B θ` always belongs to `discretePhaseSet N B`. -/
theorem nearestCircleDiscretePhase_mem (N B : ℕ) (θ : Fin N → ℝ) :
    nearestCircleDiscretePhase N B θ ∈ discretePhaseSet N B :=
  mem_discretePhaseSet_iff.mpr fun n ↦ nearestCircleDiscreteAngle_mem B (θ n)

/-- For every `ϑ : ℝ`, `nearestCircleDiscreteAngle B ϑ` approximates `ϑ` on the unit circle
within `π / 2^B`. -/
theorem norm_exp_nearestCircleDiscreteAngle_sub_le (B : ℕ) (ϑ : ℝ) :
    ‖Complex.exp ((nearestCircleDiscreteAngle B ϑ : ℂ) * Complex.I) -
        Complex.exp ((ϑ : ℂ) * Complex.I)‖ ≤ Real.pi / (2 ^ B : ℝ) := by
  obtain ⟨φ, hφ, k, hk⟩ := exists_discretePhasePoint_wrap_abs_le B ϑ
  have hmin := (Finset.exists_min_image (discretePhasePoints B)
    (fun ψ ↦ ‖Complex.exp ((ϑ : ℂ) * Complex.I) - Complex.exp ((ψ : ℂ) * Complex.I)‖)
    (discretePhasePoints_nonempty B)).choose_spec.2 φ hφ
  change ‖Complex.exp ((ϑ : ℂ) * Complex.I) -
      Complex.exp ((nearestCircleDiscreteAngle B ϑ : ℂ) * Complex.I)‖ ≤
    ‖Complex.exp ((ϑ : ℂ) * Complex.I) - Complex.exp ((φ : ℂ) * Complex.I)‖ at hmin
  have hexp_per : Complex.exp ((φ : ℂ) * Complex.I) =
      Complex.exp (((φ + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) := by
    have harg : ((φ + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I =
        (φ : ℂ) * Complex.I + (k : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [norm_sub_rev]
  refine hmin.trans ?_
  rw [hexp_per, norm_sub_rev]
  exact (norm_exp_sub_exp_le_abs (φ + 2 * Real.pi * (k : ℝ)) ϑ).trans hk

/-- Every entry of `risPhaseMatrix (nearestCircleDiscretePhase N B θ)` lies within `π / 2^B` of
`risPhaseMatrix θ`. -/
theorem norm_risPhaseMatrix_nearestCircleDiscretePhase_sub_apply_le (N B : ℕ) (θ : Fin N → ℝ)
    (i j : Fin N) :
    ‖risPhaseMatrix (nearestCircleDiscretePhase N B θ) i j - risPhaseMatrix θ i j‖ ≤
      Real.pi / (2 ^ B : ℝ) := by
  simp only [risPhaseMatrix_apply]
  split_ifs with h
  · exact norm_exp_nearestCircleDiscreteAngle_sub_le B (θ i)
  · simp only [sub_self, norm_zero]
    exact div_nonneg Real.pi_pos.le (two_pow_real_pos B).le

/-- For every phase vector `θ : Fin N → ℝ`, there exists a discrete phase vector in
`discretePhaseSet N B` whose RIS phase matrix approximates `risPhaseMatrix θ` entrywise within
`π / 2^B`. -/
theorem exists_discretePhaseSet_risPhaseMatrix_entry_norm_le (N B : ℕ) (θ : Fin N → ℝ) :
    ∃ φ ∈ discretePhaseSet N B, ∀ i j : Fin N,
      ‖risPhaseMatrix φ i j - risPhaseMatrix θ i j‖ ≤ Real.pi / (2 ^ B : ℝ) :=
  ⟨nearestCircleDiscretePhase N B θ, nearestCircleDiscretePhase_mem N B θ,
    norm_risPhaseMatrix_nearestCircleDiscretePhase_sub_apply_le N B θ⟩

/-! ### Optimizer Equivalence, Attainment, and Bit-Width Monotonicity -/

/-- Maximizing `R_sum` on `S` is equivalent to minimizing `psoFitness R_sum` on `S`. -/
theorem isMaxOn_iff_isMinOn_psoFitness {N : ℕ} (R_sum : (Fin N → ℝ) → ℝ)
    (S : Set (Fin N → ℝ)) (θ_star : Fin N → ℝ) :
    IsMaxOn R_sum S θ_star ↔ IsMinOn (psoFitness R_sum) S θ_star := by
  simp only [IsMaxOn, IsMinOn, IsMaxFilter, IsMinFilter, Filter.eventually_principal,
    psoFitness_apply, neg_le_neg_iff]

/-- Every continuous sum-rate objective attains its global maximum on `continuousPhaseSet N`. -/
theorem exists_isMaxOn_continuousPhaseSet (N : ℕ) {R_sum : (Fin N → ℝ) → ℝ}
    (hcont : ContinuousOn R_sum (continuousPhaseSet N)) :
    ∃ θ_star ∈ continuousPhaseSet N, IsMaxOn R_sum (continuousPhaseSet N) θ_star :=
  (isCompact_continuousPhaseSet N).exists_isMaxOn (continuousPhaseSet_nonempty N) hcont

/-- Every sum-rate objective attains its global maximum on the finite discrete phase set
`discretePhaseSet N B`. -/
theorem exists_isMaxOn_discretePhaseSet (N B : ℕ) (R_sum : (Fin N → ℝ) → ℝ) :
    ∃ θ_star ∈ discretePhaseSet N B, IsMaxOn R_sum (discretePhaseSet N B) θ_star := by
  classical
  let S : Finset (Fin N → ℝ) := Fintype.piFinset fun _ : Fin N ↦ discretePhasePoints B
  have hS_coe : (S : Set (Fin N → ℝ)) = discretePhaseSet N B := by
    ext θ
    simp only [S, Finset.mem_coe, Fintype.mem_piFinset, mem_discretePhaseSet_iff]
  have hS_ne : S.Nonempty := by
    obtain ⟨θ₀, hθ₀⟩ := discretePhaseSet_nonempty N B
    exact ⟨θ₀, Finset.mem_coe.mp (hS_coe.symm ▸ hθ₀)⟩
  obtain ⟨θ_star, hθ_mem, hθ_max⟩ := Finset.exists_max_image S R_sum hS_ne
  refine ⟨θ_star, hS_coe ▸ Finset.mem_coe.mpr hθ_mem, fun θ hθ ↦ ?_⟩
  exact hθ_max θ (Finset.mem_coe.mp (hS_coe.symm ▸ hθ))

/-- Increasing the RIS phase-shift quantization bit-width `B₁ ≤ B₂` can only improve or preserve
the achievable sum rate over the discrete feasible set. -/
theorem isMaxOn_discretePhaseSet_le_of_le {N B₁ B₂ : ℕ} (hB : B₁ ≤ B₂)
    {R_sum : (Fin N → ℝ) → ℝ} {θ₁ θ₂ : Fin N → ℝ}
    (h1 : θ₁ ∈ discretePhaseSet N B₁) (h2 : IsMaxOn R_sum (discretePhaseSet N B₂) θ₂) :
    R_sum θ₁ ≤ R_sum θ₂ :=
  h2 (discretePhaseSet_mono hB h1)

/-- Any discrete `B`-bit RIS phase vector achieves sum rate at most the continuous global
maximum on `[0, 2π]^N`. -/
theorem isMaxOn_discretePhaseSet_le_continuousPhaseSet {N B : ℕ}
    {R_sum : (Fin N → ℝ) → ℝ} {θ_d θ_c : Fin N → ℝ}
    (hd : θ_d ∈ discretePhaseSet N B) (hc : IsMaxOn R_sum (continuousPhaseSet N) θ_c) :
    R_sum θ_d ≤ R_sum θ_c :=
  hc (discretePhaseSet_subset_continuousPhaseSet N B hd)

end Papers.arxiv_2103_08871

end
