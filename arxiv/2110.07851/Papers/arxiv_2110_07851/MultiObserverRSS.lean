module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew David Pearce, Armin Hatefi,
   "Multiple Observers Ranked Set Samples for Shrinkage Estimators", arXiv:2110.07851 (v1),
   https://arxiv.org/abs/2110.07851. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07851.CovarianceMoments
public import PaperLib.Statistics.Dependence.Correlation

import TauCeti.Data.Fin.Tuple.OrderStatistic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Multi-Observer Ranked Set Sampling (MRS and MMR) and Concomitant Moments

Formalizes balanced and median multi-observer ranked set sampling (MRS and MMR) from Pearce and
Hatefi (`arXiv:2110.07851v1`, Section 2 and Appendix Proof of Lemma 1):

## Main declarations

1. Discrete Perceived Size (DPS) tie model and rank matrix (`dpsBin`, `dpsTied`, `dpsRankMatrix`).
2. Observer weights (`observerWeights`, `observerWeightsFromCorr`, `combinedRankMatrix`).
3. MRS & MMR selection and sample construction (`selectHighestWeightUnit`, `mmrRankIndex`,
   `mrsDesignMatrix`, `mrsResponse`, `mmrDesignMatrix`, `mmrResponse`).
4. Concomitant `L²`, mean, and covariance laws (`selectedError`, `covMatrixVec_selectedError`).
5. Concrete `Fin 3` DPS tie and selection witness (`exists_fin3_dps_tie_witness`).
6. Deterministic tie-breaking concomitant selectors, measurability, independence lifting,
   concomitant error moments, and `Fin 3` selection witness (`argmaxFin`,
   `mrsConcomitantSelection`, `mmrConcomitantSelection`, `indepFun_mrsConcomitantSelection_prod`,
   `indepFun_mmrConcomitantSelection_prod`, `meanVec_mrsConcomitantError`,
   `covMatrixVec_mrsConcomitantError`, `meanVec_mmrConcomitantError`,
   `covMatrixVec_mmrConcomitantError`, `exists_fin3_concomitant_selection_witness`).

## Source correspondence

* `arXiv:2110.07851v1` (`shrinkage_oct5.tex`, `` and ``
  Appendix proof): DPS model (`\lfloor x / c \rfloor`), observer weight matrices `W^{[r]}_{k,j}`,
  combined weights `\eta_k` and `\bar{W}^{[r]}_j`, MRS/MMR selection rules, and concomitant
  moment identities.

## Formalization notes

See `Papers/arxiv_2110_07851/README.md` (`## Formalization Notes`) for modeling notes on the
Section 5 (`shrinkage_oct5.tex:826`) Dell--Clutter observer simulation formula.
-/

public section

namespace Papers.arxiv_2110_07851

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix

/-! ### 1. Discrete Perceived Size (DPS) Tie Model and Rank Matrix -/

/-- Discrete Perceived Size (DPS) bin index `⌊x / c⌋` for value `x` and bin width `c`. -/
noncomputable def dpsBin (c x : ℝ) : ℤ := ⌊x / c⌋

/-- Definitional unfolding of `dpsBin`. -/
theorem dpsBin_def (c x : ℝ) : dpsBin c x = ⌊x / c⌋ := by rfl

/-- Two unit measurements are DPS-tied at scale `c` when they share the same DPS bin. -/
def dpsTied (c x₁ x₂ : ℝ) : Prop := dpsBin c x₁ = dpsBin c x₂

/-- Definitional characterization of `dpsTied`. -/
theorem dpsTied_def (c x₁ x₂ : ℝ) : dpsTied c x₁ x₂ ↔ dpsBin c x₁ = dpsBin c x₂ := by rfl

/-- Reflexivity of `dpsTied`. -/
theorem dpsTied_refl (c x : ℝ) : dpsTied c x x := by rw [dpsTied_def]

/-- Symmetry of `dpsTied`. -/
theorem dpsTied_symm {c x₁ x₂ : ℝ} (h : dpsTied c x₁ x₂) : dpsTied c x₂ x₁ := h.symm

/-- Transitivity of `dpsTied`. -/
theorem dpsTied_trans {c x₁ x₂ x₃ : ℝ} (h₁ : dpsTied c x₁ x₂) (h₂ : dpsTied c x₂ x₃) :
    dpsTied c x₁ x₃ := h₁.trans h₂

/-- Binary DPS rank weight matrix of size `H × H`: entry `(l₁, l₂)` is `1` when unit `l₁`
can receive 0-indexed rank `l₂` accounting for DPS ties, and `0` otherwise. -/
noncomputable def dpsRankMatrix {H : ℕ} (c : ℝ) (r : Fin H → ℝ) : Matrix (Fin H) (Fin H) ℝ :=
  Matrix.of fun (l₁ l₂ : Fin H) ↦
    if #{m : Fin H | dpsBin c (r m) < dpsBin c (r l₁)} ≤ l₂.1 ∧
        l₂.1 < #{m : Fin H | dpsBin c (r m) ≤ dpsBin c (r l₁)}
    then 1 else 0

/-- Definitional unfolding of `dpsRankMatrix`. -/
theorem dpsRankMatrix_def {H : ℕ} (c : ℝ) (r : Fin H → ℝ) :
    dpsRankMatrix c r = Matrix.of fun (l₁ l₂ : Fin H) ↦
      if #{m : Fin H | dpsBin c (r m) < dpsBin c (r l₁)} ≤ l₂.1 ∧
          l₂.1 < #{m : Fin H | dpsBin c (r m) ≤ dpsBin c (r l₁)}
      then 1 else 0 := by rfl

/-- Entrywise evaluation of `dpsRankMatrix`. -/
@[simp]
theorem dpsRankMatrix_apply {H : ℕ} (c : ℝ) (r : Fin H → ℝ) (l₁ l₂ : Fin H) :
    dpsRankMatrix c r l₁ l₂ =
      if #{m : Fin H | dpsBin c (r m) < dpsBin c (r l₁)} ≤ l₂.1 ∧
          l₂.1 < #{m : Fin H | dpsBin c (r m) ≤ dpsBin c (r l₁)}
      then 1 else 0 := by rfl

/-- Every entry of `dpsRankMatrix` is nonnegative. -/
theorem dpsRankMatrix_nonneg {H : ℕ} (c : ℝ) (r : Fin H → ℝ) (l₁ l₂ : Fin H) :
    0 ≤ dpsRankMatrix c r l₁ l₂ := by rw [dpsRankMatrix_apply]; split_ifs <;> norm_num

/-- Every entry of `dpsRankMatrix` is at most `1`. -/
theorem dpsRankMatrix_le_one {H : ℕ} (c : ℝ) (r : Fin H → ℝ) (l₁ l₂ : Fin H) :
    dpsRankMatrix c r l₁ l₂ ≤ 1 := by rw [dpsRankMatrix_apply]; split_ifs <;> norm_num

/-- Every row of `dpsRankMatrix` contains at least one `1` entry. -/
theorem dpsRankMatrix_row_nonempty {H : ℕ} (c : ℝ) (r : Fin H → ℝ) (l₁ : Fin H) :
    ∃ l₂ : Fin H, dpsRankMatrix c r l₁ l₂ = 1 := by
  classical
  let sLt := Finset.univ.filter fun m : Fin H ↦ dpsBin c (r m) < dpsBin c (r l₁)
  let sLe := Finset.univ.filter fun m : Fin H ↦ dpsBin c (r m) ≤ dpsBin c (r l₁)
  have hlt : sLt.card < sLe.card := Finset.card_lt_card <| Finset.ssubset_iff_subset_ne.mpr
    ⟨fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ m, le_of_lt (Finset.mem_filter.mp hm).2⟩,
     fun heq ↦ by have hl₁ : l₁ ∈ sLe := by simp [sLe]
                  rw [← heq] at hl₁; simp [sLt] at hl₁⟩
  have hle : sLe.card ≤ H := by simpa [Fintype.card_fin] using Finset.card_le_univ sLe
  refine ⟨⟨sLt.card, lt_of_lt_of_le hlt hle⟩, ?_⟩
  rw [dpsRankMatrix_apply]; split_ifs with h
  · rfl
  · exact (h ⟨le_rfl, hlt⟩).elim

/-- Every column of `dpsRankMatrix` contains at least one `1` entry, witnessed by the `l₂`-th
order statistic of the DPS bins. -/
theorem dpsRankMatrix_col_nonempty {H : ℕ} (c : ℝ) (r : Fin H → ℝ) (l₂ : Fin H) :
    ∃ l₁ : Fin H, dpsRankMatrix c r l₁ l₂ = 1 := by
  let b : Fin H → ℤ := fun m ↦ dpsBin c (r m)
  let l₁ : Fin H := Tuple.sort b l₂
  have hord : TauCeti.orderStatistic l₂ b = b l₁ := TauCeti.orderStatistic_def l₂ b
  have h1 : #{m : Fin H | b m < b l₁} ≤ l₂.1 := by
    by_contra hnot
    have hlt' := (TauCeti.orderStatistic_lt_iff l₂ b (b l₁)).mpr (Nat.lt_of_not_ge hnot)
    rw [hord] at hlt'; exact lt_irrefl _ hlt'
  have h2 : l₂.1 < #{m : Fin H | b m ≤ b l₁} :=
    (TauCeti.orderStatistic_le_iff l₂ b (b l₁)).mp (le_of_eq hord)
  refine ⟨l₁, ?_⟩
  rw [dpsRankMatrix_apply]; split_ifs with h
  · rfl
  · exact (h ⟨h1, h2⟩).elim

/-- DPS-tied units have identical rows in `dpsRankMatrix`. -/
theorem dpsRankMatrix_tied_row_eq {H : ℕ} (c : ℝ) (r : Fin H → ℝ) {l₁ l₁' : Fin H}
    (h : dpsTied c (r l₁) (r l₁')) : dpsRankMatrix c r l₁ = dpsRankMatrix c r l₁' := by
  ext l₂; rw [dpsTied_def] at h; simp [dpsRankMatrix_apply, h]

/-- When all units fall in distinct DPS bins, each row of `dpsRankMatrix` has a unique `1`. -/
theorem dpsRankMatrix_existsUnique_of_injective {H : ℕ} (c : ℝ) {r : Fin H → ℝ}
    (hinj : Function.Injective fun m ↦ dpsBin c (r m)) (l₁ : Fin H) :
    ∃! l₂ : Fin H, dpsRankMatrix c r l₁ l₂ = 1 := by
  classical
  let sLt := Finset.univ.filter fun m : Fin H ↦ dpsBin c (r m) < dpsBin c (r l₁)
  let sLe := Finset.univ.filter fun m : Fin H ↦ dpsBin c (r m) ≤ dpsBin c (r l₁)
  have hsLe : sLe = insert l₁ sLt := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, sLe, sLt]
    exact ⟨fun hm ↦ (lt_or_eq_of_le hm).elim Or.inr (fun heq ↦ Or.inl (hinj heq)),
      fun hm ↦ hm.elim (fun heq ↦ heq ▸ le_rfl) le_of_lt⟩
  have hcard : sLe.card = sLt.card + 1 := by rw [hsLe, Finset.card_insert_of_notMem (by simp [sLt])]
  have hle : sLe.card ≤ H := by simpa [Fintype.card_fin] using Finset.card_le_univ sLe
  refine ⟨⟨sLt.card, by omega⟩, ?_, ?_⟩
  · dsimp only; rw [dpsRankMatrix_apply]; split_ifs with h
    · rfl
    · exact (h ⟨le_rfl, by change sLt.card < sLe.card; omega⟩).elim
  · intro l₂ hl₂; rw [dpsRankMatrix_apply] at hl₂; split_ifs at hl₂ with hcond
    · exact Fin.ext (Nat.le_antisymm
        (Nat.lt_succ_iff.mp (by simpa [sLe, hcard] using hcond.2)) hcond.1)
    · norm_num at hl₂

/-- When all units fall in distinct DPS bins, each row of `dpsRankMatrix` sums to `1`. -/
theorem dpsRankMatrix_row_sum_eq_one_of_injective {H : ℕ} (c : ℝ) {r : Fin H → ℝ}
    (hinj : Function.Injective fun m ↦ dpsBin c (r m)) (l₁ : Fin H) :
    ∑ l₂ : Fin H, dpsRankMatrix c r l₁ l₂ = 1 := by
  obtain ⟨l₂₀, hl₂₀, huniq⟩ := dpsRankMatrix_existsUnique_of_injective c hinj l₁
  rw [Finset.sum_eq_single l₂₀]
  · exact hl₂₀
  · intro l₂ _ hne; rw [dpsRankMatrix_apply]; split_ifs with hcond
    · exact (hne (huniq l₂ (by dsimp only; rw [dpsRankMatrix_apply]; simp [hcond]))).elim
    · rfl
  · intro hnot; exact (hnot (Finset.mem_univ l₂₀)).elim

/-! ### 2. Observer Correlation Weights and Combined Weight Matrix -/

/-- Normalized correlation weights `η_k = |ρ_k| / ∑ k', |ρ_{k'}|` for `K` observers. -/
noncomputable def observerWeights {K : ℕ} (ρ : Fin K → ℝ) : Fin K → ℝ :=
  fun k ↦ |ρ k| / ∑ k' : Fin K, |ρ k'|

/-- Definitional unfolding of `observerWeights`. -/
theorem observerWeights_def {K : ℕ} (ρ : Fin K → ℝ) :
    observerWeights ρ = fun k ↦ |ρ k| / ∑ k' : Fin K, |ρ k'| := by rfl

/-- Coordinate evaluation of `observerWeights`. -/
@[simp]
theorem observerWeights_apply {K : ℕ} (ρ : Fin K → ℝ) (k : Fin K) :
    observerWeights ρ k = |ρ k| / ∑ k' : Fin K, |ρ k'| := by rfl

/-- Every normalized observer weight is nonnegative. -/
theorem observerWeights_nonneg {K : ℕ} (ρ : Fin K → ℝ) (k : Fin K) :
    0 ≤ observerWeights ρ k := by rw [observerWeights_apply]; positivity

/-- Every normalized observer weight is at most `1`. -/
theorem observerWeights_le_one {K : ℕ} (ρ : Fin K → ℝ) (k : Fin K) :
    observerWeights ρ k ≤ 1 := by
  rw [observerWeights_apply]
  by_cases hsum : ∑ k' : Fin K, |ρ k'| = 0
  · simp [hsum]
  · have hpos : 0 < ∑ k' : Fin K, |ρ k'| :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Ne.symm hsum)
    rw [div_le_one hpos]
    exact Finset.single_le_sum (fun k' _ ↦ abs_nonneg (ρ k')) (Finset.mem_univ k)

/-- Normalized observer weights sum to `1` when at least one correlation is nonzero. -/
theorem sum_observerWeights_eq_one {K : ℕ} {ρ : Fin K → ℝ} (hρ : ∃ k, ρ k ≠ 0) :
    ∑ k : Fin K, observerWeights ρ k = 1 := by
  obtain ⟨k₀, hk₀⟩ := hρ
  have hpos : 0 < ∑ k' : Fin K, |ρ k'| := lt_of_lt_of_le (abs_pos.mpr hk₀)
    (Finset.single_le_sum (fun k' _ ↦ abs_nonneg (ρ k')) (Finset.mem_univ k₀))
  simp only [observerWeights_apply]; rw [← Finset.sum_div, div_self hpos.ne']

/-- Normalized observer weights computed from Pearson correlations `pearsonCorr (R k) y P`. -/
noncomputable def observerWeightsFromCorr {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (P : Measure Ω) (R : Fin K → Ω → ℝ) (y : Ω → ℝ) : Fin K → ℝ :=
  observerWeights fun k ↦ ProbabilityTheory.pearsonCorr (R k) y P

/-- Definitional unfolding of `observerWeightsFromCorr`. -/
theorem observerWeightsFromCorr_def {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (P : Measure Ω) (R : Fin K → Ω → ℝ) (y : Ω → ℝ) :
    observerWeightsFromCorr P R y =
      observerWeights fun k ↦ ProbabilityTheory.pearsonCorr (R k) y P := by rfl

/-- Weighted combination `∑ k, η k • W k` of `K` observer rank matrices. -/
noncomputable def combinedRankMatrix {H K : ℕ} (η : Fin K → ℝ)
    (W : Fin K → Matrix (Fin H) (Fin H) ℝ) : Matrix (Fin H) (Fin H) ℝ :=
  ∑ k : Fin K, η k • W k

/-- Definitional unfolding of `combinedRankMatrix`. -/
theorem combinedRankMatrix_def {H K : ℕ} (η : Fin K → ℝ)
    (W : Fin K → Matrix (Fin H) (Fin H) ℝ) :
    combinedRankMatrix η W = ∑ k : Fin K, η k • W k := by rfl

/-- Entrywise evaluation of `combinedRankMatrix`. -/
@[simp]
theorem combinedRankMatrix_apply {H K : ℕ} (η : Fin K → ℝ)
    (W : Fin K → Matrix (Fin H) (Fin H) ℝ) (l₁ l₂ : Fin H) :
    combinedRankMatrix η W l₁ l₂ = ∑ k : Fin K, η k * W k l₁ l₂ := by
  simp [combinedRankMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Combined rank matrix entries are nonnegative when weights and entries are nonnegative. -/
theorem combinedRankMatrix_nonneg {H K : ℕ} {η : Fin K → ℝ}
    {W : Fin K → Matrix (Fin H) (Fin H) ℝ} (hη : ∀ k, 0 ≤ η k)
    (hW : ∀ k l₁ l₂, 0 ≤ W k l₁ l₂) (l₁ l₂ : Fin H) :
    0 ≤ combinedRankMatrix η W l₁ l₂ := by
  rw [combinedRankMatrix_apply]; exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hη k) (hW k l₁ l₂)

/-- Combined rank matrix entries are at most `1` under convex weights and entries `≤ 1`. -/
theorem combinedRankMatrix_le_one {H K : ℕ} {η : Fin K → ℝ}
    {W : Fin K → Matrix (Fin H) (Fin H) ℝ} (hη : ∀ k, 0 ≤ η k)
    (hη_sum : ∑ k : Fin K, η k = 1) (hW : ∀ k l₁ l₂, W k l₁ l₂ ≤ 1) (l₁ l₂ : Fin H) :
    combinedRankMatrix η W l₁ l₂ ≤ 1 := by
  rw [combinedRankMatrix_apply, ← hη_sum]
  exact Finset.sum_le_sum fun k _ ↦ by simpa using mul_le_mul_of_nonneg_left (hW k l₁ l₂) (hη k)

/-! ### 3. MRS & MMR Selection and Sample Construction -/

/-- Unit index `l : Fin H` maximizing weight `Wbar l r` in column `r` of `Wbar`. -/
noncomputable def selectHighestWeightUnit {H : ℕ} [NeZero H]
    (Wbar : Matrix (Fin H) (Fin H) ℝ) (r : Fin H) : Fin H :=
  Classical.choose
    ((Finset.univ : Finset (Fin H)).exists_max_image (fun l ↦ Wbar l r) Finset.univ_nonempty)

/-- The selected unit achieves the maximum weight in column `r` of `Wbar`. -/
theorem selectHighestWeightUnit_le {H : ℕ} [NeZero H] (Wbar : Matrix (Fin H) (Fin H) ℝ)
    (r l : Fin H) : Wbar l r ≤ Wbar (selectHighestWeightUnit Wbar r) r :=
  (Classical.choose_spec
    ((Finset.univ : Finset (Fin H)).exists_max_image (fun l' ↦ Wbar l' r)
      Finset.univ_nonempty)).2 l (Finset.mem_univ l)

/-- Weight `Wbar (selectHighestWeightUnit Wbar r) r` of the unit selected in column `r`. -/
noncomputable def selectedRankWeight {H : ℕ} [NeZero H] (Wbar : Matrix (Fin H) (Fin H) ℝ)
    (r : Fin H) : ℝ := Wbar (selectHighestWeightUnit Wbar r) r

/-- Definitional unfolding of `selectedRankWeight`. -/
theorem selectedRankWeight_def {H : ℕ} [NeZero H] (Wbar : Matrix (Fin H) (Fin H) ℝ) (r : Fin H) :
    selectedRankWeight Wbar r = Wbar (selectHighestWeightUnit Wbar r) r := by rfl

/-- Nonnegativity of `selectedRankWeight` from entrywise nonnegativity of `Wbar`. -/
theorem selectedRankWeight_nonneg {H : ℕ} [NeZero H] {Wbar : Matrix (Fin H) (Fin H) ℝ}
    (hW : ∀ l₁ l₂, 0 ≤ Wbar l₁ l₂) (r : Fin H) : 0 ≤ selectedRankWeight Wbar r := hW _ _

/-- Upper bound `≤ 1` on `selectedRankWeight` from entrywise upper bound `≤ 1` on `Wbar`. -/
theorem selectedRankWeight_le_one {H : ℕ} [NeZero H] {Wbar : Matrix (Fin H) (Fin H) ℝ}
    (hW : ∀ l₁ l₂, Wbar l₁ l₂ ≤ 1) (r : Fin H) : selectedRankWeight Wbar r ≤ 1 := hW _ _

/-- 0-indexed median rank target for MMR: `H / 2` (1-indexed `(H + 1) / 2`) for odd `H`;
for even `H`, `H / 2 - 1` for the first `(n * H) / 2` observations and `H / 2` thereafter. -/
def mmrRankIndex (H n : ℕ) [NeZero H] (j : Fin n) (r : Fin H) : Fin H :=
  if H % 2 = 1 then ⟨H / 2, Nat.div_lt_self (NeZero.pos H) (by decide)⟩
  else if j.1 * H + r.1 < (n * H) / 2 then
    ⟨H / 2 - 1, lt_of_le_of_lt (Nat.sub_le _ _) (Nat.div_lt_self (NeZero.pos H) (by decide))⟩
  else ⟨H / 2, Nat.div_lt_self (NeZero.pos H) (by decide)⟩

/-- For odd set size `H`, `mmrRankIndex` has 0-indexed value `H / 2`. -/
theorem mmrRankIndex_odd_val {H n : ℕ} [NeZero H] (hH : Odd H) (j : Fin n) (r : Fin H) :
    (mmrRankIndex H n j r : ℕ) = H / 2 := by
  have hmod : H % 2 = 1 := Nat.odd_iff.mp hH; simp [mmrRankIndex, hmod]

/-- For even `H` in the first half of observations, `mmrRankIndex` has value `H / 2 - 1`. -/
theorem mmrRankIndex_even_val_lt {H n : ℕ} [NeZero H] (hH : Even H) {j : Fin n} {r : Fin H}
    (hlt : j.1 * H + r.1 < (n * H) / 2) : (mmrRankIndex H n j r : ℕ) = H / 2 - 1 := by
  have hmod : H % 2 ≠ 1 := by rw [Nat.even_iff.mp hH]; decide
  simp [mmrRankIndex, hmod, hlt]

/-- For even `H` in the second half of observations, `mmrRankIndex` has value `H / 2`. -/
theorem mmrRankIndex_even_val_ge {H n : ℕ} [NeZero H] (hH : Even H) {j : Fin n} {r : Fin H}
    (hge : (n * H) / 2 ≤ j.1 * H + r.1) : (mmrRankIndex H n j r : ℕ) = H / 2 := by
  have hmod : H % 2 ≠ 1 := by rw [Nat.even_iff.mp hH]; decide
  simp [mmrRankIndex, hmod, Nat.not_lt_of_ge hge]

/-- Design matrix extracted from pool `X_pool` via selector `sel : Fin n → Fin H → Fin H`. -/
def rssDesignMatrix {n H : ℕ} {κ : Type*} (X_pool : Fin n → Fin H → Fin H → κ → ℝ)
    (sel : Fin n → Fin H → Fin H) : Matrix (Fin n × Fin H) κ ℝ :=
  Matrix.of fun s p ↦ X_pool s.1 s.2 (sel s.1 s.2) p

/-- Entrywise evaluation of `rssDesignMatrix`. -/
@[simp]
theorem rssDesignMatrix_apply {n H : ℕ} {κ : Type*} (X_pool : Fin n → Fin H → Fin H → κ → ℝ)
    (sel : Fin n → Fin H → Fin H) (s : Fin n × Fin H) (p : κ) :
    rssDesignMatrix X_pool sel s p = X_pool s.1 s.2 (sel s.1 s.2) p := by rfl

/-- Response vector extracted from pool `y_pool` via selector `sel : Fin n → Fin H → Fin H`. -/
def rssResponse {n H : ℕ} (y_pool : Fin n → Fin H → Fin H → ℝ)
    (sel : Fin n → Fin H → Fin H) : (Fin n × Fin H) → ℝ :=
  fun s ↦ y_pool s.1 s.2 (sel s.1 s.2)

/-- Coordinate evaluation of `rssResponse`. -/
@[simp]
theorem rssResponse_apply {n H : ℕ} (y_pool : Fin n → Fin H → Fin H → ℝ)
    (sel : Fin n → Fin H → Fin H) (s : Fin n × Fin H) :
    rssResponse y_pool sel s = y_pool s.1 s.2 (sel s.1 s.2) := by rfl

/-- MRS unit selection rule: in set `r` of cycle `j`, select the unit maximizing column `r` of
the combined DPS weight matrix. -/
noncomputable def mrsSelection {n H K : ℕ} [NeZero H] (c : ℝ) (η : Fin K → ℝ)
    (R : Fin n → Fin H → Fin K → Fin H → ℝ) : Fin n → Fin H → Fin H :=
  fun j r ↦ selectHighestWeightUnit (combinedRankMatrix η fun k ↦ dpsRankMatrix c (R j r k)) r

/-- MRS design matrix constructed from predictor pool `X_pool` and observer rankings `R`. -/
noncomputable def mrsDesignMatrix {n H K : ℕ} {κ : Type*} [NeZero H] (c : ℝ) (η : Fin K → ℝ)
    (R : Fin n → Fin H → Fin K → Fin H → ℝ) (X_pool : Fin n → Fin H → Fin H → κ → ℝ) :
    Matrix (Fin n × Fin H) κ ℝ := rssDesignMatrix X_pool (mrsSelection c η R)

/-- Entrywise evaluation of `mrsDesignMatrix`. -/
@[simp]
theorem mrsDesignMatrix_apply {n H K : ℕ} {κ : Type*} [NeZero H] (c : ℝ) (η : Fin K → ℝ)
    (R : Fin n → Fin H → Fin K → Fin H → ℝ) (X_pool : Fin n → Fin H → Fin H → κ → ℝ)
    (s : Fin n × Fin H) (p : κ) :
    mrsDesignMatrix c η R X_pool s p = X_pool s.1 s.2 (mrsSelection c η R s.1 s.2) p := by rfl

/-- MRS response vector constructed from response pool `y_pool` and observer rankings `R`. -/
noncomputable def mrsResponse {n H K : ℕ} [NeZero H] (c : ℝ) (η : Fin K → ℝ)
    (R : Fin n → Fin H → Fin K → Fin H → ℝ) (y_pool : Fin n → Fin H → Fin H → ℝ) :
    (Fin n × Fin H) → ℝ := rssResponse y_pool (mrsSelection c η R)

/-- Coordinate evaluation of `mrsResponse`. -/
@[simp]
theorem mrsResponse_apply {n H K : ℕ} [NeZero H] (c : ℝ) (η : Fin K → ℝ)
    (R : Fin n → Fin H → Fin K → Fin H → ℝ) (y_pool : Fin n → Fin H → Fin H → ℝ)
    (s : Fin n × Fin H) :
    mrsResponse c η R y_pool s = y_pool s.1 s.2 (mrsSelection c η R s.1 s.2) := by rfl

/-- MMR unit selection rule: in set `r` of cycle `j`, select the unit maximizing median column
`mmrRankIndex H n j r` of the combined DPS weight matrix. -/
noncomputable def mmrSelection {n H K : ℕ} [NeZero H] (c : ℝ) (η : Fin K → ℝ)
    (R : Fin n → Fin H → Fin K → Fin H → ℝ) : Fin n → Fin H → Fin H :=
  fun j r ↦ selectHighestWeightUnit
    (combinedRankMatrix η fun k ↦ dpsRankMatrix c (R j r k)) (mmrRankIndex H n j r)

/-- MMR design matrix constructed from predictor pool `X_pool` and observer rankings `R`. -/
noncomputable def mmrDesignMatrix {n H K : ℕ} {κ : Type*} [NeZero H] (c : ℝ) (η : Fin K → ℝ)
    (R : Fin n → Fin H → Fin K → Fin H → ℝ) (X_pool : Fin n → Fin H → Fin H → κ → ℝ) :
    Matrix (Fin n × Fin H) κ ℝ := rssDesignMatrix X_pool (mmrSelection c η R)

/-- Entrywise evaluation of `mmrDesignMatrix`. -/
@[simp]
theorem mmrDesignMatrix_apply {n H K : ℕ} {κ : Type*} [NeZero H] (c : ℝ) (η : Fin K → ℝ)
    (R : Fin n → Fin H → Fin K → Fin H → ℝ) (X_pool : Fin n → Fin H → Fin H → κ → ℝ)
    (s : Fin n × Fin H) (p : κ) :
    mmrDesignMatrix c η R X_pool s p = X_pool s.1 s.2 (mmrSelection c η R s.1 s.2) p := by rfl

/-- MMR response vector constructed from response pool `y_pool` and observer rankings `R`. -/
noncomputable def mmrResponse {n H K : ℕ} [NeZero H] (c : ℝ) (η : Fin K → ℝ)
    (R : Fin n → Fin H → Fin K → Fin H → ℝ) (y_pool : Fin n → Fin H → Fin H → ℝ) :
    (Fin n × Fin H) → ℝ := rssResponse y_pool (mmrSelection c η R)

/-- Coordinate evaluation of `mmrResponse`. -/
@[simp]
theorem mmrResponse_apply {n H K : ℕ} [NeZero H] (c : ℝ) (η : Fin K → ℝ)
    (R : Fin n → Fin H → Fin K → Fin H → ℝ) (y_pool : Fin n → Fin H → Fin H → ℝ)
    (s : Fin n × Fin H) :
    mmrResponse c η R y_pool s = y_pool s.1 s.2 (mmrSelection c η R s.1 s.2) := by rfl

/-! ### 4. Concomitant Moment and Independence Theorem -/

/-- Selected error vector `ε_pool s (sel s ω) ω` for random unit selector `sel`. -/
def selectedError {Ω : Type*} {n H : ℕ} (sel : (Fin n × Fin H) → Ω → Fin H)
    (ε_pool : (Fin n × Fin H) → Fin H → Ω → ℝ) (ω : Ω) (s : Fin n × Fin H) : ℝ :=
  ε_pool s (sel s ω) ω

/-- Definitional unfolding of `selectedError`. -/
theorem selectedError_def {Ω : Type*} {n H : ℕ} (sel : (Fin n × Fin H) → Ω → Fin H)
    (ε_pool : (Fin n × Fin H) → Fin H → Ω → ℝ) :
    selectedError sel ε_pool = fun ω s ↦ ε_pool s (sel s ω) ω := by rfl

/-- Coordinate evaluation of `selectedError`. -/
@[simp]
theorem selectedError_apply {Ω : Type*} {n H : ℕ} (sel : (Fin n × Fin H) → Ω → Fin H)
    (ε_pool : (Fin n × Fin H) → Fin H → Ω → ℝ) (ω : Ω) (s : Fin n × Fin H) :
    selectedError sel ε_pool ω s = ε_pool s (sel s ω) ω := by rfl

private def selInd {Ω : Type*} {n H : ℕ} (sel : (Fin n × Fin H) → Ω → Fin H)
    (s : Fin n × Fin H) (l : Fin H) (ω : Ω) : ℝ := if sel s ω = l then 1 else 0

private lemma selInd_measurable {Ω : Type*} [MeasurableSpace Ω] {n H : ℕ}
    {sel : (Fin n × Fin H) → Ω → Fin H} (h_sel : ∀ s, Measurable (sel s))
    (s : Fin n × Fin H) (l : Fin H) : Measurable (selInd sel s l) :=
  Measurable.ite (MeasurableSet.preimage (measurableSet_singleton l) (h_sel s))
    measurable_const measurable_const

private lemma measurable_selInd_pi (n H : ℕ) (s : Fin n × Fin H) (l : Fin H) :
    Measurable (fun u : (Fin n × Fin H) → Fin H ↦ if u s = l then (1 : ℝ) else 0) :=
  Measurable.ite (MeasurableSet.preimage (measurableSet_singleton l) (measurable_pi_apply s))
    measurable_const measurable_const

private lemma measurable_selInd_mul_pi (n H : ℕ) (s₁ s₂ : Fin n × Fin H) (l₁ l₂ : Fin H) :
    Measurable (fun u : (Fin n × Fin H) → Fin H ↦
      (if u s₁ = l₁ then (1 : ℝ) else 0) * (if u s₂ = l₂ then (1 : ℝ) else 0)) :=
  (measurable_selInd_pi n H s₁ l₁).mul (measurable_selInd_pi n H s₂ l₂)

private lemma measurable_eval_pi (n H : ℕ) (s : Fin n × Fin H) (l : Fin H) :
    Measurable (fun v : (Fin n × Fin H) → Fin H → ℝ ↦ v s l) :=
  (measurable_pi_apply l).comp (measurable_pi_apply s)

private lemma measurable_eval_sq_pi (n H : ℕ) (s : Fin n × Fin H) (l : Fin H) :
    Measurable (fun v : (Fin n × Fin H) → Fin H → ℝ ↦ v s l ^ 2) :=
  (measurable_eval_pi n H s l).pow_const 2

private lemma measurable_eval_mul_pi (n H : ℕ) (s₁ s₂ : Fin n × Fin H) (l₁ l₂ : Fin H) :
    Measurable (fun v : (Fin n × Fin H) → Fin H → ℝ ↦ v s₁ l₁ * v s₂ l₂) :=
  (measurable_eval_pi n H s₁ l₁).mul (measurable_eval_pi n H s₂ l₂)

private lemma selInd_norm_le_one {Ω : Type*} {n H : ℕ} (sel : (Fin n × Fin H) → Ω → Fin H)
    (s : Fin n × Fin H) (l : Fin H) (ω : Ω) : ‖selInd sel s l ω‖ ≤ 1 := by
  rw [selInd, Real.norm_eq_abs]; split_ifs <;> norm_num

private lemma selInd_mul_memLp {Ω : Type*} [MeasurableSpace Ω] {n H : ℕ} {P : Measure Ω}
    {sel : (Fin n × Fin H) → Ω → Fin H} {ε_pool : (Fin n × Fin H) → Fin H → Ω → ℝ}
    (h_sel : ∀ s, Measurable (sel s)) (h_mem : ∀ s l, MemLp (ε_pool s l) 2 P)
    (s : Fin n × Fin H) (l : Fin H) :
    MemLp (fun ω ↦ selInd sel s l ω * ε_pool s l ω) 2 P := by
  refine (h_mem s l).mono
    ((selInd_measurable h_sel s l).aestronglyMeasurable.mul (h_mem s l).aestronglyMeasurable)
    (.of_forall fun ω ↦ ?_)
  rw [norm_mul]
  simpa using mul_le_mul_of_nonneg_right (selInd_norm_le_one sel s l ω) (norm_nonneg (_ : ℝ))

private lemma selectedError_eq_sum {Ω : Type*} {n H : ℕ} (sel : (Fin n × Fin H) → Ω → Fin H)
    (ε_pool : (Fin n × Fin H) → Fin H → Ω → ℝ) (ω : Ω) (s : Fin n × Fin H) :
    selectedError sel ε_pool ω s = ∑ l : Fin H, selInd sel s l ω * ε_pool s l ω := by
  simp [selectedError, selInd]

/-- Each coordinate of `selectedError` belongs to `L²(P)` whenever each pool error does and
each selector is measurable. -/
theorem memLp_selectedError {Ω : Type*} [MeasurableSpace Ω] {n H : ℕ} {P : Measure Ω}
    {sel : (Fin n × Fin H) → Ω → Fin H} {ε_pool : (Fin n × Fin H) → Fin H → Ω → ℝ}
    (h_sel_meas : ∀ s, Measurable (sel s)) (h_memLp : ∀ s l, MemLp (ε_pool s l) 2 P)
    (s : Fin n × Fin H) : MemLp (fun ω ↦ selectedError sel ε_pool ω s) 2 P := by
  rw [show (fun ω ↦ selectedError sel ε_pool ω s) =
      fun ω ↦ ∑ l : Fin H, selInd sel s l ω * ε_pool s l ω from
    funext fun ω ↦ selectedError_eq_sum sel ε_pool ω s]
  convert memLp_finsetSum' Finset.univ fun l _ ↦ selInd_mul_memLp h_sel_meas h_memLp s l using 1
  ext ω; simp

/-- Under independence between selector `sel` and zero-mean pool errors `ε_pool`, the selected
error vector has mean vector `0`. -/
theorem meanVec_selectedError {Ω : Type*} [MeasurableSpace Ω] {n H : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {sel : (Fin n × Fin H) → Ω → Fin H}
    {ε_pool : (Fin n × Fin H) → Fin H → Ω → ℝ} (h_sel_meas : ∀ s, Measurable (sel s))
    (h_indep_sel : (fun ω s ↦ sel s ω) ⟂ᵢ[P] (fun ω s l ↦ ε_pool s l ω))
    (h_memLp : ∀ s l, MemLp (ε_pool s l) 2 P) (h_mean : ∀ s l, ∫ ω, ε_pool s l ω ∂P = 0) :
    meanVec P (selectedError sel ε_pool) = 0 := by
  ext s; rw [meanVec_apply, Pi.zero_apply]
  rw [show (fun ω ↦ selectedError sel ε_pool ω s) =
      fun ω ↦ ∑ l : Fin H, selInd sel s l ω * ε_pool s l ω from
    funext fun ω ↦ selectedError_eq_sum sel ε_pool ω s,
    integral_finsetSum Finset.univ fun l _ ↦
      (selInd_mul_memLp h_sel_meas h_memLp s l).integrable one_le_two]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  have hind : selInd sel s l ⟂ᵢ[P] ε_pool s l :=
    h_indep_sel.comp (measurable_selInd_pi n H s l) (measurable_eval_pi n H s l)
  rw [hind.integral_fun_mul_eq_mul_integral
    (selInd_measurable h_sel_meas s l).aestronglyMeasurable
    (h_memLp s l).aestronglyMeasurable, h_mean s l, mul_zero]

/-- Under independence between `sel` and mutually independent pool errors `ε_pool` with mean `0`
and common variance `σ ^ 2`, the covariance matrix of `selectedError` is `(σ ^ 2) • 1`. -/
theorem covMatrixVec_selectedError {Ω : Type*} [MeasurableSpace Ω] {n H : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {sel : (Fin n × Fin H) → Ω → Fin H}
    {ε_pool : (Fin n × Fin H) → Fin H → Ω → ℝ} {σ : ℝ}
    (h_sel_meas : ∀ s, Measurable (sel s))
    (h_indep_sel : (fun ω s ↦ sel s ω) ⟂ᵢ[P] (fun ω s l ↦ ε_pool s l ω))
    (h_indep_eps : iIndepFun (fun p : (Fin n × Fin H) × Fin H ↦ ε_pool p.1 p.2) P)
    (h_memLp : ∀ s l, MemLp (ε_pool s l) 2 P)
    (h_mean : ∀ s l, ∫ ω, ε_pool s l ω ∂P = 0)
    (h_var : ∀ s l, Var[ε_pool s l; P] = σ ^ 2) :
    covMatrixVec P (selectedError sel ε_pool) =
      (σ ^ 2) • (1 : Matrix (Fin n × Fin H) (Fin n × Fin H) ℝ) := by
  have hMem := memLp_selectedError h_sel_meas h_memLp
  have hMean0 : ∀ s, ∫ ω, selectedError sel ε_pool ω s ∂P = 0 := fun s ↦ by
    simpa [meanVec_apply] using
      congrFun (meanVec_selectedError h_sel_meas h_indep_sel h_memLp h_mean) s
  ext s₁ s₂
  rw [covMatrixVec_apply hMem s₁ s₂, Matrix.smul_apply, smul_eq_mul,
    covariance_eq_sub (hMem s₁) (hMem s₂), hMean0 s₁, hMean0 s₂, mul_zero, sub_zero]
  by_cases hs : s₁ = s₂
  · subst hs; simp only [Matrix.one_apply_eq, mul_one]
    have hsq : (fun ω ↦ selectedError sel ε_pool ω s₁ * selectedError sel ε_pool ω s₁) =
        fun ω ↦ ∑ l : Fin H, selInd sel s₁ l ω * (ε_pool s₁ l ω ^ 2) := by
      ext ω; simp [selectedError, selInd, sq]
    have hint_term : ∀ l : Fin H,
        Integrable (fun ω ↦ selInd sel s₁ l ω * (ε_pool s₁ l ω ^ 2)) P := fun l ↦ by
      have hmul : Integrable (fun ω ↦ ε_pool s₁ l ω * ε_pool s₁ l ω) P :=
        (h_memLp s₁ l).integrable_mul (h_memLp s₁ l)
      exact (by simpa only [sq] using hmul : Integrable (fun ω ↦ ε_pool s₁ l ω ^ 2) P).bdd_mul
        (selInd_measurable h_sel_meas s₁ l).aestronglyMeasurable
        (.of_forall (selInd_norm_le_one sel s₁ l))
    change ∫ ω, selectedError sel ε_pool ω s₁ * selectedError sel ε_pool ω s₁ ∂P = σ ^ 2
    rw [hsq, integral_finsetSum Finset.univ fun l _ ↦ hint_term l]
    have hterm_eq : ∀ l : Fin H, ∫ ω, selInd sel s₁ l ω * (ε_pool s₁ l ω ^ 2) ∂P =
        (∫ ω, selInd sel s₁ l ω ∂P) * σ ^ 2 := fun l ↦ by
      have hind : selInd sel s₁ l ⟂ᵢ[P] (fun ω ↦ ε_pool s₁ l ω ^ 2) :=
        h_indep_sel.comp (measurable_selInd_pi n H s₁ l) (measurable_eval_sq_pi n H s₁ l)
      have hsq_val : ∫ ω, ε_pool s₁ l ω ^ 2 ∂P = σ ^ 2 := by
        have hv := variance_eq_sub (h_memLp s₁ l)
        rw [h_var s₁ l, h_mean s₁ l] at hv; simpa [Pi.pow_apply] using hv.symm
      rw [hind.integral_fun_mul_eq_mul_integral
        (selInd_measurable h_sel_meas s₁ l).aestronglyMeasurable
        ((h_memLp s₁ l).aestronglyMeasurable.pow 2), hsq_val]
    have hint_ind : ∀ l : Fin H, Integrable (selInd sel s₁ l) P := fun l ↦ by
      simpa using (integrable_const (1 : ℝ)).bdd_mul
        (selInd_measurable h_sel_meas s₁ l).aestronglyMeasurable
        (.of_forall (selInd_norm_le_one sel s₁ l))
    simp_rw [hterm_eq]
    rw [← Finset.sum_mul, ← integral_finsetSum Finset.univ fun l _ ↦ hint_ind l, show
      (fun ω ↦ ∑ l : Fin H, selInd sel s₁ l ω) = fun _ ↦ (1 : ℝ) from by ext ω; simp [selInd]]
    simp
  · simp only [Matrix.one_apply_ne hs, mul_zero]
    have hprod : (fun ω ↦ selectedError sel ε_pool ω s₁ * selectedError sel ε_pool ω s₂) =
        fun ω ↦ ∑ l₁ : Fin H, ∑ l₂ : Fin H,
          (selInd sel s₁ l₁ ω * selInd sel s₂ l₂ ω) * (ε_pool s₁ l₁ ω * ε_pool s₂ l₂ ω) := by
      ext ω; rw [selectedError_eq_sum sel ε_pool ω s₁, selectedError_eq_sum sel ε_pool ω s₂,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun l₁ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l₂ _ ↦ by ring
    have hint_inner : ∀ l₁ l₂ : Fin H, Integrable (fun ω ↦
        (selInd sel s₁ l₁ ω * selInd sel s₂ l₂ ω) * (ε_pool s₁ l₁ ω * ε_pool s₂ l₂ ω)) P :=
      fun l₁ l₂ ↦ ((h_memLp s₁ l₁).integrable_mul (h_memLp s₂ l₂)).bdd_mul
        ((selInd_measurable h_sel_meas s₁ l₁).mul
          (selInd_measurable h_sel_meas s₂ l₂)).aestronglyMeasurable (.of_forall fun ω ↦ by
            rw [norm_mul]; simpa using mul_le_mul (selInd_norm_le_one sel s₁ l₁ ω)
              (selInd_norm_le_one sel s₂ l₂ ω) (norm_nonneg _) zero_le_one)
    change ∫ ω, selectedError sel ε_pool ω s₁ * selectedError sel ε_pool ω s₂ ∂P = 0
    rw [hprod, integral_finsetSum Finset.univ fun l₁ _ ↦
      integrable_finsetSum Finset.univ fun l₂ _ ↦ hint_inner l₁ l₂]
    refine Finset.sum_eq_zero fun l₁ _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun l₂ _ ↦ hint_inner l₁ l₂]
    refine Finset.sum_eq_zero fun l₂ _ ↦ ?_
    have hind1 : (fun ω ↦ selInd sel s₁ l₁ ω * selInd sel s₂ l₂ ω) ⟂ᵢ[P]
        (fun ω ↦ ε_pool s₁ l₁ ω * ε_pool s₂ l₂ ω) :=
      h_indep_sel.comp (measurable_selInd_mul_pi n H s₁ s₂ l₁ l₂)
        (measurable_eval_mul_pi n H s₁ s₂ l₁ l₂)
    have hε0 : ∫ ω, ε_pool s₁ l₁ ω * ε_pool s₂ l₂ ω ∂P = 0 := by
      rw [(h_indep_eps.indepFun (i := (s₁, l₁)) (j := (s₂, l₂))
          (fun heq ↦ hs (congrArg Prod.fst heq))).integral_fun_mul_eq_mul_integral
        (h_memLp s₁ l₁).aestronglyMeasurable (h_memLp s₂ l₂).aestronglyMeasurable,
        h_mean s₁ l₁, h_mean s₂ l₂, mul_zero]
    rw [hind1.integral_fun_mul_eq_mul_integral
      ((selInd_measurable h_sel_meas s₁ l₁).mul
        (selInd_measurable h_sel_meas s₂ l₂)).aestronglyMeasurable
      ((h_memLp s₁ l₁).aestronglyMeasurable.mul (h_memLp s₂ l₂).aestronglyMeasurable),
      hε0, mul_zero]

/-- Conditional expectation identity for the selected response model
`y_mrs = X_mrs *ᵥ β + selectedError sel ε_pool`. -/
theorem meanVec_rssResponse_of_selectedError {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {n H : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {sel : (Fin n × Fin H) → Ω → Fin H} {ε_pool : (Fin n × Fin H) → Fin H → Ω → ℝ}
    {X_mrs : Matrix (Fin n × Fin H) κ ℝ} {β : κ → ℝ} {y_mrs : Ω → (Fin n × Fin H) → ℝ}
    (h_model : ∀ ω s, y_mrs ω s = (X_mrs *ᵥ β) s + selectedError sel ε_pool ω s)
    (h_sel_meas : ∀ s, Measurable (sel s))
    (h_indep_sel : (fun ω s ↦ sel s ω) ⟂ᵢ[P] (fun ω s l ↦ ε_pool s l ω))
    (h_memLp : ∀ s l, MemLp (ε_pool s l) 2 P) (h_mean : ∀ s l, ∫ ω, ε_pool s l ω ∂P = 0) :
    meanVec P y_mrs = X_mrs *ᵥ β := by
  have hy : y_mrs = fun ω ↦ X_mrs *ᵥ β + selectedError sel ε_pool ω :=
    funext fun ω ↦ funext fun s ↦ h_model ω s
  rw [hy, meanVec_const_add
      (fun s ↦ (memLp_selectedError h_sel_meas h_memLp s).integrable one_le_two) (X_mrs *ᵥ β),
    meanVec_selectedError h_sel_meas h_indep_sel h_memLp h_mean, add_zero]

/-- Conditional covariance identity for the selected response model
`y_mrs = X_mrs *ᵥ β + selectedError sel ε_pool`. -/
theorem covMatrixVec_rssResponse_of_selectedError {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {n H : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {sel : (Fin n × Fin H) → Ω → Fin H} {ε_pool : (Fin n × Fin H) → Fin H → Ω → ℝ} {σ : ℝ}
    {X_mrs : Matrix (Fin n × Fin H) κ ℝ} {β : κ → ℝ} {y_mrs : Ω → (Fin n × Fin H) → ℝ}
    (h_model : ∀ ω s, y_mrs ω s = (X_mrs *ᵥ β) s + selectedError sel ε_pool ω s)
    (h_sel_meas : ∀ s, Measurable (sel s))
    (h_indep_sel : (fun ω s ↦ sel s ω) ⟂ᵢ[P] (fun ω s l ↦ ε_pool s l ω))
    (h_indep_eps : iIndepFun (fun p : (Fin n × Fin H) × Fin H ↦ ε_pool p.1 p.2) P)
    (h_memLp : ∀ s l, MemLp (ε_pool s l) 2 P)
    (h_mean : ∀ s l, ∫ ω, ε_pool s l ω ∂P = 0)
    (h_var : ∀ s l, Var[ε_pool s l; P] = σ ^ 2) :
    covMatrixVec P y_mrs = (σ ^ 2) • (1 : Matrix (Fin n × Fin H) (Fin n × Fin H) ℝ) := by
  have hy : y_mrs = fun ω ↦ X_mrs *ᵥ β + selectedError sel ε_pool ω :=
    funext fun ω ↦ funext fun s ↦ h_model ω s
  rw [hy, covMatrixVec_const_add (memLp_selectedError h_sel_meas h_memLp) (X_mrs *ᵥ β),
    covMatrixVec_selectedError h_sel_meas h_indep_sel h_indep_eps h_memLp h_mean h_var]

/-! ### 5. Concrete DPS and Selection Witness -/

/-- Concrete `Fin 3` DPS witness with `c = 1` and values `![0.2, 0.7, 2.3]` (bins `0, 0, 2`):
units `0` and `1` tie, `dpsRankMatrix` evaluates to `Matrix.of ![![1, 1, 0], ![1, 1, 0],
![0, 0, 1]]`, column `2` selects unit `2`, and every column attains maximum rank weight `1`. -/
theorem exists_fin3_dps_tie_witness :
    ∃ r : Fin 3 → ℝ, r = ![0.2, 0.7, 2.3] ∧ dpsTied 1 (r 0) (r 1) ∧
      dpsRankMatrix 1 r = Matrix.of ![![1, 1, 0], ![1, 1, 0], ![0, 0, 1]] ∧
      selectHighestWeightUnit (dpsRankMatrix 1 r) 2 = 2 ∧
      ∀ k : Fin 3, selectedRankWeight (dpsRankMatrix 1 r) k = 1 := by
  let r : Fin 3 → ℝ := ![0.2, 0.7, 2.3]
  have hbins : ∀ m : Fin 3, dpsBin 1 (r m) = ![0, 0, 2] m := fun m ↦ by
    fin_cases m <;> (rw [dpsBin_def]; dsimp [r]; norm_num)
  have hmat : dpsRankMatrix 1 r = Matrix.of ![![1, 1, 0], ![1, 1, 0], ![0, 0, 1]] := by
    ext l₁ l₂; rw [dpsRankMatrix_apply]; simp only [hbins]
    fin_cases l₁ <;> fin_cases l₂ <;>
      · simp only [Finset.card_filter, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply]
        norm_num
  have hsel2 : selectHighestWeightUnit (dpsRankMatrix 1 r) 2 = 2 := by
    have hle := selectHighestWeightUnit_le (dpsRankMatrix 1 r) 2 2; rw [hmat] at hle
    generalize hu : selectHighestWeightUnit (dpsRankMatrix 1 r) 2 = u at hle ⊢
    fin_cases u <;> simp_all <;> norm_num at hle
  have hweight : ∀ k : Fin 3, selectedRankWeight (dpsRankMatrix 1 r) k = 1 := fun k ↦ by
    refine le_antisymm (dpsRankMatrix_le_one 1 r _ k) ?_
    fin_cases k
    · exact le_trans (by rw [hmat]; norm_num) (selectHighestWeightUnit_le _ 0 0)
    · exact le_trans (by rw [hmat]; norm_num) (selectHighestWeightUnit_le _ 1 0)
    · exact le_trans (by rw [hmat]; norm_num) (selectHighestWeightUnit_le _ 2 2)
  exact ⟨r, rfl, by rw [dpsTied_def, hbins 0, hbins 1]; rfl, hmat, hsel2, hweight⟩

/-! ### 6. Measurable Concomitant Selectors and Covariance Laws -/

/-- The Discrete Perceived Size bin index `dpsBin c (r ω)` is measurable whenever `r` is
measurable. -/
theorem measurable_dpsBin {Ω : Type*} [MeasurableSpace Ω] (c : ℝ) {r : Ω → ℝ}
    (hr : Measurable r) : Measurable (fun ω ↦ dpsBin c (r ω)) :=
  Measurable.floor (hr.div_const c)

/-- Entry `(l₁, l₂)` of the DPS rank matrix `dpsRankMatrix c (r ω)` is measurable whenever each
coordinate `r · l` is measurable. -/
theorem measurable_dpsRankMatrix {Ω : Type*} [MeasurableSpace Ω] {H : ℕ} (c : ℝ)
    {r : Ω → Fin H → ℝ} (hr : ∀ l, Measurable (r · l)) (l₁ l₂ : Fin H) :
    Measurable (fun ω ↦ dpsRankMatrix c (r ω) l₁ l₂) := by
  classical
  have hbin : ∀ m : Fin H, Measurable (fun ω ↦ dpsBin c (r ω m)) :=
    fun m ↦ measurable_dpsBin c (hr m)
  have hlt_ind : ∀ m : Fin H,
      Measurable (fun ω ↦ if dpsBin c (r ω m) < dpsBin c (r ω l₁) then (1 : ℕ) else 0) :=
    fun m ↦ Measurable.ite (measurableSet_lt (hbin m) (hbin l₁)) measurable_const measurable_const
  have hle_ind : ∀ m : Fin H,
      Measurable (fun ω ↦ if dpsBin c (r ω m) ≤ dpsBin c (r ω l₁) then (1 : ℕ) else 0) :=
    fun m ↦ Measurable.ite (measurableSet_le (hbin m) (hbin l₁)) measurable_const measurable_const
  have hcard_lt : Measurable
      (fun ω ↦ #{m : Fin H | dpsBin c (r ω m) < dpsBin c (r ω l₁)}) := by
    simpa only [Finset.card_filter] using
      Finset.measurable_sum Finset.univ fun m _ ↦ hlt_ind m
  have hcard_le : Measurable
      (fun ω ↦ #{m : Fin H | dpsBin c (r ω m) ≤ dpsBin c (r ω l₁)}) := by
    simpa only [Finset.card_filter] using
      Finset.measurable_sum Finset.univ fun m _ ↦ hle_ind m
  exact Measurable.ite
    ((measurableSet_le hcard_lt measurable_const).inter
      (measurableSet_lt measurable_const hcard_le))
    measurable_const measurable_const

/-- Entry `(l₁, l₂)` of `combinedRankMatrix η (W ω)` is measurable whenever each observer
matrix entry `W ω k l₁ l₂` is measurable. -/
theorem measurable_combinedRankMatrix {Ω : Type*} [MeasurableSpace Ω] {H K : ℕ}
    (η : Fin K → ℝ) {W : Ω → Fin K → Matrix (Fin H) (Fin H) ℝ}
    (hW : ∀ k l₁ l₂, Measurable (fun ω ↦ W ω k l₁ l₂)) (l₁ l₂ : Fin H) :
    Measurable (fun ω ↦ combinedRankMatrix η (W ω) l₁ l₂) := by
  simp only [combinedRankMatrix_apply]
  exact Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul (hW k l₁ l₂)

private lemma exists_argmaxFin_nat {H : ℕ} [NeZero H] (w : Fin H → ℝ) :
    ∃ k : ℕ, ∃ hk : k < H, ∀ l : Fin H, w l ≤ w ⟨k, hk⟩ := by
  obtain ⟨l₀, _, hl₀⟩ :=
    (Finset.univ : Finset (Fin H)).exists_max_image w Finset.univ_nonempty
  exact ⟨l₀.1, l₀.2, fun l ↦ hl₀ l (Finset.mem_univ l)⟩

/-- Deterministic tie-breaking maximizer on `Fin H`: returns the least index `l : Fin H`
attaining the maximum value of `w`. -/
noncomputable def argmaxFin {H : ℕ} [NeZero H] (w : Fin H → ℝ) : Fin H :=
  ⟨Nat.find (exists_argmaxFin_nat w), (Nat.find_spec (exists_argmaxFin_nat w)).1⟩

/-- Every coordinate `w l` is bounded above by `w (argmaxFin w)`. -/
theorem argmaxFin_le {H : ℕ} [NeZero H] (w : Fin H → ℝ) (l : Fin H) :
    w l ≤ w (argmaxFin w) :=
  (Nat.find_spec (exists_argmaxFin_nat w)).2 l

/-- Any index strictly smaller than `argmaxFin w` has strictly smaller weight. -/
theorem argmaxFin_lt_of_lt {H : ℕ} [NeZero H] (w : Fin H → ℝ) {l : Fin H}
    (hlt : l < argmaxFin w) : w l < w (argmaxFin w) := by
  by_contra hnot
  have hle : ∀ l' : Fin H, w l' ≤ w l :=
    fun l' ↦ le_trans (argmaxFin_le w l') (not_lt.mp hnot)
  have hmin : Nat.find (exists_argmaxFin_nat w) ≤ l.1 :=
    Nat.find_min' (exists_argmaxFin_nat w) ⟨l.2, hle⟩
  exact not_lt_of_ge hmin hlt

/-- Characterization of `argmaxFin w = l`: `l` maximizes `w` and strictly dominates all smaller
indices. -/
theorem argmaxFin_eq_iff {H : ℕ} [NeZero H] (w : Fin H → ℝ) (l : Fin H) :
    argmaxFin w = l ↔ (∀ l' : Fin H, w l' ≤ w l) ∧ (∀ l' : Fin H, l' < l → w l' < w l) := by
  refine ⟨fun h ↦ h ▸ ⟨argmaxFin_le w, fun _ hlt ↦ argmaxFin_lt_of_lt w hlt⟩, ?_⟩
  rintro ⟨hmax, hstrict⟩
  have heq_val : w (argmaxFin w) = w l := le_antisymm (hmax _) (argmaxFin_le w l)
  rcases lt_trichotomy (argmaxFin w) l with hlt | heq | hgt
  · exact (lt_irrefl _ (heq_val ▸ hstrict _ hlt)).elim
  · exact heq
  · exact (lt_irrefl _ (heq_val ▸ argmaxFin_lt_of_lt w hgt)).elim

/-- The deterministic tie-breaking maximizer `ω ↦ argmaxFin (w ω)` is measurable whenever each
coordinate `w · l` is measurable. -/
theorem measurable_argmaxFin {Ω : Type*} [MeasurableSpace Ω] {H : ℕ} [NeZero H]
    {w : Ω → Fin H → ℝ} (hw : ∀ l, Measurable (w · l)) :
    Measurable (fun ω ↦ argmaxFin (w ω)) := by
  intro s _
  have hs : (fun ω ↦ argmaxFin (w ω)) ⁻¹' s =
      ⋃ l ∈ s, (fun ω ↦ argmaxFin (w ω)) ⁻¹' {l} := by
    ext ω; simp
  rw [hs]
  refine MeasurableSet.biUnion (Set.to_countable s) fun l _ ↦ ?_
  have hpre : (fun ω ↦ argmaxFin (w ω)) ⁻¹' {l} =
      (⋂ l' : Fin H, {ω | w ω l' ≤ w ω l}) ∩
        (⋂ l' : Fin H, ⋂ (_ : l' < l), {ω | w ω l' < w ω l}) := by
    ext ω
    simp [argmaxFin_eq_iff]
  rw [hpre]
  exact (MeasurableSet.iInter fun l' ↦ measurableSet_le (hw l') (hw l)).inter
    (MeasurableSet.iInter fun l' ↦ MeasurableSet.iInter fun _ ↦ measurableSet_lt (hw l') (hw l))

/-- Deterministic tie-breaking MRS unit selection rule: in set `r` of cycle `j`, selects the
smallest unit index maximizing column `r` of the combined DPS weight matrix. -/
noncomputable def mrsConcomitantSelection {n H K : ℕ} [NeZero H] (c : ℝ) (η : Fin K → ℝ)
    (R : Fin n → Fin H → Fin K → Fin H → ℝ) : Fin n → Fin H → Fin H :=
  fun j r ↦ argmaxFin fun l ↦
    combinedRankMatrix η (fun k ↦ dpsRankMatrix c (R j r k)) l r

/-- Definitional unfolding of `mrsConcomitantSelection`. -/
theorem mrsConcomitantSelection_def {n H K : ℕ} [NeZero H] (c : ℝ) (η : Fin K → ℝ)
    (R : Fin n → Fin H → Fin K → Fin H → ℝ) :
    mrsConcomitantSelection c η R = fun j r ↦
      argmaxFin fun l ↦ combinedRankMatrix η (fun k ↦ dpsRankMatrix c (R j r k)) l r := by
  rfl

/-- Coordinate evaluation of `mrsConcomitantSelection`. -/
@[simp]
theorem mrsConcomitantSelection_apply {n H K : ℕ} [NeZero H] (c : ℝ) (η : Fin K → ℝ)
    (R : Fin n → Fin H → Fin K → Fin H → ℝ) (j : Fin n) (r : Fin H) :
    mrsConcomitantSelection c η R j r =
      argmaxFin fun l ↦ combinedRankMatrix η (fun k ↦ dpsRankMatrix c (R j r k)) l r := by
  rfl

/-- `mrsConcomitantSelection` attains the same maximum combined rank weight as `mrsSelection`. -/
theorem combinedRankMatrix_mrsConcomitantSelection_eq {n H K : ℕ} [NeZero H] (c : ℝ)
    (η : Fin K → ℝ) (R : Fin n → Fin H → Fin K → Fin H → ℝ) (j : Fin n) (r : Fin H) :
    combinedRankMatrix η (fun k ↦ dpsRankMatrix c (R j r k))
        (mrsConcomitantSelection c η R j r) r =
      selectedRankWeight (combinedRankMatrix η fun k ↦ dpsRankMatrix c (R j r k)) r := by
  let W := combinedRankMatrix η fun k ↦ dpsRankMatrix c (R j r k)
  exact le_antisymm
    (selectHighestWeightUnit_le W r (mrsConcomitantSelection c η R j r))
    (argmaxFin_le (fun l ↦ W l r) (selectHighestWeightUnit W r))

/-- Whenever column `r` of the combined DPS weight matrix has a unique maximizer,
`mrsConcomitantSelection` coincides with `mrsSelection`. -/
theorem mrsConcomitantSelection_eq_mrsSelection_of_unique {n H K : ℕ} [NeZero H] (c : ℝ)
    (η : Fin K → ℝ) (R : Fin n → Fin H → Fin K → Fin H → ℝ) (j : Fin n) (r : Fin H)
    (huniq : ∀ l₁ l₂ : Fin H,
      (∀ l, combinedRankMatrix η (fun k ↦ dpsRankMatrix c (R j r k)) l r ≤
        combinedRankMatrix η (fun k ↦ dpsRankMatrix c (R j r k)) l₁ r) →
      (∀ l, combinedRankMatrix η (fun k ↦ dpsRankMatrix c (R j r k)) l r ≤
        combinedRankMatrix η (fun k ↦ dpsRankMatrix c (R j r k)) l₂ r) →
      l₁ = l₂) :
    mrsConcomitantSelection c η R j r = mrsSelection c η R j r :=
  huniq _ _ (argmaxFin_le _) (selectHighestWeightUnit_le _ r)

/-- Deterministic tie-breaking MMR unit selection rule: in set `r` of cycle `j`, selects the
smallest unit index maximizing median column `mmrRankIndex H n j r` of the combined DPS weight
matrix. -/
noncomputable def mmrConcomitantSelection {n H K : ℕ} [NeZero H] (c : ℝ) (η : Fin K → ℝ)
    (R : Fin n → Fin H → Fin K → Fin H → ℝ) : Fin n → Fin H → Fin H :=
  fun j r ↦ argmaxFin fun l ↦
    combinedRankMatrix η (fun k ↦ dpsRankMatrix c (R j r k)) l (mmrRankIndex H n j r)

/-- Definitional unfolding of `mmrConcomitantSelection`. -/
theorem mmrConcomitantSelection_def {n H K : ℕ} [NeZero H] (c : ℝ) (η : Fin K → ℝ)
    (R : Fin n → Fin H → Fin K → Fin H → ℝ) :
    mmrConcomitantSelection c η R = fun j r ↦
      argmaxFin fun l ↦
        combinedRankMatrix η (fun k ↦ dpsRankMatrix c (R j r k)) l (mmrRankIndex H n j r) := by
  rfl

/-- Coordinate evaluation of `mmrConcomitantSelection`. -/
@[simp]
theorem mmrConcomitantSelection_apply {n H K : ℕ} [NeZero H] (c : ℝ) (η : Fin K → ℝ)
    (R : Fin n → Fin H → Fin K → Fin H → ℝ) (j : Fin n) (r : Fin H) :
    mmrConcomitantSelection c η R j r =
      argmaxFin fun l ↦
        combinedRankMatrix η (fun k ↦ dpsRankMatrix c (R j r k)) l (mmrRankIndex H n j r) := by
  rfl

/-- `mmrConcomitantSelection` attains the same maximum combined rank weight as `mmrSelection`. -/
theorem combinedRankMatrix_mmrConcomitantSelection_eq {n H K : ℕ} [NeZero H] (c : ℝ)
    (η : Fin K → ℝ) (R : Fin n → Fin H → Fin K → Fin H → ℝ) (j : Fin n) (r : Fin H) :
    combinedRankMatrix η (fun k ↦ dpsRankMatrix c (R j r k))
        (mmrConcomitantSelection c η R j r) (mmrRankIndex H n j r) =
      selectedRankWeight (combinedRankMatrix η fun k ↦ dpsRankMatrix c (R j r k))
        (mmrRankIndex H n j r) := by
  let W := combinedRankMatrix η fun k ↦ dpsRankMatrix c (R j r k)
  exact le_antisymm
    (selectHighestWeightUnit_le W (mmrRankIndex H n j r) (mmrConcomitantSelection c η R j r))
    (argmaxFin_le (fun l ↦ W l (mmrRankIndex H n j r))
      (selectHighestWeightUnit W (mmrRankIndex H n j r)))

/-- Whenever median column `mmrRankIndex H n j r` of the combined DPS weight matrix has a unique
maximizer, `mmrConcomitantSelection` coincides with `mmrSelection`. -/
theorem mmrConcomitantSelection_eq_mmrSelection_of_unique {n H K : ℕ} [NeZero H] (c : ℝ)
    (η : Fin K → ℝ) (R : Fin n → Fin H → Fin K → Fin H → ℝ) (j : Fin n) (r : Fin H)
    (huniq : ∀ l₁ l₂ : Fin H,
      (∀ l, combinedRankMatrix η (fun k ↦ dpsRankMatrix c (R j r k)) l (mmrRankIndex H n j r) ≤
        combinedRankMatrix η (fun k ↦ dpsRankMatrix c (R j r k)) l₁ (mmrRankIndex H n j r)) →
      (∀ l, combinedRankMatrix η (fun k ↦ dpsRankMatrix c (R j r k)) l (mmrRankIndex H n j r) ≤
        combinedRankMatrix η (fun k ↦ dpsRankMatrix c (R j r k)) l₂ (mmrRankIndex H n j r)) →
      l₁ = l₂) :
    mmrConcomitantSelection c η R j r = mmrSelection c η R j r :=
  huniq _ _ (argmaxFin_le _) (selectHighestWeightUnit_le _ (mmrRankIndex H n j r))

/-- Coordinate `s` of the random MRS concomitant selector
`ω ↦ mrsConcomitantSelection c η (R ω) s.1 s.2` is measurable whenever all concomitant
observations `R ω j r k l` are measurable. -/
theorem measurable_mrsConcomitantSelection {Ω : Type*} [MeasurableSpace Ω] {n H K : ℕ} [NeZero H]
    (c : ℝ) (η : Fin K → ℝ) {R : Ω → Fin n → Fin H → Fin K → Fin H → ℝ}
    (hR : ∀ j r k l, Measurable (fun ω ↦ R ω j r k l)) (s : Fin n × Fin H) :
    Measurable (fun ω ↦ mrsConcomitantSelection c η (R ω) s.1 s.2) :=
  measurable_argmaxFin fun l ↦
    measurable_combinedRankMatrix η
      (fun k l₁ l₂ ↦ measurable_dpsRankMatrix c (hR s.1 s.2 k) l₁ l₂) l s.2

/-- Coordinate `s` of the random MMR concomitant selector
`ω ↦ mmrConcomitantSelection c η (R ω) s.1 s.2` is measurable whenever all concomitant
observations `R ω j r k l` are measurable. -/
theorem measurable_mmrConcomitantSelection {Ω : Type*} [MeasurableSpace Ω] {n H K : ℕ} [NeZero H]
    (c : ℝ) (η : Fin K → ℝ) {R : Ω → Fin n → Fin H → Fin K → Fin H → ℝ}
    (hR : ∀ j r k l, Measurable (fun ω ↦ R ω j r k l)) (s : Fin n × Fin H) :
    Measurable (fun ω ↦ mmrConcomitantSelection c η (R ω) s.1 s.2) :=
  measurable_argmaxFin fun l ↦
    measurable_combinedRankMatrix η
      (fun k l₁ l₂ ↦ measurable_dpsRankMatrix c (hR s.1 s.2 k) l₁ l₂) l
      (mmrRankIndex H n s.1 s.2)

private lemma measurable_coord_R {n H K : ℕ} (j : Fin n) (r : Fin H) (k : Fin K) (l : Fin H) :
    Measurable (fun R₀ : Fin n → Fin H → Fin K → Fin H → ℝ ↦ R₀ j r k l) :=
  (measurable_pi_apply l).comp
    ((measurable_pi_apply k).comp ((measurable_pi_apply r).comp (measurable_pi_apply j)))

/-- If the concomitant observation tensor `R` is independent of `Z`, then the induced MRS
concomitant selector is independent of `Z`. -/
theorem indepFun_mrsConcomitantSelection {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {n H K : ℕ} [NeZero H] (c : ℝ) (η : Fin K → ℝ) {P : Measure Ω}
    {R : Ω → Fin n → Fin H → Fin K → Fin H → ℝ} {Z : Ω → α}
    (h_indep : R ⟂ᵢ[P] Z) :
    (fun ω (s : Fin n × Fin H) ↦ mrsConcomitantSelection c η (R ω) s.1 s.2) ⟂ᵢ[P] Z := by
  have hmeas : Measurable
      (fun R₀ : Fin n → Fin H → Fin K → Fin H → ℝ ↦
        fun s : Fin n × Fin H ↦ mrsConcomitantSelection c η R₀ s.1 s.2) :=
    Measurable.of_eval fun s ↦ measurable_mrsConcomitantSelection c η measurable_coord_R s
  exact h_indep.comp hmeas measurable_id

/-- If the concomitant observation tensor `R` is independent of `Z`, then the induced MMR
concomitant selector is independent of `Z`. -/
theorem indepFun_mmrConcomitantSelection {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {n H K : ℕ} [NeZero H] (c : ℝ) (η : Fin K → ℝ) {P : Measure Ω}
    {R : Ω → Fin n → Fin H → Fin K → Fin H → ℝ} {Z : Ω → α}
    (h_indep : R ⟂ᵢ[P] Z) :
    (fun ω (s : Fin n × Fin H) ↦ mmrConcomitantSelection c η (R ω) s.1 s.2) ⟂ᵢ[P] Z := by
  have hmeas : Measurable
      (fun R₀ : Fin n → Fin H → Fin K → Fin H → ℝ ↦
        fun s : Fin n × Fin H ↦ mmrConcomitantSelection c η R₀ s.1 s.2) :=
    Measurable.of_eval fun s ↦ measurable_mmrConcomitantSelection c η measurable_coord_R s
  exact h_indep.comp hmeas measurable_id

/-- If `(R, Z₁)` is independent of `Z₂`, then the pair of the induced MRS concomitant selector
and `Z₁` is independent of `Z₂`. -/
theorem indepFun_mrsConcomitantSelection_prod {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {n H K : ℕ} [NeZero H] (c : ℝ) (η : Fin K → ℝ)
    {P : Measure Ω} {R : Ω → Fin n → Fin H → Fin K → Fin H → ℝ} {Z₁ : Ω → α} {Z₂ : Ω → β}
    (h_indep : (fun ω ↦ (R ω, Z₁ ω)) ⟂ᵢ[P] Z₂) :
    (fun ω ↦ (fun s : Fin n × Fin H ↦ mrsConcomitantSelection c η (R ω) s.1 s.2, Z₁ ω))
      ⟂ᵢ[P] Z₂ := by
  have hmeas : Measurable
      (fun R₀ : Fin n → Fin H → Fin K → Fin H → ℝ ↦
        fun s : Fin n × Fin H ↦ mrsConcomitantSelection c η R₀ s.1 s.2) :=
    Measurable.of_eval fun s ↦ measurable_mrsConcomitantSelection c η measurable_coord_R s
  exact h_indep.comp (hmeas.prodMap measurable_id) measurable_id

/-- If `(R, Z₁)` is independent of `Z₂`, then the pair of the induced MMR concomitant selector
and `Z₁` is independent of `Z₂`. -/
theorem indepFun_mmrConcomitantSelection_prod {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {n H K : ℕ} [NeZero H] (c : ℝ) (η : Fin K → ℝ)
    {P : Measure Ω} {R : Ω → Fin n → Fin H → Fin K → Fin H → ℝ} {Z₁ : Ω → α} {Z₂ : Ω → β}
    (h_indep : (fun ω ↦ (R ω, Z₁ ω)) ⟂ᵢ[P] Z₂) :
    (fun ω ↦ (fun s : Fin n × Fin H ↦ mmrConcomitantSelection c η (R ω) s.1 s.2, Z₁ ω))
      ⟂ᵢ[P] Z₂ := by
  have hmeas : Measurable
      (fun R₀ : Fin n → Fin H → Fin K → Fin H → ℝ ↦
        fun s : Fin n × Fin H ↦ mmrConcomitantSelection c η R₀ s.1 s.2) :=
    Measurable.of_eval fun s ↦ measurable_mmrConcomitantSelection c η measurable_coord_R s
  exact h_indep.comp (hmeas.prodMap measurable_id) measurable_id

/-- Under independence between concomitant observations `R` and zero-mean pool errors `ε_pool`,
the MRS-selected error vector has mean vector `0`. -/
theorem meanVec_mrsConcomitantError {Ω : Type*} [MeasurableSpace Ω] {n H K : ℕ} [NeZero H]
    (c : ℝ) (η : Fin K → ℝ) {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Ω → Fin n → Fin H → Fin K → Fin H → ℝ} {ε_pool : (Fin n × Fin H) → Fin H → Ω → ℝ}
    (hR : ∀ j r k l, Measurable (fun ω ↦ R ω j r k l))
    (h_indep_R : R ⟂ᵢ[P] (fun ω s l ↦ ε_pool s l ω))
    (h_memLp : ∀ s l, MemLp (ε_pool s l) 2 P) (h_mean : ∀ s l, ∫ ω, ε_pool s l ω ∂P = 0) :
    meanVec P (selectedError (fun s ω ↦ mrsConcomitantSelection c η (R ω) s.1 s.2) ε_pool) = 0 :=
  meanVec_selectedError (measurable_mrsConcomitantSelection c η hR)
    (indepFun_mrsConcomitantSelection c η h_indep_R) h_memLp h_mean

/-- Under independence between concomitant observations `R` and mutually independent zero-mean
pool errors `ε_pool` with common variance `σ ^ 2`, the MRS-selected error vector has covariance
matrix `(σ ^ 2) • 1`. -/
theorem covMatrixVec_mrsConcomitantError {Ω : Type*} [MeasurableSpace Ω] {n H K : ℕ} [NeZero H]
    (c : ℝ) (η : Fin K → ℝ) {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Ω → Fin n → Fin H → Fin K → Fin H → ℝ} {ε_pool : (Fin n × Fin H) → Fin H → Ω → ℝ}
    {σ : ℝ} (hR : ∀ j r k l, Measurable (fun ω ↦ R ω j r k l))
    (h_indep_R : R ⟂ᵢ[P] (fun ω s l ↦ ε_pool s l ω))
    (h_indep_eps : iIndepFun (fun p : (Fin n × Fin H) × Fin H ↦ ε_pool p.1 p.2) P)
    (h_memLp : ∀ s l, MemLp (ε_pool s l) 2 P)
    (h_mean : ∀ s l, ∫ ω, ε_pool s l ω ∂P = 0)
    (h_var : ∀ s l, Var[ε_pool s l; P] = σ ^ 2) :
    covMatrixVec P
        (selectedError (fun s ω ↦ mrsConcomitantSelection c η (R ω) s.1 s.2) ε_pool) =
      (σ ^ 2) • (1 : Matrix (Fin n × Fin H) (Fin n × Fin H) ℝ) :=
  covMatrixVec_selectedError (measurable_mrsConcomitantSelection c η hR)
    (indepFun_mrsConcomitantSelection c η h_indep_R) h_indep_eps h_memLp h_mean h_var

/-- Under independence between concomitant observations `R` and zero-mean pool errors `ε_pool`,
the MMR-selected error vector has mean vector `0`. -/
theorem meanVec_mmrConcomitantError {Ω : Type*} [MeasurableSpace Ω] {n H K : ℕ} [NeZero H]
    (c : ℝ) (η : Fin K → ℝ) {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Ω → Fin n → Fin H → Fin K → Fin H → ℝ} {ε_pool : (Fin n × Fin H) → Fin H → Ω → ℝ}
    (hR : ∀ j r k l, Measurable (fun ω ↦ R ω j r k l))
    (h_indep_R : R ⟂ᵢ[P] (fun ω s l ↦ ε_pool s l ω))
    (h_memLp : ∀ s l, MemLp (ε_pool s l) 2 P) (h_mean : ∀ s l, ∫ ω, ε_pool s l ω ∂P = 0) :
    meanVec P (selectedError (fun s ω ↦ mmrConcomitantSelection c η (R ω) s.1 s.2) ε_pool) = 0 :=
  meanVec_selectedError (measurable_mmrConcomitantSelection c η hR)
    (indepFun_mmrConcomitantSelection c η h_indep_R) h_memLp h_mean

/-- Under independence between concomitant observations `R` and mutually independent zero-mean
pool errors `ε_pool` with common variance `σ ^ 2`, the MMR-selected error vector has covariance
matrix `(σ ^ 2) • 1`. -/
theorem covMatrixVec_mmrConcomitantError {Ω : Type*} [MeasurableSpace Ω] {n H K : ℕ} [NeZero H]
    (c : ℝ) (η : Fin K → ℝ) {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Ω → Fin n → Fin H → Fin K → Fin H → ℝ} {ε_pool : (Fin n × Fin H) → Fin H → Ω → ℝ}
    {σ : ℝ} (hR : ∀ j r k l, Measurable (fun ω ↦ R ω j r k l))
    (h_indep_R : R ⟂ᵢ[P] (fun ω s l ↦ ε_pool s l ω))
    (h_indep_eps : iIndepFun (fun p : (Fin n × Fin H) × Fin H ↦ ε_pool p.1 p.2) P)
    (h_memLp : ∀ s l, MemLp (ε_pool s l) 2 P)
    (h_mean : ∀ s l, ∫ ω, ε_pool s l ω ∂P = 0)
    (h_var : ∀ s l, Var[ε_pool s l; P] = σ ^ 2) :
    covMatrixVec P
        (selectedError (fun s ω ↦ mmrConcomitantSelection c η (R ω) s.1 s.2) ε_pool) =
      (σ ^ 2) • (1 : Matrix (Fin n × Fin H) (Fin n × Fin H) ℝ) :=
  covMatrixVec_selectedError (measurable_mmrConcomitantSelection c η hR)
    (indepFun_mmrConcomitantSelection c η h_indep_R) h_indep_eps h_memLp h_mean h_var

/-- Concrete `Fin 3` concomitant selection witness (`c = 1`, `r = ![0.2, 0.7, 2.3]`):
`argmaxFin` deterministically resolves the DPS tie between units `0` and `1` in columns `0` and
`1` in favor of unit `0`, selects unit `2` in column `2` in agreement with `mrsSelection`, and
selects unit `0` for `mmrConcomitantSelection`. -/
theorem exists_fin3_concomitant_selection_witness :
    ∃ (r : Fin 3 → ℝ) (R : Fin 1 → Fin 3 → Fin 1 → Fin 3 → ℝ),
      r = ![0.2, 0.7, 2.3] ∧
      R = (fun _ _ _ ↦ r) ∧
      mrsConcomitantSelection 1 ![1] R 0 0 = 0 ∧
      mrsConcomitantSelection 1 ![1] R 0 1 = 0 ∧
      mrsConcomitantSelection 1 ![1] R 0 2 = 2 ∧
      mrsConcomitantSelection 1 ![1] R 0 2 = mrsSelection 1 ![1] R 0 2 ∧
      mmrConcomitantSelection 1 ![1] R 0 0 = 0 := by
  obtain ⟨r, hr, _, hmat, hsel2, _⟩ := exists_fin3_dps_tie_witness
  let R : Fin 1 → Fin 3 → Fin 1 → Fin 3 → ℝ := fun _ _ _ ↦ r
  have hcol : ∀ (j : Fin 1) (r₀ : Fin 3) (col : Fin 3) (l : Fin 3),
      combinedRankMatrix ![1] (fun k ↦ dpsRankMatrix 1 (R j r₀ k)) l col =
        dpsRankMatrix 1 r l col := by
    intro j r₀ col l
    simp [combinedRankMatrix_apply, R]
  have hsel0 : mrsConcomitantSelection 1 ![1] R 0 0 = 0 := by
    rw [mrsConcomitantSelection_apply, argmaxFin_eq_iff]
    simp only [hcol, hmat]
    refine ⟨fun l' ↦ ?_, fun l' hlt ↦ ?_⟩
    · fin_cases l' <;> norm_num
    · fin_cases l' <;> simp at hlt
  have hsel1 : mrsConcomitantSelection 1 ![1] R 0 1 = 0 := by
    rw [mrsConcomitantSelection_apply, argmaxFin_eq_iff]
    simp only [hcol, hmat]
    refine ⟨fun l' ↦ ?_, fun l' hlt ↦ ?_⟩
    · fin_cases l' <;> norm_num
    · fin_cases l' <;> simp at hlt
  have hsel2' : mrsConcomitantSelection 1 ![1] R 0 2 = 2 := by
    rw [mrsConcomitantSelection_apply, argmaxFin_eq_iff]
    simp only [hcol, hmat]
    refine ⟨fun l' ↦ ?_, fun l' hlt ↦ ?_⟩
    · fin_cases l' <;> norm_num
    · fin_cases l' <;> first | exact absurd hlt (by decide) | norm_num
  have hmrs2 : mrsSelection 1 ![1] R 0 2 = 2 := by
    have hle := selectHighestWeightUnit_le
      (combinedRankMatrix ![1] fun k ↦ dpsRankMatrix 1 (R 0 2 k)) 2 2
    simp only [hcol, hmat] at hle
    change selectHighestWeightUnit
      (combinedRankMatrix ![1] fun k ↦ dpsRankMatrix 1 (R 0 2 k)) 2 = 2
    generalize hu : selectHighestWeightUnit
      (combinedRankMatrix ![1] fun k ↦ dpsRankMatrix 1 (R 0 2 k)) 2 = u at hle ⊢
    fin_cases u <;> simp_all <;> norm_num at hle
  have hmmr0 : mmrConcomitantSelection 1 ![1] R 0 0 = 0 := by
    rw [mmrConcomitantSelection_apply, argmaxFin_eq_iff]
    simp only [hcol, hmat, mmrRankIndex]
    refine ⟨fun l' ↦ ?_, fun l' hlt ↦ ?_⟩
    · fin_cases l' <;> norm_num
    · fin_cases l' <;> simp at hlt
  exact ⟨r, R, hr, rfl, hsel0, hsel1, hsel2', hsel2'.trans hmrs2.symm, hmmr0⟩

end Papers.arxiv_2110_07851

end
