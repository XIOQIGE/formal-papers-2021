module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Verma, Mark Lewis, "Constraint
   Programming to Discover One-Flip Local Optima of Quadratic Unconstrained Binary Optimization
   Problems", arXiv:2104.01709 (v1), https://arxiv.org/abs/2104.01709. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01709.OneFlipLocalOptima

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Frequency-Based Matrix Transformations and Elite-Set Diversity Metrics

Formalizes Algorithm 1 (variable frequency calculation over a set of locally optimal binary
solutions), Algorithm 2 (favoring and escaping QUBO matrix transformations `Q₁` and `Q₂`,
including flip-incentive shifts, strict constraint enforcement for large `δ`, and `α = 1`
consensus shifts), and the elite-set diversity and quality metrics (`μ_d` and `μ_Obj`) from
Sections 2 and 3 of Verma and Lewis (`arXiv:2104.01709v1`).

## Main declarations

- `freqZero`, `freqOne`, `freqZero_add_freqOne`, `not_both_freq_ge_of_half_lt`,
  `freqZero_eq_one_iff`, `freqZero_eq_zero_iff`, `freqOne_eq_one_iff`, `freqOne_eq_zero_iff`:
  relative frequencies of `xᵢ = 0` and `xᵢ = 1` across `L` (Algorithm 1).
- `favorDelta`, `favorMatrix`, `escapeMatrix`, `favorMatrix_add_escapeMatrix`,
  `quboObj_favorMatrix_sub`, `quboObj_escapeMatrix_sub`, `quboObj_favorMatrix_add_escapeMatrix`:
  diagonal perturbations `Q₁`, `Q₂` (Algorithm 2), anti-symmetry `Q₁ + Q₂ = 2 • Q`, and objective
  shifts on `{0, 1}^ι`.
- `flipMargin_favorMatrix`, `flipMargin_escapeMatrix`, `favorMatrix_flipMargin_of_freqOne_ge`,
  `escapeMatrix_flipMargin_of_freqOne_ge`, `favorMatrix_flipMargin_of_freqZero_ge`,
  `escapeMatrix_flipMargin_of_freqZero_ge`, `quboObj_favorMatrix_flipCoord_sub_of_freqOne_ge`,
  `quboObj_escapeMatrix_flipCoord_sub_of_freqOne_ge`,
  `quboObj_favorMatrix_flipCoord_sub_of_freqZero_ge`,
  `quboObj_escapeMatrix_flipCoord_sub_of_freqZero_ge`: flip-margin and objective flip-incentive
  shifts for `α > 1 / 2`.
- `eq_one_of_isOneFlipLocalMax_favorMatrix_of_large_delta`,
  `eq_zero_of_isOneFlipLocalMax_favorMatrix_of_large_delta`,
  `eq_zero_of_isOneFlipLocalMax_escapeMatrix_of_large_delta`,
  `eq_one_of_isOneFlipLocalMax_escapeMatrix_of_large_delta`, `favorDelta_one_of_mem_of_eq_one`,
  `favorDelta_one_of_mem_of_eq_zero`, `quboObj_favorMatrix_sub_of_alpha_one`,
  `quboObj_escapeMatrix_sub_of_alpha_one`: large-`δ` strict enforcement and `α = 1` consensus
  shifts.
- `meanHammingDist`, `meanQuboObj`, `meanHammingDist_eq_two_mul_card_mul_sum_freq`,
  `meanHammingDist_le_half_card_mul_of_isBinaryVec`: diversity `μ_d` and mean objective `μ_Obj`.
- `learning_exampleQ_localOptima_metrics_witness`, `learning_algorithm1_algorithm2_witness`:
  concrete `Fin 3` joint non-vacuity and sharpness witnesses on `exampleQ`.

## Source correspondence

Corresponds to `onefliplocaloptimav9.tex` (Sections 2–3):
- Algorithm 1 (``, lines 314–333) and line 337: `freqZero`, `freqOne`, and their
  bounds, sum-to-one, mutual exclusion, and consensus characterizations.
- Section 2 (line 345) and Algorithm 2 (``, lines 347–368): `favorDelta`,
  `favorMatrix`, `escapeMatrix`, anti-symmetry, objective and flip-margin shifts, large-`δ`
  constraint enforcement, and `α = 1` consensus shifts.
- Section 3 (``, line 382): `meanHammingDist`, `meanQuboObj`, exact binary diversity
  formula, upper bounds, and objective averaging bounds.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_01709

open Optimization.Qubo PaperLib.UnitCommitment

section FrequencyCalculation

variable {ι : Type*}

/-- Relative frequency `freq₀[i]` of coordinate `i` taking value `0` in a finite set `L`
(Algorithm 1 of `arXiv:2104.01709v1`). -/
noncomputable def freqZero (L : Finset (ι → ℝ)) (i : ι) : ℝ :=
  let : DecidablePred (fun x : ι → ℝ ↦ x i = 0) := Classical.decPred _
  ((L.filter fun x ↦ x i = 0).card : ℝ) / (L.card : ℝ)

lemma freqZero_def (L : Finset (ι → ℝ)) (i : ι) :
    freqZero L i =
      (let : DecidablePred (fun x : ι → ℝ ↦ x i = 0) := Classical.decPred _
       ((L.filter fun x ↦ x i = 0).card : ℝ) / (L.card : ℝ)) := by rfl

lemma freqZero_eq [DecidableEq ℝ] (L : Finset (ι → ℝ)) (i : ι) :
    freqZero L i = ((L.filter fun x ↦ x i = 0).card : ℝ) / (L.card : ℝ) := by
  rw [freqZero_def]; dsimp only
  rw [Subsingleton.elim (Classical.decPred (fun x : ι → ℝ ↦ x i = 0)) inferInstance]

@[simp] lemma freqZero_empty (i : ι) : freqZero (∅ : Finset (ι → ℝ)) i = 0 := by
  classical rw [freqZero_eq]; simp

lemma freqZero_singleton [DecidableEq ℝ] (x : ι → ℝ) (i : ι) :
    freqZero ({x} : Finset (ι → ℝ)) i = if x i = 0 then 1 else 0 := by
  rw [freqZero_eq]; split_ifs with h <;> simp [Finset.filter_singleton, h]

/-- Relative frequency `freq₁[i]` of coordinate `i` taking value `1` in a finite set `L`
(Algorithm 1 of `arXiv:2104.01709v1`). -/
noncomputable def freqOne (L : Finset (ι → ℝ)) (i : ι) : ℝ :=
  let : DecidablePred (fun x : ι → ℝ ↦ x i = 1) := Classical.decPred _
  ((L.filter fun x ↦ x i = 1).card : ℝ) / (L.card : ℝ)

lemma freqOne_def (L : Finset (ι → ℝ)) (i : ι) :
    freqOne L i =
      (let : DecidablePred (fun x : ι → ℝ ↦ x i = 1) := Classical.decPred _
       ((L.filter fun x ↦ x i = 1).card : ℝ) / (L.card : ℝ)) := by rfl

lemma freqOne_eq [DecidableEq ℝ] (L : Finset (ι → ℝ)) (i : ι) :
    freqOne L i = ((L.filter fun x ↦ x i = 1).card : ℝ) / (L.card : ℝ) := by
  rw [freqOne_def]; dsimp only
  rw [Subsingleton.elim (Classical.decPred (fun x : ι → ℝ ↦ x i = 1)) inferInstance]

@[simp] lemma freqOne_empty (i : ι) : freqOne (∅ : Finset (ι → ℝ)) i = 0 := by
  classical rw [freqOne_eq]; simp

lemma freqOne_singleton [DecidableEq ℝ] (x : ι → ℝ) (i : ι) :
    freqOne ({x} : Finset (ι → ℝ)) i = if x i = 1 then 1 else 0 := by
  rw [freqOne_eq]; split_ifs with h <;> simp [Finset.filter_singleton, h]

private lemma filter_card_div_le_one [DecidableEq ℝ] (L : Finset (ι → ℝ)) (i : ι) (c : ℝ) :
    ((L.filter fun x ↦ x i = c).card : ℝ) / (L.card : ℝ) ≤ 1 := by
  by_cases hcard : L.card = 0
  · simp [hcard]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard))]
    exact_mod_cast Finset.card_filter_le L _

private lemma filter_card_div_eq_one_iff [DecidableEq ℝ] (L : Finset (ι → ℝ)) (i : ι) (c : ℝ) :
    ((L.filter fun x ↦ x i = c).card : ℝ) / (L.card : ℝ) = 1 ↔
      L.Nonempty ∧ ∀ x ∈ L, x i = c := by
  by_cases hL : L.Nonempty
  · have hne : (L.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hL)
    rw [div_eq_one_iff_eq hne, Nat.cast_inj]
    refine ⟨fun hcard ↦ ⟨hL, fun x hx ↦ ?_⟩, fun ⟨_, hall⟩ ↦ by rw [Finset.filter_eq_self.mpr hall]⟩
    have hfilt := Finset.eq_of_subset_of_card_le (Finset.filter_subset (fun y ↦ y i = c) L) hcard.ge
    have hmem : x ∈ L.filter (fun y ↦ y i = c) := by rwa [hfilt]
    exact (Finset.mem_filter.mp hmem).2
  · rw [Finset.not_nonempty_iff_eq_empty] at hL; subst hL; simp

private lemma filter_card_div_eq_zero_iff [DecidableEq ℝ] (L : Finset (ι → ℝ)) (i : ι) (c : ℝ) :
    ((L.filter fun x ↦ x i = c).card : ℝ) / (L.card : ℝ) = 0 ↔ ∀ x ∈ L, x i ≠ c := by
  by_cases hL : L.Nonempty
  · have hne : (L.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hL)
    rw [div_eq_zero_iff]; simp [hne, Finset.filter_eq_empty_iff]
  · rw [Finset.not_nonempty_iff_eq_empty] at hL; subst hL; simp

/-- `freqZero L i` is always nonnegative. -/
theorem freqZero_nonneg (L : Finset (ι → ℝ)) (i : ι) : 0 ≤ freqZero L i := by
  classical rw [freqZero_eq]; positivity

/-- `freqOne L i` is always nonnegative. -/
theorem freqOne_nonneg (L : Finset (ι → ℝ)) (i : ι) : 0 ≤ freqOne L i := by
  classical rw [freqOne_eq]; positivity

/-- `freqZero L i` never exceeds `1`. -/
theorem freqZero_le_one (L : Finset (ι → ℝ)) (i : ι) : freqZero L i ≤ 1 := by
  classical rw [freqZero_eq]; exact filter_card_div_le_one L i 0

/-- `freqOne L i` never exceeds `1`. -/
theorem freqOne_le_one (L : Finset (ι → ℝ)) (i : ι) : freqOne L i ≤ 1 := by
  classical rw [freqOne_eq]; exact filter_card_div_le_one L i 1

/-- `freqZero L i = 1` iff `L` is nonempty and every vector in `L` has `x i = 0`. -/
theorem freqZero_eq_one_iff (L : Finset (ι → ℝ)) (i : ι) :
    freqZero L i = 1 ↔ L.Nonempty ∧ ∀ x ∈ L, x i = 0 := by
  classical rw [freqZero_eq]; exact filter_card_div_eq_one_iff L i 0

/-- `freqZero L i = 0` iff no vector in `L` has `x i = 0`. -/
theorem freqZero_eq_zero_iff (L : Finset (ι → ℝ)) (i : ι) :
    freqZero L i = 0 ↔ ∀ x ∈ L, x i ≠ 0 := by
  classical rw [freqZero_eq]; exact filter_card_div_eq_zero_iff L i 0

/-- `freqOne L i = 1` iff `L` is nonempty and every vector in `L` has `x i = 1`. -/
theorem freqOne_eq_one_iff (L : Finset (ι → ℝ)) (i : ι) :
    freqOne L i = 1 ↔ L.Nonempty ∧ ∀ x ∈ L, x i = 1 := by
  classical rw [freqOne_eq]; exact filter_card_div_eq_one_iff L i 1

/-- `freqOne L i = 0` iff no vector in `L` has `x i = 1`. -/
theorem freqOne_eq_zero_iff (L : Finset (ι → ℝ)) (i : ι) :
    freqOne L i = 0 ↔ ∀ x ∈ L, x i ≠ 1 := by
  classical rw [freqOne_eq]; exact filter_card_div_eq_zero_iff L i 1

/-- For any nonempty finite set `L` of binary vectors, `freq₀[i] + freq₁[i] = 1` for every
coordinate `i`. -/
theorem freqZero_add_freqOne {L : Finset (ι → ℝ)} (hL : L.Nonempty)
    (hbin : ∀ x ∈ L, IsBinaryVec x) (i : ι) :
    freqZero L i + freqOne L i = 1 := by
  classical
  have hdisj : Disjoint (L.filter fun x ↦ x i = 0) (L.filter fun x ↦ x i = 1) := by
    rw [Finset.disjoint_filter]; intro x _ h0 h1; linarith
  have hunion : (L.filter fun x ↦ x i = 0) ∪ (L.filter fun x ↦ x i = 1) = L := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨by rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx, fun hx ↦ ?_⟩
    rcases (isBinaryVec_iff x).mp (hbin x hx) i with h0 | h1
    · exact Or.inl ⟨hx, h0⟩
    · exact Or.inr ⟨hx, h1⟩
  have hcards :
      (L.filter fun x ↦ x i = 0).card + (L.filter fun x ↦ x i = 1).card = L.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hne : (L.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hL)
  rw [freqZero_eq, freqOne_eq, ← add_div, div_eq_one_iff_eq hne]
  exact_mod_cast hcards

/-- When `α > 1 / 2`, a variable `i` in a nonempty binary set cannot simultaneously satisfy
`freq₀[i] ≥ α` and `freq₁[i] ≥ α`. -/
theorem not_both_freq_ge_of_half_lt {L : Finset (ι → ℝ)} (hL : L.Nonempty)
    (hbin : ∀ x ∈ L, IsBinaryVec x) {α : ℝ} (hα : 1 / 2 < α) (i : ι) :
    ¬(α ≤ freqZero L i ∧ α ≤ freqOne L i) := by
  rintro ⟨h0, h1⟩; linarith [freqZero_add_freqOne hL hbin i]

end FrequencyCalculation

section MatrixTransformations

variable {ι : Type*}

/-- Diagonal soft-constraint perturbation `Δᵢ` for Algorithm 2 of `arXiv:2104.01709v1`:
subtracts `δ` when `freq₀[i] ≥ α` and adds `δ` when `freq₁[i] ≥ α`. -/
@[expose] noncomputable def favorDelta (freq₀ freq₁ : ι → ℝ) (α δ : ℝ) (i : ι) : ℝ :=
  (if α ≤ freq₀ i then -δ else 0) + (if α ≤ freq₁ i then δ else 0)

lemma favorDelta_def (freq₀ freq₁ : ι → ℝ) (α δ : ℝ) (i : ι) :
    favorDelta freq₀ freq₁ α δ i =
      (if α ≤ freq₀ i then -δ else 0) + (if α ≤ freq₁ i then δ else 0) := rfl

/-- Transformed matrix `Q₁` favoring local optima (Algorithm 2, strategy (i)). -/
@[expose] noncomputable def favorMatrix [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (freq₀ freq₁ : ι → ℝ) (α δ : ℝ) : Matrix ι ι ℝ :=
  Q + Matrix.diagonal (favorDelta freq₀ freq₁ α δ)

lemma favorMatrix_def [DecidableEq ι] (Q : Matrix ι ι ℝ) (freq₀ freq₁ : ι → ℝ) (α δ : ℝ) :
    favorMatrix Q freq₀ freq₁ α δ = Q + Matrix.diagonal (favorDelta freq₀ freq₁ α δ) := rfl

/-- Transformed matrix `Q₂` escaping local optima (Algorithm 2, strategy (ii)). -/
@[expose] noncomputable def escapeMatrix [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (freq₀ freq₁ : ι → ℝ) (α δ : ℝ) : Matrix ι ι ℝ :=
  Q - Matrix.diagonal (favorDelta freq₀ freq₁ α δ)

lemma escapeMatrix_def [DecidableEq ι] (Q : Matrix ι ι ℝ) (freq₀ freq₁ : ι → ℝ) (α δ : ℝ) :
    escapeMatrix Q freq₀ freq₁ α δ = Q - Matrix.diagonal (favorDelta freq₀ freq₁ α δ) := rfl

@[simp] lemma favorMatrix_apply_diag [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (freq₀ freq₁ : ι → ℝ) (α δ : ℝ) (i : ι) :
    favorMatrix Q freq₀ freq₁ α δ i i = Q i i + favorDelta freq₀ freq₁ α δ i := by
  simp [favorMatrix_def]

@[simp] lemma favorMatrix_apply_of_ne [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (freq₀ freq₁ : ι → ℝ) (α δ : ℝ) {i j : ι} (hij : i ≠ j) :
    favorMatrix Q freq₀ freq₁ α δ i j = Q i j := by
  simp [favorMatrix_def, hij]

@[simp] lemma escapeMatrix_apply_diag [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (freq₀ freq₁ : ι → ℝ) (α δ : ℝ) (i : ι) :
    escapeMatrix Q freq₀ freq₁ α δ i i = Q i i - favorDelta freq₀ freq₁ α δ i := by
  simp [escapeMatrix_def]

@[simp] lemma escapeMatrix_apply_of_ne [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (freq₀ freq₁ : ι → ℝ) (α δ : ℝ) {i j : ι} (hij : i ≠ j) :
    escapeMatrix Q freq₀ freq₁ α δ i j = Q i j := by
  simp [escapeMatrix_def, hij]

/-- The two transformed matrices `Q₁` and `Q₂` apply exact opposite diagonal perturbations:
`Q₁ + Q₂ = 2 • Q`. -/
theorem favorMatrix_add_escapeMatrix [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (freq₀ freq₁ : ι → ℝ) (α δ : ℝ) :
    favorMatrix Q freq₀ freq₁ α δ + escapeMatrix Q freq₀ freq₁ α δ = (2 : ℝ) • Q := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp only [Matrix.add_apply, favorMatrix_apply_diag, escapeMatrix_apply_diag,
      Matrix.smul_apply, smul_eq_mul]; ring
  · simp only [Matrix.add_apply, favorMatrix_apply_of_ne Q freq₀ freq₁ α δ hij,
      escapeMatrix_apply_of_ne Q freq₀ freq₁ α δ hij, Matrix.smul_apply, smul_eq_mul]; ring

private lemma quboObj_add_diagonal_sub [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (d : ι → ℝ) {x : ι → ℝ} (hx : IsBinaryVec x) :
    quboObj (Q + Matrix.diagonal d) 0 0 x - quboObj Q 0 0 x = ∑ i, d i * x i := by
  rw [quboObj_eq_sum, quboObj_eq_sum]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag : (Q + Matrix.diagonal d) i i * x i * x i - Q i i * x i * x i = d i * x i := by
    have hsq : x i * x i = x i := by simpa [sq] using hx.sq_eq i
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq]
    calc
      (Q i i + d i) * x i * x i - Q i i * x i * x i = d i * (x i * x i) := by ring
      _ = d i * x i := by rw [hsq]
  have hoff :
      ∑ j ∈ Finset.univ.erase i,
        ((Q + Matrix.diagonal d) i j * x i * x j - Q i j * x i * x j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp [Matrix.diagonal_apply_ne _ (Finset.mem_erase.mp hj).1.symm]
  rw [hdiag, hoff, add_zero]

private lemma flipMargin_add_diagonal [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (d : ι → ℝ) (x : ι → ℝ) (i : ι) :
    flipMargin (Q + Matrix.diagonal d) x i = flipMargin Q x i + d i := by
  rw [flipMargin_def, flipMargin_def, Matrix.add_apply, Matrix.diagonal_apply_eq]
  have hoff :
      ∑ j ∈ Finset.univ.erase i,
        ((Q + Matrix.diagonal d) i j + (Q + Matrix.diagonal d) j i) * x j =
      ∑ j ∈ Finset.univ.erase i, (Q i j + Q j i) * x j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [Matrix.diagonal_apply_ne _ hji.symm, Matrix.diagonal_apply_ne _ hji]
  rw [hoff]; ring

/-- On binary vectors `x ∈ {0, 1}^ι`, the objective shift induced by `Q₁` (`favorMatrix`) equals
`∑ i, favorDelta freq₀ freq₁ α δ i * x i`. -/
theorem quboObj_favorMatrix_sub [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (freq₀ freq₁ : ι → ℝ) (α δ : ℝ) {x : ι → ℝ} (hx : IsBinaryVec x) :
    quboObj (favorMatrix Q freq₀ freq₁ α δ) 0 0 x - quboObj Q 0 0 x =
      ∑ i, favorDelta freq₀ freq₁ α δ i * x i := by
  rw [favorMatrix_def]; exact quboObj_add_diagonal_sub Q _ hx

private lemma escapeMatrix_eq_add_neg [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (freq₀ freq₁ : ι → ℝ) (α δ : ℝ) :
    escapeMatrix Q freq₀ freq₁ α δ = Q + Matrix.diagonal (-favorDelta freq₀ freq₁ α δ) := by
  rw [escapeMatrix_def, sub_eq_add_neg, Matrix.diagonal_neg]; rfl

/-- On binary vectors `x ∈ {0, 1}^ι`, the objective shift induced by `Q₂` (`escapeMatrix`) equals
`- ∑ i, favorDelta freq₀ freq₁ α δ i * x i`. -/
theorem quboObj_escapeMatrix_sub [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (freq₀ freq₁ : ι → ℝ) (α δ : ℝ) {x : ι → ℝ} (hx : IsBinaryVec x) :
    quboObj (escapeMatrix Q freq₀ freq₁ α δ) 0 0 x - quboObj Q 0 0 x =
      -∑ i, favorDelta freq₀ freq₁ α δ i * x i := by
  rw [escapeMatrix_eq_add_neg, quboObj_add_diagonal_sub Q _ hx]; simp [Finset.sum_neg_distrib]

/-- For every binary vector `x`, `xᵀ Q₁ x + xᵀ Q₂ x = 2 xᵀ Q x`. -/
theorem quboObj_favorMatrix_add_escapeMatrix [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (freq₀ freq₁ : ι → ℝ) (α δ : ℝ) {x : ι → ℝ} (hx : IsBinaryVec x) :
    quboObj (favorMatrix Q freq₀ freq₁ α δ) 0 0 x +
      quboObj (escapeMatrix Q freq₀ freq₁ α δ) 0 0 x =
    2 * quboObj Q 0 0 x := by
  linarith [quboObj_favorMatrix_sub Q freq₀ freq₁ α δ hx,
    quboObj_escapeMatrix_sub Q freq₀ freq₁ α δ hx]

/-- `Q₁` shifts the marginal flip expression at `i` by `+ favorDelta freq₀ freq₁ α δ i`. -/
theorem flipMargin_favorMatrix [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (freq₀ freq₁ : ι → ℝ) (α δ : ℝ) (x : ι → ℝ) (i : ι) :
    flipMargin (favorMatrix Q freq₀ freq₁ α δ) x i =
      flipMargin Q x i + favorDelta freq₀ freq₁ α δ i := by
  rw [favorMatrix_def]; exact flipMargin_add_diagonal Q _ x i

/-- `Q₂` shifts the marginal flip expression at `i` by `- favorDelta freq₀ freq₁ α δ i`. -/
theorem flipMargin_escapeMatrix [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (freq₀ freq₁ : ι → ℝ) (α δ : ℝ) (x : ι → ℝ) (i : ι) :
    flipMargin (escapeMatrix Q freq₀ freq₁ α δ) x i =
      flipMargin Q x i - favorDelta freq₀ freq₁ α δ i := by
  rw [escapeMatrix_eq_add_neg, flipMargin_add_diagonal Q _ x i, Pi.neg_apply, sub_eq_add_neg]

/-- When `α > 1 / 2` and `freq₁[i] ≥ α` on a nonempty binary set `L`, `favorDelta ... i = δ`. -/
theorem favorDelta_of_freqOne_ge {L : Finset (ι → ℝ)} (hL : L.Nonempty)
    (hbin : ∀ x ∈ L, IsBinaryVec x) {α : ℝ} (hα : 1 / 2 < α) (δ : ℝ) {i : ι}
    (h1 : α ≤ freqOne L i) :
    favorDelta (freqZero L) (freqOne L) α δ i = δ := by
  have hnot0 : ¬(α ≤ freqZero L i) := fun h0 ↦ not_both_freq_ge_of_half_lt hL hbin hα i ⟨h0, h1⟩
  simp [favorDelta_def, hnot0, h1]

/-- When `α > 1 / 2` and `freq₀[i] ≥ α` on a nonempty binary set `L`, `favorDelta ... i = -δ`. -/
theorem favorDelta_of_freqZero_ge {L : Finset (ι → ℝ)} (hL : L.Nonempty)
    (hbin : ∀ x ∈ L, IsBinaryVec x) {α : ℝ} (hα : 1 / 2 < α) (δ : ℝ) {i : ι}
    (h0 : α ≤ freqZero L i) :
    favorDelta (freqZero L) (freqOne L) α δ i = -δ := by
  have hnot1 : ¬(α ≤ freqOne L i) := fun h1 ↦ not_both_freq_ge_of_half_lt hL hbin hα i ⟨h0, h1⟩
  simp [favorDelta_def, h0, hnot1]

/-- Strategy (i) (`Q₁`) shifts the flip margin at `i` by `+δ` whenever `freq₁[i] ≥ α`. -/
theorem favorMatrix_flipMargin_of_freqOne_ge [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    {L : Finset (ι → ℝ)} (hL : L.Nonempty) (hbin : ∀ x ∈ L, IsBinaryVec x)
    {α : ℝ} (hα : 1 / 2 < α) (δ : ℝ) (x : ι → ℝ) {i : ι} (h1 : α ≤ freqOne L i) :
    flipMargin (favorMatrix Q (freqZero L) (freqOne L) α δ) x i = flipMargin Q x i + δ := by
  rw [flipMargin_favorMatrix, favorDelta_of_freqOne_ge hL hbin hα δ h1]

/-- Strategy (ii) (`Q₂`) shifts the flip margin at `i` by `-δ` whenever `freq₁[i] ≥ α`. -/
theorem escapeMatrix_flipMargin_of_freqOne_ge [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    {L : Finset (ι → ℝ)} (hL : L.Nonempty) (hbin : ∀ x ∈ L, IsBinaryVec x)
    {α : ℝ} (hα : 1 / 2 < α) (δ : ℝ) (x : ι → ℝ) {i : ι} (h1 : α ≤ freqOne L i) :
    flipMargin (escapeMatrix Q (freqZero L) (freqOne L) α δ) x i = flipMargin Q x i - δ := by
  rw [flipMargin_escapeMatrix, favorDelta_of_freqOne_ge hL hbin hα δ h1]

/-- Strategy (i) (`Q₁`) shifts the flip margin at `i` by `-δ` whenever `freq₀[i] ≥ α`. -/
theorem favorMatrix_flipMargin_of_freqZero_ge [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    {L : Finset (ι → ℝ)} (hL : L.Nonempty) (hbin : ∀ x ∈ L, IsBinaryVec x)
    {α : ℝ} (hα : 1 / 2 < α) (δ : ℝ) (x : ι → ℝ) {i : ι} (h0 : α ≤ freqZero L i) :
    flipMargin (favorMatrix Q (freqZero L) (freqOne L) α δ) x i = flipMargin Q x i - δ := by
  rw [flipMargin_favorMatrix, favorDelta_of_freqZero_ge hL hbin hα δ h0]; ring

/-- Strategy (ii) (`Q₂`) shifts the flip margin at `i` by `+δ` whenever `freq₀[i] ≥ α`. -/
theorem escapeMatrix_flipMargin_of_freqZero_ge [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    {L : Finset (ι → ℝ)} (hL : L.Nonempty) (hbin : ∀ x ∈ L, IsBinaryVec x)
    {α : ℝ} (hα : 1 / 2 < α) (δ : ℝ) (x : ι → ℝ) {i : ι} (h0 : α ≤ freqZero L i) :
    flipMargin (escapeMatrix Q (freqZero L) (freqOne L) α δ) x i = flipMargin Q x i + δ := by
  rw [flipMargin_escapeMatrix, favorDelta_of_freqZero_ge hL hbin hα δ h0]; ring

/-- Objective flip-incentive shift under `Q₁` when `freq₁[i] ≥ α`. -/
theorem quboObj_favorMatrix_flipCoord_sub_of_freqOne_ge [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) {L : Finset (ι → ℝ)} (hL : L.Nonempty) (hbin : ∀ y ∈ L, IsBinaryVec y)
    {α : ℝ} (hα : 1 / 2 < α) (δ : ℝ) {x : ι → ℝ} (hx : IsBinaryVec x) {i : ι}
    (h1 : α ≤ freqOne L i) :
    quboObj (favorMatrix Q (freqZero L) (freqOne L) α δ) 0 0 (flipCoord x i) -
      quboObj (favorMatrix Q (freqZero L) (freqOne L) α δ) 0 0 x =
      (quboObj Q 0 0 (flipCoord x i) - quboObj Q 0 0 x) + (1 - 2 * x i) * δ := by
  rw [quboObj_flipCoord_sub _ hx i, quboObj_flipCoord_sub Q hx i,
    favorMatrix_flipMargin_of_freqOne_ge Q hL hbin hα δ x h1]; ring

/-- Objective flip-incentive shift under `Q₂` when `freq₁[i] ≥ α`. -/
theorem quboObj_escapeMatrix_flipCoord_sub_of_freqOne_ge [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) {L : Finset (ι → ℝ)} (hL : L.Nonempty) (hbin : ∀ y ∈ L, IsBinaryVec y)
    {α : ℝ} (hα : 1 / 2 < α) (δ : ℝ) {x : ι → ℝ} (hx : IsBinaryVec x) {i : ι}
    (h1 : α ≤ freqOne L i) :
    quboObj (escapeMatrix Q (freqZero L) (freqOne L) α δ) 0 0 (flipCoord x i) -
      quboObj (escapeMatrix Q (freqZero L) (freqOne L) α δ) 0 0 x =
      (quboObj Q 0 0 (flipCoord x i) - quboObj Q 0 0 x) - (1 - 2 * x i) * δ := by
  rw [quboObj_flipCoord_sub _ hx i, quboObj_flipCoord_sub Q hx i,
    escapeMatrix_flipMargin_of_freqOne_ge Q hL hbin hα δ x h1]; ring

/-- Objective flip-incentive shift under `Q₁` when `freq₀[i] ≥ α`. -/
theorem quboObj_favorMatrix_flipCoord_sub_of_freqZero_ge [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) {L : Finset (ι → ℝ)} (hL : L.Nonempty) (hbin : ∀ y ∈ L, IsBinaryVec y)
    {α : ℝ} (hα : 1 / 2 < α) (δ : ℝ) {x : ι → ℝ} (hx : IsBinaryVec x) {i : ι}
    (h0 : α ≤ freqZero L i) :
    quboObj (favorMatrix Q (freqZero L) (freqOne L) α δ) 0 0 (flipCoord x i) -
      quboObj (favorMatrix Q (freqZero L) (freqOne L) α δ) 0 0 x =
      (quboObj Q 0 0 (flipCoord x i) - quboObj Q 0 0 x) - (1 - 2 * x i) * δ := by
  rw [quboObj_flipCoord_sub _ hx i, quboObj_flipCoord_sub Q hx i,
    favorMatrix_flipMargin_of_freqZero_ge Q hL hbin hα δ x h0]; ring

/-- Objective flip-incentive shift under `Q₂` when `freq₀[i] ≥ α`. -/
theorem quboObj_escapeMatrix_flipCoord_sub_of_freqZero_ge [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) {L : Finset (ι → ℝ)} (hL : L.Nonempty) (hbin : ∀ y ∈ L, IsBinaryVec y)
    {α : ℝ} (hα : 1 / 2 < α) (δ : ℝ) {x : ι → ℝ} (hx : IsBinaryVec x) {i : ι}
    (h0 : α ≤ freqZero L i) :
    quboObj (escapeMatrix Q (freqZero L) (freqOne L) α δ) 0 0 (flipCoord x i) -
      quboObj (escapeMatrix Q (freqZero L) (freqOne L) α δ) 0 0 x =
      (quboObj Q 0 0 (flipCoord x i) - quboObj Q 0 0 x) + (1 - 2 * x i) * δ := by
  rw [quboObj_flipCoord_sub _ hx i, quboObj_flipCoord_sub Q hx i,
    escapeMatrix_flipMargin_of_freqZero_ge Q hL hbin hα δ x h0]; ring

private lemma eq_one_of_isOneFlipLocalMax_of_margin_add [Fintype ι] [DecidableEq ι]
    {Q Q' : Matrix ι ι ℝ} {δ : ℝ} {i : ι} {x : ι → ℝ} (hx : IsOneFlipLocalMax Q' x)
    (hm : flipMargin Q' x i = flipMargin Q x i + δ)
    (hδ : |Q i i| + ∑ j ∈ Finset.univ.erase i, |Q i j + Q j i| < δ) : x i = 1 := by
  obtain ⟨hxbin, hsign⟩ := (isOneFlipLocalMax_iff_sign _ x).mp hx
  have hbound := lt_of_le_of_lt (abs_flipMargin_le_of_isBinaryVec hxbin i) hδ
  exact (hsign i).2 (by rw [hm]; linarith [(abs_lt.mp hbound).1])

private lemma eq_zero_of_isOneFlipLocalMax_of_margin_sub [Fintype ι] [DecidableEq ι]
    {Q Q' : Matrix ι ι ℝ} {δ : ℝ} {i : ι} {x : ι → ℝ} (hx : IsOneFlipLocalMax Q' x)
    (hm : flipMargin Q' x i = flipMargin Q x i - δ)
    (hδ : |Q i i| + ∑ j ∈ Finset.univ.erase i, |Q i j + Q j i| < δ) : x i = 0 := by
  obtain ⟨hxbin, hsign⟩ := (isOneFlipLocalMax_iff_sign _ x).mp hx
  have hbound := lt_of_le_of_lt (abs_flipMargin_le_of_isBinaryVec hxbin i) hδ
  exact (hsign i).1 (by rw [hm]; linarith [(abs_lt.mp hbound).2])

/-- Strict enforcement for `Q₁`: if `freq₁[i] ≥ α` (`α > 1 / 2`) and `δ` exceeds the row margin
bound at `i`, every one-flip local maximum of `favorMatrix` satisfies `x i = 1`. -/
theorem eq_one_of_isOneFlipLocalMax_favorMatrix_of_large_delta [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} {L : Finset (ι → ℝ)} (hL : L.Nonempty) (hbin : ∀ y ∈ L, IsBinaryVec y)
    {α δ : ℝ} (hα : 1 / 2 < α) {i : ι} (h1 : α ≤ freqOne L i)
    (hδ : |Q i i| + ∑ j ∈ Finset.univ.erase i, |Q i j + Q j i| < δ)
    {x : ι → ℝ} (hx : IsOneFlipLocalMax (favorMatrix Q (freqZero L) (freqOne L) α δ) x) :
    x i = 1 :=
  eq_one_of_isOneFlipLocalMax_of_margin_add hx
    (favorMatrix_flipMargin_of_freqOne_ge Q hL hbin hα δ x h1) hδ

/-- Strict enforcement for `Q₁`: if `freq₀[i] ≥ α` (`α > 1 / 2`) and `δ` exceeds the row margin
bound at `i`, every one-flip local maximum of `favorMatrix` satisfies `x i = 0`. -/
theorem eq_zero_of_isOneFlipLocalMax_favorMatrix_of_large_delta [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} {L : Finset (ι → ℝ)} (hL : L.Nonempty) (hbin : ∀ y ∈ L, IsBinaryVec y)
    {α δ : ℝ} (hα : 1 / 2 < α) {i : ι} (h0 : α ≤ freqZero L i)
    (hδ : |Q i i| + ∑ j ∈ Finset.univ.erase i, |Q i j + Q j i| < δ)
    {x : ι → ℝ} (hx : IsOneFlipLocalMax (favorMatrix Q (freqZero L) (freqOne L) α δ) x) :
    x i = 0 :=
  eq_zero_of_isOneFlipLocalMax_of_margin_sub hx
    (favorMatrix_flipMargin_of_freqZero_ge Q hL hbin hα δ x h0) hδ

/-- Strict enforcement for `Q₂`: if `freq₁[i] ≥ α` (`α > 1 / 2`) and `δ` exceeds the row margin
bound at `i`, every one-flip local maximum of `escapeMatrix` satisfies `x i = 0`. -/
theorem eq_zero_of_isOneFlipLocalMax_escapeMatrix_of_large_delta [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} {L : Finset (ι → ℝ)} (hL : L.Nonempty) (hbin : ∀ y ∈ L, IsBinaryVec y)
    {α δ : ℝ} (hα : 1 / 2 < α) {i : ι} (h1 : α ≤ freqOne L i)
    (hδ : |Q i i| + ∑ j ∈ Finset.univ.erase i, |Q i j + Q j i| < δ)
    {x : ι → ℝ} (hx : IsOneFlipLocalMax (escapeMatrix Q (freqZero L) (freqOne L) α δ) x) :
    x i = 0 :=
  eq_zero_of_isOneFlipLocalMax_of_margin_sub hx
    (escapeMatrix_flipMargin_of_freqOne_ge Q hL hbin hα δ x h1) hδ

/-- Strict enforcement for `Q₂`: if `freq₀[i] ≥ α` (`α > 1 / 2`) and `δ` exceeds the row margin
bound at `i`, every one-flip local maximum of `escapeMatrix` satisfies `x i = 1`. -/
theorem eq_one_of_isOneFlipLocalMax_escapeMatrix_of_large_delta [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} {L : Finset (ι → ℝ)} (hL : L.Nonempty) (hbin : ∀ y ∈ L, IsBinaryVec y)
    {α δ : ℝ} (hα : 1 / 2 < α) {i : ι} (h0 : α ≤ freqZero L i)
    (hδ : |Q i i| + ∑ j ∈ Finset.univ.erase i, |Q i j + Q j i| < δ)
    {x : ι → ℝ} (hx : IsOneFlipLocalMax (escapeMatrix Q (freqZero L) (freqOne L) α δ) x) :
    x i = 1 :=
  eq_one_of_isOneFlipLocalMax_of_margin_add hx
    (escapeMatrix_flipMargin_of_freqZero_ge Q hL hbin hα δ x h0) hδ

/-- At `α = 1`, if some `x ∈ L` satisfies `x i = 1`, then `freq₀[i] < 1` and
`favorDelta ... 1 δ i = if 1 ≤ freqOne L i then δ else 0`. -/
theorem favorDelta_one_of_mem_of_eq_one {L : Finset (ι → ℝ)} {x : ι → ℝ} (hx : x ∈ L)
    (δ : ℝ) {i : ι} (hxi : x i = 1) :
    favorDelta (freqZero L) (freqOne L) 1 δ i = if 1 ≤ freqOne L i then δ else 0 := by
  have hnot0 : ¬(1 ≤ freqZero L i) := fun hle ↦ by
    linarith [((freqZero_eq_one_iff L i).mp (le_antisymm (freqZero_le_one L i) hle)).2 x hx]
  simp [favorDelta_def, hnot0]

/-- At `α = 1`, if some `x ∈ L` satisfies `x i = 0`, then `freq₁[i] < 1` and
`favorDelta ... 1 δ i = if 1 ≤ freqZero L i then -δ else 0`. -/
theorem favorDelta_one_of_mem_of_eq_zero {L : Finset (ι → ℝ)} {x : ι → ℝ} (hx : x ∈ L)
    (δ : ℝ) {i : ι} (hxi : x i = 0) :
    favorDelta (freqZero L) (freqOne L) 1 δ i = if 1 ≤ freqZero L i then -δ else 0 := by
  have hnot1 : ¬(1 ≤ freqOne L i) := fun hle ↦ by
    linarith [((freqOne_eq_one_iff L i).mp (le_antisymm (freqOne_le_one L i) hle)).2 x hx]
  simp [favorDelta_def, hnot1]

/-- At `α = 1`, `Q₁` shifts the objective of every `x ∈ L` by the constant `δ` times the number
of consensus-`1` coordinates in `L`. -/
theorem quboObj_favorMatrix_sub_of_alpha_one [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    {L : Finset (ι → ℝ)} (hbin : ∀ y ∈ L, IsBinaryVec y) (δ : ℝ) {x : ι → ℝ} (hx : x ∈ L) :
    quboObj (favorMatrix Q (freqZero L) (freqOne L) 1 δ) 0 0 x - quboObj Q 0 0 x =
      ((Finset.univ.filter fun i ↦ 1 ≤ freqOne L i).card : ℝ) * δ := by
  rw [quboObj_favorMatrix_sub Q (freqZero L) (freqOne L) 1 δ (hbin x hx)]
  have hterm :
      ∀ i : ι,
        favorDelta (freqZero L) (freqOne L) 1 δ i * x i = if 1 ≤ freqOne L i then δ else 0 := by
    intro i
    rcases (isBinaryVec_iff x).mp (hbin x hx) i with h0 | h1
    · have hnot1 : ¬(1 ≤ freqOne L i) := fun hle ↦ by
        linarith [((freqOne_eq_one_iff L i).mp (le_antisymm (freqOne_le_one L i) hle)).2 x hx]
      simp [h0, hnot1]
    · rw [favorDelta_one_of_mem_of_eq_one hx δ h1, h1, mul_one]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

/-- At `α = 1`, `Q₂` shifts the objective of every `x ∈ L` by `-δ` times the number of
consensus-`1` coordinates in `L`. -/
theorem quboObj_escapeMatrix_sub_of_alpha_one [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    {L : Finset (ι → ℝ)} (hbin : ∀ y ∈ L, IsBinaryVec y) (δ : ℝ) {x : ι → ℝ} (hx : x ∈ L) :
    quboObj (escapeMatrix Q (freqZero L) (freqOne L) 1 δ) 0 0 x - quboObj Q 0 0 x =
      -(((Finset.univ.filter fun i ↦ 1 ≤ freqOne L i).card : ℝ) * δ) := by
  linarith [quboObj_favorMatrix_sub_of_alpha_one Q hbin δ hx,
    quboObj_favorMatrix_add_escapeMatrix Q (freqZero L) (freqOne L) 1 δ (hbin x hx)]

end MatrixTransformations

section EliteSetMetrics

variable {ι : Type*} [Fintype ι]

/-- Mean pairwise Hamming distance `μ_d = ∑_{a, b ∈ L, a ≠ b} d(a, b) / |L|` measuring elite-set
diversity (Section 3 of `arXiv:2104.01709v1`, line 382). -/
noncomputable def meanHammingDist (L : Finset (ι → ℝ)) : ℝ :=
  let : DecidableEq (ι → ℝ) := Classical.decEq _
  let : DecidableEq ℝ := Classical.decEq _
  (∑ a ∈ L, ∑ b ∈ L with a ≠ b, (hammingDist a b : ℝ)) / (L.card : ℝ)

lemma meanHammingDist_def (L : Finset (ι → ℝ)) :
    meanHammingDist L =
      (let : DecidableEq (ι → ℝ) := Classical.decEq _
       let : DecidableEq ℝ := Classical.decEq _
       (∑ a ∈ L, ∑ b ∈ L with a ≠ b, (hammingDist a b : ℝ)) / (L.card : ℝ)) := by rfl

lemma meanHammingDist_eq [DecidableEq (ι → ℝ)] [DecidableEq ℝ] (L : Finset (ι → ℝ)) :
    meanHammingDist L =
      (∑ a ∈ L, ∑ b ∈ L with a ≠ b, (hammingDist a b : ℝ)) / (L.card : ℝ) := by
  rw [meanHammingDist_def]; dsimp only
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hfilt :
      @Finset.filter _ (fun b ↦ a ≠ b) (fun b ↦ @instDecidableNot _ (Classical.decEq _ a b)) L =
        L.filter (fun b ↦ a ≠ b) := by
    ext b; simp
  rw [hfilt]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1
  change @hammingDist _ _ _ (fun _ ↦ Classical.decEq ℝ) a b = hammingDist a b
  rw [Subsingleton.elim (fun _ : ι ↦ Classical.decEq ℝ) (fun _ ↦ inferInstance)]

@[simp] lemma meanHammingDist_empty : meanHammingDist (∅ : Finset (ι → ℝ)) = 0 := by
  classical rw [meanHammingDist_eq]; simp

@[simp] lemma meanHammingDist_singleton (x : ι → ℝ) :
    meanHammingDist ({x} : Finset (ι → ℝ)) = 0 := by
  classical rw [meanHammingDist_eq]; simp [Finset.filter_singleton]

/-- Mean QUBO objective value `μ_Obj = (∑_{x ∈ L} xᵀ Q x) / |L|` measuring elite-set solution
quality (Section 3 of `arXiv:2104.01709v1`, line 382). -/
noncomputable def meanQuboObj (Q : Matrix ι ι ℝ) (L : Finset (ι → ℝ)) : ℝ :=
  (∑ x ∈ L, quboObj Q 0 0 x) / (L.card : ℝ)

lemma meanQuboObj_def (Q : Matrix ι ι ℝ) (L : Finset (ι → ℝ)) :
    meanQuboObj Q L = (∑ x ∈ L, quboObj Q 0 0 x) / (L.card : ℝ) := by rfl

@[simp] lemma meanQuboObj_empty (Q : Matrix ι ι ℝ) :
    meanQuboObj Q (∅ : Finset (ι → ℝ)) = 0 := by
  rw [meanQuboObj_def]; simp

@[simp] lemma meanQuboObj_singleton (Q : Matrix ι ι ℝ) (x : ι → ℝ) :
    meanQuboObj Q ({x} : Finset (ι → ℝ)) = quboObj Q 0 0 x := by
  rw [meanQuboObj_def]; simp

/-- `meanHammingDist L` is always nonnegative. -/
theorem meanHammingDist_nonneg (L : Finset (ι → ℝ)) : 0 ≤ meanHammingDist L := by
  classical rw [meanHammingDist_eq]; positivity

/-- For an empty or singleton set `L` (`L.card ≤ 1`), `meanHammingDist L = 0`. -/
theorem meanHammingDist_eq_zero_of_card_le_one {L : Finset (ι → ℝ)} (hL : L.card ≤ 1) :
    meanHammingDist L = 0 := by
  classical
  rw [meanHammingDist_eq]
  have hsum : (∑ a ∈ L, ∑ b ∈ L with a ≠ b, (hammingDist a b : ℝ)) = 0 :=
    Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦
      absurd (Finset.card_le_one.mp hL a ha b (Finset.mem_filter.mp hb).1)
        (Finset.mem_filter.mp hb).2
  simp [hsum]

/-- `meanHammingDist L` is bounded above by `((L.card - 1 : ℕ) : ℝ) * Fintype.card ι`. -/
theorem meanHammingDist_le (L : Finset (ι → ℝ)) :
    meanHammingDist L ≤ ((L.card - 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ) := by
  classical
  by_cases hcard : L.card = 0
  · rw [meanHammingDist_eq]; simp [hcard]
  · rw [meanHammingDist_eq, div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard))]
    have hinner :
        ∀ a ∈ L,
          (∑ b ∈ L with a ≠ b, (hammingDist a b : ℝ)) ≤
            ((L.card - 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ) := by
      intro a ha
      have hsub : (L.filter fun b ↦ a ≠ b) ⊆ L.erase a := fun b hb ↦
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hb).2.symm, (Finset.mem_filter.mp hb).1⟩
      have hcard_le : (L.filter fun b ↦ a ≠ b).card ≤ L.card - 1 :=
        (Finset.card_le_card hsub).trans (Finset.card_erase_of_mem ha).le
      calc
        (∑ b ∈ L with a ≠ b, (hammingDist a b : ℝ))
          ≤ ∑ _b ∈ L with a ≠ _b, (Fintype.card ι : ℝ) :=
              Finset.sum_le_sum fun b _ ↦ by
                exact_mod_cast hammingDist_le_card_fintype (x := a) (y := b)
        _ = ((L.filter fun b ↦ a ≠ b).card : ℝ) * (Fintype.card ι : ℝ) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((L.card - 1 : ℕ) : ℝ) * (Fintype.card ι : ℝ) := by gcongr
    convert Finset.sum_le_sum hinner
    simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Exact coordinate-frequency identity for the diversity metric `μ_d` on binary sets:
`meanHammingDist L = 2 * |L| * ∑ i, freq₀[i] * freq₁[i]`. -/
theorem meanHammingDist_eq_two_mul_card_mul_sum_freq {L : Finset (ι → ℝ)}
    (hbin : ∀ x ∈ L, IsBinaryVec x) :
    meanHammingDist L = 2 * (L.card : ℝ) * ∑ i : ι, freqZero L i * freqOne L i := by
  classical
  by_cases hL : L.Nonempty
  · have hne : (L.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hL)
    rw [meanHammingDist_eq]
    have hdrop :
        (∑ a ∈ L, ∑ b ∈ L with a ≠ b, (hammingDist a b : ℝ)) =
          ∑ a ∈ L, ∑ b ∈ L, (hammingDist a b : ℝ) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    have hdist : ∀ a b : ι → ℝ,
        (hammingDist a b : ℝ) = ∑ i : ι, if a i ≠ b i then (1 : ℝ) else 0 := fun a b ↦ by
      rw [hammingDist, ← Finset.sum_boole]
    have hswap :
        (∑ a ∈ L, ∑ b ∈ L, (hammingDist a b : ℝ)) =
          ∑ i : ι, ∑ a ∈ L, ∑ b ∈ L, if a i ≠ b i then (1 : ℝ) else 0 := by
      simp_rw [hdist]
      exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    have hcoord :
        ∀ i : ι,
          (∑ a ∈ L, ∑ b ∈ L, if a i ≠ b i then (1 : ℝ) else 0) =
            2 * ((L.filter fun x ↦ x i = 0).card : ℝ) *
              ((L.filter fun x ↦ x i = 1).card : ℝ) := by
      intro i
      have hinner :
          ∀ a ∈ L,
            (∑ b ∈ L, if a i ≠ b i then (1 : ℝ) else 0) =
              (if a i = 0 then ((L.filter fun b ↦ b i = 1).card : ℝ) else 0) +
              (if a i = 1 then ((L.filter fun b ↦ b i = 0).card : ℝ) else 0) := by
        intro a ha
        rcases (isBinaryVec_iff a).mp (hbin a ha) i with ha0 | ha1
        · simp only [ha0, ↓reduceIte, zero_ne_one, add_zero]
          rw [Finset.sum_congr rfl fun b hb ↦ show
            (if (0 : ℝ) ≠ b i then (1 : ℝ) else 0) = if b i = (1 : ℝ) then (1 : ℝ) else 0 by
              rcases (isBinaryVec_iff b).mp (hbin b hb) i with hb | hb <;> simp [hb],
            Finset.sum_boole]
        · simp only [ha1, ↓reduceIte, one_ne_zero, zero_add]
          rw [Finset.sum_congr rfl fun b hb ↦ show
            (if (1 : ℝ) ≠ b i then (1 : ℝ) else 0) = if b i = (0 : ℝ) then (1 : ℝ) else 0 by
              rcases (isBinaryVec_iff b).mp (hbin b hb) i with hb | hb <;> simp [hb],
            Finset.sum_boole]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
      simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hdrop, hswap]
    simp_rw [hcoord, freqZero_eq, freqOne_eq]
    rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hne]
  · rw [Finset.not_nonempty_iff_eq_empty] at hL; subst hL; simp

/-- Tight diversity upper bound on binary sets: `meanHammingDist L ≤ (|L| / 2) * |ι|`. -/
theorem meanHammingDist_le_half_card_mul_of_isBinaryVec {L : Finset (ι → ℝ)}
    (hbin : ∀ x ∈ L, IsBinaryVec x) :
    meanHammingDist L ≤ (L.card : ℝ) / 2 * (Fintype.card ι : ℝ) := by
  by_cases hL : L.Nonempty
  · rw [meanHammingDist_eq_two_mul_card_mul_sum_freq hbin]
    have hsum_le : (∑ i : ι, freqZero L i * freqOne L i) ≤ (Fintype.card ι : ℝ) * (1 / 4) := by
      calc
        (∑ i : ι, freqZero L i * freqOne L i)
          ≤ ∑ _i : ι, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              have hsum := freqZero_add_freqOne hL hbin i
              nlinarith [sq_nonneg (freqZero L i - freqOne L i)]
        _ = (Fintype.card ι : ℝ) * (1 / 4) := by simp [Finset.sum_const, nsmul_eq_mul]
    calc
      2 * (L.card : ℝ) * ∑ i : ι, freqZero L i * freqOne L i
        ≤ 2 * (L.card : ℝ) * ((Fintype.card ι : ℝ) * (1 / 4)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (L.card : ℝ) / 2 * (Fintype.card ι : ℝ) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hL; subst hL; simp

/-- If every element of a nonempty set `L` has objective at most `B`, then `meanQuboObj Q L ≤ B`. -/
theorem meanQuboObj_le_of_forall_le {Q : Matrix ι ι ℝ} {L : Finset (ι → ℝ)} (hL : L.Nonempty)
    {B : ℝ} (hB : ∀ x ∈ L, quboObj Q 0 0 x ≤ B) :
    meanQuboObj Q L ≤ B := by
  rw [meanQuboObj_def, div_le_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hL))]
  calc
    (∑ x ∈ L, quboObj Q 0 0 x) ≤ ∑ _x ∈ L, B := Finset.sum_le_sum hB
    _ = B * (L.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- If every element of a nonempty set `L` has objective at least `B`, then
`B ≤ meanQuboObj Q L`. -/
theorem le_meanQuboObj_of_forall_le {Q : Matrix ι ι ℝ} {L : Finset (ι → ℝ)} (hL : L.Nonempty)
    {B : ℝ} (hB : ∀ x ∈ L, B ≤ quboObj Q 0 0 x) :
    B ≤ meanQuboObj Q L := by
  rw [meanQuboObj_def, le_div_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hL))]
  calc
    B * (L.card : ℝ) = ∑ _x ∈ L, B := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ L, quboObj Q 0 0 x := Finset.sum_le_sum hB

end EliteSetMetrics

section ConcreteWitnesses

private lemma vec3_ne_of_coord {a b : Fin 3 → ℝ} (k : Fin 3) (h : a k ≠ b k) : a ≠ b :=
  fun hab ↦ h (congrFun hab k)

private lemma isBinaryVec_vec3 (x₀ x₁ x₂ : ℝ) :
    IsBinaryVec (![x₀, x₁, x₂] : Fin 3 → ℝ) ↔
      (x₀ = 0 ∨ x₀ = 1) ∧ (x₁ = 0 ∨ x₁ = 1) ∧ (x₂ = 0 ∨ x₂ = 1) := by
  rw [isBinaryVec_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]; simp

private lemma flipMargin_exampleQ_sol001 :
    flipMargin exampleQ ![0, 0, 1] 0 = -16 ∧
    flipMargin exampleQ ![0, 0, 1] 1 = -16 ∧
    flipMargin exampleQ ![0, 0, 1] 2 = 9 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [flipMargin_def, show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide,
      Finset.sum_pair (by decide)]; simp; norm_num
  · rw [flipMargin_def, show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide,
      Finset.sum_pair (by decide)]; simp; norm_num
  · rw [flipMargin_def, show (Finset.univ.erase (2 : Fin 3)) = {0, 1} by decide,
      Finset.sum_pair (by decide)]; simp

/-- Concrete `Fin 3` witness evaluating `μ_d` and `μ_Obj` on the complete set of one-flip local
optima `L₁ = {[0, 0, 1], [1, 1, 0]}` of `exampleQ`. -/
theorem learning_exampleQ_localOptima_metrics_witness :
    let L₁ : Finset (Fin 3 → ℝ) := {![0, 0, 1], ![1, 1, 0]}
    L₁.Nonempty ∧
    (∀ x ∈ L₁, IsOneFlipLocalMax exampleQ x) ∧
    meanHammingDist L₁ = 3 ∧
    meanQuboObj exampleQ L₁ = 9 / 2 := by
  dsimp only
  set L₁ : Finset (Fin 3 → ℝ) := {![0, 0, 1], ![1, 1, 0]}
  have hne : (![0, 0, 1] : Fin 3 → ℝ) ≠ ![1, 1, 0] := vec3_ne_of_coord 0 (by norm_num)
  have hL₁_nonempty : L₁.Nonempty := ⟨![0, 0, 1], by simp [L₁]⟩
  have hL₁_opt : ∀ x ∈ L₁, IsOneFlipLocalMax exampleQ x := by
    intro x hx; simp only [L₁, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact isOneFlipLocalMax_exampleQ_sol001
    · exact isOneFlipLocalMax_exampleQ_sol110
  have hL₁_bin : ∀ x ∈ L₁, IsBinaryVec x := fun x hx ↦ (hL₁_opt x hx).1
  have hcard : L₁.card = 2 := Finset.card_pair hne
  have hfreq0 : ∀ i : Fin 3, freqZero L₁ i = 1 / 2 := fun i ↦ by
    rw [freqZero_eq, hcard]
    fin_cases i <;> simp [L₁, Finset.filter_insert, Finset.filter_singleton]
  have hfreq1 : ∀ i : Fin 3, freqOne L₁ i = 1 / 2 := fun i ↦ by
    linarith [freqZero_add_freqOne hL₁_nonempty hL₁_bin i, hfreq0 i]
  have hham : meanHammingDist L₁ = 3 := by
    rw [meanHammingDist_eq_two_mul_card_mul_sum_freq hL₁_bin, hcard]
    simp_rw [hfreq0, hfreq1]; simp; norm_num
  have hobj : meanQuboObj exampleQ L₁ = 9 / 2 := by
    rw [meanQuboObj_def, Finset.sum_pair hne, hcard,
      quboObj_exampleQ_sol001_and_neighbors.1, quboObj_exampleQ_sol110_and_neighbors.1]; norm_num
  exact ⟨hL₁_nonempty, hL₁_opt, hham, hobj⟩

/-- Concrete `Fin 3` joint non-vacuity and sharpness witness for Algorithms 1 and 2 on `exampleQ`:
for `L₂ = {[1, 0, 1], [1, 1, 0], [1, 1, 1]}`, `α = 19 / 20`, and `δ = 30`, coordinate `0` meets
the threshold while coordinate `1` does not, large `δ = 30` strictly enforces `x 0 = 1` on `Q₁`
and `x 0 = 0` on `Q₂`, whereas small `δ = 1` does not force `x 0 = 1` because `[0, 0, 1]` remains
a one-flip local maximum of `Q₁`. -/
theorem learning_algorithm1_algorithm2_witness :
    let L₂ : Finset (Fin 3 → ℝ) := {![1, 0, 1], ![1, 1, 0], ![1, 1, 1]}
    let α : ℝ := 19 / 20
    let δ : ℝ := 30
    (1 / 2 : ℝ) < α ∧
    α ≤ freqOne L₂ 0 ∧
    ¬(α ≤ freqOne L₂ 1) ∧
    favorDelta (freqZero L₂) (freqOne L₂) α δ 0 = 30 ∧
    favorDelta (freqZero L₂) (freqOne L₂) α δ 1 = 0 ∧
    (∀ x, IsOneFlipLocalMax (favorMatrix exampleQ (freqZero L₂) (freqOne L₂) α δ) x →
      x 0 = 1) ∧
    (∀ x, IsOneFlipLocalMax (escapeMatrix exampleQ (freqZero L₂) (freqOne L₂) α δ) x →
      x 0 = 0) ∧
    IsOneFlipLocalMax (favorMatrix exampleQ (freqZero L₂) (freqOne L₂) α 1) ![0, 0, 1] ∧
    ¬(∀ x, IsOneFlipLocalMax (favorMatrix exampleQ (freqZero L₂) (freqOne L₂) α 1) x →
      x 0 = 1) := by
  dsimp only
  set L₂ : Finset (Fin 3 → ℝ) := {![1, 0, 1], ![1, 1, 0], ![1, 1, 1]}
  have h12 : (![1, 0, 1] : Fin 3 → ℝ) ≠ ![1, 1, 0] := vec3_ne_of_coord 1 (by norm_num)
  have h13 : (![1, 0, 1] : Fin 3 → ℝ) ≠ ![1, 1, 1] := vec3_ne_of_coord 1 (by norm_num)
  have h23 : (![1, 1, 0] : Fin 3 → ℝ) ≠ ![1, 1, 1] := vec3_ne_of_coord 2 (by norm_num)
  have hL₂_nonempty : L₂.Nonempty := ⟨![1, 0, 1], by simp [L₂]⟩
  have hL₂_bin : ∀ y ∈ L₂, IsBinaryVec y := by
    intro y hy; simp only [L₂, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact (isBinaryVec_vec3 1 0 1).mpr ⟨Or.inr rfl, Or.inl rfl, Or.inr rfl⟩
    · exact (isBinaryVec_vec3 1 1 0).mpr ⟨Or.inr rfl, Or.inr rfl, Or.inl rfl⟩
    · exact (isBinaryVec_vec3 1 1 1).mpr ⟨Or.inr rfl, Or.inr rfl, Or.inr rfl⟩
  have hcard : L₂.card = 3 := by simp [L₂, Finset.card_insert_of_notMem, h12, h13, h23]
  have hf1_0 : freqOne L₂ 0 = 1 := (freqOne_eq_one_iff L₂ 0).mpr ⟨hL₂_nonempty, fun y hy ↦ by
    simp only [L₂, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> rfl⟩
  have hf1_1 : freqOne L₂ 1 = 2 / 3 := by
    rw [freqOne_eq, hcard, show L₂.filter (fun y : Fin 3 → ℝ ↦ y 1 = 1) = {![1, 1, 0], ![1, 1, 1]}
      by simp only [L₂, Finset.filter_insert, Finset.filter_singleton]; norm_num,
      Finset.card_pair h23]; norm_num
  have hf1_2 : freqOne L₂ 2 = 2 / 3 := by
    rw [freqOne_eq, hcard, show L₂.filter (fun y : Fin 3 → ℝ ↦ y 2 = 1) = {![1, 0, 1], ![1, 1, 1]}
      by simp only [L₂, Finset.filter_insert, Finset.filter_singleton]; norm_num,
      Finset.card_pair h13]; norm_num
  have hα : (1 / 2 : ℝ) < 19 / 20 := by norm_num
  have h1_0_ge : (19 / 20 : ℝ) ≤ freqOne L₂ 0 := by rw [hf1_0]; norm_num
  have h1_1_not : ¬((19 / 20 : ℝ) ≤ freqOne L₂ 1) := by rw [hf1_1]; norm_num
  have h0_1_not : ¬((19 / 20 : ℝ) ≤ freqZero L₂ 1) := by
    linarith [freqZero_add_freqOne hL₂_nonempty hL₂_bin 1, hf1_1]
  have h1_2_not : ¬((19 / 20 : ℝ) ≤ freqOne L₂ 2) := by rw [hf1_2]; norm_num
  have h0_2_not : ¬((19 / 20 : ℝ) ≤ freqZero L₂ 2) := by
    linarith [freqZero_add_freqOne hL₂_nonempty hL₂_bin 2, hf1_2]
  have hdelta_0 : favorDelta (freqZero L₂) (freqOne L₂) (19 / 20) 30 0 = 30 :=
    favorDelta_of_freqOne_ge hL₂_nonempty hL₂_bin hα 30 h1_0_ge
  have hdelta_1 : ∀ d : ℝ, favorDelta (freqZero L₂) (freqOne L₂) (19 / 20) d 1 = 0 := fun _ ↦ by
    simp [favorDelta_def, h0_1_not, h1_1_not]
  have hdelta_2 : ∀ d : ℝ, favorDelta (freqZero L₂) (freqOne L₂) (19 / 20) d 2 = 0 := fun _ ↦ by
    simp [favorDelta_def, h0_2_not, h1_2_not]
  have hrow0 :
      |exampleQ 0 0| + ∑ j ∈ Finset.univ.erase (0 : Fin 3), |exampleQ 0 j + exampleQ j 0| < 30 := by
    rw [show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide, Finset.sum_pair (by decide)]
    simp; norm_num
  have hsmall_opt :
      IsOneFlipLocalMax (favorMatrix exampleQ (freqZero L₂) (freqOne L₂) (19 / 20) 1)
        ![0, 0, 1] := by
    rw [isOneFlipLocalMax_iff_sign]
    refine ⟨isOneFlipLocalMax_exampleQ_sol001.1, fun i ↦ ?_⟩
    fin_cases i
    · change (flipMargin _ _ 0 < 0 → _ = 0) ∧ (0 < flipMargin _ _ 0 → _ = 1)
      rw [favorMatrix_flipMargin_of_freqOne_ge exampleQ hL₂_nonempty hL₂_bin hα 1 _ h1_0_ge,
        flipMargin_exampleQ_sol001.1]; norm_num
    · change (flipMargin _ _ 1 < 0 → _ = 0) ∧ (0 < flipMargin _ _ 1 → _ = 1)
      rw [flipMargin_favorMatrix, hdelta_1 1, flipMargin_exampleQ_sol001.2.1]; norm_num
    · change (flipMargin _ _ 2 < 0 → _ = 0) ∧ (0 < flipMargin _ _ 2 → _ = 1)
      rw [flipMargin_favorMatrix, hdelta_2 1, flipMargin_exampleQ_sol001.2.2]; norm_num
  exact ⟨hα, h1_0_ge, h1_1_not, hdelta_0, hdelta_1 30,
    fun _ hx ↦ eq_one_of_isOneFlipLocalMax_favorMatrix_of_large_delta hL₂_nonempty hL₂_bin hα
      h1_0_ge hrow0 hx,
    fun _ hx ↦ eq_zero_of_isOneFlipLocalMax_escapeMatrix_of_large_delta hL₂_nonempty hL₂_bin hα
      h1_0_ge hrow0 hx,
    hsmall_opt, fun h ↦ by have h0 := h ![0, 0, 1] hsmall_opt; norm_num at h0⟩

end ConcreteWitnesses

end Papers.arxiv_2104_01709

end
