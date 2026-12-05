module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Mohammadi, Sophie Stevens, "Attaining
   the Exponent 5/4 for the Sum-Product Problem in Finite Fields", arXiv:2103.08252,
   https://arxiv.org/abs/2103.08252, DOI: https://doi.org/10.1093/imrn/rnab338. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.BalogSzemerediGowers
public import PaperLib.Combinatorics.Additive.DyadicPigeonhole
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Moment Energies, Plünnecke–Ruzsa Bounds, and Energy Regularisation

This module formalizes Section 2 (*Preliminaries* and Subsection 2.1 *Regularisation arguments*)
of Ali Mohammadi and Sophie Stevens, *"Attaining the exponent 5/4 for the sum-product problem in
finite fields"* (`arXiv:2103.08252`):

1. **Logarithmic scale factor (`logFactor`)**: `log (max |A| 2)`, providing a uniform
   strictly positive logarithmic factor valid for all finite sets including `|A| ≤ 1`.
2. **Higher-moment multiplicative and additive energies (`mulMomentEnergy`,
   `addMomentEnergy`)**: `\E_k^\times(A, B) = \sum_{x \in A / B} r_{A / B}(x)^k` and
   `\E_k(A, B) = \sum_{x \in A - B} r_{A - B}(x)^k`, together with monotonicity, `k = 1` and
   `k = 2` specializations, upper bounds `(|A||B|)(min |A| |B|)^{k-1}`, and unit-gap dyadic
   pigeonholing (`exists_dyadicShell_mulMomentEnergy`).
3. **Zero-guarded field ratio sets and multiplicative moment energies (`fieldDivSet`,
   `fieldDivRep`, `fieldMulMomentEnergy`, `toUnitsFinset`)**: canonical
   division-by-zero guards excluding `0` from denominators and bridging nonzero subsets of a field
   `F` to the commutative group of units `Fˣ`.
4. **Iterated Plünnecke–Ruzsa inequalities (Lemma 1, ``)**: bounds on `|kA - lA|`
   and `|A^k / A^l|` in terms of both `|A + A|` / `|A * A|` and `|A - A|` / `|A / A|`.
5. **Xue–Rudnev energy regularisation (Lemma 2, ``)**: extraction of dense
   subsets `C ⊆ B ⊆ A` and a dyadic shell `S_τ ⊆ B - B` (`B / B`) such that `\E_k(B) \approx
   |S_τ| \tau^k` and `r_{S_τ + B}(c) \approx |S_τ| \tau / |A|` for all `c ∈ C`.
6. **Rudnev–Stevens stopping-time regularisation (Lemma 3, ``)**: iterative
   retention of `\E_s` under any high-density refinement rule `\mathcal{R}_\epsilon`.

## Main declarations

* `logFactor`, `mulMomentEnergy`, `addMomentEnergy`.
* `fieldDivSet`, `fieldDivRep`, `fieldMulMomentEnergy`, `toUnitsFinset`.
* `card_pow_div_pow_le_zpow`, `card_nsmul_sub_nsmul_le_zpow`,
  `card_pow_div_pow_le_of_div_zpow`, `card_nsmul_sub_nsmul_le_of_sub_zpow` (Lemma 1).
* `exists_subsets_mulMomentEnergy_regular`,
  `exists_subsets_addMomentEnergy_regular` (Lemma 2).
* `exists_subset_mulMomentEnergy_regularisation`,
  `exists_subset_addMomentEnergy_regularisation`,
  `exists_subset_mulMomentEnergy_regularisation_logFactor`,
  `exists_subset_addMomentEnergy_regularisation_logFactor` (Lemma 3).

## Source correspondence

`main.tex`:
* Lines 136–158 (Preliminaries: representation functions, `\E_k`, `\E_k^\times`, Cauchy–Schwarz,
  dyadic pigeonholing): `mulMomentEnergy`, `addMomentEnergy`,
  `fieldDivSet`, `fieldDivRep`, `fieldMulMomentEnergy`,
  `exists_dyadicShell_mulMomentEnergy`, `exists_dyadicShell_addMomentEnergy`.
* Lemma 1 (``, lines 161–167): `card_nsmul_sub_nsmul_le_zpow`,
  `card_pow_div_pow_le_zpow`, `card_nsmul_sub_nsmul_mul_pow_le`,
  `card_pow_div_pow_mul_pow_le`, and difference/ratio variants.
* Lemma 2 (``, lines 173–177):
  `exists_subsets_addMomentEnergy_regular`,
  `exists_subsets_mulMomentEnergy_regular`.
* Lemma 3 (``, lines 181–187):
  `exists_subset_addMomentEnergy_regularisation`,
  `exists_subset_mulMomentEnergy_regularisation`.

## Formalization notes

None in this module (Lemmas 1, 2, and 3 hold in full generality over commutative groups).
-/

@[expose] public section

namespace Papers.arxiv_2103_08252

open Finset
open scoped BigOperators Pointwise Combinatorics.Additive

/-! ### 1. Logarithmic Scale Factor -/

section LogFactor

/-- Uniform positive logarithmic factor `\log(\max(|A|, 2))` suppressing degenerate `\log 0` and
`\log 1` zeros when `|A| ≤ 1` while coinciding with `\log |A|` for all `|A| ≥ 2`. -/
noncomputable def logFactor (n : ℕ) : ℝ :=
  Real.log (max (n : ℝ) 2)

/-- Definitional unfolding of `Finset.logFactor`. -/
lemma logFactor_def (n : ℕ) : logFactor n = Real.log (max (n : ℝ) 2) := rfl

/-- For `n ≥ 2`, `logFactor n = Real.log n`. -/
lemma logFactor_of_two_le {n : ℕ} (hn : 2 ≤ n) : logFactor n = Real.log (n : ℝ) := by
  rw [logFactor_def, max_eq_left (by exact_mod_cast hn)]

/-- `logFactor n ≥ Real.log 2` for every `n : ℕ`. -/
lemma log_two_le_logFactor (n : ℕ) : Real.log 2 ≤ logFactor n :=
  Real.log_le_log zero_lt_two (le_max_right (n : ℝ) 2)

/-- `logFactor n > 2 / 3` for every `n : ℕ`. -/
lemma two_div_three_lt_logFactor (n : ℕ) : (2 / 3 : ℝ) < logFactor n :=
  lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) (log_two_le_logFactor n)

/-- `logFactor n` is strictly positive for every `n : ℕ`. -/
lemma logFactor_pos (n : ℕ) : 0 < logFactor n :=
  lt_trans (by norm_num) (two_div_three_lt_logFactor n)

/-- `1 / 2 ≤ logFactor n` for every `n : ℕ`. -/
lemma half_le_logFactor (n : ℕ) : (1 / 2 : ℝ) ≤ logFactor n :=
  le_trans (by norm_num) (two_div_three_lt_logFactor n).le

/-- Monotonicity of `Finset.logFactor`. -/
lemma logFactor_mono {m n : ℕ} (h : m ≤ n) : logFactor m ≤ logFactor n :=
  Real.log_le_log (lt_of_lt_of_le zero_lt_two (le_max_right (m : ℝ) 2))
    (max_le_max_right 2 (by exact_mod_cast h))

/-- `Real.log n ≤ logFactor n` for every `n : ℕ` (including `n = 0` and `n = 1`). -/
lemma log_le_logFactor (n : ℕ) : Real.log (n : ℝ) ≤ logFactor n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [Nat.cast_zero, Real.log_zero]; exact (logFactor_pos 0).le
  · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) (le_max_left _ _)

/-- `n ≤ exp (logFactor n)` for every `n : ℕ`. -/
lemma natCast_le_exp_logFactor (n : ℕ) : (n : ℝ) ≤ Real.exp (logFactor n) := by
  rw [logFactor_def, Real.exp_log (lt_of_lt_of_le zero_lt_two (le_max_right (n : ℝ) 2))]
  exact le_max_left _ _

/-- Dyadic-shell denominator bound `2 + 2 log₂ M ≤ 6 logFactor n` whenever `1 ≤ M ≤ max n 2`. -/
lemma two_add_two_mul_logb_le_six_mul_logFactor {M : ℝ} (n : ℕ) (h1 : 1 ≤ M)
    (hM : M ≤ max (n : ℝ) 2) :
    2 + 2 * Real.logb 2 M ≤ 6 * logFactor n := by
  have hlogb : Real.logb 2 M ≤ Real.logb 2 (max (n : ℝ) 2) :=
    Real.logb_le_logb_of_le one_lt_two (lt_of_lt_of_le zero_lt_one h1) hM
  rw [logFactor_def]
  linarith [two_add_two_mul_logb_le_six_mul_log (le_max_right (n : ℝ) 2)]

end LogFactor

/-! ### 2. Higher-Moment Multiplicative and Additive Energies -/

section MomentEnergyGroup

variable {G : Type*} [Group G] [DecidableEq G]

@[to_additive]
private lemma inv_subset_inv_of_subset {B₁ B₂ : Finset G} (h : B₁ ⊆ B₂) : B₁⁻¹ ⊆ B₂⁻¹ := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_inv.mp hx
  exact mem_inv.mpr ⟨y, h hy, rfl⟩

/-- The `k`-th moment multiplicative energy `\E_k^\times(A, B) = \sum_{x \in A / B} r_{A / B}(x)^k`
of two finite subsets `A, B` of a group `G`, where `r_{A / B}(x) = A.convolution B⁻¹ x`. -/
@[to_additive /-- The `k`-th moment additive energy
`\E_k(A, B) = \sum_{x \in A - B} r_{A - B}(x)^k` of two finite subsets `A, B` of an additive group
`G`, where `r_{A - B}(x) = A.addConvolution (-B) x`. -/]
noncomputable def mulMomentEnergy (A B : Finset G) (k : ℝ) : ℝ :=
  ∑ x ∈ A / B, (A.convolution B⁻¹ x : ℝ) ^ k

/-- Definitional unfolding of `Finset.mulMomentEnergy`. -/
@[to_additive /-- Definitional unfolding of `Finset.addMomentEnergy`. -/]
lemma mulMomentEnergy_def (A B : Finset G) (k : ℝ) :
    mulMomentEnergy A B k = ∑ x ∈ A / B, (A.convolution B⁻¹ x : ℝ) ^ k := rfl

/-- `\E_k^\times(\emptyset, B) = 0`. -/
@[to_additive (attr := simp) /-- `\E_k(\emptyset, B) = 0`. -/]
lemma mulMomentEnergy_empty_left (B : Finset G) (k : ℝ) :
    mulMomentEnergy (∅ : Finset G) B k = 0 := by
  simp [mulMomentEnergy_def]

/-- `\E_k^\times(A, \emptyset) = 0`. -/
@[to_additive (attr := simp) /-- `\E_k(A, \emptyset) = 0`. -/]
lemma mulMomentEnergy_empty_right (A : Finset G) (k : ℝ) :
    mulMomentEnergy A (∅ : Finset G) k = 0 := by
  simp [mulMomentEnergy_def]

/-- Nonnegativity of `Finset.mulMomentEnergy` for every real exponent `k`. -/
@[to_additive /-- Nonnegativity of `Finset.addMomentEnergy` for every real exponent `k`. -/]
lemma mulMomentEnergy_nonneg (A B : Finset G) (k : ℝ) : 0 ≤ mulMomentEnergy A B k :=
  sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) k

/-- Strict positivity of `Finset.mulMomentEnergy` for nonempty `A` and `B`. -/
@[to_additive /-- Strict positivity of `Finset.addMomentEnergy` for nonempty `A` and `B`. -/]
lemma mulMomentEnergy_pos {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) (k : ℝ) :
    0 < mulMomentEnergy A B k := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have hmem : a / b ∈ A / B := div_mem_div ha hb
  have hconv : 0 < A.convolution B⁻¹ (a / b) := by
    rw [convolution_pos, ← div_eq_mul_inv]; exact hmem
  exact sum_pos' (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) k)
    ⟨a / b, hmem, Real.rpow_pos_of_pos (Nat.cast_pos.mpr hconv) k⟩

/-- At `k = 1`, `mulMomentEnergy A B 1 = |A| * |B|`. -/
@[to_additive (attr := simp) addMomentEnergy_one
/-- At `k = 1`, `addMomentEnergy A B 1 = |A| * |B|`. -/]
lemma mulMomentEnergy_one (A B : Finset G) :
    mulMomentEnergy A B 1 = (#A : ℝ) * (#B : ℝ) := by
  rw [mulMomentEnergy_def, div_eq_mul_inv]
  simp_rw [Real.rpow_one]
  exact_mod_cast (sum_convolution A B⁻¹).trans (by rw [card_inv])

/-- Pointwise monotonicity of `convolution` with respect to subset inclusion. -/
@[to_additive addConvolution_mono]
lemma convolution_mono {A₁ A₂ B₁ B₂ : Finset G} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (x : G) :
    A₁.convolution B₁ x ≤ A₂.convolution B₂ x :=
  card_le_card (filter_subset_filter _ (product_subset_product hA hB))

/-- Monotonicity of `mulMomentEnergy` in both sets when `0 ≤ k`. -/
@[to_additive /-- Monotonicity of `addMomentEnergy` in both sets when `0 ≤ k`. -/]
lemma mulMomentEnergy_mono {A₁ A₂ B₁ B₂ : Finset G} {k : ℝ}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (hk : 0 ≤ k) :
    mulMomentEnergy A₁ B₁ k ≤ mulMomentEnergy A₂ B₂ k := by
  rw [mulMomentEnergy_def, mulMomentEnergy_def]
  refine (sum_le_sum fun x _ ↦ Real.rpow_le_rpow (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (convolution_mono hA (inv_subset_inv_of_subset hB) x)) hk).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (div_subset_div hA hB)
    fun _ _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) k

/-- Left monotonicity of `mulMomentEnergy` when `0 ≤ k`. -/
@[to_additive]
lemma mulMomentEnergy_mono_left {A₁ A₂ : Finset G} (B : Finset G) {k : ℝ}
    (hA : A₁ ⊆ A₂) (hk : 0 ≤ k) :
    mulMomentEnergy A₁ B k ≤ mulMomentEnergy A₂ B k :=
  mulMomentEnergy_mono hA Subset.rfl hk

/-- Right monotonicity of `mulMomentEnergy` when `0 ≤ k`. -/
@[to_additive]
lemma mulMomentEnergy_mono_right (A : Finset G) {B₁ B₂ : Finset G} {k : ℝ}
    (hB : B₁ ⊆ B₂) (hk : 0 ≤ k) :
    mulMomentEnergy A B₁ k ≤ mulMomentEnergy A B₂ k :=
  mulMomentEnergy_mono Subset.rfl hB hk

/-- For `k ≥ 1`, `|A| * |B| ≤ mulMomentEnergy A B k`. -/
@[to_additive card_mul_card_le_addMomentEnergy
/-- For `k ≥ 1`, `|A| * |B| ≤ addMomentEnergy A B k`. -/]
lemma card_mul_card_le_mulMomentEnergy (A B : Finset G) {k : ℝ} (hk : 1 ≤ k) :
    (#A : ℝ) * (#B : ℝ) ≤ mulMomentEnergy A B k := by
  rw [← mulMomentEnergy_one A B, mulMomentEnergy_def, mulMomentEnergy_def]
  refine sum_le_sum fun x hx ↦ Real.rpow_le_rpow_of_exponent_le ?_ hk
  rw [Nat.one_le_cast, Nat.succ_le_iff, convolution_pos, ← div_eq_mul_inv]
  exact hx

/-- For `k ≥ 1` and nonempty `A`, `1 ≤ |A|^2 ≤ mulMomentEnergy A A k`. -/
@[to_additive one_le_addMomentEnergy_self]
lemma one_le_mulMomentEnergy_self {A : Finset G} (hA : A.Nonempty) {k : ℝ} (hk : 1 ≤ k) :
    1 ≤ mulMomentEnergy A A k := by
  have h1 : (1 : ℝ) ≤ (#A : ℝ) := Nat.one_le_cast.mpr hA.card_pos
  exact (by nlinarith : (1 : ℝ) ≤ (#A : ℝ) * (#A : ℝ)).trans
    (card_mul_card_le_mulMomentEnergy A A hk)

/-- Trivial upper bound `mulMomentEnergy A B k ≤ |A| * |B| * (min |A| |B|) ^ (k - 1)`
for `1 ≤ k`. -/
@[to_additive addMomentEnergy_le_card_mul_min_rpow
/-- Trivial upper bound `addMomentEnergy A B k ≤ |A| * |B| * (min |A| |B|) ^ (k - 1)` for
`1 ≤ k`. -/]
lemma mulMomentEnergy_le_card_mul_min_rpow (A B : Finset G) {k : ℝ} (hk : 1 ≤ k) :
    mulMomentEnergy A B k ≤
      (#A : ℝ) * (#B : ℝ) * (min (#A : ℝ) (#B : ℝ)) ^ (k - 1) := by
  rw [mulMomentEnergy_def]
  calc ∑ x ∈ A / B, (A.convolution B⁻¹ x : ℝ) ^ k
      = ∑ x ∈ A / B, (A.convolution B⁻¹ x : ℝ) * (A.convolution B⁻¹ x : ℝ) ^ (k - 1) := by
        refine sum_congr rfl fun x hx ↦ ?_
        have hpos : 0 < (A.convolution B⁻¹ x : ℝ) :=
          Nat.cast_pos.mpr (convolution_pos.mpr (div_eq_mul_inv A B ▸ hx))
        rw [← Real.rpow_one_add' hpos.le (by linarith), add_sub_cancel]
    _ ≤ ∑ x ∈ A / B, (A.convolution B⁻¹ x : ℝ) * (min (#A : ℝ) (#B : ℝ)) ^ (k - 1) := by
        refine sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by linarith)) (Nat.cast_nonneg _)
        exact le_min (Nat.cast_le.mpr convolution_le_card_left)
          (Nat.cast_le.mpr (convolution_le_card_right.trans (card_inv B).le))
    _ = (#A : ℝ) * (#B : ℝ) * (min (#A : ℝ) (#B : ℝ)) ^ (k - 1) := by
        rw [← sum_mul, ← mulMomentEnergy_one A B, mulMomentEnergy_def]
        simp_rw [Real.rpow_one]

/-- Self-energy upper bound `mulMomentEnergy A A k ≤ |A| ^ (k + 1)` for `1 ≤ k`. -/
@[to_additive]
lemma mulMomentEnergy_self_le_card_rpow (A : Finset G) {k : ℝ} (hk : 1 ≤ k) :
    mulMomentEnergy A A k ≤ (#A : ℝ) ^ (k + 1) := by
  obtain rfl | hA := A.eq_empty_or_nonempty
  · rw [mulMomentEnergy_empty_left, card_empty, Nat.cast_zero, Real.zero_rpow (by positivity)]
  · have hpos : 0 < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
    refine (mulMomentEnergy_le_card_mul_min_rpow A A hk).trans_eq ?_
    rw [min_self, mul_assoc, ← Real.rpow_one_add' hpos.le (by linarith),
      ← Real.rpow_one_add' hpos.le (by linarith)]
    ring_nf

/-- **Dyadic pigeonholing for `mulMomentEnergy`** (`main.tex` lines 153–158): for nonempty `A, B`
and any `k ≥ 0`, there exist `τ ∈ [1, min |A| |B|]` and a nonempty dyadic shell
`D = dyadicShell (A / B) (fun x ↦ (A.convolution B⁻¹ x : ℝ)) τ ⊆ A / B` such that
`τ ≤ r_{A / B}(x) < 2τ` on `D` and
`|D| * τ ^ k ≤ mulMomentEnergy A B k ≤ 6 * 2 ^ k * logFactor (min |A| |B|) * |D| * τ ^ k`. -/
@[to_additive
/-- **Dyadic pigeonholing for `addMomentEnergy`** (`main.tex` lines 153–158): for nonempty `A, B`
and any `k ≥ 0`, there exist `τ ∈ [1, min |A| |B|]` and a nonempty dyadic shell
`D = dyadicShell (A - B) (fun x ↦ (A.addConvolution (-B) x : ℝ)) τ ⊆ A - B` such that
`τ ≤ r_{A - B}(x) < 2τ` on `D` and
`|D| * τ ^ k ≤ addMomentEnergy A B k ≤ 6 * 2 ^ k * logFactor (min |A| |B|) * |D| * τ ^ k`. -/]
theorem exists_dyadicShell_mulMomentEnergy {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty)
    {k : ℝ} (hk : 0 ≤ k) :
    ∃ τ : ℝ,
      let D := dyadicShell (A / B) (fun x ↦ (A.convolution B⁻¹ x : ℝ)) τ
      D.Nonempty ∧
      1 ≤ τ ∧ τ ≤ min (#A : ℝ) (#B : ℝ) ∧
      (∀ x ∈ D, τ ≤ (A.convolution B⁻¹ x : ℝ) ∧ (A.convolution B⁻¹ x : ℝ) < 2 * τ) ∧
      (#D : ℝ) * τ ^ k ≤ mulMomentEnergy A B k ∧
      mulMomentEnergy A B k ≤
        6 * (2 : ℝ) ^ k * logFactor (min #A #B) * (#D : ℝ) * τ ^ k := by
  set f : G → ℝ := fun x ↦ (A.convolution B⁻¹ x : ℝ)
  set w : G → ℝ := fun x ↦ f x ^ (k - 1)
  set m : ℕ := min #A #B
  set M : ℝ := max (m : ℝ) 2
  have hM2 : 2 ≤ M := le_max_right _ _
  have hK : 0 < mulMomentEnergy A B k := mulMomentEnergy_pos hA hB k
  have hf_le_m : ∀ x ∈ A / B, f x ≤ (m : ℝ) := fun x _ ↦ by
    dsimp [f, m]
    rw [Nat.cast_min]
    exact le_min (Nat.cast_le.mpr convolution_le_card_left)
      (Nat.cast_le.mpr (convolution_le_card_right.trans (card_inv B).le))
  have hfM : ∀ x ∈ A / B, f x ≤ M := fun x hx ↦ (hf_le_m x hx).trans (le_max_left _ _)
  have hfw : ∀ x, 0 < f x → f x * w x = f x ^ k := fun x hpos ↦ by
    dsimp [w]
    calc f x * f x ^ (k - 1)
        = f x ^ (1 : ℝ) * f x ^ (k - 1) := by rw [Real.rpow_one]
      _ = f x ^ k := by rw [← Real.rpow_add hpos, add_sub_cancel]
  have hsum : mulMomentEnergy A B k ≤ ∑ x ∈ A / B, f x * w x := by
    rw [mulMomentEnergy_def]
    exact le_of_eq (sum_congr rfl fun x hx ↦
      (hfw x (Nat.cast_pos.mpr (convolution_pos.mpr (div_eq_mul_inv A B ▸ hx)))).symm)
  obtain ⟨τ, hne, hτ_lo, _, hreg, _, hlog_six, _, _⟩ :=
    exists_dyadicShell_sum_mul_ge_log_of_one_le hM2
      (fun x _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) hfM
      (fun x hx _ ↦ Nat.one_le_cast.mpr (convolution_pos.mpr (div_eq_mul_inv A B ▸ hx)))
      hK hsum
  set D := dyadicShell (A / B) f τ
  have ⟨x₀, hx₀⟩ := hne
  have hτ_le_m : τ ≤ (m : ℝ) :=
    (mem_dyadicShell_iff.mp hx₀).2.1.trans (hf_le_m x₀ (dyadicShell_subset hx₀))
  have h1τ : 1 ≤ τ := (le_max_left _ _).trans hτ_lo
  have hlo : (#D : ℝ) * τ ^ k ≤ mulMomentEnergy A B k := by
    calc (#D : ℝ) * τ ^ k
        = ∑ _x ∈ D, τ ^ k := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ D, f x ^ k := sum_le_sum fun x hx ↦
          Real.rpow_le_rpow (by linarith) (hreg x hx).1 hk
      _ ≤ mulMomentEnergy A B k := sum_le_sum_of_subset_of_nonneg dyadicShell_subset
          fun _ _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) k
  have hshell_up : ∑ x ∈ D, f x * w x ≤ (2 : ℝ) ^ k * (#D : ℝ) * τ ^ k := by
    calc ∑ x ∈ D, f x * w x
        = ∑ x ∈ D, f x ^ k := sum_congr rfl fun x hx ↦
          hfw x (lt_of_lt_of_le zero_lt_one (h1τ.trans (hreg x hx).1))
      _ ≤ ∑ _x ∈ D, (2 * τ) ^ k := sum_le_sum fun x hx ↦
          Real.rpow_le_rpow (Nat.cast_nonneg _) (hreg x hx).2.le hk
      _ = (2 : ℝ) ^ k * (#D : ℝ) * τ ^ k := by
          rw [sum_const, nsmul_eq_mul, Real.mul_rpow zero_le_two (by linarith)]; ring
  have hlog_eq : Real.log M = logFactor m := rfl
  rw [hlog_eq] at hlog_six
  have hden_pos : 0 < 6 * logFactor m := mul_pos (by norm_num) (logFactor_pos m)
  have hhi : mulMomentEnergy A B k ≤ 6 * (2 : ℝ) ^ k * logFactor m * (#D : ℝ) * τ ^ k := by
    have hmul := (div_le_iff₀ hden_pos).mp (hlog_six.trans hshell_up)
    linarith
  exact ⟨τ, hne, h1τ, by simpa [m, Nat.cast_min] using hτ_le_m, hreg, hlo, hhi⟩

end MomentEnergyGroup

section MomentEnergyCommGroup

variable {G : Type*} [CommGroup G] [DecidableEq G]

/-- At `k = 2` in a commutative group, `mulMomentEnergy A B 2 = Eₘ[A, B]`. -/
@[to_additive (attr := simp)
/-- At `k = 2` in a commutative additive group, `addMomentEnergy A B 2 = E[A, B]`. -/]
lemma mulMomentEnergy_two (A B : Finset G) :
    mulMomentEnergy A B 2 = (Eₘ[A, B] : ℝ) := by
  rw [mulMomentEnergy_def, mulEnergy_eq_sum_sq_convolution_inv, Nat.cast_sum]
  exact sum_congr rfl fun x _ ↦ by norm_cast

/-- Symmetry `mulMomentEnergy A B k = mulMomentEnergy B A k` in a commutative group. -/
@[to_additive
/-- Symmetry `addMomentEnergy A B k = addMomentEnergy B A k` in a commutative additive group. -/]
lemma mulMomentEnergy_comm (A B : Finset G) (k : ℝ) :
    mulMomentEnergy A B k = mulMomentEnergy B A k := by
  rw [mulMomentEnergy_def, mulMomentEnergy_def]
  refine sum_bij (fun x _ ↦ x⁻¹) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ inv_inj.mp h)
    (fun y hy ↦ ⟨y⁻¹, ?_, inv_inv y⟩) (fun x _ ↦ ?_)
  · rw [← inv_div]; exact mem_inv.mpr ⟨x, hx, rfl⟩
  · rw [← inv_div]; exact mem_inv.mpr ⟨y, hy, rfl⟩
  · rw [convolution_inv, inv_inv]

/-- Cauchy–Schwarz bound `(|A| * |B|) ^ 2 ≤ |A * B| * mulMomentEnergy A B 2`. -/
@[to_additive sq_card_mul_le_card_add_mul_addMomentEnergy_two]
lemma sq_card_mul_le_card_mul_mul_mulMomentEnergy_two (A B : Finset G) :
    ((#A : ℝ) * (#B : ℝ)) ^ 2 ≤ (#(A * B) : ℝ) * mulMomentEnergy A B 2 := by
  rw [mulMomentEnergy_two, mul_pow]
  exact_mod_cast le_card_mul_mul_mulEnergy A B

/-- Cauchy–Schwarz bound `(|A| * |B|) ^ 2 ≤ |A / B| * mulMomentEnergy A B 2`. -/
@[to_additive sq_card_mul_le_card_sub_mul_addMomentEnergy_two]
lemma sq_card_mul_le_card_div_mul_mulMomentEnergy_two (A B : Finset G) :
    ((#A : ℝ) * (#B : ℝ)) ^ 2 ≤ (#(A / B) : ℝ) * mulMomentEnergy A B 2 := by
  rw [mulMomentEnergy_two, mul_pow]
  exact_mod_cast card_sq_mul_card_sq_le_card_div_mul_mulEnergy A B

end MomentEnergyCommGroup

/-! ### 3. Zero-Guarded Field Ratio Sets, Multiplicative Moment Energy, and Units Bridge -/

section FieldBridge

variable {F : Type*} [Field F] [DecidableEq F]

/-- Zero-guarded ratio set `A / (B \ {0})` of two finite subsets `A, B` of a field `F`, excluding
division by zero (`b = 0`). -/
def fieldDivSet (A B : Finset F) : Finset F :=
  A / B.erase 0

/-- Definitional unfolding of `Finset.fieldDivSet`. -/
lemma fieldDivSet_def (A B : Finset F) : fieldDivSet A B = A / B.erase 0 := rfl

/-- Membership characterization of `Finset.fieldDivSet`. -/
@[simp]
lemma mem_fieldDivSet_iff {A B : Finset F} {x : F} :
    x ∈ fieldDivSet A B ↔ ∃ a ∈ A, ∃ b ∈ B, b ≠ 0 ∧ a / b = x := by
  simp only [fieldDivSet_def, mem_div, mem_erase]
  exact ⟨fun ⟨a, ha, b, ⟨hb0, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, hb0, h⟩,
    fun ⟨a, ha, b, hb, hb0, h⟩ ↦ ⟨a, ha, b, ⟨hb0, hb⟩, h⟩⟩

/-- `fieldDivSet ∅ B = ∅`. -/
@[simp]
lemma fieldDivSet_empty_left (B : Finset F) : fieldDivSet (∅ : Finset F) B = ∅ := by
  simp [fieldDivSet_def]

/-- `fieldDivSet A ∅ = ∅`. -/
lemma fieldDivSet_empty_right (A : Finset F) : fieldDivSet A (∅ : Finset F) = ∅ := by
  simp [fieldDivSet_def]

/-- `fieldDivSet A {0} = ∅`. -/
@[simp]
lemma fieldDivSet_singleton_zero (A : Finset F) : fieldDivSet A ({0} : Finset F) = ∅ := by
  simp [fieldDivSet_def]

/-- When `0 ∉ B`, `fieldDivSet A B` coincides with the pointwise Finset quotient `A / B`. -/
@[simp]
lemma fieldDivSet_of_zero_notMem (A : Finset F) {B : Finset F} (hB : (0 : F) ∉ B) :
    fieldDivSet A B = A / B := by
  rw [fieldDivSet_def, erase_eq_of_notMem hB]

/-- Inclusion `fieldDivSet A B ⊆ A / B`. -/
lemma fieldDivSet_subset_div (A B : Finset F) : fieldDivSet A B ⊆ A / B :=
  div_subset_div Subset.rfl (erase_subset 0 B)

/-- Cardinality comparison `#(fieldDivSet A B) ≤ #(A / B)`. -/
lemma card_fieldDivSet_le_card_div (A B : Finset F) : #(fieldDivSet A B) ≤ #(A / B) :=
  card_le_card (fieldDivSet_subset_div A B)

/-- Monotonicity of `Finset.fieldDivSet`. -/
lemma fieldDivSet_mono {A₁ A₂ B₁ B₂ : Finset F} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    fieldDivSet A₁ B₁ ⊆ fieldDivSet A₂ B₂ :=
  div_subset_div hA (erase_subset_erase 0 hB)

/-- Zero-guarded ratio representation function
`r_{A / B}(x) = |{(a, b) ∈ A × (B \ {0}) : a / b = x}|` on a field `F`. -/
def fieldDivRep (A B : Finset F) (x : F) : ℕ :=
  #{ab ∈ A ×ˢ B.erase 0 | ab.1 / ab.2 = x}

/-- Definitional unfolding of `Finset.fieldDivRep`. -/
lemma fieldDivRep_def (A B : Finset F) (x : F) :
    fieldDivRep A B x = #{ab ∈ A ×ˢ B.erase 0 | ab.1 / ab.2 = x} := rfl

/-- Zero-guarded `k`-th moment multiplicative energy
`\E_k^\times(A, B) = \sum_{x \in A / (B \setminus \{0\})} r_{A / B}(x)^k` on a field `F`. -/
noncomputable def fieldMulMomentEnergy (A B : Finset F) (k : ℝ) : ℝ :=
  ∑ x ∈ fieldDivSet A B, (fieldDivRep A B x : ℝ) ^ k

/-- Definitional unfolding of `Finset.fieldMulMomentEnergy`. -/
lemma fieldMulMomentEnergy_def (A B : Finset F) (k : ℝ) :
    fieldMulMomentEnergy A B k = ∑ x ∈ fieldDivSet A B, (fieldDivRep A B x : ℝ) ^ k := rfl

/-- `fieldMulMomentEnergy ∅ B k = 0`. -/
@[simp]
lemma fieldMulMomentEnergy_empty_left (B : Finset F) (k : ℝ) :
    fieldMulMomentEnergy (∅ : Finset F) B k = 0 := by
  simp [fieldMulMomentEnergy_def]

/-- `fieldMulMomentEnergy A ∅ k = 0`. -/
@[simp]
lemma fieldMulMomentEnergy_empty_right (A : Finset F) (k : ℝ) :
    fieldMulMomentEnergy A (∅ : Finset F) k = 0 := by
  simp [fieldMulMomentEnergy_def]

/-- Nonnegativity of `Finset.fieldMulMomentEnergy`. -/
lemma fieldMulMomentEnergy_nonneg (A B : Finset F) (k : ℝ) : 0 ≤ fieldMulMomentEnergy A B k :=
  sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) k

/-- Monotonicity of `Finset.fieldMulMomentEnergy` when `0 ≤ k`. -/
lemma fieldMulMomentEnergy_mono {A₁ A₂ B₁ B₂ : Finset F} {k : ℝ}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (hk : 0 ≤ k) :
    fieldMulMomentEnergy A₁ B₁ k ≤ fieldMulMomentEnergy A₂ B₂ k := by
  rw [fieldMulMomentEnergy_def, fieldMulMomentEnergy_def]
  refine (sum_le_sum fun x _ ↦ Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr ?_) hk).trans
    (sum_le_sum_of_subset_of_nonneg (fieldDivSet_mono hA hB)
      fun _ _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) k)
  exact card_le_card (filter_subset_filter _
    (product_subset_product hA (erase_subset_erase 0 hB)))

/-- Embedding of the nonzero elements `A \ {0}` of `A : Finset F` into the unit group `Fˣ`. -/
def toUnitsFinset (A : Finset F) : Finset Fˣ :=
  (A.erase 0).attach.map
    ⟨fun x ↦ Units.mk0 x.1 (mem_erase.mp x.2).1,
      fun _ _ h ↦ Subtype.ext (by simpa using congrArg ((↑) : Fˣ → F) h)⟩

/-- Membership characterization of `Finset.toUnitsFinset`. -/
@[simp]
lemma mem_toUnitsFinset {A : Finset F} {u : Fˣ} :
    u ∈ toUnitsFinset A ↔ (u : F) ∈ A := by
  simp only [toUnitsFinset, mem_map, mem_attach, true_and, Subtype.exists]
  refine ⟨fun ⟨a, ha, hu⟩ ↦ ?_, fun hu ↦ ⟨(u : F), mem_erase.mpr ⟨u.ne_zero, hu⟩, Units.ext rfl⟩⟩
  rw [← hu]; exact (mem_erase.mp ha).2

/-- `toUnitsFinset (A.erase 0) = toUnitsFinset A`. -/
@[simp]
lemma toUnitsFinset_erase_zero (A : Finset F) :
    toUnitsFinset (A.erase 0) = toUnitsFinset A := by
  ext u; simp [u.ne_zero]

/-- Cardinality `#(toUnitsFinset A) = #(A.erase 0)`. -/
@[simp]
lemma card_toUnitsFinset (A : Finset F) : #(toUnitsFinset A) = #(A.erase 0) := by
  simp [toUnitsFinset]

/-- When `0 ∉ A`, `#(toUnitsFinset A) = #A`. -/
lemma card_toUnitsFinset_of_zero_notMem {A : Finset F} (hA : (0 : F) ∉ A) :
    #(toUnitsFinset A) = #A := by
  rw [card_toUnitsFinset, erase_eq_of_notMem hA]

/-- Monotonicity of `Finset.toUnitsFinset`. -/
lemma toUnitsFinset_mono {A B : Finset F} (h : A ⊆ B) :
    toUnitsFinset A ⊆ toUnitsFinset B :=
  fun _ hu ↦ mem_toUnitsFinset.mpr (h (mem_toUnitsFinset.mp hu))

section OfUnits

omit [DecidableEq F]

/-- Mapping a subset `S : Finset Fˣ` back into `F` via coercion `Fˣ → F`. -/
def ofUnitsFinset (S : Finset Fˣ) : Finset F :=
  S.map ⟨((↑) : Fˣ → F), Units.val_injective⟩

/-- Membership characterization of `Finset.ofUnitsFinset`. -/
@[simp]
lemma mem_ofUnitsFinset {S : Finset Fˣ} {x : F} :
    x ∈ ofUnitsFinset S ↔ ∃ u ∈ S, (u : F) = x := by
  simp [ofUnitsFinset]

/-- `0` never belongs to `ofUnitsFinset S`. -/
lemma zero_notMem_ofUnitsFinset (S : Finset Fˣ) : (0 : F) ∉ ofUnitsFinset S := by
  rw [mem_ofUnitsFinset]
  rintro ⟨u, _, hu⟩
  exact u.ne_zero hu

/-- `#(ofUnitsFinset S) = #S`. -/
@[simp]
lemma card_ofUnitsFinset (S : Finset Fˣ) : #(ofUnitsFinset S) = #S :=
  card_map _

end OfUnits

/-- Round-trip `toUnitsFinset (ofUnitsFinset S) = S`. -/
@[simp]
lemma toUnitsFinset_ofUnitsFinset (S : Finset Fˣ) :
    toUnitsFinset (ofUnitsFinset S) = S := by
  ext u
  simp only [mem_toUnitsFinset, mem_ofUnitsFinset, Units.val_inj, exists_eq_right]

/-- Round-trip `ofUnitsFinset (toUnitsFinset A) = A.erase 0`. -/
@[simp]
lemma ofUnitsFinset_toUnitsFinset (A : Finset F) :
    ofUnitsFinset (toUnitsFinset A) = A.erase 0 := by
  ext x
  simp only [mem_ofUnitsFinset, mem_toUnitsFinset, mem_erase]
  exact ⟨fun ⟨u, hu, hval⟩ ↦ ⟨hval ▸ u.ne_zero, hval ▸ hu⟩,
    fun ⟨hx0, hx⟩ ↦ ⟨Units.mk0 x hx0, hx, rfl⟩⟩

/-- `ofUnitsFinset (S * T) = ofUnitsFinset S * ofUnitsFinset T`. -/
@[simp]
lemma ofUnitsFinset_mul (S T : Finset Fˣ) :
    ofUnitsFinset (S * T) = ofUnitsFinset S * ofUnitsFinset T := by
  ext x
  simp only [mem_ofUnitsFinset, mem_mul]
  constructor
  · rintro ⟨w, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    exact ⟨u, ⟨u, hu, rfl⟩, v, ⟨v, hv, rfl⟩, Units.val_mul u v⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u * v, ⟨u, hu, v, hv, rfl⟩, Units.val_mul u v⟩

/-- `ofUnitsFinset (S / T) = fieldDivSet (ofUnitsFinset S) (ofUnitsFinset T)`. -/
@[simp]
lemma ofUnitsFinset_div (S T : Finset Fˣ) :
    ofUnitsFinset (S / T) = fieldDivSet (ofUnitsFinset S) (ofUnitsFinset T) := by
  ext x
  simp only [mem_ofUnitsFinset, mem_div, mem_fieldDivSet_iff]
  constructor
  · rintro ⟨w, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    exact ⟨u, ⟨u, hu, rfl⟩, v, ⟨v, hv, rfl⟩, v.ne_zero, (Units.val_div_eq_div_val u v).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, _, rfl⟩
    exact ⟨u / v, ⟨u, hu, v, hv, rfl⟩, Units.val_div_eq_div_val u v⟩

/-- `#(toUnitsFinset A * toUnitsFinset B) ≤ #(A * B)`. -/
lemma card_mul_toUnitsFinset_le (A B : Finset F) :
    #(toUnitsFinset A * toUnitsFinset B) ≤ #(A * B) := by
  rw [← card_ofUnitsFinset, ofUnitsFinset_mul, ofUnitsFinset_toUnitsFinset,
    ofUnitsFinset_toUnitsFinset]
  exact card_le_card (mul_subset_mul (erase_subset 0 A) (erase_subset 0 B))

/-- `#(toUnitsFinset A / toUnitsFinset B) ≤ #(fieldDivSet A B)`. -/
lemma card_div_toUnitsFinset_le (A B : Finset F) :
    #(toUnitsFinset A / toUnitsFinset B) ≤ #(fieldDivSet A B) := by
  rw [← card_ofUnitsFinset, ofUnitsFinset_div, ofUnitsFinset_toUnitsFinset,
    ofUnitsFinset_toUnitsFinset]
  exact card_le_card (fieldDivSet_mono (erase_subset 0 A) (erase_subset 0 B))

/-- Exact representation-count bridge: for every unit `u : Fˣ`,
`fieldDivRep A B (u : F) = (toUnitsFinset A).convolution (toUnitsFinset B)⁻¹ u`. -/
lemma fieldDivRep_coe_unit (A B : Finset F) (u : Fˣ) :
    fieldDivRep A B (u : F) = (toUnitsFinset A).convolution (toUnitsFinset B)⁻¹ u := by
  rw [fieldDivRep_def, ← card_div_eq]
  refine card_bij (fun ab hab ↦ (Units.mk0 ab.1 ?_, Units.mk0 ab.2 ?_))
    (fun ab hab ↦ ?_) (fun ab₁ _ ab₂ _ h ↦ ?_) (fun uv huv ↦ ?_)
  · rcases mem_filter.mp hab with ⟨_, heq⟩
    intro h0; rw [h0, zero_div] at heq; exact u.ne_zero heq.symm
  · exact (mem_erase.mp (mem_product.mp (mem_filter.mp hab).1).2).1
  · rcases mem_filter.mp hab with ⟨hp, heq⟩
    rcases mem_product.mp hp with ⟨ha, hb⟩
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_toUnitsFinset.mpr ha,
      mem_toUnitsFinset.mpr (mem_erase.mp hb).2⟩, Units.ext ?_⟩
    simpa [Units.val_div_eq_div_val] using heq
  · exact Prod.ext (by simpa using congrArg ((↑) : Fˣ → F) (Prod.mk.inj h).1)
      (by simpa using congrArg ((↑) : Fˣ → F) (Prod.mk.inj h).2)
  · rcases mem_filter.mp huv with ⟨hp, heq⟩
    rcases mem_product.mp hp with ⟨huA, hvB⟩
    refine ⟨((uv.1 : F), (uv.2 : F)), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_toUnitsFinset.mp huA, mem_erase.mpr ⟨uv.2.ne_zero, mem_toUnitsFinset.mp hvB⟩⟩, ?_⟩, ?_⟩
    · simpa [Units.val_div_eq_div_val] using congrArg ((↑) : Fˣ → F) heq
    · exact Prod.ext (Units.ext rfl) (Units.ext rfl)

/-- **Units bridge for `fieldMulMomentEnergy`**: whenever `0 ∉ A` (even if `0 ∈ B`),
`fieldMulMomentEnergy A B k = mulMomentEnergy (toUnitsFinset A) (toUnitsFinset B) k`. -/
theorem fieldMulMomentEnergy_eq_mulMomentEnergy_toUnitsFinset {A : Finset F} (hA : (0 : F) ∉ A)
    (B : Finset F) (k : ℝ) :
    fieldMulMomentEnergy A B k =
      mulMomentEnergy (toUnitsFinset A) (toUnitsFinset B) k := by
  have hdiv : fieldDivSet A B = ofUnitsFinset (toUnitsFinset A / toUnitsFinset B) := by
    rw [ofUnitsFinset_div, ofUnitsFinset_toUnitsFinset, ofUnitsFinset_toUnitsFinset,
      erase_eq_of_notMem hA, fieldDivSet_def, fieldDivSet_def, erase_idem]
  rw [fieldMulMomentEnergy_def, hdiv, ofUnitsFinset, sum_map, mulMomentEnergy_def]
  exact sum_congr rfl fun u _ ↦ by
    change (fieldDivRep A B (u : F) : ℝ) ^ k = _; rw [fieldDivRep_coe_unit]

/-- Multiplicative `2`-energy comparison `Eₘ[ofUnitsFinset S, ofUnitsFinset T] = Eₘ[S, T]`. -/
@[simp]
lemma mulEnergy_ofUnitsFinset (S T : Finset Fˣ) :
    Eₘ[ofUnitsFinset S, ofUnitsFinset T] = Eₘ[S, T] := by
  rw [mulEnergy, mulEnergy]
  refine (card_bij (fun x _ ↦ ((x.1.1.val, x.1.2.val), (x.2.1.val, x.2.2.val)))
    (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_) (fun ⟨⟨y11, y12⟩, ⟨y21, y22⟩⟩ hy ↦ ?_)).symm
  · rcases mem_filter.mp hx with ⟨hp, heq⟩
    rcases mem_product.mp hp with ⟨h1, h2⟩
    rcases mem_product.mp h1 with ⟨ha1, ha2⟩
    rcases mem_product.mp h2 with ⟨hb1, hb2⟩
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
      ⟨mem_ofUnitsFinset.mpr ⟨_, ha1, rfl⟩, mem_ofUnitsFinset.mpr ⟨_, ha2, rfl⟩⟩,
      mem_product.mpr ⟨mem_ofUnitsFinset.mpr ⟨_, hb1, rfl⟩,
        mem_ofUnitsFinset.mpr ⟨_, hb2, rfl⟩⟩⟩, ?_⟩
    simpa [Units.val_mul] using congrArg ((↑) : Fˣ → F) heq
  · have h1 := Prod.mk.inj h
    have h11 := Prod.mk.inj h1.1
    have h12 := Prod.mk.inj h1.2
    exact Prod.ext (Prod.ext (Units.ext h11.1) (Units.ext h11.2))
      (Prod.ext (Units.ext h12.1) (Units.ext h12.2))
  · rcases mem_filter.mp hy with ⟨hp, heq⟩
    rcases mem_product.mp hp with ⟨h1, h2⟩
    rcases mem_product.mp h1 with ⟨hu1, hu2⟩
    obtain ⟨u1, hu1', rfl⟩ := mem_ofUnitsFinset.mp hu1
    obtain ⟨u2, hu2', rfl⟩ := mem_ofUnitsFinset.mp hu2
    rcases mem_product.mp h2 with ⟨hv1, hv2⟩
    obtain ⟨v1, hv1', rfl⟩ := mem_ofUnitsFinset.mp hv1
    obtain ⟨v2, hv2', rfl⟩ := mem_ofUnitsFinset.mp hv2
    refine ⟨((u1, u2), (v1, v2)), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_product.mpr ⟨hu1', hu2'⟩, mem_product.mpr ⟨hv1', hv2'⟩⟩,
      Units.ext (by simpa [Units.val_mul] using heq)⟩, rfl⟩

/-- Decomposition of `Eₘ[C, U]` when `0 ∉ C` (`main.tex` line 233):
`Eₘ[C, U] ≤ Eₘ[C, U.erase 0] + #C ^ 2`. -/
lemma mulEnergy_le_mulEnergy_erase_zero_add_sq {C : Finset F} (hC : (0 : F) ∉ C)
    (U : Finset F) :
    Eₘ[C, U] ≤ Eₘ[C, U.erase 0] + #C ^ 2 := by
  by_cases hU0 : (0 : F) ∈ U
  · rw [mulEnergy, mulEnergy]
    let Q := ((C ×ˢ C) ×ˢ U ×ˢ U).filter fun x ↦ x.1.1 * x.2.1 = x.1.2 * x.2.2
    let Q₁ := ((C ×ˢ C) ×ˢ U.erase 0 ×ˢ U.erase 0).filter
      fun x ↦ x.1.1 * x.2.1 = x.1.2 * x.2.2
    have hsub : Q ⊆ Q₁ ∪ ((C ×ˢ C).map
        ⟨fun cc ↦ (cc, ((0 : F), (0 : F))), fun _ _ h ↦ (Prod.mk.inj h).1⟩) := by
      intro ⟨⟨c₁, c₂⟩, ⟨u₁, u₂⟩⟩ hx
      rcases mem_filter.mp hx with ⟨hp, heq⟩
      rcases mem_product.mp hp with ⟨hcc, huu⟩
      rcases mem_product.mp hcc with ⟨hc₁, hc₂⟩
      rcases mem_product.mp huu with ⟨hu₁, hu₂⟩
      have hc₁0 : c₁ ≠ 0 := fun h0 ↦ hC (h0 ▸ hc₁)
      have hc₂0 : c₂ ≠ 0 := fun h0 ↦ hC (h0 ▸ hc₂)
      by_cases hu₁0 : u₁ = 0
      · have hu₂0 : u₂ = 0 := by
          rw [hu₁0, mul_zero] at heq
          exact (mul_eq_zero.mp heq.symm).resolve_left hc₂0
        rw [hu₁0, hu₂0]
        exact mem_union_right _ (mem_map.mpr ⟨(c₁, c₂), mem_product.mpr ⟨hc₁, hc₂⟩, rfl⟩)
      · have hu₂0 : u₂ ≠ 0 := fun h0 ↦ by
          rw [h0, mul_zero] at heq
          exact mul_ne_zero hc₁0 hu₁0 heq
        exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hcc, mem_product.mpr
          ⟨mem_erase.mpr ⟨hu₁0, hu₁⟩, mem_erase.mpr ⟨hu₂0, hu₂⟩⟩⟩, heq⟩)
    calc #Q ≤ #(Q₁ ∪ _) := card_le_card hsub
      _ ≤ #Q₁ + #((C ×ˢ C).map _) := card_union_le _ _
      _ = #Q₁ + #C ^ 2 := by rw [card_map, card_product, sq]
  · rw [erase_eq_of_notMem hU0]; exact Nat.le_add_right _ _

end FieldBridge

/-! ### 4. Iterated Plünnecke–Ruzsa Inequalities (Lemma 1) -/

section PluenneckeRuzsa

variable {G : Type*} [CommGroup G] [DecidableEq G]

/-- **Lemma 1 (``, `main.tex` lines 161–167)**: for any finite nonempty subset `A`
of a commutative group and all integers `k, l ≥ 0`,
`|A^k / A^l| ≤ |A * A| ^ (k + l) / |A| ^ (k + l - 1)` (stated with `zpow` so `k = l = 0` is exact
without `ℕ`-subtraction truncation). -/
@[to_additive card_nsmul_sub_nsmul_le_zpow
/-- **Lemma 1 (``, `main.tex` lines 161–167)**: for any finite nonempty subset `A`
of a commutative additive group and all integers `k, l ≥ 0`,
`|kA - lA| ≤ |A + A| ^ (k + l) / |A| ^ (k + l - 1)`. -/]
theorem card_pow_div_pow_le_zpow {A : Finset G} (hA : A.Nonempty) (k l : ℕ) :
    (#(A ^ k / A ^ l) : ℝ) ≤
      (#(A * A) : ℝ) ^ (k + l) / (#A : ℝ) ^ ((k : ℤ) + (l : ℤ) - 1) := by
  have hpr := pluennecke_ruzsa_inequality_pow_div_pow_mul hA A k l
  have hreal : (#(A ^ k / A ^ l) : ℝ) ≤ ((#(A * A) : ℝ) / (#A : ℝ)) ^ (k + l) * (#A : ℝ) := by
    simpa using (NNRat.cast_le (K := ℝ)).mpr hpr
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  refine hreal.trans_eq ?_
  have hz : (#A : ℝ) ^ (k + l) = (#A : ℝ) ^ ((k : ℤ) + (l : ℤ) - 1) * (#A : ℝ) := by
    calc (#A : ℝ) ^ (k + l)
        = (#A : ℝ) ^ ((k + l : ℕ) : ℤ) := (zpow_natCast _ _).symm
      _ = (#A : ℝ) ^ (((k : ℤ) + (l : ℤ) - 1) + (1 : ℤ)) := by congr 1; omega
      _ = (#A : ℝ) ^ ((k : ℤ) + (l : ℤ) - 1) * (#A : ℝ) ^ (1 : ℤ) := zpow_add₀ hApos.ne' _ _
      _ = (#A : ℝ) ^ ((k : ℤ) + (l : ℤ) - 1) * (#A : ℝ) := by rw [zpow_one]
  rw [div_pow, div_mul_eq_mul_div, hz, mul_div_mul_right _ _ hApos.ne']

/-- Difference/ratio variant of **Lemma 1** from `pluennecke_ruzsa_inequality_pow_div_pow_div`:
`|A^k / A^l| ≤ |A / A| ^ (k + l) / |A| ^ (k + l - 1)`. -/
@[to_additive card_nsmul_sub_nsmul_le_of_sub_zpow
/-- Difference variant of **Lemma 1**:
`|kA - lA| ≤ |A - A| ^ (k + l) / |A| ^ (k + l - 1)`. -/]
theorem card_pow_div_pow_le_of_div_zpow {A : Finset G} (hA : A.Nonempty) (k l : ℕ) :
    (#(A ^ k / A ^ l) : ℝ) ≤
      (#(A / A) : ℝ) ^ (k + l) / (#A : ℝ) ^ ((k : ℤ) + (l : ℤ) - 1) := by
  have hpr := pluennecke_ruzsa_inequality_pow_div_pow_div hA A k l
  have hreal : (#(A ^ k / A ^ l) : ℝ) ≤ ((#(A / A) : ℝ) / (#A : ℝ)) ^ (k + l) * (#A : ℝ) := by
    simpa using (NNRat.cast_le (K := ℝ)).mpr hpr
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  refine hreal.trans_eq ?_
  have hz : (#A : ℝ) ^ (k + l) = (#A : ℝ) ^ ((k : ℤ) + (l : ℤ) - 1) * (#A : ℝ) := by
    calc (#A : ℝ) ^ (k + l)
        = (#A : ℝ) ^ ((k + l : ℕ) : ℤ) := (zpow_natCast _ _).symm
      _ = (#A : ℝ) ^ (((k : ℤ) + (l : ℤ) - 1) + (1 : ℤ)) := by congr 1; omega
      _ = (#A : ℝ) ^ ((k : ℤ) + (l : ℤ) - 1) * (#A : ℝ) ^ (1 : ℤ) := zpow_add₀ hApos.ne' _ _
      _ = (#A : ℝ) ^ ((k : ℤ) + (l : ℤ) - 1) * (#A : ℝ) := by rw [zpow_one]
  rw [div_pow, div_mul_eq_mul_div, hz, mul_div_mul_right _ _ hApos.ne']

/-- Polynomial-cleared `ℕ` form of **Lemma 1** when `1 ≤ k + l`:
`#(A ^ k / A ^ l) * #A ^ (k + l - 1) ≤ #(A * A) ^ (k + l)`. -/
@[to_additive card_nsmul_sub_nsmul_mul_pow_le
/-- Polynomial-cleared `ℕ` form of **Lemma 1** when `1 ≤ k + l`:
`#(k • A - l • A) * #A ^ (k + l - 1) ≤ #(A + A) ^ (k + l)`. -/]
theorem card_pow_div_pow_mul_pow_le (A : Finset G) {k l : ℕ} (hkl : 1 ≤ k + l) :
    #(A ^ k / A ^ l) * #A ^ (k + l - 1) ≤ #(A * A) ^ (k + l) := by
  obtain rfl | hA := A.eq_empty_or_nonempty
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hl : l ≠ 0 := by omega
      rw [Finset.empty_pow hl, div_empty, card_empty, zero_mul]
      exact Nat.zero_le _
    · rw [Finset.empty_pow hk.ne', empty_div, card_empty, zero_mul]
      exact Nat.zero_le _
  · have h := card_pow_div_pow_le_zpow hA k l
    have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
    have hz : (#A : ℝ) ^ ((k : ℤ) + (l : ℤ) - 1) = (#A : ℝ) ^ (k + l - 1) := by
      rw [show (k : ℤ) + (l : ℤ) - 1 = ((k + l - 1 : ℕ) : ℤ) by omega, zpow_natCast]
    rw [hz, le_div_iff₀ (pow_pos hApos _)] at h
    exact_mod_cast h

/-- Polynomial-cleared `ℕ` difference/ratio form of **Lemma 1** when `1 ≤ k + l`:
`#(A ^ k / A ^ l) * #A ^ (k + l - 1) ≤ #(A / A) ^ (k + l)`. -/
@[to_additive card_nsmul_sub_nsmul_mul_pow_le_of_sub
/-- Polynomial-cleared `ℕ` difference form of **Lemma 1** when `1 ≤ k + l`:
`#(k • A - l • A) * #A ^ (k + l - 1) ≤ #(A - A) ^ (k + l)`. -/]
theorem card_pow_div_pow_mul_pow_le_of_div (A : Finset G) {k l : ℕ} (hkl : 1 ≤ k + l) :
    #(A ^ k / A ^ l) * #A ^ (k + l - 1) ≤ #(A / A) ^ (k + l) := by
  obtain rfl | hA := A.eq_empty_or_nonempty
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hl : l ≠ 0 := by omega
      rw [Finset.empty_pow hl, div_empty, card_empty, zero_mul]
      exact Nat.zero_le _
    · rw [Finset.empty_pow hk.ne', empty_div, card_empty, zero_mul]
      exact Nat.zero_le _
  · have h := card_pow_div_pow_le_of_div_zpow hA k l
    have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
    have hz : (#A : ℝ) ^ ((k : ℤ) + (l : ℤ) - 1) = (#A : ℝ) ^ (k + l - 1) := by
      rw [show (k : ℤ) + (l : ℤ) - 1 = ((k + l - 1 : ℕ) : ℤ) by omega, zpow_natCast]
    rw [hz, le_div_iff₀ (pow_pos hApos _)] at h
    exact_mod_cast h

end PluenneckeRuzsa

/-! ### 5. Xue–Rudnev Energy Regularisation (Lemma 2) -/

section XueRegularisation

private lemma rpow_sub_rpow_ge_sub_mul {u v k : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (hk : 1 ≤ k) :
    (u - v) * u ^ (k - 1) ≤ u ^ k - v ^ k := by
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · rw [sub_zero, Real.zero_rpow (by positivity : k ≠ 0), sub_zero]
    rcases eq_or_lt_of_le hvu with rfl | hu_pos
    · simp [Real.zero_rpow (by positivity : k ≠ 0)]
    · rw [← Real.rpow_one_add' hu_pos.le (by linarith), add_sub_cancel]
  · have hu_pos : 0 < u := lt_of_lt_of_le hv_pos hvu
    have hq_pos : 0 < v / u := div_pos hv_pos hu_pos
    have hq1 : v / u ≤ 1 := (div_le_one hu_pos).mpr hvu
    have hpow : (v / u) ^ k ≤ v / u := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hq_pos hq1 hk
    have hv_eq : v ^ k = (v / u) ^ k * u ^ k := by
      rw [← Real.mul_rpow hq_pos.le hu_pos.le, div_mul_cancel₀ _ hu_pos.ne']
    have huk : u ^ k = u * u ^ (k - 1) := by
      rw [← Real.rpow_one_add' hu_pos.le (by linarith), add_sub_cancel]
    have hmul : (v / u) * u ^ k = v * u ^ (k - 1) := by
      rw [huk, ← mul_assoc, div_mul_cancel₀ _ hu_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hu_pos.le k)]

variable {G : Type*} [CommGroup G] [DecidableEq G]

@[to_additive]
private lemma sum_mul_convolution_shell_eq (B S : Finset G) :
    ∑ b ∈ B, S.convolution B b = ∑ s ∈ S, B.convolution B⁻¹ s := by
  rw [show ∑ b ∈ B, S.convolution B b =
      #((S ×ˢ B).filter fun sb ↦ sb.1 * sb.2 ∈ B) by
    simp only [convolution, sum_card_fiberwise_eq_card_filter]]
  simp_rw [← card_div_eq]
  rw [sum_card_fiberwise_eq_card_filter]
  refine card_bij (fun p _ ↦ (p.1 * p.2, p.2)) (fun ⟨s, b'⟩ hp ↦ ?_)
    (fun ⟨s₁, b₁⟩ _ ⟨s₂, b₂⟩ _ h ↦ ?_) (fun ⟨b, b'⟩ hp ↦ ?_)
  · rcases mem_filter.mp hp with ⟨hprod, hsb⟩
    rcases mem_product.mp hprod with ⟨hs, hb'⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hsb, hb'⟩,
      by rw [mul_div_cancel_right]; exact hs⟩
  · obtain ⟨h1, rfl⟩ := Prod.mk.inj h
    exact Prod.ext (mul_right_cancel h1) rfl
  · rcases mem_filter.mp hp with ⟨hprod, hdiv⟩
    rcases mem_product.mp hprod with ⟨hb, hb'⟩
    exact ⟨(b / b', b'), mem_filter.mpr ⟨mem_product.mpr ⟨hdiv, hb'⟩,
      by rw [div_mul_cancel]; exact hb⟩, by simp [div_mul_cancel]⟩

@[to_additive]
private lemma mul_convolution_le_card_right_of_comm (S B : Finset G) (c : G) :
    S.convolution B c ≤ #B := by
  rw [convolution]
  refine card_le_card_of_injOn Prod.snd
    (fun p hp ↦ (mem_product.mp (mem_filter.mp hp).1).2)
    fun ⟨s₁, b₁⟩ h₁ ⟨s₂, b₂⟩ h₂ hb ↦ ?_
  dsimp at hb; subst hb
  have eq₁ := (mem_filter.mp h₁).2
  have eq₂ := (mem_filter.mp h₂).2
  have hb0 : s₁ * b₁ = s₂ * b₁ := eq₁.trans eq₂.symm
  exact Prod.ext (mul_right_cancel hb0) rfl

@[to_additive]
private lemma sum_sub_mul_convolution_sdiff_ge (B C S : Finset G) (hCB : C ⊆ B) :
    ∑ c ∈ C, S.convolution B c ≤
      ∑ s ∈ S, (B.convolution B⁻¹ s - (B \ C).convolution (B \ C)⁻¹ s) := by
  simp_rw [← card_div_eq]
  have hdiff_eq : ∀ s, #{ab ∈ B ×ˢ B | ab.1 / ab.2 = s} -
      #{ab ∈ (B \ C) ×ˢ (B \ C) | ab.1 / ab.2 = s} =
      #{ab ∈ (B ×ˢ B) \ ((B \ C) ×ˢ (B \ C)) | ab.1 / ab.2 = s} := fun s ↦ by
    have hsub_f : ((B \ C) ×ˢ (B \ C)).filter (fun ab ↦ ab.1 / ab.2 = s) ⊆
        (B ×ˢ B).filter (fun ab ↦ ab.1 / ab.2 = s) :=
      filter_subset_filter _ (product_subset_product sdiff_subset sdiff_subset)
    rw [← card_sdiff_of_subset hsub_f]
    congr 1; ext ab; simp only [mem_sdiff, mem_filter]; tauto
  simp_rw [hdiff_eq, sum_card_fiberwise_eq_card_filter]
  rw [show ∑ c ∈ C, S.convolution B c =
      #((S ×ˢ B).filter fun sb ↦ sb.1 * sb.2 ∈ C) by
    simp only [convolution, sum_card_fiberwise_eq_card_filter]]
  refine card_le_card_of_injOn (fun sb ↦ (sb.1 * sb.2, sb.2))
    (fun ⟨s, b⟩ hsb ↦ ?_) (fun ⟨s₁, b₁⟩ _ ⟨s₂, b₂⟩ _ h ↦ ?_)
  · simp only [mem_coe, mem_filter, mem_product, mem_sdiff] at hsb ⊢
    rcases hsb with ⟨⟨hs, hb⟩, hc⟩
    refine ⟨⟨⟨hCB hc, hb⟩, fun hnot ↦ hnot.1.2 hc⟩, ?_⟩
    rw [mul_div_cancel_right]; exact hs
  · obtain ⟨h1, rfl⟩ := Prod.mk.inj h
    exact Prod.ext (mul_right_cancel h1) rfl

@[to_additive]
private lemma mulMomentEnergy_sdiff_eq_sum_div (B B₁ : Finset G) (hB₁ : B₁ ⊆ B)
    {k : ℝ} (hk : 1 ≤ k) :
    mulMomentEnergy B₁ B₁ k = ∑ x ∈ B / B, (B₁.convolution B₁⁻¹ x : ℝ) ^ k := by
  rw [mulMomentEnergy_def]
  refine sum_subset (div_subset_div hB₁ hB₁) fun x _ hxnot ↦ ?_
  have hconv0 : B₁.convolution B₁⁻¹ x = 0 := by
    by_contra hne
    exact hxnot (div_eq_mul_inv B₁ B₁ ▸ convolution_pos.mp (Nat.pos_of_ne_zero hne))
  rw [hconv0, Nat.cast_zero, Real.zero_rpow (by positivity)]

@[to_additive]
private lemma xue_mul_peeling_aux {A : Finset G} (hA2 : 2 ≤ #A) {k L α θ : ℝ} (hk : 1 ≤ k)
    (hL_def : L = logFactor #A) (hα_pos : 0 < α) (hα_lt_half : α < 1 / 2)
    (hθ_pos : 0 < θ) (hθ_lt_half : θ < 1 / 2)
    (hα_eq : α * (72 * (2 : ℝ) ^ k * L ^ 2) = 1)
    (hθ_eq : θ * (2 * (k + 2) * L) = α) :
    ∀ (n : ℕ) (B : Finset G) (m : ℕ),
      B.Nonempty → #B ≤ n → B ⊆ A →
      (#A : ℝ) - (m : ℝ) * θ * (#A : ℝ) ≤ (#B : ℝ) →
      mulMomentEnergy B B k ≤ (1 - α) ^ m * mulMomentEnergy A A k →
      ∃ C B' : Finset G, ∃ S : Finset G, ∃ τ : ℝ,
        C ⊆ B' ∧ B' ⊆ B ∧ S ⊆ B' / B' ∧ 1 ≤ τ ∧ τ ≤ (#B' : ℝ) ∧ (#S : ℝ) * τ ≤ (#B' : ℝ) ^ 2 ∧
        (#A : ℝ) / 2 ≤ (#B' : ℝ) ∧
        θ * (#B' : ℝ) ≤ (#C : ℝ) ∧
        (#S : ℝ) * τ ^ k ≤ mulMomentEnergy B' B' k ∧
        mulMomentEnergy B' B' k ≤ 6 * (2 : ℝ) ^ k * L * (#S : ℝ) * τ ^ k ∧
        ∀ c ∈ C,
          (#S : ℝ) * τ / (12 * L * (#A : ℝ)) ≤ (S.convolution B' c : ℝ) ∧
          (S.convolution B' c : ℝ) ≤ (8 / θ) * ((#S : ℝ) * τ / (#A : ℝ)) := by
  intro n
  have hL_eq : L = Real.log (#A : ℝ) := hL_def.trans (logFactor_of_two_le hA2)
  have hL_pos : 0 < L := hL_def ▸ logFactor_pos #A
  have hA_ge2 : (2 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hA2
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by positivity
  induction n with
  | zero =>
    intro B _ hBne hBn _ _ _
    exact absurd hBn (not_le_of_gt hBne.card_pos)
  | succ n ih =>
    intro B m hBne hBn hBA hBcard hE
    by_cases hBhalf : (#A : ℝ) / 2 ≤ (#B : ℝ)
    · obtain ⟨τ, hSne, h1τ, hτ_le_min, hSreg, hSlo, hShi_B⟩ :=
        exists_dyadicShell_mulMomentEnergy hBne hBne (by linarith : 0 ≤ k)
      set S := dyadicShell (B / B) (fun x ↦ (B.convolution B⁻¹ x : ℝ)) τ
      have hSB : S ⊆ B / B := dyadicShell_subset
      have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one h1τ
      have hτ_le_B : τ ≤ (#B : ℝ) := by simpa using hτ_le_min
      have hShi : mulMomentEnergy B B k ≤ 6 * (2 : ℝ) ^ k * L * (#S : ℝ) * τ ^ k := by
        have hLF : logFactor (min #B #B) ≤ L := by
          rw [min_self, hL_def]; exact logFactor_mono (card_le_card hBA)
        calc mulMomentEnergy B B k
            ≤ 6 * (2 : ℝ) ^ k * logFactor (min #B #B) * (#S : ℝ) * τ ^ k := hShi_B
          _ ≤ 6 * (2 : ℝ) ^ k * L * (#S : ℝ) * τ ^ k := by gcongr
      have hS_pos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hSne.card_pos
      have hdeg_le : ∀ b ∈ B, (S.convolution B b : ℝ) ≤ (#A : ℝ) := fun b _ ↦
        Nat.cast_le.mpr ((mul_convolution_le_card_right_of_comm S B b).trans (card_le_card hBA))
      have hsum_eq : ∑ b ∈ B, (S.convolution B b : ℝ) =
          ∑ s ∈ S, (B.convolution B⁻¹ s : ℝ) := by
        exact_mod_cast sum_mul_convolution_shell_eq B S
      have hsum_lo : (#S : ℝ) * τ ≤ ∑ b ∈ B, (S.convolution B b : ℝ) := by
        rw [hsum_eq]
        calc (#S : ℝ) * τ = ∑ _s ∈ S, τ := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ s ∈ S, (B.convolution B⁻¹ s : ℝ) := sum_le_sum fun s hs ↦ (hSreg s hs).1
      have hSτ_le_sq : (#S : ℝ) * τ ≤ (#B : ℝ) ^ 2 := by
        calc (#S : ℝ) * τ = ∑ _s ∈ S, τ := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ s ∈ S, (B.convolution B⁻¹ s : ℝ) := sum_le_sum fun s hs ↦ (hSreg s hs).1
          _ ≤ ∑ s ∈ B / B, (B.convolution B⁻¹ s : ℝ) :=
              sum_le_sum_of_subset_of_nonneg hSB fun _ _ _ ↦ Nat.cast_nonneg _
          _ = (#B : ℝ) ^ 2 := by
              have h1 := mulMomentEnergy_one B B
              rw [mulMomentEnergy_def] at h1
              simp_rw [Real.rpow_one] at h1
              linarith [sq (#B : ℝ)]
      have hsum_hi : ∑ b ∈ B, (S.convolution B b : ℝ) ≤ 2 * (#S : ℝ) * τ := by
        rw [hsum_eq]
        calc ∑ s ∈ S, (B.convolution B⁻¹ s : ℝ)
            ≤ ∑ _s ∈ S, 2 * τ := sum_le_sum fun s hs ↦ (hSreg s hs).2.le
          _ = 2 * (#S : ℝ) * τ := by rw [sum_const, nsmul_eq_mul]; ring
      obtain ⟨δ, hCne, _, _, hCreg, _, hCmass⟩ :=
        exists_dyadicShell_natCast_sum_ge hA_ge2 hdeg_le (mul_pos hS_pos hτ_pos) hsum_lo
      set C := dyadicShell B (fun b ↦ (S.convolution B b : ℝ)) δ
      have hCB : C ⊆ B := dyadicShell_subset
      rw [← hL_eq] at hCmass
      by_cases hCbig : θ * (#B : ℝ) ≤ (#C : ℝ)
      · refine ⟨C, B, S, τ, hCB, Subset.rfl, hSB, h1τ, hτ_le_B, hSτ_le_sq, hBhalf, hCbig, hSlo,
          hShi, ?_⟩
        intro c hc
        have hC_le_A : (#C : ℝ) ≤ (#A : ℝ) :=
          Nat.cast_le.mpr (card_le_card (hCB.trans hBA))
        have hδ_pos : 0 < δ := pos_of_dyadicShell_nonempty hCne
        have hδ_lo : (#S : ℝ) * τ / (12 * L * (#A : ℝ)) ≤ δ := by
          rw [div_le_iff₀ (by positivity)]
          have h1 : (#S : ℝ) * τ ≤ δ * (#C : ℝ) * (12 * L) :=
            (div_le_iff₀ (by positivity)).mp hCmass
          have h2 : δ * (#C : ℝ) ≤ δ * (#A : ℝ) :=
            mul_le_mul_of_nonneg_left hC_le_A hδ_pos.le
          nlinarith
        have hδC_hi : δ * (#C : ℝ) ≤ 2 * (#S : ℝ) * τ := by
          calc δ * (#C : ℝ) = ∑ _c ∈ C, δ := by rw [sum_const, nsmul_eq_mul]; ring
            _ ≤ ∑ c' ∈ C, (S.convolution B c' : ℝ) := sum_le_sum fun c' hc' ↦ (hCreg c' hc').1
            _ ≤ ∑ b ∈ B, (S.convolution B b : ℝ) :=
                sum_le_sum_of_subset_of_nonneg hCB fun _ _ _ ↦ Nat.cast_nonneg _
            _ ≤ 2 * (#S : ℝ) * τ := hsum_hi
        have hC_lo_A : (θ / 2) * (#A : ℝ) ≤ (#C : ℝ) := by nlinarith
        have h2δ_hi : 2 * δ ≤ (8 / θ) * ((#S : ℝ) * τ / (#A : ℝ)) := by
          have hmul : δ * ((θ / 2) * (#A : ℝ)) ≤ 2 * (#S : ℝ) * τ :=
            (mul_le_mul_of_nonneg_left hC_lo_A hδ_pos.le).trans hδC_hi
          have hrew : (8 / θ) * ((#S : ℝ) * τ / (#A : ℝ)) =
              (4 * (2 * (#S : ℝ) * τ)) / (θ * (#A : ℝ)) := by
            field_simp [hθ_pos.ne', hA_pos.ne']; ring
          rw [hrew, le_div_iff₀ (by positivity)]
          linarith
        exact ⟨hδ_lo.trans (hCreg c hc).1, (hCreg c hc).2.le.trans h2δ_hi⟩
      · have hC_lt : (#C : ℝ) < θ * (#B : ℝ) := not_le.mp hCbig
        set B₁ := B \ C
        have hB₁B : B₁ ⊆ B := sdiff_subset
        have hcard_B₁ : #B₁ = #B - #C := card_sdiff_of_subset hCB
        have hC_le_B : #C ≤ #B := card_le_card hCB
        have hB₁_card_real : (#B₁ : ℝ) = (#B : ℝ) - (#C : ℝ) := by
          rw [hcard_B₁, Nat.cast_sub hC_le_B]
        have hB_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hBne.card_pos
        have hθB_lt : θ * (#B : ℝ) < (1 / 2) * (#B : ℝ) :=
          mul_lt_mul_of_pos_right hθ_lt_half hB_pos
        have hB₁_gt_pos : (0 : ℝ) < (#B₁ : ℝ) := by linarith
        have hB₁_ne : B₁.Nonempty := card_pos.mp (Nat.cast_pos.mp hB₁_gt_pos)
        have hB₁_le_n : #B₁ ≤ n := by
          have hCpos : 0 < #C := hCne.card_pos
          omega
        have hB_le_A : (#B : ℝ) ≤ (#A : ℝ) := Nat.cast_le.mpr (card_le_card hBA)
        have hB₁_card_lo : (#A : ℝ) - ((m + 1 : ℕ) : ℝ) * θ * (#A : ℝ) ≤ (#B₁ : ℝ) := by
          push_cast
          have hθBA : θ * (#B : ℝ) ≤ θ * (#A : ℝ) :=
            mul_le_mul_of_nonneg_left hB_le_A hθ_pos.le
          linarith
        have hE_drop : α * mulMomentEnergy B B k ≤
            mulMomentEnergy B B k - mulMomentEnergy B₁ B₁ k := by
          have hdiff_sum : mulMomentEnergy B B k - mulMomentEnergy B₁ B₁ k =
              ∑ x ∈ B / B, ((B.convolution B⁻¹ x : ℝ) ^ k -
                (B₁.convolution B₁⁻¹ x : ℝ) ^ k) := by
            rw [mulMomentEnergy_sdiff_eq_sum_div B B₁ hB₁B hk, mulMomentEnergy_def,
              ← sum_sub_distrib]
          have hterm_nonneg : ∀ x ∈ B / B, 0 ≤ (B.convolution B⁻¹ x : ℝ) ^ k -
              (B₁.convolution B₁⁻¹ x : ℝ) ^ k := fun x _ ↦ by
            refine sub_nonneg.mpr (Real.rpow_le_rpow (Nat.cast_nonneg _)
              (Nat.cast_le.mpr (convolution_mono hB₁B (inv_subset_inv_of_subset hB₁B) x))
              (by linarith))
          have hS_sub_sum : ∑ s ∈ S, ((B.convolution B⁻¹ s : ℝ) ^ k -
              (B₁.convolution B₁⁻¹ s : ℝ) ^ k) ≤
              mulMomentEnergy B B k - mulMomentEnergy B₁ B₁ k := by
            rw [hdiff_sum]
            exact sum_le_sum_of_subset_of_nonneg hSB fun x hx _ ↦ hterm_nonneg x hx
          have hS_rpow : (∑ s ∈ S, ((B.convolution B⁻¹ s : ℝ) -
              (B₁.convolution B₁⁻¹ s : ℝ))) * τ ^ (k - 1) ≤
              ∑ s ∈ S, ((B.convolution B⁻¹ s : ℝ) ^ k -
                (B₁.convolution B₁⁻¹ s : ℝ) ^ k) := by
            rw [sum_mul]
            refine sum_le_sum fun s hs ↦ ?_
            have hle_s : (B₁.convolution B₁⁻¹ s : ℝ) ≤ (B.convolution B⁻¹ s : ℝ) :=
              Nat.cast_le.mpr (convolution_mono hB₁B (inv_subset_inv_of_subset hB₁B) s)
            have hτ_le_u : τ ^ (k - 1) ≤ (B.convolution B⁻¹ s : ℝ) ^ (k - 1) :=
              Real.rpow_le_rpow hτ_pos.le (hSreg s hs).1 (by linarith)
            exact (mul_le_mul_of_nonneg_left hτ_le_u (sub_nonneg.mpr hle_s)).trans
              (rpow_sub_rpow_ge_sub_mul (Nat.cast_nonneg _) hle_s hk)
          have hnat_sub : ∑ c ∈ C, (S.convolution B c : ℝ) ≤
              ∑ s ∈ S, ((B.convolution B⁻¹ s : ℝ) - (B₁.convolution B₁⁻¹ s : ℝ)) := by
            have hnat := sum_sub_mul_convolution_sdiff_ge B C S hCB
            calc ∑ c ∈ C, (S.convolution B c : ℝ)
                = ((∑ c ∈ C, S.convolution B c : ℕ) : ℝ) := (Nat.cast_sum _ _).symm
              _ ≤ ((∑ s ∈ S, (B.convolution B⁻¹ s - B₁.convolution B₁⁻¹ s) : ℕ) : ℝ) :=
                  Nat.cast_le.mpr hnat
              _ = ∑ s ∈ S, ((B.convolution B⁻¹ s : ℝ) - (B₁.convolution B₁⁻¹ s : ℝ)) := by
                  rw [Nat.cast_sum]
                  exact sum_congr rfl fun s _ ↦
                    Nat.cast_sub (convolution_mono hB₁B (inv_subset_inv_of_subset hB₁B) s)
          have hC_sum_lo : (#S : ℝ) * τ / (12 * L) ≤ ∑ c ∈ C, (S.convolution B c : ℝ) := by
            refine hCmass.trans ?_
            calc δ * (#C : ℝ) = ∑ _c ∈ C, δ := by rw [sum_const, nsmul_eq_mul]; ring
              _ ≤ ∑ c ∈ C, (S.convolution B c : ℝ) := sum_le_sum fun c hc ↦ (hCreg c hc).1
          have hτ_comb : ((#S : ℝ) * τ / (12 * L)) * τ ^ (k - 1) =
              (#S : ℝ) * τ ^ k / (12 * L) := by
            have hτk : τ * τ ^ (k - 1) = τ ^ k := by
              rw [← Real.rpow_one_add' hτ_pos.le (by linarith), add_sub_cancel]
            calc ((#S : ℝ) * τ / (12 * L)) * τ ^ (k - 1)
                = (#S : ℝ) * (τ * τ ^ (k - 1)) / (12 * L) := by ring
              _ = (#S : ℝ) * τ ^ k / (12 * L) := by rw [hτk]
          have hαE : α * mulMomentEnergy B B k ≤ (#S : ℝ) * τ ^ k / (12 * L) := by
            rw [le_div_iff₀ (by positivity)]
            calc α * mulMomentEnergy B B k * (12 * L)
                ≤ α * (6 * (2 : ℝ) ^ k * L * (#S : ℝ) * τ ^ k) * (12 * L) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hShi hα_pos.le)
                    (by positivity)
              _ = (α * (72 * (2 : ℝ) ^ k * L ^ 2)) * ((#S : ℝ) * τ ^ k) := by ring
              _ = (#S : ℝ) * τ ^ k := by rw [hα_eq, one_mul]
          exact hαE.trans ((hτ_comb ▸ mul_le_mul_of_nonneg_right
            (hC_sum_lo.trans hnat_sub) (Real.rpow_nonneg hτ_pos.le _)).trans
            (hS_rpow.trans hS_sub_sum))
        have hE_B₁ : mulMomentEnergy B₁ B₁ k ≤ (1 - α) ^ (m + 1) * mulMomentEnergy A A k := by
          have h1 : mulMomentEnergy B₁ B₁ k ≤ (1 - α) * mulMomentEnergy B B k := by linarith
          calc mulMomentEnergy B₁ B₁ k
              ≤ (1 - α) * mulMomentEnergy B B k := h1
            _ ≤ (1 - α) * ((1 - α) ^ m * mulMomentEnergy A A k) :=
                mul_le_mul_of_nonneg_left hE (by linarith)
            _ = (1 - α) ^ (m + 1) * mulMomentEnergy A A k := by rw [pow_succ']; ring
        obtain ⟨C', B', S', τ', hC'B', hB'B₁, hS'B', h1τ', hτ'B', hS'τ'sq, hB'half, hC'big,
            hS'lo, hS'hi, hreg'⟩ :=
          ih B₁ (m + 1) hB₁_ne hB₁_le_n (hB₁B.trans hBA) hB₁_card_lo hE_B₁
        exact ⟨C', B', S', τ', hC'B', hB'B₁.trans hB₁B, hS'B', h1τ', hτ'B', hS'τ'sq, hB'half,
          hC'big, hS'lo, hS'hi, hreg'⟩
    · exfalso
      have hB_lt : (#B : ℝ) < (#A : ℝ) / 2 := not_le.mp hBhalf
      have hm_theta : 1 / 2 < (m : ℝ) * θ := by
        have h1 : (1 / 2) * (#A : ℝ) < ((m : ℝ) * θ) * (#A : ℝ) := by linarith
        exact lt_of_mul_lt_mul_right h1 hA_pos.le
      have hαm_gt : (k + 2) * L < α * (m : ℝ) := by
        have hmul : (1 / 2) * (2 * (k + 2) * L) < ((m : ℝ) * θ) * (2 * (k + 2) * L) :=
          mul_lt_mul_of_pos_right hm_theta (by positivity)
        have hrew : ((m : ℝ) * θ) * (2 * (k + 2) * L) = α * (m : ℝ) := by
          calc ((m : ℝ) * θ) * (2 * (k + 2) * L)
              = (m : ℝ) * (θ * (2 * (k + 2) * L)) := by ring
            _ = α * (m : ℝ) := by rw [hθ_eq, mul_comm]
        linarith
      have hpow_exp : (1 - α) ^ m ≤ Real.exp (-(α * (m : ℝ))) := by
        calc (1 - α) ^ m
            ≤ (Real.exp (-α)) ^ m := pow_le_pow_left₀ (by linarith)
              (by linarith [Real.add_one_le_exp (-α)]) m
          _ = Real.exp (-(α * (m : ℝ))) := by
              rw [← Real.exp_nat_mul]; ring_nf
      have hEA_le : mulMomentEnergy A A k ≤ Real.exp ((k + 1) * L) := by
        calc mulMomentEnergy A A k
            ≤ (#A : ℝ) ^ (k + 1) := mulMomentEnergy_self_le_card_rpow A hk
          _ = Real.exp ((k + 1) * L) := by
              rw [Real.rpow_def_of_pos hA_pos, ← hL_eq, mul_comm]
      have hEB_lo : 1 ≤ mulMomentEnergy B B k := one_le_mulMomentEnergy_self hBne hk
      have hEB_hi : mulMomentEnergy B B k < 1 := by
        calc mulMomentEnergy B B k
            ≤ (1 - α) ^ m * mulMomentEnergy A A k := hE
          _ ≤ Real.exp (-(α * (m : ℝ))) * Real.exp ((k + 1) * L) :=
              mul_le_mul hpow_exp hEA_le (mulMomentEnergy_nonneg A A k) (by positivity)
          _ = Real.exp ((k + 1) * L - α * (m : ℝ)) := by
              rw [← Real.exp_add]; ring_nf
          _ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith

/-- **Lemma 2 (``, `main.tex` lines 173–177, Xue–Rudnev energy regularisation)**:
for every finite subset `A` of a commutative group `G` and every real `k ≥ 1`, letting
`L = logFactor #A` (`= log #A` for `#A ≥ 2`), there exist subsets `C ⊆ B ⊆ A`, a subset
`S ⊆ B / B`, and `τ ≥ 1` such that `τ ≤ |B|` (when `A.Nonempty`), `|S| * τ ≤ |B| ^ 2`, and:
* `|A| / 2 ≤ |B|` and `|B| / (144 * (k + 2) * 2 ^ k * L ^ 3) ≤ |C|` (`|C| ≳ |B| ≫ |A|`),
* `|S| * τ ^ k ≤ \E_k^\times(B) ≤ 6 * 2 ^ k * L * |S| * τ ^ k` (`\E_k^\times(B) ≈ |S| τ ^ k`),
* for every `c ∈ C`, `|S| * τ / (12 * L * |A|) ≤ r_{S * B}(c) ≤
  1152 * (k + 2) * 2 ^ k * L ^ 3 * (|S| * τ / |A|)` (`r_{S * B}(c) ≈ |S| τ / |A|`). -/
@[to_additive
/-- **Lemma 2 (``, `main.tex` lines 173–177, Xue–Rudnev energy regularisation)**:
for every finite subset `A` of a commutative additive group `G` and every real `k ≥ 1`, letting
`L = logFactor #A` (`= log #A` for `#A ≥ 2`), there exist subsets `C ⊆ B ⊆ A`, a subset
`S ⊆ B - B`, and `τ ≥ 1` such that `τ ≤ |B|` (when `A.Nonempty`), `|S| * τ ≤ |B| ^ 2`, and:
* `|A| / 2 ≤ |B|` and `|B| / (144 * (k + 2) * 2 ^ k * L ^ 3) ≤ |C|` (`|C| ≳ |B| ≫ |A|`),
* `|S| * τ ^ k ≤ \E_k(B) ≤ 6 * 2 ^ k * L * |S| * τ ^ k` (`\E_k(B) ≈ |S| τ ^ k`),
* for every `c ∈ C`, `|S| * τ / (12 * L * |A|) ≤ r_{S + B}(c) ≤
  1152 * (k + 2) * 2 ^ k * L ^ 3 * (|S| * τ / |A|)` (`r_{S + B}(c) ≈ |S| τ / |A|`). -/]
theorem exists_subsets_mulMomentEnergy_regular (A : Finset G) {k : ℝ} (hk : 1 ≤ k) :
    let L := logFactor #A
    ∃ C B S : Finset G, ∃ τ : ℝ,
      C ⊆ B ∧ B ⊆ A ∧ S ⊆ B / B ∧ 1 ≤ τ ∧ (A.Nonempty → τ ≤ (#B : ℝ)) ∧
      (#S : ℝ) * τ ≤ (#B : ℝ) ^ 2 ∧
      (#A : ℝ) / 2 ≤ (#B : ℝ) ∧
      (#B : ℝ) / (144 * (k + 2) * (2 : ℝ) ^ k * L ^ 3) ≤ (#C : ℝ) ∧
      (#S : ℝ) * τ ^ k ≤ mulMomentEnergy B B k ∧
      mulMomentEnergy B B k ≤ 6 * (2 : ℝ) ^ k * L * (#S : ℝ) * τ ^ k ∧
      ∀ c ∈ C,
        (#S : ℝ) * τ / (12 * L * (#A : ℝ)) ≤ (S.convolution B c : ℝ) ∧
        (S.convolution B c : ℝ) ≤
          1152 * (k + 2) * (2 : ℝ) ^ k * L ^ 3 * ((#S : ℝ) * τ / (#A : ℝ)) := by
  intro L
  have hL_gt : (2 / 3 : ℝ) < L := two_div_three_lt_logFactor #A
  have hL_pos : 0 < L := logFactor_pos #A
  have h2k_ge : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two hk
  rcases lt_or_ge #A 2 with hA_small | hA2
  · have h01 : #A = 0 ∨ #A = 1 := by omega
    rcases h01 with hcard | hcard
    · rw [card_eq_zero] at hcard; subst hcard
      refine ⟨∅, ∅, ∅, 1, Subset.rfl, Subset.rfl, empty_subset _, le_rfl,
        fun h ↦ absurd h not_nonempty_empty, by norm_num,
        by norm_num, by norm_num, by simp, by simp, fun _ hc ↦ absurd hc (notMem_empty _)⟩
    · obtain ⟨a, rfl⟩ := card_eq_one.mp hcard
      have hdiv1 : ({a} : Finset G) / {a} = {1} := by simp [div_singleton]
      have hE1 : mulMomentEnergy ({a} : Finset G) {a} k = 1 := by
        have hconv : ({a} : Finset G).convolution ({a} : Finset G)⁻¹ 1 = 1 := by
          rw [← card_div_eq, singleton_product_singleton, filter_true_of_mem (by simp),
            card_singleton]
        rw [mulMomentEnergy_def, hdiv1, sum_singleton, hconv, Nat.cast_one, Real.one_rpow]
      have hconv_a : ({1} : Finset G).convolution {a} a = 1 := by
        rw [convolution, singleton_product_singleton, filter_true_of_mem (by simp),
          card_singleton]
      have hL2 : (4 / 9 : ℝ) < L ^ 2 := by nlinarith
      have hL3 : (8 / 27 : ℝ) < L ^ 3 := by nlinarith
      have hk_prod : (6 : ℝ) ≤ (k + 2) * (2 : ℝ) ^ k := by nlinarith
      refine ⟨{a}, {a}, {1}, 1, Subset.rfl, Subset.rfl, hdiv1 ▸ Subset.rfl, le_rfl,
        fun _ ↦ by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
      · simp only [card_singleton, Nat.cast_one]
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      · simp [hE1]
      · simp only [hE1, card_singleton, Nat.cast_one, Real.one_rpow, mul_one]
        nlinarith
      · intro c hc
        rw [mem_singleton.mp hc]
        simp only [hconv_a, card_singleton, Nat.cast_one, mul_one, div_one]
        exact ⟨(div_le_one (by positivity)).mpr (by linarith), by nlinarith⟩
  · have hA_ne : A.Nonempty := card_pos.mp (by omega)
    set α := 1 / (72 * (2 : ℝ) ^ k * L ^ 2)
    set θ := α / (2 * (k + 2) * L)
    have hα_pos : 0 < α := by dsimp [α]; positivity
    have hα_lt_half : α < 1 / 2 := by
      dsimp [α]
      rw [div_lt_iff₀ (by positivity)]
      have hL2 : (4 / 9 : ℝ) < L ^ 2 := by nlinarith
      nlinarith
    have hθ_pos : 0 < θ := by dsimp [θ]; positivity
    have hθ_lt_half : θ < 1 / 2 := by
      dsimp [θ]
      have hden : (2 : ℝ) < 2 * (k + 2) * L := by nlinarith
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    have hα_eq : α * (72 * (2 : ℝ) ^ k * L ^ 2) = 1 := by
      dsimp [α]; exact one_div_mul_cancel (by positivity)
    have hθ_eq_mul : θ * (2 * (k + 2) * L) = α := by
      dsimp [θ]; exact div_mul_cancel₀ α (by positivity)
    obtain ⟨C, B, S, τ, hCB, hBA, hSB, h1τ, hτB, hSτsq, hBhalf, hC_lo, hSlo, hShi, hreg⟩ :=
      xue_mul_peeling_aux hA2 hk rfl hα_pos hα_lt_half hθ_pos hθ_lt_half hα_eq hθ_eq_mul
        #A A 0 hA_ne le_rfl Subset.rfl (by simp) (by simp)
    have hθ_eq : θ = 1 / (144 * (k + 2) * (2 : ℝ) ^ k * L ^ 3) := by
      dsimp [θ, α]
      field_simp [hL_pos.ne', (by positivity : (2 : ℝ) ^ k ≠ 0),
        (by linarith : k + 2 ≠ 0)]
      ring
    have h8_div_θ : 8 / θ = 1152 * (k + 2) * (2 : ℝ) ^ k * L ^ 3 := by
      rw [hθ_eq, one_div, div_inv_eq_mul]
      ring
    refine ⟨C, B, S, τ, hCB, hBA, hSB, h1τ, fun _ ↦ hτB, hSτsq, hBhalf, ?_, hSlo, hShi,
      fun c hc ↦ ?_⟩
    · rw [div_eq_inv_mul, ← one_div, ← hθ_eq]
      exact hC_lo
    · rw [← h8_div_θ]
      exact hreg c hc

end XueRegularisation

/-! ### 6. Rudnev–Stevens Stopping-Time Regularisation (Lemma 3) -/

section StoppingTimeRegularisation

variable {G : Type*} [Group G] [DecidableEq G]

@[to_additive]
private lemma exists_subset_mulMomentEnergy_stopping_time (A : Finset G) {s c₁ ε c₂ : ℝ}
    (hs : 1 ≤ s) (hc₁ : c₁ < 1) (hε_pos : 0 < ε) (hc₂_pos : 0 < c₂)
    {J : ℕ} (hJε : (J : ℝ) * ε ≤ c₁)
    (hkill : A.Nonempty → c₂ ^ J * (#A : ℝ) ^ (s + 1) < 1)
    {R : Finset G → Finset G}
    (hR : ∀ X ⊆ A, (1 - c₁) * (#A : ℝ) ≤ (#X : ℝ) →
      R X ⊆ X ∧ (1 - ε) * (#X : ℝ) ≤ (#(R X) : ℝ)) :
    ∃ B ⊆ A, (1 - c₁) * (#A : ℝ) ≤ (#B : ℝ) ∧
      c₂ * mulMomentEnergy B B s ≤ mulMomentEnergy (R B) (R B) s := by
  obtain rfl | hAne := A.eq_empty_or_nonempty
  · refine ⟨∅, Subset.rfl, by simp, ?_⟩
    have hR0 : R ∅ = ∅ := subset_empty.mp (hR ∅ Subset.rfl (by simp)).1
    simp [hR0]
  · by_contra! hfail
    have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hAne.card_pos
    have hiter : ∀ j ≤ J,
        (R^[j] A) ⊆ A ∧
        (#A : ℝ) - (j : ℝ) * ε * (#A : ℝ) ≤ (#(R^[j] A) : ℝ) ∧
        mulMomentEnergy (R^[j] A) (R^[j] A) s ≤ c₂ ^ j * mulMomentEnergy A A s := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hj_le : j ≤ J := Nat.le_of_succ_le hj
        obtain ⟨hsub, hcard, hE⟩ := ih hj_le
        have hjε : (j : ℝ) * ε ≤ c₁ :=
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hj_le) hε_pos.le).trans hJε
        have hcard_c₁ : (1 - c₁) * (#A : ℝ) ≤ (#(R^[j] A) : ℝ) := by
          have : (1 - c₁) * (#A : ℝ) ≤ (#A : ℝ) - (j : ℝ) * ε * (#A : ℝ) := by nlinarith
          exact this.trans hcard
        obtain ⟨hRsub, hRcard⟩ := hR (R^[j] A) hsub hcard_c₁
        rw [Function.iterate_succ_apply']
        refine ⟨hRsub.trans hsub, ?_, ?_⟩
        · have hX_le_A : (#(R^[j] A) : ℝ) ≤ (#A : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
          have hεX : ε * (#(R^[j] A) : ℝ) ≤ ε * (#A : ℝ) :=
            mul_le_mul_of_nonneg_left hX_le_A hε_pos.le
          push_cast
          linarith
        · have hstep := (hfail (R^[j] A) hsub hcard_c₁).le
          calc mulMomentEnergy (R (R^[j] A)) (R (R^[j] A)) s
              ≤ c₂ * mulMomentEnergy (R^[j] A) (R^[j] A) s := hstep
            _ ≤ c₂ * (c₂ ^ j * mulMomentEnergy A A s) :=
                mul_le_mul_of_nonneg_left hE hc₂_pos.le
            _ = c₂ ^ (j + 1) * mulMomentEnergy A A s := by rw [pow_succ']; ring
    obtain ⟨_, hcardJ, hEJ⟩ := hiter J le_rfl
    have hBJ_pos : (0 : ℝ) < (#(R^[J] A) : ℝ) := by
      have h1 : (1 - c₁) * (#A : ℝ) ≤ (#A : ℝ) - (J : ℝ) * ε * (#A : ℝ) := by nlinarith
      have h2 : 0 < (1 - c₁) * (#A : ℝ) := mul_pos (by linarith) hA_pos
      linarith
    have hBJ_ne : (R^[J] A).Nonempty := card_pos.mp (Nat.cast_pos.mp hBJ_pos)
    have h1_le : 1 ≤ mulMomentEnergy (R^[J] A) (R^[J] A) s :=
      one_le_mulMomentEnergy_self hBJ_ne hs
    have h_lt_1 : mulMomentEnergy (R^[J] A) (R^[J] A) s < 1 := by
      calc mulMomentEnergy (R^[J] A) (R^[J] A) s
          ≤ c₂ ^ J * mulMomentEnergy A A s := hEJ
        _ ≤ c₂ ^ J * (#A : ℝ) ^ (s + 1) :=
            mul_le_mul_of_nonneg_left (mulMomentEnergy_self_le_card_rpow A hs) (by positivity)
        _ < 1 := hkill hAne
    linarith

/-- **Lemma 3 (``, `main.tex` lines 181–187, Rudnev–Stevens stopping-time
regularisation with exact `ε = c₁ / log |A|`)**: for every `s > 1` and `c₁ ∈ (0, 1)`, there
exists a constant `c₂ ∈ (0, 1]` depending only on `s` (explicitly `c₂ = exp (-2 * (s + 1))`) such
that for every finite set `A ⊆ G` with `3 ≤ #A` (so `ε = c₁ / log #A ∈ (0, 1)`) and every
procedure `R : Finset G → Finset G` satisfying `R X ⊆ X` and `#(R X) ≥ (1 - ε) #X` on subsets
`X ⊆ A` of size `≥ (1 - c₁) #A`, there exists `B ⊆ A` with `(1 - c₁) #A ≤ #B` and
`c₂ * \E_s^\times(B) ≤ \E_s^\times(R B)`. -/
@[to_additive
/-- **Lemma 3 (``, `main.tex` lines 181–187, Rudnev–Stevens stopping-time
regularisation with exact `ε = c₁ / log |A|`)**: for every `s > 1` and `c₁ ∈ (0, 1)`, there
exists a constant `c₂ ∈ (0, 1]` depending only on `s` (explicitly `c₂ = exp (-2 * (s + 1))`) such
that for every finite set `A ⊆ G` with `3 ≤ #A` (so `ε = c₁ / log #A ∈ (0, 1)`) and every
procedure `R : Finset G → Finset G` satisfying `R X ⊆ X` and `#(R X) ≥ (1 - ε) #X` on subsets
`X ⊆ A` of size `≥ (1 - c₁) #A`, there exists `B ⊆ A` with `(1 - c₁) #A ≤ #B` and
`c₂ * \E_s(B) ≤ \E_s(R B)`. -/]
theorem exists_subset_mulMomentEnergy_regularisation {s c₁ : ℝ} (hs : 1 < s)
    (hc₁_pos : 0 < c₁) (hc₁_lt : c₁ < 1) {A : Finset G} (hA3 : 3 ≤ #A)
    {R : Finset G → Finset G}
    (hR : ∀ X ⊆ A, (1 - c₁) * (#A : ℝ) ≤ (#X : ℝ) →
      R X ⊆ X ∧ (1 - c₁ / Real.log (#A : ℝ)) * (#X : ℝ) ≤ (#(R X) : ℝ)) :
    let c₂ := Real.exp (-2 * (s + 1))
    0 < c₂ ∧ c₂ ≤ 1 ∧
    ∃ B ⊆ A, (1 - c₁) * (#A : ℝ) ≤ (#B : ℝ) ∧
      c₂ * mulMomentEnergy B B s ≤ mulMomentEnergy (R B) (R B) s := by
  intro c₂
  have hc₂_pos : 0 < c₂ := Real.exp_pos _
  have hc₂_le : c₂ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  refine ⟨hc₂_pos, hc₂_le, ?_⟩
  have hA_ge3 : (3 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hA3
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by linarith
  have hexp1 : Real.exp 1 < (#A : ℝ) := lt_of_lt_of_le
    (lt_trans Real.exp_one_lt_d9 (by norm_num)) hA_ge3
  have h1_lt_log : 1 < Real.log (#A : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp1
  have hlog_pos : 0 < Real.log (#A : ℝ) := lt_trans zero_lt_one h1_lt_log
  set ε := c₁ / Real.log (#A : ℝ)
  set J := ⌊Real.log (#A : ℝ)⌋₊
  have hJ_ge1 : 1 ≤ J := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr h1_lt_log.le).ne'
  have hJ_le : (J : ℝ) ≤ Real.log (#A : ℝ) := Nat.floor_le hlog_pos.le
  have hJ_gt : Real.log (#A : ℝ) < (J : ℝ) + 1 := Nat.lt_floor_add_one _
  have hJ_half : Real.log (#A : ℝ) / 2 < (J : ℝ) := by
    have : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_ge1
    linarith
  have hJε : (J : ℝ) * ε ≤ c₁ := by
    dsimp [ε]
    rw [mul_div_assoc', div_le_iff₀ hlog_pos]
    linarith [mul_le_mul_of_nonneg_left hJ_le hc₁_pos.le]
  refine exists_subset_mulMomentEnergy_stopping_time A hs.le hc₁_lt (by positivity) hc₂_pos hJε
    (fun _ ↦ ?_) hR
  calc c₂ ^ J * (#A : ℝ) ^ (s + 1)
      = Real.exp (-2 * (s + 1) * (J : ℝ)) * Real.exp ((s + 1) * Real.log (#A : ℝ)) := by
        dsimp [c₂]
        rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hA_pos]
        ring_nf
    _ = Real.exp ((s + 1) * Real.log (#A : ℝ) - 2 * (s + 1) * (J : ℝ)) := by
        rw [← Real.exp_add]; ring_nf
    _ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)

/-- Uniform `logFactor` version of **Lemma 3 (``)** valid for **all** finite
subsets `A ⊆ G` (including `#A ≤ 2`) with `ε = c₁ / (2 * logFactor #A) ∈ (0, 1)` and explicit
constant `c₂ = exp (-(s + 1))`. -/
@[to_additive
/-- Uniform `logFactor` version of **Lemma 3 (``)** valid for **all** finite
subsets `A ⊆ G` (including `#A ≤ 2`) with `ε = c₁ / (2 * logFactor #A) ∈ (0, 1)` and explicit
constant `c₂ = exp (-(s + 1))`. -/]
theorem exists_subset_mulMomentEnergy_regularisation_logFactor {s c₁ : ℝ} (hs : 1 ≤ s)
    (hc₁_pos : 0 < c₁) (hc₁_lt : c₁ < 1) (A : Finset G)
    {R : Finset G → Finset G}
    (hR : ∀ X ⊆ A, (1 - c₁) * (#A : ℝ) ≤ (#X : ℝ) →
      R X ⊆ X ∧ (1 - c₁ / (2 * logFactor #A)) * (#X : ℝ) ≤ (#(R X) : ℝ)) :
    let c₂ := Real.exp (-(s + 1))
    0 < c₂ ∧ c₂ ≤ 1 ∧
    ∃ B ⊆ A, (1 - c₁) * (#A : ℝ) ≤ (#B : ℝ) ∧
      c₂ * mulMomentEnergy B B s ≤ mulMomentEnergy (R B) (R B) s := by
  intro c₂
  have hc₂_pos : 0 < c₂ := Real.exp_pos _
  have hc₂_le : c₂ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  refine ⟨hc₂_pos, hc₂_le, ?_⟩
  have hL_gt : (2 / 3 : ℝ) < logFactor #A := two_div_three_lt_logFactor #A
  have hL_pos : 0 < logFactor #A := logFactor_pos #A
  set ε := c₁ / (2 * logFactor #A)
  set J := ⌊2 * logFactor #A⌋₊
  have hJ_ge1 : 1 ≤ J := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (by linarith)).ne'
  have hJ_le : (J : ℝ) ≤ 2 * logFactor #A := Nat.floor_le (by positivity)
  have hJ_gt : 2 * logFactor #A < (J : ℝ) + 1 := Nat.lt_floor_add_one _
  have hL_lt_J : logFactor #A < (J : ℝ) := by
    have : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_ge1
    linarith
  have hJε : (J : ℝ) * ε ≤ c₁ := by
    dsimp [ε]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hJ_le hc₁_pos.le]
  refine exists_subset_mulMomentEnergy_stopping_time A hs hc₁_lt (by positivity) hc₂_pos hJε
    (fun hAne ↦ ?_) hR
  have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have hA_le_exp : (#A : ℝ) ^ (s + 1) ≤ Real.exp ((s + 1) * logFactor #A) := by
    calc (#A : ℝ) ^ (s + 1)
        ≤ (Real.exp (logFactor #A)) ^ (s + 1) :=
          Real.rpow_le_rpow hA_pos.le (natCast_le_exp_logFactor #A) (by linarith)
      _ = Real.exp ((s + 1) * logFactor #A) := by
          rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
  calc c₂ ^ J * (#A : ℝ) ^ (s + 1)
      ≤ c₂ ^ J * Real.exp ((s + 1) * logFactor #A) :=
        mul_le_mul_of_nonneg_left hA_le_exp (by positivity)
    _ = Real.exp ((s + 1) * logFactor #A - (s + 1) * (J : ℝ)) := by
        dsimp [c₂]
        rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    _ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)

end StoppingTimeRegularisation

end Papers.arxiv_2103_08252
