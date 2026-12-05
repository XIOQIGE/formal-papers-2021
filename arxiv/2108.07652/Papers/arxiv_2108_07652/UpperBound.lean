module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Size of local finite
   field Kakeya sets", arXiv:2108.07652 (v1), https://arxiv.org/abs/2108.07652. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2108_07652.Defs

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Local Finite Field Kakeya Sets: Probabilistic Upper Bound and Exponential Corollaries

This module formalizes the probabilistic upper bound on the minimum size `minKakeyaSize T` of a
local Kakeya set in `Fin n → F` over a finite field `F`, together with the exponential upper bound
corollary for dense direction sets and a concrete counterexample on `Fin 2 → ZMod 3` showing why
scale-closure (`IsScaleClosed T` with `0 ∉ T`, or replacing `#T / (q - 1)` by `directionCount T`)
is required in the upper bound. All results are formalized under standard Lean axioms.

* **Probabilistic model and expectation recurrence**: for `m` nonzero direction vectors
  `x : Fin m → (Fin n → F)` and independent uniformly random shift vectors
  `Y : Fin m → (Fin n → F)`, `randomKakeyaPrefix x i Y` models the union `S_i` of the first `i`
  shifted lines, and `expectedPrefixSize x i` models its expected cardinality `θ_i = 𝔼[#S_i]`.
  Double-counting incidences and splitting coordinates at step `i` yield the exact recurrence
  `θ_{i+1} = θ_i + q (1 - θ_i / q^n) = θ_i (1 - 1 / q^{n-1}) + q`, its closed form, and a
  first-moment realization of size at most `θ_m`.
* **Sharp upper bounds on `minKakeyaSize T`**: using a minimal representative set of projective
  directions of cardinality `directionCount T`, we obtain the exact expected-value bound and the
  simplified upper bound `q + q^n (1 - (1 - 1 / q^{n-1})^{r - 1})` in terms of
  `r = directionCount T` for any subset `T` containing a nonzero vector, recovering the formula in
  `M = #T / (q - 1)` whenever `T` is scale-closed and avoids `0`.
* **Analytical and exponential bounds**: proving `exp(-x - x^2) ≤ 1 - x` on `[0, 1/2]` gives the
  exponential bound `minKakeyaSize T ≤ q + q^n (1 - exp(-Δ))` when
  `M = ε (q^n - 1) / (q - 1)` with `0 < ε ≤ 1`.
* **Non-scale-closed counterexample**: for `T = {e_0, e_1} ⊆ (Fin 2 → ZMod 3)`, `#T = 2` is
  divisible by `q - 1 = 2` with `M = 1`, yet `minKakeyaSize T = 5 > 3`.

## Main declarations

* `Papers.arxiv_2108_07652.randomKakeyaPrefix`: union of the first `i` shifted affine lines
  `kakeyaLine (x j) (Y j)`.
* `Papers.arxiv_2108_07652.expectedPrefixSize`: expected cardinality `θ_i` of
  `randomKakeyaPrefix x i Y` under uniform independent shifts `Y`.
* `Papers.arxiv_2108_07652.sum_ncard_kakeyaLine_inter_div` and
  `Papers.arxiv_2108_07652.sum_ncard_kakeyaLine_inter_randomKakeyaPrefix_div`: single-step
  expected line-intersection identities.
* `Papers.arxiv_2108_07652.expectedPrefixSize_succ` and
  `Papers.arxiv_2108_07652.expectedPrefixSize_succ_one_sub`: recurrence for `θ_i`.
* `Papers.arxiv_2108_07652.expectedPrefixSize_closed_form`,
  `Papers.arxiv_2108_07652.expectedPrefixSize_le_bound`, and
  `Papers.arxiv_2108_07652.exists_realization_ncard_le_expectedPrefixSize`: closed form, upper
  bound, and first-moment realization.
* `Papers.arxiv_2108_07652.minKakeyaSize_upper_bound_directionCount_exact`,
  `Papers.arxiv_2108_07652.minKakeyaSize_upper_bound_directionCount`, and
  `Papers.arxiv_2108_07652.minKakeyaSize_upper_bound_of_isScaleClosed`: sharp upper bounds on
  `minKakeyaSize T`.
* `Papers.arxiv_2108_07652.exp_neg_add_sq_le_one_sub`,
  `Papers.arxiv_2108_07652.one_sub_inv_pow_ge_exp_intermediate`,
  `Papers.arxiv_2108_07652.one_sub_inv_pow_ge_exp_neg_delta`, and
  `Papers.arxiv_2108_07652.minKakeyaSize_le_exponential_bound`: analytical inequality and
  exponential upper bound corollary.
* `Papers.arxiv_2108_07652.minKakeyaSize_pair_of_not_vecEquiv` and
  `Papers.arxiv_2108_07652.counterexample_upper_bound_not_scaleClosed`: exact two-direction
  formula `2q - 1` and disproof of the unconditioned `M = #T / (q - 1)` upper bound on
  `Fin 2 → ZMod 3`.

## Source correspondence

* Main theorem upper bound (``, ``, lines 88–94 of
  `paper_1.tex`, `arXiv:2108.07652v1`):
  `minKakeyaSize_upper_bound_directionCount`, `minKakeyaSize_upper_bound_of_isScaleClosed`.
* Dense-regime exponential upper bound example (lines 95–98):
  `exp_neg_add_sq_le_one_sub`, `one_sub_inv_pow_ge_exp_intermediate`,
  `exp_neg_delta_le_exp_intermediate`, `one_sub_inv_pow_ge_exp_neg_delta`,
  `minKakeyaSize_le_exponential_bound`.
* Probabilistic construction, expectation recurrence, and closed form (``,
  lines 134–153): `randomKakeyaPrefix`, `expectedPrefixSize`,
  `sum_ncard_kakeyaLine_inter_randomKakeyaPrefix_div`, `expectedPrefixSize_succ`,
  `expectedPrefixSize_succ_one_sub`, `expectedPrefixSize_closed_form`,
  `expectedPrefixSize_le_bound`, `exists_realization_ncard_le_expectedPrefixSize`.

## Formalization Notes

* In `` (lines 89–93) and the start of the upper-bound proof (lines 135–140), the
  paper assumes only that `#T` is an integer multiple `M (q - 1)` of `q - 1` and claims that `M`
  pairwise non-equivalent vectors `x_1, ..., x_M` selected in Step 1 generate a Kakeya set `S_M`
  with respect to all of `T`. When `T` is not closed under nonzero scalar multiplication, `T` can
  meet strictly more than `M` projective direction classes (`directionCount T > M`), so `S_M` need
  not contain lines in the remaining directions of `T`. Over `ZMod 3` in dimension `n = 2`,
  `T = {(1, 0), (0, 1)}` satisfies `#T = 2 = 1 · (3 - 1)` (`M = 1`) and `0 ∉ T`, yet
  `minKakeyaSize T = 5 > 3` (`counterexample_upper_bound_not_scaleClosed`). Replacing `M` by
  `directionCount T` (`minKakeyaSize_upper_bound_directionCount`), or requiring `IsScaleClosed T`
  with `0 ∉ T` (`minKakeyaSize_upper_bound_of_isScaleClosed`), restores the upper bound cleanly.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2108_07652

/-! ### Probabilistic line-union prefixes and expected size -/

section RandomKakeyaPrefix

variable {F : Type*} [Field F] {n m : ℕ}

/-- The union `⋃_{j < i} L(x_j, Y_j)` of the first `i` shifted affine lines in directions
`x : Fin m → (Fin n → F)` with shift vectors `Y : Fin m → (Fin n → F)`. -/
def randomKakeyaPrefix (x : Fin m → (Fin n → F)) (i : ℕ)
    (Y : Fin m → (Fin n → F)) : Set (Fin n → F) :=
  ⋃ (j : Fin m) (_ : j.1 < i), kakeyaLine (x j) (Y j)

/-- Definitional unfolding of `randomKakeyaPrefix`. -/
theorem randomKakeyaPrefix_def (x : Fin m → (Fin n → F)) (i : ℕ)
    (Y : Fin m → (Fin n → F)) :
    randomKakeyaPrefix x i Y = ⋃ (j : Fin m) (_ : j.1 < i), kakeyaLine (x j) (Y j) := by
  rfl

@[simp, grind =]
theorem mem_randomKakeyaPrefix_iff {x : Fin m → (Fin n → F)} {i : ℕ}
    {Y : Fin m → (Fin n → F)} {z : Fin n → F} :
    z ∈ randomKakeyaPrefix x i Y ↔ ∃ j : Fin m, j.1 < i ∧ z ∈ kakeyaLine (x j) (Y j) := by
  simp [randomKakeyaPrefix_def]

@[simp]
theorem randomKakeyaPrefix_zero (x : Fin m → (Fin n → F)) (Y : Fin m → (Fin n → F)) :
    randomKakeyaPrefix x 0 Y = ∅ := by
  ext z
  simp

/-- One-step decomposition of `randomKakeyaPrefix` when `i < m`: the `(i + 1)`-st prefix adds the
affine line `kakeyaLine (x ⟨i, hi⟩) (Y ⟨i, hi⟩)` to the `i`-th prefix. -/
theorem randomKakeyaPrefix_succ (x : Fin m → (Fin n → F)) {i : ℕ} (hi : i < m)
    (Y : Fin m → (Fin n → F)) :
    randomKakeyaPrefix x (i + 1) Y =
      randomKakeyaPrefix x i Y ∪ kakeyaLine (x ⟨i, hi⟩) (Y ⟨i, hi⟩) := by
  ext z
  simp only [Set.mem_union, mem_randomKakeyaPrefix_iff, Nat.lt_succ_iff_lt_or_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj | hj, hz⟩
    · exact Or.inl ⟨j, hj, hz⟩
    · have hjeq : j = ⟨i, hi⟩ := Fin.ext hj
      exact Or.inr (hjeq ▸ hz)
  · rintro (⟨j, hj, hz⟩ | hz)
    · exact ⟨j, Or.inl hj, hz⟩
    · exact ⟨⟨i, hi⟩, Or.inr rfl, hz⟩

/-- The first prefix `randomKakeyaPrefix x 1 Y` when `1 ≤ m` is the single affine line
`kakeyaLine (x ⟨0, hm⟩) (Y ⟨0, hm⟩)`. -/
theorem randomKakeyaPrefix_one (x : Fin m → (Fin n → F)) (hm : 1 ≤ m)
    (Y : Fin m → (Fin n → F)) :
    randomKakeyaPrefix x 1 Y = kakeyaLine (x ⟨0, hm⟩) (Y ⟨0, hm⟩) := by
  rw [randomKakeyaPrefix_succ x hm Y, randomKakeyaPrefix_zero, Set.empty_union]

/-- The prefix `randomKakeyaPrefix x i Y` depends only on the coordinates `Y j` with `j.1 < i`. -/
theorem randomKakeyaPrefix_congr (x : Fin m → (Fin n → F)) (i : ℕ)
    {Y₁ Y₂ : Fin m → (Fin n → F)} (hY : ∀ j : Fin m, j.1 < i → Y₁ j = Y₂ j) :
    randomKakeyaPrefix x i Y₁ = randomKakeyaPrefix x i Y₂ := by
  ext z
  simp only [mem_randomKakeyaPrefix_iff]
  refine ⟨fun ⟨j, hj, hz⟩ ↦ ⟨j, hj, hY j hj ▸ hz⟩,
    fun ⟨j, hj, hz⟩ ↦ ⟨j, hj, (hY j hj).symm ▸ hz⟩⟩

/-- For every choice of shift vectors `Y`, the full union `randomKakeyaPrefix x m Y` is a local
Kakeya set with respect to `Set.range x`. -/
theorem isKakeyaSetWRT_randomKakeyaPrefix_range (x : Fin m → (Fin n → F))
    (Y : Fin m → (Fin n → F)) :
    IsKakeyaSetWRT (randomKakeyaPrefix x m Y) (Set.range x) := by
  rw [isKakeyaSetWRT_iff]
  rintro _ ⟨j, rfl⟩
  rw [isKakeyaSetWRTVec_iff]
  exact ⟨Y j, fun z hz ↦ mem_randomKakeyaPrefix_iff.mpr ⟨j, j.2, hz⟩⟩

end RandomKakeyaPrefix

/-- Expected cardinality of `randomKakeyaPrefix x i Y` under the uniform product distribution on
shift vectors `Y : Fin m → (Fin n → F)`. -/
noncomputable def expectedPrefixSize {F : Type*} [Field F] [Fintype F] {n m : ℕ}
    (x : Fin m → (Fin n → F)) (i : ℕ) : ℝ :=
  (∑ Y : Fin m → (Fin n → F), ((randomKakeyaPrefix x i Y).ncard : ℝ)) /
    ((Fintype.card F : ℝ) ^ n) ^ m

section ExpectedPrefixSize

variable {F : Type*} [Field F] [Fintype F] {n m : ℕ}

private lemma card_ambient_real_pos (n : ℕ) : 0 < (Fintype.card F : ℝ) ^ n := by
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  positivity

omit [Field F] in
private lemma card_sample_space_eq (n m : ℕ) :
    ((Fintype.card (Fin m → (Fin n → F)) : ℕ) : ℝ) = ((Fintype.card F : ℝ) ^ n) ^ m := by
  simp [Fintype.card_fin]

/-- Definitional unfolding of `expectedPrefixSize`. -/
theorem expectedPrefixSize_def (x : Fin m → (Fin n → F)) (i : ℕ) :
    expectedPrefixSize x i =
      (∑ Y : Fin m → (Fin n → F), ((randomKakeyaPrefix x i Y).ncard : ℝ)) /
        ((Fintype.card F : ℝ) ^ n) ^ m := by
  rfl

@[simp]
theorem expectedPrefixSize_zero (x : Fin m → (Fin n → F)) :
    expectedPrefixSize x 0 = 0 := by
  simp [expectedPrefixSize_def]

/-- When `1 ≤ m` and the initial direction `x ⟨0, hm⟩` is nonzero, the expected size of the first
random line is `Fintype.card F`. -/
theorem expectedPrefixSize_one {x : Fin m → (Fin n → F)} (hm : 1 ≤ m)
    (hx : x ⟨0, hm⟩ ≠ 0) :
    expectedPrefixSize x 1 = (Fintype.card F : ℝ) := by
  have hpos : 0 < ((Fintype.card F : ℝ) ^ n) ^ m := pow_pos (card_ambient_real_pos n) m
  rw [expectedPrefixSize_def]
  have hsum :
      (∑ Y : Fin m → (Fin n → F), ((randomKakeyaPrefix x 1 Y).ncard : ℝ)) =
        ((Fintype.card F : ℝ) ^ n) ^ m * (Fintype.card F : ℝ) := by
    have hterm : ∀ Y : Fin m → (Fin n → F),
        ((randomKakeyaPrefix x 1 Y).ncard : ℝ) = (Fintype.card F : ℝ) := by
      intro Y
      rw [randomKakeyaPrefix_one x hm Y, ncard_kakeyaLine_of_ne_zero hx (Y ⟨0, hm⟩)]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_sample_space_eq]
  rw [hsum, mul_div_cancel_left₀ _ hpos.ne']

/-! ### Single-step line-intersection expectation and recurrence -/

private lemma sum_ncard_kakeyaLine_inter_nat (S : Set (Fin n → F)) {v : Fin n → F} (hv : v ≠ 0) :
    (∑ y : Fin n → F, (kakeyaLine v y ∩ S).ncard) = Fintype.card F * S.ncard := by
  classical
  have hcard_inter : ∀ y : Fin n → F,
      (kakeyaLine v y ∩ S).ncard = ∑ z ∈ S.toFinset, if z ∈ kakeyaLine v y then 1 else 0 := by
    intro y
    rw [Set.ncard_eq_toFinset_card', ← Finset.card_filter]
    congr 1
    ext z
    simp [and_comm]
  simp_rw [hcard_inter]
  rw [Finset.sum_comm]
  have hcard_line : ∀ z : Fin n → F,
      (∑ y : Fin n → F, if z ∈ kakeyaLine v y then 1 else 0) = Fintype.card F := by
    intro z
    simp_rw [mem_kakeyaLine_comm (x := v) (z := z)]
    rw [← Finset.card_filter]
    have hfin : Finset.filter (fun y : Fin n → F ↦ y ∈ kakeyaLine v z) Finset.univ =
        (kakeyaLine v z).toFinset := by
      ext y
      simp
    rw [hfin, ← Set.ncard_eq_toFinset_card', ncard_kakeyaLine_of_ne_zero hv z]
  simp_rw [hcard_line, Finset.sum_const, smul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card']

/-- Averaging the intersection size `|(kakeyaLine v y) ∩ S|` over a uniformly random base point
`y : Fin n → F` for a nonzero direction `v ≠ 0` yields `q * (#S / q^n)`. -/
theorem sum_ncard_kakeyaLine_inter_div (S : Set (Fin n → F)) {v : Fin n → F} (hv : v ≠ 0) :
    (∑ y : Fin n → F, ((kakeyaLine v y ∩ S).ncard : ℝ)) / ((Fintype.card F : ℝ) ^ n) =
      (Fintype.card F : ℝ) * ((S.ncard : ℝ) / ((Fintype.card F : ℝ) ^ n)) := by
  have hnat : (∑ y : Fin n → F, ((kakeyaLine v y ∩ S).ncard : ℝ)) =
      (Fintype.card F : ℝ) * (S.ncard : ℝ) := by
    exact_mod_cast sum_ncard_kakeyaLine_inter_nat S hv
  rw [hnat, mul_div_assoc]

/-- Independent-step line-intersection expectation: for `i < m` and `x ⟨i, hi⟩ ≠ 0`, the expected
number of points in `kakeyaLine (x ⟨i, hi⟩) (Y ⟨i, hi⟩) ∩ randomKakeyaPrefix x i Y` equals
`q * (expectedPrefixSize x i / q^n)`. -/
theorem sum_ncard_kakeyaLine_inter_randomKakeyaPrefix_div {x : Fin m → (Fin n → F)} {i : ℕ}
    (hi : i < m) (hx : x ⟨i, hi⟩ ≠ 0) :
    (∑ Y : Fin m → (Fin n → F),
        ((kakeyaLine (x ⟨i, hi⟩) (Y ⟨i, hi⟩) ∩ randomKakeyaPrefix x i Y).ncard : ℝ)) /
      ((Fintype.card F : ℝ) ^ n) ^ m =
      (Fintype.card F : ℝ) * (expectedPrefixSize x i / ((Fintype.card F : ℝ) ^ n)) := by
  let idx : Fin m := ⟨i, hi⟩
  let Rest := {j : Fin m // j ≠ idx} → (Fin n → F)
  let e : (Fin n → F) × Rest ≃ (Fin m → (Fin n → F)) :=
    (Equiv.piSplitAt idx (fun _ : Fin m ↦ Fin n → F)).symm
  have he_idx : ∀ (y : Fin n → F) (Y' : Rest), e (y, Y') idx = y := by
    intro y Y'
    change (Equiv.piSplitAt idx (fun _ : Fin m ↦ Fin n → F)).symm (y, Y') idx = y
    have h := (Equiv.piSplitAt idx (fun _ : Fin m ↦ Fin n → F)).apply_symm_apply (y, Y')
    exact congrArg Prod.fst h
  have he_prefix : ∀ (y : Fin n → F) (Y' : Rest),
      randomKakeyaPrefix x i (e (y, Y')) = randomKakeyaPrefix x i (e (0, Y')) := by
    intro y Y'
    refine randomKakeyaPrefix_congr x i (fun j hj ↦ ?_)
    have hjne : j ≠ idx := fun h ↦ hj.ne (congrArg Fin.val h)
    have h1 := congrFun (congrArg Prod.snd
      ((Equiv.piSplitAt idx (fun _ : Fin m ↦ Fin n → F)).apply_symm_apply (y, Y'))) ⟨j, hjne⟩
    have h2 := congrFun (congrArg Prod.snd
      ((Equiv.piSplitAt idx (fun _ : Fin m ↦ Fin n → F)).apply_symm_apply (0, Y'))) ⟨j, hjne⟩
    exact h1.trans h2.symm
  have hsum_inter :
      (∑ Y : Fin m → (Fin n → F),
        ((kakeyaLine (x idx) (Y idx) ∩ randomKakeyaPrefix x i Y).ncard : ℝ)) =
        (Fintype.card F : ℝ) * ∑ Y' : Rest, ((randomKakeyaPrefix x i (e (0, Y'))).ncard : ℝ) := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [he_idx, he_prefix]
    have dinner : ∀ Y' : Rest,
        (∑ y : Fin n → F,
          ((kakeyaLine (x idx) y ∩ randomKakeyaPrefix x i (e (0, Y'))).ncard : ℝ)) =
          (Fintype.card F : ℝ) * ((randomKakeyaPrefix x i (e (0, Y'))).ncard : ℝ) := by
      intro Y'
      exact_mod_cast sum_ncard_kakeyaLine_inter_nat (randomKakeyaPrefix x i (e (0, Y'))) hx
    simp_rw [dinner]
    rw [← Finset.mul_sum]
  have hsum_pref :
      (∑ Y : Fin m → (Fin n → F), ((randomKakeyaPrefix x i Y).ncard : ℝ)) =
        ((Fintype.card F : ℝ) ^ n) *
          ∑ Y' : Rest, ((randomKakeyaPrefix x i (e (0, Y'))).ncard : ℝ) := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    have hinner_pref : ∀ Y' : Rest,
        (∑ y : Fin n → F, ((randomKakeyaPrefix x i (e (y, Y'))).ncard : ℝ)) =
          ((Fintype.card F : ℝ) ^ n) * ((randomKakeyaPrefix x i (e (0, Y'))).ncard : ℝ) := by
      intro Y'
      simp_rw [he_prefix]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
        Nat.cast_pow]
    simp_rw [hinner_pref]
    rw [← Finset.mul_sum]
  have hqn_ne : ((Fintype.card F : ℝ) ^ n) ≠ 0 := (card_ambient_real_pos n).ne'
  rw [expectedPrefixSize_def, hsum_inter, hsum_pref]
  field_simp

/-- Expected prefix size recurrence: adding a uniformly shifted line in nonzero direction
`x ⟨i, hi⟩` increases `expectedPrefixSize x i` by `q * (1 - expectedPrefixSize x i / q^n)`. -/
theorem expectedPrefixSize_succ {x : Fin m → (Fin n → F)} {i : ℕ} (hi : i < m)
    (hx : x ⟨i, hi⟩ ≠ 0) :
    expectedPrefixSize x (i + 1) =
      expectedPrefixSize x i +
        (Fintype.card F : ℝ) * (1 - expectedPrefixSize x i / ((Fintype.card F : ℝ) ^ n)) := by
  have hpointwise : ∀ Y : Fin m → (Fin n → F),
      ((randomKakeyaPrefix x (i + 1) Y).ncard : ℝ) =
        ((randomKakeyaPrefix x i Y).ncard : ℝ) + (Fintype.card F : ℝ) -
          ((kakeyaLine (x ⟨i, hi⟩) (Y ⟨i, hi⟩) ∩ randomKakeyaPrefix x i Y).ncard : ℝ) := by
    intro Y
    have hunion := Set.ncard_union_add_ncard_inter
      (randomKakeyaPrefix x i Y) (kakeyaLine (x ⟨i, hi⟩) (Y ⟨i, hi⟩))
    rw [← randomKakeyaPrefix_succ x hi Y, Set.inter_comm,
      ncard_kakeyaLine_of_ne_zero hx (Y ⟨i, hi⟩)] at hunion
    have hunion_real :
        ((randomKakeyaPrefix x (i + 1) Y).ncard : ℝ) +
          ((kakeyaLine (x ⟨i, hi⟩) (Y ⟨i, hi⟩) ∩ randomKakeyaPrefix x i Y).ncard : ℝ) =
          ((randomKakeyaPrefix x i Y).ncard : ℝ) + (Fintype.card F : ℝ) := by
      exact_mod_cast hunion
    linarith
  have hpos : 0 < ((Fintype.card F : ℝ) ^ n) ^ m := pow_pos (card_ambient_real_pos n) m
  have hdiv := sum_ncard_kakeyaLine_inter_randomKakeyaPrefix_div hi hx
  rw [expectedPrefixSize_def x (i + 1)]
  simp_rw [hpointwise, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, card_sample_space_eq]
  rw [sub_div, add_div, mul_div_cancel_left₀ _ hpos.ne', ← expectedPrefixSize_def x i, hdiv]
  ring

/-- Linear contraction form of the expected prefix size recurrence when `1 ≤ n`:
`θ_{i+1} = θ_i * (1 - 1 / q^{n-1}) + q`. -/
theorem expectedPrefixSize_succ_one_sub {x : Fin m → (Fin n → F)} {i : ℕ} (hn : 1 ≤ n)
    (hi : i < m) (hx : x ⟨i, hi⟩ ≠ 0) :
    expectedPrefixSize x (i + 1) =
      expectedPrefixSize x i * (1 - 1 / ((Fintype.card F : ℝ) ^ (n - 1))) +
        (Fintype.card F : ℝ) := by
  rw [expectedPrefixSize_succ hi hx]
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpow : (Fintype.card F : ℝ) ^ n = (Fintype.card F : ℝ) ^ (n - 1) * (Fintype.card F : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hpow]
  have hpow_ne : (Fintype.card F : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ hq
  field_simp
  ring

/-! ### Closed form, upper bound, and first-moment realization -/

/-- Closed-form expression for `expectedPrefixSize x i` (`1 ≤ i ≤ m`, `1 ≤ n`) when every direction
`x j` is nonzero: setting `a = 1 - 1 / q^{n-1}`, we have `θ_i = a^{i-1} q + q^n (1 - a^{i-1})`. -/
theorem expectedPrefixSize_closed_form {x : Fin m → (Fin n → F)} {i : ℕ} (hn : 1 ≤ n)
    (hi1 : 1 ≤ i) (him : i ≤ m) (hx : ∀ j : Fin m, x j ≠ 0) :
    expectedPrefixSize x i =
      (1 - 1 / ((Fintype.card F : ℝ) ^ (n - 1))) ^ (i - 1) * (Fintype.card F : ℝ) +
        (Fintype.card F : ℝ) ^ n *
          (1 - (1 - 1 / ((Fintype.card F : ℝ) ^ (n - 1))) ^ (i - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi1
  induction k with
  | zero =>
    have hm1 : 1 ≤ m := him
    simp [expectedPrefixSize_one hm1 (hx ⟨0, hm1⟩)]
  | succ k ih =>
    have hk_lt : k + 1 < m := him
    have hk_le : k + 1 ≤ m := hk_lt.le
    rw [expectedPrefixSize_succ_one_sub hn hk_lt (hx ⟨k + 1, hk_lt⟩),
      ih (Nat.succ_pos k) hk_le]
    set q : ℝ := (Fintype.card F : ℝ)
    set a : ℝ := 1 - 1 / (q ^ (n - 1))
    have hq_ne : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hqn : q ^ n * (1 - a) = q := by
      have hpow : q ^ n = q ^ (n - 1) * q := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      have hpow_ne : q ^ (n - 1) ≠ 0 := pow_ne_zero _ hq_ne
      simp only [a, hpow]
      field_simp
      ring
    have hsub1 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    have hsub2 : k + 1 + 1 - 1 = k + 1 := Nat.add_sub_cancel (k + 1) 1
    rw [hsub1, hsub2, pow_succ]
    have hstep :
        (a ^ k * q + q ^ n * (1 - a ^ k)) * a + q ^ n * (1 - a) =
          a ^ k * a * q + q ^ n * (1 - a ^ k * a) := by
      ring
    rwa [hqn] at hstep

private lemma zero_le_contraction_factor (n : ℕ) :
    0 ≤ 1 - 1 / ((Fintype.card F : ℝ) ^ (n - 1)) := by
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hpow1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ (n - 1) := one_le_pow₀ hq1
  have hdiv : 1 / ((Fintype.card F : ℝ) ^ (n - 1)) ≤ 1 :=
    div_le_one_of_le₀ hpow1 (card_ambient_real_pos (n - 1)).le
  linarith

private lemma contraction_factor_le_one (n : ℕ) :
    1 - 1 / ((Fintype.card F : ℝ) ^ (n - 1)) ≤ 1 := by
  have hpos : 0 < 1 / ((Fintype.card F : ℝ) ^ (n - 1)) :=
    one_div_pos.mpr (card_ambient_real_pos (n - 1))
  linarith

/-- Upper bound on `expectedPrefixSize x m` when `1 ≤ n`, `1 ≤ m`, and all `x j ≠ 0`:
`θ_m ≤ q + q^n (1 - (1 - 1 / q^{n-1})^{m - 1})`. -/
theorem expectedPrefixSize_le_bound {x : Fin m → (Fin n → F)} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hx : ∀ j : Fin m, x j ≠ 0) :
    expectedPrefixSize x m ≤
      (Fintype.card F : ℝ) +
        (Fintype.card F : ℝ) ^ n *
          (1 - (1 - 1 / ((Fintype.card F : ℝ) ^ (n - 1))) ^ (m - 1)) := by
  rw [expectedPrefixSize_closed_form hn hm le_rfl hx]
  have hpow_le : (1 - 1 / ((Fintype.card F : ℝ) ^ (n - 1))) ^ (m - 1) ≤ 1 :=
    pow_le_one₀ (zero_le_contraction_factor n) (contraction_factor_le_one n)
  have hq_nonneg : (0 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.cast_nonneg _
  have hmul_le :
      (1 - 1 / ((Fintype.card F : ℝ) ^ (n - 1))) ^ (m - 1) * (Fintype.card F : ℝ) ≤
        (Fintype.card F : ℝ) :=
    mul_le_of_le_one_left hq_nonneg hpow_le
  linarith

/-- First-moment realization: there exists a deterministic tuple of shift vectors
`Y : Fin m → (Fin n → F)` whose line union `randomKakeyaPrefix x m Y` has cardinality at most
`expectedPrefixSize x m`. -/
theorem exists_realization_ncard_le_expectedPrefixSize (x : Fin m → (Fin n → F)) :
    ∃ Y : Fin m → (Fin n → F),
      ((randomKakeyaPrefix x m Y).ncard : ℝ) ≤ expectedPrefixSize x m := by
  by_contra! hgt
  have hne : (Finset.univ : Finset (Fin m → (Fin n → F))).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hsum_lt :
      (∑ _Y : Fin m → (Fin n → F), expectedPrefixSize x m) <
        ∑ Y : Fin m → (Fin n → F), ((randomKakeyaPrefix x m Y).ncard : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hne (fun Y _ ↦ hgt Y)
  have hpos : 0 < ((Fintype.card F : ℝ) ^ n) ^ m := pow_pos (card_ambient_real_pos n) m
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_sample_space_eq,
    expectedPrefixSize_def, mul_div_cancel₀ _ hpos.ne'] at hsum_lt
  exact lt_irrefl _ hsum_lt

end ExpectedPrefixSize

/-! ### Sharp upper bounds on `minKakeyaSize` -/

section MinKakeyaSizeUpperBounds

variable {F : Type*} [Field F] [Fintype F]

/-- Exact expected-value upper bound on `minKakeyaSize T` in terms of `r = directionCount T` for
any subset `T ⊆ (Fin n → F)` containing at least one nonzero vector (`1 ≤ n`). -/
theorem minKakeyaSize_upper_bound_directionCount_exact {n : ℕ} (hn : 1 ≤ n)
    {T : Set (Fin n → F)} (hT : (T \ {(0 : Fin n → F)}).Nonempty) :
    (minKakeyaSize T : ℝ) ≤
      (1 - 1 / ((Fintype.card F : ℝ) ^ (n - 1))) ^ (directionCount T - 1) *
          (Fintype.card F : ℝ) +
        (Fintype.card F : ℝ) ^ n *
          (1 - (1 - 1 / ((Fintype.card F : ℝ) ^ (n - 1))) ^ (directionCount T - 1)) := by
  classical
  obtain ⟨N, hNT, h0N, _, hNcard, hcov⟩ := exists_representatives_eq_directionCount T
  set r : ℕ := directionCount T
  have hr_pos : 0 < r := directionCount_pos_iff.mpr hT
  have hr1 : 1 ≤ r := Nat.succ_le_of_lt hr_pos
  have hNne : N.Nonempty := Set.nonempty_of_ncard_ne_zero (hNcard.trans_ne hr_pos.ne')
  have hmin_eq : minKakeyaSize T = minKakeyaSize N :=
    minKakeyaSize_eq_of_representatives hNT hcov (Or.inr hNne)
  have hfin_card : N.toFinset.card = r := by
    rw [← Set.ncard_eq_toFinset_card', hNcard]
  let equivN : Fin r ≃ N.toFinset := (Finset.equivFinOfCardEq hfin_card).symm
  let x : Fin r → (Fin n → F) := fun j ↦ (equivN j).1
  have hrange : Set.range x = N := by
    ext z
    simp only [x, Set.mem_range]
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨j, rfl⟩
      exact Set.mem_toFinset.mp (equivN j).2
    · refine ⟨equivN.symm ⟨z, Set.mem_toFinset.mpr hz⟩, ?_⟩
      simp
  have hx_ne : ∀ j : Fin r, x j ≠ 0 := by
    intro j hj0
    apply h0N
    rw [← hj0, ← hrange]
    exact ⟨j, rfl⟩
  obtain ⟨Y, hYle⟩ := exists_realization_ncard_le_expectedPrefixSize x
  have hkak : IsKakeyaSetWRT (randomKakeyaPrefix x r Y) N := by
    rw [← hrange]
    exact isKakeyaSetWRT_randomKakeyaPrefix_range x Y
  have hmin_le : (minKakeyaSize T : ℝ) ≤ ((randomKakeyaPrefix x r Y).ncard : ℝ) := by
    rw [hmin_eq]
    exact_mod_cast minKakeyaSize_le_ncard_of_isKakeyaSetWRT hkak
  exact (hmin_le.trans hYle).trans_eq (expectedPrefixSize_closed_form hn hr1 le_rfl hx_ne)

/-- Upper bound on `minKakeyaSize T` in terms of `r = directionCount T` for any subset
`T ⊆ (Fin n → F)` containing at least one nonzero vector (`1 ≤ n`):
`minKakeyaSize T ≤ q + q^n (1 - (1 - 1 / q^{n-1})^{r - 1})`. -/
theorem minKakeyaSize_upper_bound_directionCount {n : ℕ} (hn : 1 ≤ n)
    {T : Set (Fin n → F)} (hT : (T \ {(0 : Fin n → F)}).Nonempty) :
    (minKakeyaSize T : ℝ) ≤
      (Fintype.card F : ℝ) +
        (Fintype.card F : ℝ) ^ n *
          (1 - (1 - 1 / ((Fintype.card F : ℝ) ^ (n - 1))) ^ (directionCount T - 1)) := by
  have hexact := minKakeyaSize_upper_bound_directionCount_exact hn hT
  have hpow_le :
      (1 - 1 / ((Fintype.card F : ℝ) ^ (n - 1))) ^ (directionCount T - 1) ≤ 1 :=
    pow_le_one₀ (zero_le_contraction_factor n) (contraction_factor_le_one n)
  have hq_nonneg : (0 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.cast_nonneg _
  have hmul_le :
      (1 - 1 / ((Fintype.card F : ℝ) ^ (n - 1))) ^ (directionCount T - 1) *
          (Fintype.card F : ℝ) ≤
        (Fintype.card F : ℝ) :=
    mul_le_of_le_one_left hq_nonneg hpow_le
  linarith

/-- Monotonicity of the upper bound in the direction-count parameter: if `directionCount T ≤ M` and
`T` contains at least one nonzero vector (`1 ≤ n`), then
`minKakeyaSize T ≤ q + q^n (1 - (1 - 1 / q^{n-1})^{M - 1})`. -/
theorem minKakeyaSize_upper_bound_of_directionCount_le {n : ℕ} (hn : 1 ≤ n)
    {T : Set (Fin n → F)} (hT : (T \ {(0 : Fin n → F)}).Nonempty) {M : ℕ}
    (hM : directionCount T ≤ M) :
    (minKakeyaSize T : ℝ) ≤
      (Fintype.card F : ℝ) +
        (Fintype.card F : ℝ) ^ n *
          (1 - (1 - 1 / ((Fintype.card F : ℝ) ^ (n - 1))) ^ (M - 1)) := by
  have hbase := minKakeyaSize_upper_bound_directionCount hn hT
  have hpow :
      (1 - 1 / ((Fintype.card F : ℝ) ^ (n - 1))) ^ (M - 1) ≤
        (1 - 1 / ((Fintype.card F : ℝ) ^ (n - 1))) ^ (directionCount T - 1) :=
    pow_le_pow_of_le_one (zero_le_contraction_factor n) (contraction_factor_le_one n)
      (Nat.sub_le_sub_right hM 1)
  have hqn_nonneg : 0 ≤ (Fintype.card F : ℝ) ^ n := (card_ambient_real_pos n).le
  have hmul :
      (Fintype.card F : ℝ) ^ n *
          (1 - (1 - 1 / ((Fintype.card F : ℝ) ^ (n - 1))) ^ (directionCount T - 1)) ≤
        (Fintype.card F : ℝ) ^ n *
          (1 - (1 - 1 / ((Fintype.card F : ℝ) ^ (n - 1))) ^ (M - 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hqn_nonneg
  linarith

/-- Upper bound on `minKakeyaSize T` in terms of `M = T.ncard / (Fintype.card F - 1)` for any
nonempty scale-closed subset `T ⊆ (Fin n → F)` avoiding `0` (`1 ≤ n`). -/
theorem minKakeyaSize_upper_bound_of_isScaleClosed {n : ℕ} (hn : 1 ≤ n)
    {T : Set (Fin n → F)} (hTne : T.Nonempty) (h0 : (0 : Fin n → F) ∉ T)
    (hScale : IsScaleClosed T) :
    (minKakeyaSize T : ℝ) ≤
      (Fintype.card F : ℝ) +
        (Fintype.card F : ℝ) ^ n *
          (1 - (1 - 1 / ((Fintype.card F : ℝ) ^ (n - 1))) ^
            (T.ncard / (Fintype.card F - 1) - 1)) := by
  have hTdiff : (T \ {(0 : Fin n → F)}).Nonempty := by
    rwa [Set.sdiff_singleton_eq_self h0]
  rw [← directionCount_eq_ncard_div_of_isScaleClosed hScale h0]
  exact minKakeyaSize_upper_bound_directionCount hn hTdiff

end MinKakeyaSizeUpperBounds

/-! ### Analytical inequality and exponential upper bound corollaries -/

section ExponentialUpperBound

/-- Quadratic lower bound on `1 - x`: for every `x ∈ [0, 1/2]`, `Real.exp (-x - x^2) ≤ 1 - x`. -/
theorem exp_neg_add_sq_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-x - x ^ 2) ≤ 1 - x := by
  set u : ℝ := x + x ^ 2
  have hu0 : 0 ≤ u := by positivity
  have hsum := Real.sum_le_exp_of_nonneg hu0 3
  have hsum_eq :
      (∑ m ∈ Finset.range 3, u ^ m / (m.factorial : ℝ)) = 1 + u + u ^ 2 / 2 := by
    rw [show (3 : ℕ) = 1 + 1 + 1 from rfl]
    repeat rw [Finset.sum_range_succ]
    simp [Nat.factorial]
  rw [hsum_eq] at hsum
  have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith
  have hx3 : x ^ 3 ≤ 1 / 8 := by nlinarith
  have hpoly_nonneg : 0 ≤ 1 - x - x ^ 2 - x ^ 3 := by linarith
  have hprod_ge_one : 1 ≤ (1 - x) * (1 + u + u ^ 2 / 2) := by
    have hid : (1 - x) * (1 + u + u ^ 2 / 2) - 1 = (x ^ 2 / 2) * (1 - x - x ^ 2 - x ^ 3) := by
      simp only [u]
      ring
    have hrhs : 0 ≤ (x ^ 2 / 2) * (1 - x - x ^ 2 - x ^ 3) :=
      mul_nonneg (by positivity) hpoly_nonneg
    linarith
  have h1x_nonneg : 0 ≤ 1 - x := by linarith
  have hexp_prod : 1 ≤ (1 - x) * Real.exp u :=
    hprod_ge_one.trans (mul_le_mul_of_nonneg_left hsum h1x_nonneg)
  have hcancel : Real.exp u * Real.exp (-x - x ^ 2) = 1 := by
    rw [← Real.exp_add]
    have hzero : u + (-x - x ^ 2) = 0 := by
      simp only [u]
      ring
    rw [hzero, Real.exp_zero]
  have hmul := mul_le_mul_of_nonneg_right hexp_prod (Real.exp_nonneg (-x - x ^ 2))
  calc
    Real.exp (-x - x ^ 2) = 1 * Real.exp (-x - x ^ 2) := (one_mul _).symm
    _ ≤ ((1 - x) * Real.exp u) * Real.exp (-x - x ^ 2) := hmul
    _ = (1 - x) * (Real.exp u * Real.exp (-x - x ^ 2)) := mul_assoc _ _ _
    _ = 1 - x := by rw [hcancel, mul_one]

/-- Intermediate exponential lower bound on `(1 - 1 / q^{n-1})^{M - 1}` when `1 ≤ n`, `1 ≤ M`,
`ε ≤ 1`, and `M = ε * ((q^n - 1) / (q - 1))`. -/
theorem one_sub_inv_pow_ge_exp_intermediate {F : Type*} [Field F] [Fintype F]
    {n M : ℕ} (hn : 1 ≤ n) (hM1 : 1 ≤ M) {ε : ℝ} (hε1 : ε ≤ 1)
    (hM : (M : ℝ) = ε * (((Fintype.card F : ℝ) ^ n - 1) / ((Fintype.card F : ℝ) - 1))) :
    Real.exp (-(((M : ℝ) - 1) / ((Fintype.card F : ℝ) ^ (n - 1))) *
        (1 + 1 / ((Fintype.card F : ℝ) ^ (n - 1)))) ≤
      (1 - 1 / ((Fintype.card F : ℝ) ^ (n - 1))) ^ (M - 1) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : 2 ≤ q := Nat.ofNat_le_cast.mpr (Nat.succ_le_of_lt Fintype.one_lt_card)
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hq1_ne : q - 1 ≠ 0 := by linarith
    have hdiv1 : (q ^ 1 - 1) / (q - 1) = 1 := by
      rw [pow_one, div_self hq1_ne]
    have hM_le1 : (M : ℝ) ≤ 1 := by
      rw [hM, hdiv1, mul_one]
      exact hε1
    have hM_le_nat : M ≤ 1 := by exact_mod_cast hM_le1
    have hMeq1 : M = 1 := le_antisymm hM_le_nat hM1
    subst hMeq1
    simp
  · have hn_sub : 1 ≤ n - 1 := Nat.le_sub_one_of_lt hn2
    have hpow_ge_two : 2 ≤ q ^ (n - 1) := by
      calc
        (2 : ℝ) ≤ q := hq2
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ (n - 1) := pow_le_pow_right₀ (by linarith) hn_sub
    set x : ℝ := 1 / (q ^ (n - 1))
    have hx0 : 0 ≤ x := by
      simp only [x]
      positivity
    have hx1 : x ≤ 1 / 2 := by
      simp only [x]
      exact one_div_le_one_div_of_le (by norm_num) hpow_ge_two
    have hstep := exp_neg_add_sq_le_one_sub hx0 hx1
    have hpow := pow_le_pow_left₀ (Real.exp_nonneg _) hstep (M - 1)
    rw [← Real.exp_nat_mul] at hpow
    have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub hM1, Nat.cast_one]
    have hexp_eq :
        ((M - 1 : ℕ) : ℝ) * (-x - x ^ 2) = -(((M : ℝ) - 1) / (q ^ (n - 1))) * (1 + x) := by
      rw [hcast]
      simp only [x]
      ring
    rwa [hexp_eq] at hpow

/-- Monotonicity comparison of exponential exponents: for `1 ≤ n`, `0 < ε`, and
`M = ε * ((q^n - 1) / (q - 1))`, letting `Δ = (q * ε / (q - 1)) * (1 + 1 / q^{n-1})`, we have
`Real.exp (-Δ) ≤ Real.exp (-(((M - 1) / q^{n-1}) * (1 + 1 / q^{n-1})))`. -/
theorem exp_neg_delta_le_exp_intermediate {F : Type*} [Field F] [Fintype F]
    {n M : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε)
    (hM : (M : ℝ) = ε * (((Fintype.card F : ℝ) ^ n - 1) / ((Fintype.card F : ℝ) - 1))) :
    Real.exp (-(((Fintype.card F : ℝ) * ε / ((Fintype.card F : ℝ) - 1)) *
        (1 + 1 / ((Fintype.card F : ℝ) ^ (n - 1))))) ≤
      Real.exp (-(((M : ℝ) - 1) / ((Fintype.card F : ℝ) ^ (n - 1))) *
        (1 + 1 / ((Fintype.card F : ℝ) ^ (n - 1)))) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : 2 ≤ q := Nat.ofNat_le_cast.mpr (Nat.succ_le_of_lt Fintype.one_lt_card)
  have hq1_pos : 0 < q - 1 := by linarith
  have hpow_pos : 0 < q ^ (n - 1) := pow_pos (by linarith) (n - 1)
  have hpow_split : q ^ n = q * q ^ (n - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn]
  have hfrac_lt : ((M : ℝ) - 1) / (q ^ (n - 1)) < q * ε / (q - 1) := by
    have hM_lt_qn : (M : ℝ) < ε * (q ^ n / (q - 1)) := by
      rw [hM]
      refine mul_lt_mul_of_pos_left ?_ hε0
      exact div_lt_div_of_pos_right (by linarith) hq1_pos
    have hsub_lt : (M : ℝ) - 1 < ε * (q ^ n / (q - 1)) := by linarith
    have hdiv_lt := div_lt_div_of_pos_right hsub_lt hpow_pos
    have hrhs_eq : ε * (q ^ n / (q - 1)) / (q ^ (n - 1)) = q * ε / (q - 1) := by
      rw [hpow_split]
      have hq1_ne : q - 1 ≠ 0 := hq1_pos.ne'
      have hpow_ne : q ^ (n - 1) ≠ 0 := hpow_pos.ne'
      field_simp
    rwa [hrhs_eq] at hdiv_lt
  have hfactor_pos : 0 < 1 + 1 / (q ^ (n - 1)) := by positivity
  have hmul_lt := mul_lt_mul_of_pos_right hfrac_lt hfactor_pos
  exact Real.exp_le_exp.mpr (by linarith)

/-- Exponential lower bound on `(1 - 1 / q^{n-1})^{M - 1}` when `1 ≤ n`, `1 ≤ M`, `0 < ε ≤ 1`,
and `M = ε * ((q^n - 1) / (q - 1))`. -/
theorem one_sub_inv_pow_ge_exp_neg_delta {F : Type*} [Field F] [Fintype F]
    {n M : ℕ} (hn : 1 ≤ n) (hM1 : 1 ≤ M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hM : (M : ℝ) = ε * (((Fintype.card F : ℝ) ^ n - 1) / ((Fintype.card F : ℝ) - 1))) :
    Real.exp (-(((Fintype.card F : ℝ) * ε / ((Fintype.card F : ℝ) - 1)) *
        (1 + 1 / ((Fintype.card F : ℝ) ^ (n - 1))))) ≤
      (1 - 1 / ((Fintype.card F : ℝ) ^ (n - 1))) ^ (M - 1) :=
  (exp_neg_delta_le_exp_intermediate hn hε0 hM).trans
    (one_sub_inv_pow_ge_exp_intermediate hn hM1 hε1 hM)

/-- Exponential upper bound on `minKakeyaSize T` for a nonempty scale-closed direction set `T`
avoiding `0` when `#T / (q - 1) = ε * ((q^n - 1) / (q - 1))` with `0 < ε ≤ 1` (`1 ≤ n`). -/
theorem minKakeyaSize_le_exponential_bound {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (hn : 1 ≤ n) {T : Set (Fin n → F)} (hTne : T.Nonempty)
    (h0 : (0 : Fin n → F) ∉ T) (hScale : IsScaleClosed T)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hM : (T.ncard / (Fintype.card F - 1) : ℝ) =
      ε * (((Fintype.card F : ℝ) ^ n - 1) / ((Fintype.card F : ℝ) - 1))) :
    (minKakeyaSize T : ℝ) ≤
      (Fintype.card F : ℝ) +
        (Fintype.card F : ℝ) ^ n *
          (1 - Real.exp (-(((Fintype.card F : ℝ) * ε / ((Fintype.card F : ℝ) - 1)) *
            (1 + 1 / ((Fintype.card F : ℝ) ^ (n - 1)))))) := by
  set q : ℕ := Fintype.card F
  set M : ℕ := T.ncard / (q - 1)
  have hTdiff : (T \ {(0 : Fin n → F)}).Nonempty := by
    rwa [Set.sdiff_singleton_eq_self h0]
  have hM_eq_dir : M = directionCount T :=
    (directionCount_eq_ncard_div_of_isScaleClosed hScale h0).symm
  have hM1 : 1 ≤ M := by
    rw [hM_eq_dir]
    exact Nat.succ_le_of_lt (directionCount_pos_iff.mpr hTdiff)
  have hq2 : 2 ≤ q := Nat.succ_le_of_lt Fintype.one_lt_card
  have hq1_ne : ((q : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq2
    linarith
  have hncard_mul : T.ncard = M * (q - 1) := by
    rw [hM_eq_dir]
    exact ncard_eq_directionCount_mul_of_isScaleClosed hScale h0
  have hM_cast : (M : ℝ) = (T.ncard : ℝ) / ((q : ℝ) - 1) := by
    have hreal : (T.ncard : ℝ) = (M : ℝ) * ((q : ℝ) - 1) := by
      have hcast := congrArg (Nat.cast (R := ℝ)) hncard_mul
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at hcast
      exact hcast
    rw [hreal, mul_div_cancel_right₀ _ hq1_ne]
  have hM_eq : (M : ℝ) = ε * (((q : ℝ) ^ n - 1) / ((q : ℝ) - 1)) :=
    hM_cast.trans hM
  have hexp_le := one_sub_inv_pow_ge_exp_neg_delta hn hM1 hε0 hε1 hM_eq
  have hbase := minKakeyaSize_upper_bound_of_isScaleClosed hn hTne h0 hScale
  have hqn_nonneg : 0 ≤ (q : ℝ) ^ n := by positivity
  have hmul :
      (q : ℝ) ^ n * (1 - (1 - 1 / ((q : ℝ) ^ (n - 1))) ^ (M - 1)) ≤
        (q : ℝ) ^ n *
          (1 - Real.exp (-(((q : ℝ) * ε / ((q : ℝ) - 1)) * (1 + 1 / ((q : ℝ) ^ (n - 1)))))) :=
    mul_le_mul_of_nonneg_left (by linarith) hqn_nonneg
  exact hbase.trans (by linarith)

end ExponentialUpperBound

/-! ### Exact two-direction size and counterexample for non-scale-closed sets -/

section Counterexample

/-- For any two nonzero scalar-inequivalent vectors `v₁, v₂` over a finite field `F`, the minimum
size of a Kakeya set with respect to `{v₁, v₂}` is `2 * Fintype.card F - 1`. -/
theorem minKakeyaSize_pair_of_not_vecEquiv {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {v₁ v₂ : Fin n → F} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hnot : ¬ VecEquiv v₁ v₂) :
    minKakeyaSize {v₁, v₂} = 2 * Fintype.card F - 1 := by
  apply le_antisymm
  · let K₀ : Set (Fin n → F) := kakeyaLine v₁ 0 ∪ kakeyaLine v₂ 0
    have hkak₀ : IsKakeyaSetWRT K₀ {v₁, v₂} := by
      rw [Set.pair_comm, ← Set.singleton_union, isKakeyaSetWRT_union_iff,
        isKakeyaSetWRT_singleton_iff, isKakeyaSetWRT_singleton_iff]
      exact ⟨(isKakeyaSetWRTVec_kakeyaLine v₂ 0).mono Set.subset_union_right,
        (isKakeyaSetWRTVec_kakeyaLine v₁ 0).mono Set.subset_union_left⟩
    have hinter₀ : kakeyaLine v₁ 0 ∩ kakeyaLine v₂ 0 = {0} :=
      inter_kakeyaLine_eq_singleton_of_not_vecEquiv hnot
        (self_mem_kakeyaLine v₁ 0) (self_mem_kakeyaLine v₂ 0)
    have hunion₀ := Set.ncard_union_add_ncard_inter (kakeyaLine v₁ 0) (kakeyaLine v₂ 0)
    rw [hinter₀, Set.ncard_singleton, ncard_kakeyaLine_of_ne_zero hv₁ 0,
      ncard_kakeyaLine_of_ne_zero hv₂ 0] at hunion₀
    have hcard₀ : K₀.ncard = 2 * Fintype.card F - 1 := by
      change (kakeyaLine v₁ 0 ∪ kakeyaLine v₂ 0).ncard = 2 * Fintype.card F - 1
      omega
    exact (minKakeyaSize_le_ncard_of_isKakeyaSetWRT hkak₀).trans_eq hcard₀
  · rw [le_minKakeyaSize_iff]
    intro K hK
    have h₁ : IsKakeyaSetWRTVec K v₁ := isKakeyaSetWRT_iff.mp hK v₁ (Set.mem_insert v₁ {v₂})
    have h₂ : IsKakeyaSetWRTVec K v₂ :=
      isKakeyaSetWRT_iff.mp hK v₂ (Set.mem_insert_of_mem v₁ rfl)
    obtain ⟨y₁, hy₁⟩ := isKakeyaSetWRTVec_iff.mp h₁
    obtain ⟨y₂, hy₂⟩ := isKakeyaSetWRTVec_iff.mp h₂
    have hsub : kakeyaLine v₁ y₁ ∪ kakeyaLine v₂ y₂ ⊆ K := Set.union_subset hy₁ hy₂
    have hle_K : (kakeyaLine v₁ y₁ ∪ kakeyaLine v₂ y₂).ncard ≤ K.ncard :=
      Set.ncard_le_ncard hsub
    have hinter_le : (kakeyaLine v₁ y₁ ∩ kakeyaLine v₂ y₂).ncard ≤ 1 :=
      ncard_inter_kakeyaLine_le_one_of_not_vecEquiv hnot y₁ y₂
    have hunion := Set.ncard_union_add_ncard_inter (kakeyaLine v₁ y₁) (kakeyaLine v₂ y₂)
    rw [ncard_kakeyaLine_of_ne_zero hv₁ y₁, ncard_kakeyaLine_of_ne_zero hv₂ y₂] at hunion
    omega

private lemma pi_single_zero_ne_zero_zmod3 :
    (Pi.single 0 1 : Fin 2 → ZMod 3) ≠ 0 := by
  intro h
  have h0 : (Pi.single 0 1 : Fin 2 → ZMod 3) 0 = 0 := congrFun h 0
  simp at h0

private lemma pi_single_one_ne_zero_zmod3 :
    (Pi.single 1 1 : Fin 2 → ZMod 3) ≠ 0 := by
  intro h
  have h1 : (Pi.single 1 1 : Fin 2 → ZMod 3) 1 = 0 := congrFun h 1
  simp at h1

private lemma pi_single_zero_ne_one_zmod3 :
    (Pi.single 0 1 : Fin 2 → ZMod 3) ≠ Pi.single 1 1 := by
  intro h
  have h0 : (Pi.single 0 1 : Fin 2 → ZMod 3) 0 = (Pi.single 1 1 : Fin 2 → ZMod 3) 0 :=
    congrFun h 0
  simp at h0

private lemma not_vecEquiv_pi_single_zmod3 :
    ¬ VecEquiv (Pi.single 0 1 : Fin 2 → ZMod 3) (Pi.single 1 1 : Fin 2 → ZMod 3) := by
  rw [vecEquiv_iff]
  rintro ⟨a, _, ha⟩
  have h0 : (Pi.single 0 1 : Fin 2 → ZMod 3) 0 = (a • (Pi.single 1 1 : Fin 2 → ZMod 3)) 0 :=
    congrFun ha 0
  simp at h0

/-- The standard basis pair `T = {Pi.single 0 1, Pi.single 1 1}` in `Fin 2 → ZMod 3` is not closed
under nonzero scalar multiplication. -/
theorem not_isScaleClosed_pair_basis_zmod3 :
    ¬ IsScaleClosed ({Pi.single 0 1, Pi.single 1 1} : Set (Fin 2 → ZMod 3)) := by
  rw [isScaleClosed_iff]
  intro hScale
  have hmem := hScale (Pi.single 0 1) (Set.mem_insert _ _) (2 : ZMod 3) (by decide)
  rcases hmem with h0 | h1
  · have hval : ((2 : ZMod 3) • (Pi.single 0 1 : Fin 2 → ZMod 3)) 0 =
        (Pi.single 0 1 : Fin 2 → ZMod 3) 0 := congrFun h0 0
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hval
    exact (by decide : (2 : ZMod 3) ≠ 1) hval
  · rw [Set.mem_singleton_iff] at h1
    have hval : ((2 : ZMod 3) • (Pi.single 0 1 : Fin 2 → ZMod 3)) 0 =
        (Pi.single 1 1 : Fin 2 → ZMod 3) 0 := congrFun h1 0
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hval
    have hrhs : (Pi.single 1 1 : Fin 2 → ZMod 3) 0 = 0 :=
      Pi.single_eq_of_ne (by decide) 1
    rw [hrhs] at hval
    exact (by decide : (2 : ZMod 3) ≠ 0) hval

/-- The minimum Kakeya set size for `{Pi.single 0 1, Pi.single 1 1}` in `Fin 2 → ZMod 3` is `5`. -/
theorem minKakeyaSize_pair_basis_zmod3 :
    minKakeyaSize ({Pi.single 0 1, Pi.single 1 1} : Set (Fin 2 → ZMod 3)) = 5 := by
  rw [minKakeyaSize_pair_of_not_vecEquiv pi_single_zero_ne_zero_zmod3
    pi_single_one_ne_zero_zmod3 not_vecEquiv_pi_single_zmod3, ZMod.card 3]

/-- Concrete counterexample on `Fin 2 → ZMod 3` showing that without `IsScaleClosed T` (or
replacing `M = #T / (q - 1)` by `directionCount T`), a subset `T` avoiding `0` whose cardinality is
an integer multiple of `q - 1` can strictly violate the `M = #T / (q - 1)` upper bound (`3 < 5`). -/
theorem counterexample_upper_bound_not_scaleClosed :
    let T : Set (Fin 2 → ZMod 3) := {Pi.single 0 1, Pi.single 1 1}
    let q : ℕ := Fintype.card (ZMod 3)
    let M : ℕ := T.ncard / (q - 1)
    1 ≤ (2 : ℕ) ∧
      T.Nonempty ∧
      (0 : Fin 2 → ZMod 3) ∉ T ∧
      T.ncard = 2 ∧
      (q - 1) ∣ T.ncard ∧
      M = 1 ∧
      minKakeyaSize T = 5 ∧
      (q : ℝ) + (q : ℝ) ^ 2 * (1 - (1 - 1 / ((q : ℝ) ^ (2 - 1))) ^ (M - 1)) <
        (minKakeyaSize T : ℝ) := by
  dsimp only
  have h0_notMem :
      (0 : Fin 2 → ZMod 3) ∉ ({Pi.single 0 1, Pi.single 1 1} : Set (Fin 2 → ZMod 3)) := by
    rintro (h0 | h1)
    · exact pi_single_zero_ne_zero_zmod3 h0.symm
    · exact pi_single_one_ne_zero_zmod3 (Set.mem_singleton_iff.mp h1).symm
  have hncard : ({Pi.single 0 1, Pi.single 1 1} : Set (Fin 2 → ZMod 3)).ncard = 2 :=
    Set.ncard_pair pi_single_zero_ne_one_zmod3
  have hq : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  refine ⟨by omega, Set.insert_nonempty _ _, h0_notMem, hncard, ?_, ?_,
    minKakeyaSize_pair_basis_zmod3, ?_⟩
  · rw [hq, hncard]
  · rw [hq, hncard]
  · rw [hq, hncard, minKakeyaSize_pair_basis_zmod3]
    norm_num

end Counterexample

end Papers.arxiv_2108_07652

end
