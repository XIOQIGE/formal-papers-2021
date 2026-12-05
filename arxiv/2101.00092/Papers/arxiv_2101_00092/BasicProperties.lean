module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijin Zhang, Honggang Li, Maoming Jin,
   Zongbing Lin, "Fuzzy Rate Analysis of Operators and its Applications in Linear Spaces",
   arXiv:2101.00092 (v1), https://arxiv.org/abs/2101.00092. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2101_00092.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Section 3: Basic Properties of the Fuzzy Rate of Operators

This module formalizes Section 3 (`main.tex:236-437`, `arXiv:2101.00092v1`): refutations, repairs,
and sound results for operator fuzzy rates in `ℝ≥0∞` and `ℝ`.

## Main declarations

- **Witnesses**: `approxHalfMembership`, `approxHalfMembership_bounds`, `zeroAtZeroMembership`.
- **Supremum attainment**: `theorem_3_2_counterexample`, `not_theorem_3_2`,
  `not_theorem_3_2_pointwise`, `theorem_3_2_hypotheses_nonvacuous`, `theorem_3_2_of_singleton`.
- **Ratio recovery**: `theorem_3_3`, `theorem_3_3_eq`, `theorem_3_3_forall`,
  `not_theorem_3_3_with_arbitrary_const`.
- **Basic inequalities**: `theorem_3_4_part1_counterexample`, `not_theorem_3_4_part1`,
  `fuzzyRateReal_pos_of_exists_pos`, `fuzzyRate_id`, `hasFuzzyRate_id`, `fuzzyRateReal_id`,
  `fuzzyRate_smul_linear_le`, `fuzzyRateReal_smul_linear_le`, `fuzzyRate_mono_of_le`,
  `fuzzyRateReal_mono_of_le`, `not_theorem_3_4_part5_literal`, `fuzzyRate_add_le`,
  `fuzzyRateReal_add_le`, `fuzzyRate_sub_le`, `fuzzyRateReal_sub_le`, `fuzzyRate_comp_le`,
  `hasFuzzyRate_comp`, `fuzzyRateReal_comp_le`, `theorem_3_4_part7_literal_counterexample`,
  `not_theorem_3_4_part7_literal`, `fuzzyRate_mono_set`, `fuzzyRateReal_mono_set`.
- **Iterates**: `fuzzyRate_iterate_le_prod`, `hasFuzzyRate_iterate`,
  `fuzzyRateReal_iterate_le_prod`, `inv_prod_fuzzyRate_le_inv_fuzzyRate`,
  `inv_prod_fuzzyRateReal_le_inv_fuzzyRateReal`.

## Source correspondence

- Theorem 3.2 (`main.tex:236-242`): `theorem_3_2_counterexample`, `not_theorem_3_2`,
  `not_theorem_3_2_pointwise`, `theorem_3_2_hypotheses_nonvacuous`, `theorem_3_2_of_singleton`.
- Theorem 3.3 (`main.tex:293-303`): `theorem_3_3`, `theorem_3_3_eq`, `theorem_3_3_forall`,
  `not_theorem_3_3_with_arbitrary_const`.
- Theorem 3.4(1)-(8) (`main.tex:312-408`): `theorem_3_4_part1_counterexample` through
  `fuzzyRateReal_mono_set` (parts (1)-(8) in order).
- Corollary 3.5 (`main.tex:416-422`): `fuzzyRate_iterate_le_prod`, `hasFuzzyRate_iterate`,
  `fuzzyRateReal_iterate_le_prod`, `inv_prod_fuzzyRate_le_inv_fuzzyRate`,
  `inv_prod_fuzzyRateReal_le_inv_fuzzyRateReal`.

Theorem 3.2 and Theorem 3.4(1) do not hold as stated and are formally refuted under standard Lean
axioms; Theorem 3.4(5) and 3.4(7) contain typographical errors (`‖B₁‖_y` in place of `‖B₂‖_y`);
and the real reciprocal inequality in Corollary 3.5 requires positivity of `fuzzyRateReal (B^[n])`.
See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2101_00092

open unitInterval
open scoped ENNReal

section Theorem32

private lemma approxHalf_bounds (n : ℕ) (x : ℝ) :
    let val := by classical exact if x = 2 then 1 / 2 - 1 / (4 * ((n : ℝ) + 1)) else 1 / 2
    (1 / 4 : ℝ) ≤ val ∧ val ≤ 1 / 2 := by
  classical
  dsimp only
  split_ifs
  · have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle : 1 / (4 * ((n : ℝ) + 1)) ≤ (1 / 4 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hpos : (0 : ℝ) < 1 / (4 * ((n : ℝ) + 1)) := by positivity
    exact ⟨by linarith, by linarith⟩
  · norm_num

/-- Sequence of membership functions taking value `1 / 2 - 1 / (4 * (n + 1))` at `2` and `1 / 2`
elsewhere. -/
noncomputable def approxHalfMembership (n : ℕ) (x : ℝ) : unitInterval := by
  classical
  exact ⟨if x = 2 then 1 / 2 - 1 / (4 * ((n : ℝ) + 1)) else 1 / 2,
    ⟨by linarith [(approxHalf_bounds n x).1], by linarith [(approxHalf_bounds n x).2]⟩⟩

/-- Every `approxHalfMembership n x` lies in `[1 / 4, 1 / 2]`. -/
theorem approxHalfMembership_bounds (n : ℕ) (x : ℝ) :
    (1 / 4 : ℝ) ≤ (approxHalfMembership n x : ℝ) ∧ (approxHalfMembership n x : ℝ) ≤ 1 / 2 :=
  approxHalf_bounds n x

/-- Evaluation of `approxHalfMembership n` at `1`. -/
lemma approxHalfMembership_one (n : ℕ) : (approxHalfMembership n 1 : ℝ) = 1 / 2 := by
  classical
  dsimp only [approxHalfMembership]
  norm_num

/-- Evaluation of `approxHalfMembership n` at `2`. -/
lemma approxHalfMembership_two (n : ℕ) :
    (approxHalfMembership n 2 : ℝ) = 1 / 2 - 1 / (4 * ((n : ℝ) + 1)) := by
  classical
  simp [approxHalfMembership]

/-- Concrete counterexample showing that a finite fuzzy rate supremum need not be attained:
for `B(x) = 2x` on `ℝ` and `FSet = Set.range approxHalfMembership`, every `G ∈ FSet` is strictly
positive everywhere and `HasFuzzyRate B FSet y` holds for every `y : ℝ`, yet
`fuzzyRateReal B FSet 1 * G 1 ≠ H (B 1)` for all `G, H ∈ FSet`. -/
theorem theorem_3_2_counterexample :
    let B : ℝ →ₗ[ℝ] ℝ := 2 • LinearMap.id
    let FSet : Set (ℝ → unitInterval) := Set.range approxHalfMembership
    FSet.Nonempty ∧
      (∀ G ∈ FSet, ∀ x : ℝ, 0 < G x) ∧
      (∀ y : ℝ, HasFuzzyRate B FSet y) ∧
      (∀ G ∈ FSet, ∀ H ∈ FSet, fuzzyRateReal B FSet 1 * (G 1 : ℝ) ≠ (H (B 1) : ℝ)) := by
  intro B FSet
  have hne : FSet.Nonempty := ⟨approxHalfMembership 0, 0, rfl⟩
  have hpos : ∀ G ∈ FSet, ∀ x : ℝ, 0 < G x := by
    rintro _ ⟨n, rfl⟩ x; rw [← unitInterval.coe_pos]; linarith [(approxHalfMembership_bounds n x).1]
  have hrate : ∀ y : ℝ, HasFuzzyRate B FSet y := by
    intro y; refine hasFuzzyRate_of_le hne (fun G hG ↦ hpos G hG y) (M := 2) ?_
    rintro _ ⟨n, rfl⟩
    have hlo := (approxHalfMembership_bounds n y).1
    have hhi := (approxHalfMembership_bounds n (B y)).2
    rw [div_le_iff₀ (by linarith)]; linarith
  have hB1 : B 1 = 2 := by simp [B]
  have hfr1_le : fuzzyRateReal B FSet 1 ≤ 1 := by
    refine (hrate 1).fuzzyRateReal_le zero_le_one ?_
    rintro _ ⟨n, rfl⟩
    rw [hB1, approxHalfMembership_one n, approxHalfMembership_two n, div_le_one (by norm_num)]
    have hpos_n : (0 : ℝ) < 1 / (4 * ((n : ℝ) + 1)) := by positivity
    linarith
  have hfr1_ge : 1 ≤ fuzzyRateReal B FSet 1 := by
    by_contra! hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by linarith : 0 < 2 * (1 - fuzzyRateReal B FSet 1))
    have hratio : fuzzyRateReal B FSet 1 <
        (approxHalfMembership n (B 1) : ℝ) / (approxHalfMembership n 1 : ℝ) := by
      rw [hB1, approxHalfMembership_one n, approxHalfMembership_two n]
      have hdiv : (1 / 2 - 1 / (4 * ((n : ℝ) + 1))) / (1 / 2) =
          1 - 1 / (2 * ((n : ℝ) + 1)) := by field_simp; ring
      have hhalf : 1 / (2 * ((n : ℝ) + 1)) < 1 - fuzzyRateReal B FSet 1 := by
        have h1 : (1 : ℝ) / (2 * ((n : ℝ) + 1)) = (1 / ((n : ℝ) + 1)) / 2 := by
          rw [div_div, mul_comm]
        linarith
      linarith
    exact absurd ((hrate 1).ratio_le_fuzzyRateReal ⟨n, rfl⟩) (not_le_of_gt hratio)
  have hfr1 : fuzzyRateReal B FSet 1 = 1 := le_antisymm hfr1_le hfr1_ge
  refine ⟨hne, hpos, hrate, ?_⟩
  rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
  rw [hfr1, one_mul, approxHalfMembership_one n, hB1, approxHalfMembership_two m]
  have hpos_m : (0 : ℝ) < 1 / (4 * ((m : ℝ) + 1)) := by positivity
  linarith

/-- Formal disproof of the pointwise supremum attainment claim: even for a linear operator on `ℝ`
with strictly positive membership functions and finite fuzzy rates everywhere, the supremum at a
point `y` need not be attained by any pair `F, G ∈ FSet`. -/
theorem not_theorem_3_2_pointwise :
    ¬ (∀ (X : Type) [AddCommGroup X] [Module ℝ X] [Nontrivial X]
        (B : X →ₗ[ℝ] X) (FSet : Set (X → unitInterval)),
        FSet.Nonempty →
        (∀ F ∈ FSet, ∀ x : X, 0 < F x) →
        (∀ y : X, HasFuzzyRate B FSet y) →
        ∀ y : X, ∃ F ∈ FSet, ∃ G ∈ FSet,
          fuzzyRateReal B FSet y * (F y : ℝ) = (G (B y) : ℝ)) := by
  intro h
  rcases theorem_3_2_counterexample with ⟨hne, hpos, hrate, hne_eq⟩
  obtain ⟨F, hF, G, hG, heq⟩ := h ℝ (2 • LinearMap.id) _ hne hpos hrate 1
  exact hne_eq F hF G hG heq

/-- Formal disproof of the uniform supremum attainment claim over nontrivial real linear spaces:
there need not exist `F, G ∈ FSet` realizing `fuzzyRateReal B FSet y * F y = G (B y)` for all
`y`. -/
theorem not_theorem_3_2 :
    ¬ (∀ (X : Type) [AddCommGroup X] [Module ℝ X] [Nontrivial X]
        (B : X →ₗ[ℝ] X) (FSet : Set (X → unitInterval)),
        FSet.Nonempty →
        (∀ F ∈ FSet, ∀ x : X, 0 < F x) →
        (∀ y : X, HasFuzzyRate B FSet y) →
        ∃ F ∈ FSet, ∃ G ∈ FSet, ∀ y : X,
          fuzzyRateReal B FSet y * (F y : ℝ) = (G (B y) : ℝ)) := by
  intro h
  apply not_theorem_3_2_pointwise
  intro X _ _ _ B FSet hne hpos hrate y
  obtain ⟨F, hF, G, hG, hy⟩ := h X B FSet hne hpos hrate
  exact ⟨F, hF, G, hG, hy y⟩

/-- Joint non-vacuity witness showing that the hypotheses of the supremum attainment claim are
simultaneously satisfied on `ℝ` by a linear operator and an infinite family of strictly positive
membership functions. -/
theorem theorem_3_2_hypotheses_nonvacuous :
    ∃ (B : ℝ →ₗ[ℝ] ℝ) (FSet : Set (ℝ → unitInterval)),
      FSet.Nonempty ∧
      (∀ G ∈ FSet, ∀ x : ℝ, 0 < G x) ∧
      (∀ y : ℝ, HasFuzzyRate B FSet y) := by
  rcases theorem_3_2_counterexample with ⟨hne, hpos, hrate, _⟩
  exact ⟨2 • LinearMap.id, _, hne, hpos, hrate⟩

/-- For a singleton family `{F₀}` with `F₀` strictly positive everywhere, the fuzzy rate identity
`fuzzyRateReal B {F₀} y * F₀ y = F₀ (B y)` holds for all `y`. -/
theorem theorem_3_2_of_singleton {X : Type*} {B : X → X} {F₀ : X → unitInterval}
    (hpos : ∀ y : X, 0 < F₀ y) :
    ∃ F ∈ ({F₀} : Set (X → unitInterval)), ∃ G ∈ ({F₀} : Set (X → unitInterval)),
      ∀ y : X, fuzzyRateReal B {F₀} y * (F y : ℝ) = (G (B y) : ℝ) := by
  refine ⟨F₀, Set.mem_singleton _, F₀, Set.mem_singleton _, fun y ↦ ?_⟩
  rw [fuzzyRateReal_singleton (hpos y),
    div_mul_cancel₀ _ (unitInterval.coe_pos.mpr (hpos y)).ne']

end Theorem32

section Theorem33

/-- Pointwise extended-real identity: if `fuzzyRate B FSet y * F y = G (B y)` in `ℝ≥0∞` and
`F y ≠ 0`, then `fuzzyRate B FSet y` equals the quotient `G (B y) / F y` and is finite. -/
theorem theorem_3_3_eq {X : Type*} {B : X → X} {FSet : Set (X → unitInterval)} {y : X}
    {F G : X → unitInterval} (hFy : F y ≠ 0)
    (heq : fuzzyRate B FSet y * ENNReal.ofReal (F y : ℝ) = ENNReal.ofReal (G (B y) : ℝ)) :
    fuzzyRate B FSet y = ENNReal.ofReal (G (B y) : ℝ) / ENNReal.ofReal (F y : ℝ) ∧
      fuzzyRate B FSet y < ⊤ := by
  have hFy_pos : 0 < (F y : ℝ) := unitInterval.coe_pos.mpr (pos_iff_ne_zero.mpr hFy)
  have hFy_ne0 : ENNReal.ofReal (F y : ℝ) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hFy_pos
  have hrate : fuzzyRate B FSet y = ENNReal.ofReal (G (B y) : ℝ) / ENNReal.ofReal (F y : ℝ) := by
    rw [← heq, ENNReal.mul_div_cancel_right hFy_ne0 ENNReal.ofReal_ne_top]
  exact ⟨hrate, hrate ▸ ENNReal.div_lt_top ENNReal.ofReal_ne_top hFy_ne0⟩

/-- Existential form of the extended-real ratio recovery theorem at a point `y`: if there exist
`F, G ∈ FSet` with `F y ≠ 0` and `fuzzyRate B FSet y * F y = G (B y)` in `ℝ≥0∞`, then
`fuzzyRate B FSet y = G (B y) / F y < ⊤`. -/
theorem theorem_3_3 {X : Type*} {B : X → X} {FSet : Set (X → unitInterval)} {y : X}
    (h : ∃ F ∈ FSet, ∃ G ∈ FSet, F y ≠ 0 ∧
      fuzzyRate B FSet y * ENNReal.ofReal (F y : ℝ) = ENNReal.ofReal (G (B y) : ℝ)) :
    ∃ F ∈ FSet, ∃ G ∈ FSet, F y ≠ 0 ∧
      fuzzyRate B FSet y = ENNReal.ofReal (G (B y) : ℝ) / ENNReal.ofReal (F y : ℝ) ∧
      fuzzyRate B FSet y < ⊤ := by
  obtain ⟨F, hF, G, hG, hFy, heq⟩ := h
  exact ⟨F, hF, G, hG, hFy, theorem_3_3_eq hFy heq⟩

/-- Uniform converse across all `y : X`: if some pair `F, G ∈ FSet` satisfies `F y ≠ 0` and
`fuzzyRate B FSet y * F y = G (B y)` for every `y`, then `fuzzyRate B FSet y = G (B y) / F y < ⊤`
for every `y`. -/
theorem theorem_3_3_forall {X : Type*} {B : X → X} {FSet : Set (X → unitInterval)}
    (h : ∃ F ∈ FSet, ∃ G ∈ FSet, ∀ y : X, F y ≠ 0 ∧
      fuzzyRate B FSet y * ENNReal.ofReal (F y : ℝ) = ENNReal.ofReal (G (B y) : ℝ)) :
    ∃ F ∈ FSet, ∃ G ∈ FSet, ∀ y : X,
      fuzzyRate B FSet y = ENNReal.ofReal (G (B y) : ℝ) / ENNReal.ofReal (F y : ℝ) ∧
      fuzzyRate B FSet y < ⊤ := by
  obtain ⟨F, hF, G, hG, hxy⟩ := h
  exact ⟨F, hF, G, hG, fun y ↦ theorem_3_3_eq (hxy y).1 (hxy y).2⟩

/-- Counterexample showing that replacing `fuzzyRate B FSet y` in the premise by an arbitrary
nonnegative real constant `r` fails even for a linear operator on `ℝ` and a two-element family of
strictly positive membership functions. -/
theorem not_theorem_3_3_with_arbitrary_const :
    ¬ (∀ (X : Type) [AddCommGroup X] [Module ℝ X] [Nontrivial X]
        (B : X →ₗ[ℝ] X) (FSet : Set (X → unitInterval)) (y : X) (r : ℝ),
        0 ≤ r →
        FSet.Nonempty →
        (∀ H ∈ FSet, ∀ x : X, 0 < H x) →
        (∀ z : X, HasFuzzyRate B FSet z) →
        (∃ F ∈ FSet, ∃ G ∈ FSet, F y ≠ 0 ∧ r * (F y : ℝ) = (G (B y) : ℝ)) →
        fuzzyRate B FSet y = ENNReal.ofReal r ∧ fuzzyRate B FSet y < ⊤) := by
  classical
  intro h
  let B : ℝ →ₗ[ℝ] ℝ := 2 • LinearMap.id
  let F₁ : ℝ → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num⟩
  let F₂ : ℝ → unitInterval := fun x ↦ ⟨if x = 2 then 1 else 1 / 2, by split_ifs <;> norm_num⟩
  let FSet : Set (ℝ → unitInterval) := {F₁, F₂}
  have hne : FSet.Nonempty := ⟨F₁, Set.mem_insert _ _⟩
  have hbounds : ∀ H ∈ FSet, ∀ x : ℝ, (1 / 2 : ℝ) ≤ (H x : ℝ) ∧ (H x : ℝ) ≤ 1 := by
    intro H hH x
    rcases Set.mem_insert_iff.mp hH with rfl | hH2
    · norm_num [F₁]
    · rw [Set.mem_singleton_iff.mp hH2]; dsimp only [F₂]; split_ifs <;> norm_num
  have hpos : ∀ H ∈ FSet, ∀ x : ℝ, 0 < H x := fun H hH x ↦
    unitInterval.coe_pos.mp (by linarith [(hbounds H hH x).1])
  have hrate : ∀ z : ℝ, HasFuzzyRate B FSet z := fun z ↦
    hasFuzzyRate_of_le hne (fun H hH ↦ hpos H hH z) (M := 2) fun H hH ↦ by
      have hlo := (hbounds H hH z).1; have hhi := (hbounds H hH (B z)).2
      rw [div_le_iff₀ (by linarith)]; linarith
  have heq : ∃ F ∈ FSet, ∃ G ∈ FSet, F 1 ≠ 0 ∧ (1 : ℝ) * (F 1 : ℝ) = (G (B 1) : ℝ) :=
    ⟨F₁, Set.mem_insert _ _, F₁, Set.mem_insert _ _,
      (hpos F₁ (Set.mem_insert _ _) 1).ne', by norm_num [F₁]⟩
  have hconcl := (h ℝ B FSet 1 1 zero_le_one hne hpos hrate heq).1
  have h2 : (F₂ (B 1) : ℝ) = 1 := by rw [show B 1 = 2 by simp [B]]; simp [F₂]
  have h1 : (F₂ 1 : ℝ) = 1 / 2 := by dsimp only [F₂]; norm_num
  have hratio : ENNReal.ofReal (F₂ (B 1) : ℝ) / ENNReal.ofReal (F₂ 1 : ℝ) ≤
      fuzzyRate B FSet 1 := ratio_le_fuzzyRate (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [h2, h1, hconcl, ENNReal.ofReal_one] at hratio
  have htwo : (1 : ℝ≥0∞) / ENNReal.ofReal (1 / 2) = 2 := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  rw [htwo] at hratio; norm_num at hratio

end Theorem33

section Theorem34

private lemma ennreal_div_le_div_mul_div {u v w : ℝ≥0∞} (hv0 : v ≠ 0) (hvtop : v ≠ ⊤) :
    u / w ≤ (u / v) * (v / w) := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [ENNReal.div_zero hv0, ENNReal.mul_top (ENNReal.div_pos hu0 hvtop).ne']
    exact le_top
  · rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_assoc v⁻¹ v w⁻¹,
      ENNReal.inv_mul_cancel hv0 hvtop, one_mul]

/-- Membership function equal to `0` at `0` and `1` elsewhere. -/
noncomputable def zeroAtZeroMembership (x : ℝ) : unitInterval := by
  classical
  exact if x = 0 then 0 else 1

/-- At `0`, `zeroAtZeroMembership 0 = 0`. -/
@[simp]
lemma zeroAtZeroMembership_zero : zeroAtZeroMembership 0 = 0 := by
  classical
  simp [zeroAtZeroMembership]

/-- Away from `0`, `zeroAtZeroMembership x = 1`. -/
lemma zeroAtZeroMembership_of_ne {x : ℝ} (hx : x ≠ 0) : zeroAtZeroMembership x = 1 := by
  classical
  simp [zeroAtZeroMembership, hx]

/-- Concrete counterexample refuting strict positivity of the fuzzy rate: for `B = 0` on `ℝ`,
`y = 1`, and `{zeroAtZeroMembership}`, `HasFuzzyRate B FSet 1` holds while both `fuzzyRate B FSet 1`
and `fuzzyRateReal B FSet 1` equal `0`. -/
theorem theorem_3_4_part1_counterexample :
    let B : ℝ →ₗ[ℝ] ℝ := 0
    let FSet : Set (ℝ → unitInterval) := {zeroAtZeroMembership}
    HasFuzzyRate B FSet 1 ∧ fuzzyRate B FSet 1 = 0 ∧ fuzzyRateReal B FSet 1 = 0 := by
  intro B FSet
  have hrate : HasFuzzyRate B FSet 1 :=
    hasFuzzyRate_singleton (by rw [zeroAtZeroMembership_of_ne one_ne_zero]; exact zero_lt_one)
  have hfr : fuzzyRate B FSet 1 = 0 := by
    rw [fuzzyRate_singleton, show B 1 = 0 from rfl, zeroAtZeroMembership_zero]; simp
  exact ⟨hrate, hfr, by rw [fuzzyRateReal_def, hfr, ENNReal.toReal_zero]⟩

/-- Formal disproof of unconditional positivity of `fuzzyRateReal` over nontrivial real linear
spaces, even under `HasFuzzyRate` and linear operators. -/
theorem not_theorem_3_4_part1 :
    ¬ (∀ (X : Type) [AddCommGroup X] [Module ℝ X] [Nontrivial X]
        (B : X →ₗ[ℝ] X) (FSet : Set (X → unitInterval)) (y : X),
        HasFuzzyRate B FSet y → 0 < fuzzyRateReal B FSet y) := by
  intro h
  rcases theorem_3_4_part1_counterexample with ⟨hrate, _, hzero⟩
  have hpos := h ℝ 0 _ 1 hrate
  linarith

/-- Repaired strict positivity of `fuzzyRateReal`: if `HasFuzzyRate B FSet y` holds and some
`F ∈ FSet` satisfies `0 < F (B y)`, then `0 < fuzzyRateReal B FSet y`. -/
theorem fuzzyRateReal_pos_of_exists_pos {X : Type*} {B : X → X}
    {FSet : Set (X → unitInterval)} {y : X}
    (h : HasFuzzyRate B FSet y) (hex : ∃ F ∈ FSet, 0 < F (B y)) :
    0 < fuzzyRateReal B FSet y :=
  let ⟨_, hF, hpos⟩ := hex
  h.fuzzyRateReal_pos_of_mem_pos hF hpos

/-- The extended fuzzy rate of the identity map equals `1` whenever `FSet` is nonempty and every
`F ∈ FSet` is strictly positive at `y`. -/
theorem fuzzyRate_id {X : Type*} {FSet : Set (X → unitInterval)} {y : X}
    (hne : FSet.Nonempty) (hpos : ∀ F ∈ FSet, 0 < F y) :
    fuzzyRate id FSet y = 1 := by
  refine le_antisymm (fuzzyRate_le fun F hF ↦ ?_) ?_
  · have hFy : ENNReal.ofReal (F y : ℝ) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (unitInterval.coe_pos.mpr (hpos F hF))
    rw [id_eq, ENNReal.div_self hFy ENNReal.ofReal_ne_top]
  · obtain ⟨F₀, hF₀⟩ := hne
    have hFy : ENNReal.ofReal (F₀ y : ℝ) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (unitInterval.coe_pos.mpr (hpos F₀ hF₀))
    calc
      (1 : ℝ≥0∞) = ENNReal.ofReal (F₀ y : ℝ) / ENNReal.ofReal (F₀ y : ℝ) :=
        (ENNReal.div_self hFy ENNReal.ofReal_ne_top).symm
      _ ≤ fuzzyRate id FSet y := ratio_le_fuzzyRate (B := id) hF₀

/-- A nonempty family strictly positive at `y` has finite fuzzy rate for the identity map. -/
theorem hasFuzzyRate_id {X : Type*} {FSet : Set (X → unitInterval)} {y : X}
    (hne : FSet.Nonempty) (hpos : ∀ F ∈ FSet, 0 < F y) :
    HasFuzzyRate id FSet y :=
  hasFuzzyRate_iff.mpr ⟨hne, hpos, by rw [fuzzyRate_id hne hpos]; exact ENNReal.one_lt_top⟩

/-- The real fuzzy rate of the identity map equals `1` whenever `FSet` is nonempty and every
`F ∈ FSet` is strictly positive at `y`. -/
theorem fuzzyRateReal_id {X : Type*} {FSet : Set (X → unitInterval)} {y : X}
    (hne : FSet.Nonempty) (hpos : ∀ F ∈ FSet, 0 < F y) :
    fuzzyRateReal id FSet y = 1 := by
  rw [fuzzyRateReal_def, fuzzyRate_id hne hpos, ENNReal.toReal_one]

/-- Extended-real scalar multiplication bound for a linear operator `B₁ : X →ₗ[ℝ] X`:
`fuzzyRate (a • B₁) FSet y ≤ fuzzyRate B₁ FSet (a • y) * fuzzyRate (a • LinearMap.id) FSet y`
provided every `F ∈ FSet` is strictly positive at `a • y`. -/
theorem fuzzyRate_smul_linear_le {X : Type*} [AddCommGroup X] [Module ℝ X]
    (B₁ : X →ₗ[ℝ] X) (a : ℝ) {FSet : Set (X → unitInterval)} {y : X}
    (hpos : ∀ F ∈ FSet, 0 < F (a • y)) :
    fuzzyRate (a • B₁) FSet y ≤
      fuzzyRate B₁ FSet (a • y) * fuzzyRate (a • (LinearMap.id : X →ₗ[ℝ] X)) FSet y := by
  refine fuzzyRate_le fun F hF ↦ ?_
  have hsmul : (a • B₁) y = B₁ (a • y) := by rw [LinearMap.smul_apply, map_smul]
  have hid : (a • (LinearMap.id : X →ₗ[ℝ] X)) y = a • y := by simp
  have hv0 : ENNReal.ofReal (F (a • y) : ℝ) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (unitInterval.coe_pos.mpr (hpos F hF))
  calc
    ENNReal.ofReal (F ((a • B₁) y) : ℝ) / ENNReal.ofReal (F y : ℝ)
        = ENNReal.ofReal (F (B₁ (a • y)) : ℝ) / ENNReal.ofReal (F y : ℝ) := by rw [hsmul]
    _ ≤ (ENNReal.ofReal (F (B₁ (a • y)) : ℝ) / ENNReal.ofReal (F (a • y) : ℝ)) *
          (ENNReal.ofReal (F ((a • (LinearMap.id : X →ₗ[ℝ] X)) y) : ℝ) /
            ENNReal.ofReal (F y : ℝ)) := by
          rw [hid]
          exact ennreal_div_le_div_mul_div hv0 ENNReal.ofReal_ne_top
    _ ≤ fuzzyRate B₁ FSet (a • y) *
          fuzzyRate (a • (LinearMap.id : X →ₗ[ℝ] X)) FSet y :=
          mul_le_mul' (ratio_le_fuzzyRate hF) (ratio_le_fuzzyRate hF)

/-- Real-valued scalar multiplication bound for a linear operator `B₁ : X →ₗ[ℝ] X` when the
right-hand fuzzy rates exist. -/
theorem fuzzyRateReal_smul_linear_le {X : Type*} [AddCommGroup X] [Module ℝ X]
    (B₁ : X →ₗ[ℝ] X) (a : ℝ) {FSet : Set (X → unitInterval)} {y : X}
    (h₁ : HasFuzzyRate B₁ FSet (a • y))
    (h₂ : HasFuzzyRate (a • (LinearMap.id : X →ₗ[ℝ] X)) FSet y) :
    fuzzyRateReal (a • B₁) FSet y ≤
      fuzzyRateReal B₁ FSet (a • y) *
        fuzzyRateReal (a • (LinearMap.id : X →ₗ[ℝ] X)) FSet y := by
  have hle := fuzzyRate_smul_linear_le B₁ a (fun F hF ↦ h₁.pos hF)
  rw [fuzzyRateReal_def, fuzzyRateReal_def, fuzzyRateReal_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top h₁.ne_top h₂.ne_top) hle

/-- Pointwise monotonicity of `fuzzyRate` with respect to operator values on `FSet`. -/
theorem fuzzyRate_mono_of_le {X : Type*} {B₁ B₂ : X → X}
    {FSet : Set (X → unitInterval)} {y : X}
    (hle : ∀ F ∈ FSet, F (B₂ y) ≤ F (B₁ y)) :
    fuzzyRate B₂ FSet y ≤ fuzzyRate B₁ FSet y := by
  refine fuzzyRate_le fun F hF ↦ ?_
  have hcoe : ENNReal.ofReal (F (B₂ y) : ℝ) ≤ ENNReal.ofReal (F (B₁ y) : ℝ) :=
    ENNReal.ofReal_le_ofReal (Subtype.coe_le_coe.mpr (hle F hF))
  exact le_trans (ENNReal.div_le_div_right hcoe _) (ratio_le_fuzzyRate hF)

/-- Pointwise monotonicity of `fuzzyRateReal` with respect to operator values on `FSet`, assuming
`fuzzyRate B₁ FSet y < ⊤`. -/
theorem fuzzyRateReal_mono_of_le {X : Type*} {B₁ B₂ : X → X}
    {FSet : Set (X → unitInterval)} {y : X}
    (hle : ∀ F ∈ FSet, F (B₂ y) ≤ F (B₁ y)) (hfin : fuzzyRate B₁ FSet y < ⊤) :
    fuzzyRateReal B₂ FSet y ≤ fuzzyRateReal B₁ FSet y := by
  rw [fuzzyRateReal_def, fuzzyRateReal_def]
  exact ENNReal.toReal_mono hfin.ne (fuzzyRate_mono_of_le hle)

/-- Counterexample refuting the literal subadditivity typo `‖B₁ + B₂‖_y ≤ ‖B₁‖_y + ‖B₁‖_y` using
constant operators `B₁ = const 2`, `B₂ = const 3`, and a strictly positive membership function `F₀`
satisfying `F₀ (B₁ y + B₂ y) = F₀ (B₁ y) + F₀ (B₂ y)` for every `y`. -/
theorem not_theorem_3_4_part5_literal :
    ¬ (∀ (X : Type) [AddCommGroup X] [Module ℝ X] [Nontrivial X]
        (B₁ B₂ : X → X) (FSet : Set (X → unitInterval)),
        FSet.Nonempty →
        (∀ F ∈ FSet, ∀ x : X, 0 < F x) →
        (∀ B : X → X, ∀ z : X, HasFuzzyRate B FSet z) →
        (∀ F ∈ FSet, ∀ y : X, (F (B₁ y + B₂ y) : ℝ) = (F (B₁ y) : ℝ) + (F (B₂ y) : ℝ)) →
        ∀ y : X, fuzzyRateReal (B₁ + B₂) FSet y ≤
          fuzzyRateReal B₁ FSet y + fuzzyRateReal B₁ FSet y) := by
  classical
  intro h
  let B₁ : ℝ → ℝ := fun _ ↦ 2
  let B₂ : ℝ → ℝ := fun _ ↦ 3
  let F₀ : ℝ → unitInterval := fun x ↦
    ⟨if x = 2 then 1 / 4 else if x = 3 then 3 / 4 else if x = 5 then 1 else 1 / 2, by
      split_ifs <;> norm_num⟩
  have hF0_eq : ∀ x : ℝ, (F₀ x : ℝ) =
      if x = 2 then 1 / 4 else if x = 3 then 3 / 4 else if x = 5 then 1 else 1 / 2 :=
    fun _ ↦ rfl
  have hpos : ∀ F ∈ ({F₀} : Set (ℝ → unitInterval)), ∀ x : ℝ, 0 < F x := fun F hF x ↦ by
    rw [Set.mem_singleton_iff.mp hF, ← unitInterval.coe_pos, hF0_eq]; split_ifs <;> norm_num
  have hrate : ∀ B : ℝ → ℝ, ∀ z : ℝ, HasFuzzyRate B ({F₀} : Set (ℝ → unitInterval)) z :=
    fun B z ↦ hasFuzzyRate_singleton (hpos F₀ (Set.mem_singleton _) z)
  have h0 : (F₀ 0 : ℝ) = 1 / 2 := by rw [hF0_eq]; norm_num
  have h2 : (F₀ 2 : ℝ) = 1 / 4 := by rw [hF0_eq]; norm_num
  have h3 : (F₀ 3 : ℝ) = 3 / 4 := by rw [hF0_eq]; norm_num
  have h5 : (F₀ 5 : ℝ) = 1 := by rw [hF0_eq]; norm_num
  have hadd : ∀ F ∈ ({F₀} : Set (ℝ → unitInterval)), ∀ y : ℝ,
      (F (B₁ y + B₂ y) : ℝ) = (F (B₁ y) : ℝ) + (F (B₂ y) : ℝ) := by
    intro F hF y; rw [Set.mem_singleton_iff.mp hF]; dsimp only [B₁, B₂]
    rw [show (2 : ℝ) + 3 = 5 by norm_num, h5, h2, h3]; norm_num
  have hbound := h ℝ B₁ B₂ {F₀} (Set.singleton_nonempty _) hpos hrate hadd 0
  rw [fuzzyRateReal_singleton (hpos F₀ (Set.mem_singleton _) 0),
    fuzzyRateReal_singleton (hpos F₀ (Set.mem_singleton _) 0)] at hbound
  rw [show (B₁ + B₂) 0 = 5 by norm_num [B₁, B₂], show B₁ 0 = 2 from rfl, h5, h2, h0] at hbound
  norm_num at hbound

/-- Repaired extended-real subadditivity: if `F (B₁ y + B₂ y) = F (B₁ y) + F (B₂ y)` for all
`F ∈ FSet`, then `fuzzyRate (B₁ + B₂) FSet y ≤ fuzzyRate B₁ FSet y + fuzzyRate B₂ FSet y`. -/
theorem fuzzyRate_add_le {X : Type*} [Add X] {B₁ B₂ : X → X}
    {FSet : Set (X → unitInterval)} {y : X}
    (hadd : ∀ F ∈ FSet, (F (B₁ y + B₂ y) : ℝ) = (F (B₁ y) : ℝ) + (F (B₂ y) : ℝ)) :
    fuzzyRate (B₁ + B₂) FSet y ≤ fuzzyRate B₁ FSet y + fuzzyRate B₂ FSet y := by
  refine fuzzyRate_le fun F hF ↦ ?_
  have hof : ENNReal.ofReal (F ((B₁ + B₂) y) : ℝ) =
      ENNReal.ofReal (F (B₁ y) : ℝ) + ENNReal.ofReal (F (B₂ y) : ℝ) := by
    rw [Pi.add_apply, hadd F hF, ENNReal.ofReal_add (unitInterval.nonneg _) (unitInterval.nonneg _)]
  rw [hof, ENNReal.add_div]
  exact add_le_add (ratio_le_fuzzyRate hF) (ratio_le_fuzzyRate hF)

/-- Repaired real-valued subadditivity assuming both summands on the right are finite. -/
theorem fuzzyRateReal_add_le {X : Type*} [Add X] {B₁ B₂ : X → X}
    {FSet : Set (X → unitInterval)} {y : X}
    (hadd : ∀ F ∈ FSet, (F (B₁ y + B₂ y) : ℝ) = (F (B₁ y) : ℝ) + (F (B₂ y) : ℝ))
    (h₁ : fuzzyRate B₁ FSet y < ⊤) (h₂ : fuzzyRate B₂ FSet y < ⊤) :
    fuzzyRateReal (B₁ + B₂) FSet y ≤ fuzzyRateReal B₁ FSet y + fuzzyRateReal B₂ FSet y := by
  rw [fuzzyRateReal_def, fuzzyRateReal_def, fuzzyRateReal_def, ← ENNReal.toReal_add h₁.ne h₂.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁.ne, h₂.ne⟩) (fuzzyRate_add_le hadd)

/-- Extended-real difference inequality: if `F (B₁ y - B₂ y) = F (B₁ y) - F (B₂ y)` for all
`F ∈ FSet`, then `fuzzyRate B₂ FSet y ≤ fuzzyRate B₁ FSet y` and
`fuzzyRate B₁ FSet y - fuzzyRate B₂ FSet y ≤ fuzzyRate (B₁ - B₂) FSet y`. -/
theorem fuzzyRate_sub_le {X : Type*} [Sub X] {B₁ B₂ : X → X}
    {FSet : Set (X → unitInterval)} {y : X}
    (hsub : ∀ F ∈ FSet, (F (B₁ y - B₂ y) : ℝ) = (F (B₁ y) : ℝ) - (F (B₂ y) : ℝ)) :
    fuzzyRate B₂ FSet y ≤ fuzzyRate B₁ FSet y ∧
      fuzzyRate B₁ FSet y - fuzzyRate B₂ FSet y ≤ fuzzyRate (B₁ - B₂) FSet y := by
  have hmono : fuzzyRate B₂ FSet y ≤ fuzzyRate B₁ FSet y :=
    fuzzyRate_mono_of_le fun F hF ↦ Subtype.coe_le_coe.mp (by
      linarith [unitInterval.nonneg (F (B₁ y - B₂ y)), hsub F hF])
  have hsum : fuzzyRate B₁ FSet y ≤ fuzzyRate (B₁ - B₂) FSet y + fuzzyRate B₂ FSet y := by
    refine fuzzyRate_le fun F hF ↦ ?_
    have heq : (F (B₁ y) : ℝ) = (F ((B₁ - B₂) y) : ℝ) + (F (B₂ y) : ℝ) := by
      rw [Pi.sub_apply]; linarith [hsub F hF]
    rw [heq, ENNReal.ofReal_add (unitInterval.nonneg _) (unitInterval.nonneg _), ENNReal.add_div]
    exact add_le_add (ratio_le_fuzzyRate hF) (ratio_le_fuzzyRate hF)
  exact ⟨hmono, tsub_le_iff_right.mpr hsum⟩

/-- Real-valued difference inequality assuming `fuzzyRate B₁ FSet y < ⊤`:
`0 ≤ fuzzyRateReal B₁ FSet y - fuzzyRateReal B₂ FSet y ≤ fuzzyRateReal (B₁ - B₂) FSet y`. -/
theorem fuzzyRateReal_sub_le {X : Type*} [Sub X] {B₁ B₂ : X → X}
    {FSet : Set (X → unitInterval)} {y : X}
    (hsub : ∀ F ∈ FSet, (F (B₁ y - B₂ y) : ℝ) = (F (B₁ y) : ℝ) - (F (B₂ y) : ℝ))
    (h₁ : fuzzyRate B₁ FSet y < ⊤) :
    0 ≤ fuzzyRateReal B₁ FSet y - fuzzyRateReal B₂ FSet y ∧
      fuzzyRateReal B₁ FSet y - fuzzyRateReal B₂ FSet y ≤ fuzzyRateReal (B₁ - B₂) FSet y := by
  obtain ⟨h2_le_1, hdiff⟩ := fuzzyRate_sub_le hsub
  have h2_lt : fuzzyRate B₂ FSet y < ⊤ := lt_of_le_of_lt h2_le_1 h₁
  have hsub_le_1 : fuzzyRate (B₁ - B₂) FSet y ≤ fuzzyRate B₁ FSet y :=
    fuzzyRate_mono_of_le fun F hF ↦ Subtype.coe_le_coe.mp (by
      rw [Pi.sub_apply, hsub F hF]; linarith [unitInterval.nonneg (F (B₂ y))])
  have hsub_lt : fuzzyRate (B₁ - B₂) FSet y < ⊤ := lt_of_le_of_lt hsub_le_1 h₁
  have hreal_21 : fuzzyRateReal B₂ FSet y ≤ fuzzyRateReal B₁ FSet y := by
    rw [fuzzyRateReal_def, fuzzyRateReal_def]; exact ENNReal.toReal_mono h₁.ne h2_le_1
  have hreal_sum : fuzzyRateReal B₁ FSet y ≤
      fuzzyRateReal (B₁ - B₂) FSet y + fuzzyRateReal B₂ FSet y := by
    rw [fuzzyRateReal_def, fuzzyRateReal_def, fuzzyRateReal_def,
      ← ENNReal.toReal_add hsub_lt.ne h2_lt.ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hsub_lt.ne, h2_lt.ne⟩)
      (tsub_le_iff_right.mp hdiff)
  exact ⟨sub_nonneg.mpr hreal_21, sub_le_iff_le_add.mpr hreal_sum⟩

/-- Extended-real submultiplicativity under operator composition:
`fuzzyRate (B₁ ∘ B₂) FSet y ≤ fuzzyRate B₁ FSet (B₂ y) * fuzzyRate B₂ FSet y`
provided every `F ∈ FSet` is strictly positive at `B₂ y`. -/
theorem fuzzyRate_comp_le {X : Type*} {B₁ B₂ : X → X}
    {FSet : Set (X → unitInterval)} {y : X}
    (hpos : ∀ F ∈ FSet, 0 < F (B₂ y)) :
    fuzzyRate (B₁ ∘ B₂) FSet y ≤ fuzzyRate B₁ FSet (B₂ y) * fuzzyRate B₂ FSet y := by
  refine fuzzyRate_le fun F hF ↦ ?_
  have hv0 : ENNReal.ofReal (F (B₂ y) : ℝ) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (unitInterval.coe_pos.mpr (hpos F hF))
  calc
    ENNReal.ofReal (F ((B₁ ∘ B₂) y) : ℝ) / ENNReal.ofReal (F y : ℝ)
        ≤ (ENNReal.ofReal (F (B₁ (B₂ y)) : ℝ) / ENNReal.ofReal (F (B₂ y) : ℝ)) *
            (ENNReal.ofReal (F (B₂ y) : ℝ) / ENNReal.ofReal (F y : ℝ)) :=
          ennreal_div_le_div_mul_div hv0 ENNReal.ofReal_ne_top
    _ ≤ fuzzyRate B₁ FSet (B₂ y) * fuzzyRate B₂ FSet y :=
          mul_le_mul' (ratio_le_fuzzyRate hF) (ratio_le_fuzzyRate hF)

/-- Closure of `HasFuzzyRate` under operator composition: if `HasFuzzyRate B₁ FSet (B₂ y)` and
`HasFuzzyRate B₂ FSet y`, then `HasFuzzyRate (B₁ ∘ B₂) FSet y`. -/
theorem hasFuzzyRate_comp {X : Type*} {B₁ B₂ : X → X}
    {FSet : Set (X → unitInterval)} {y : X}
    (h₁ : HasFuzzyRate B₁ FSet (B₂ y)) (h₂ : HasFuzzyRate B₂ FSet y) :
    HasFuzzyRate (B₁ ∘ B₂) FSet y :=
  hasFuzzyRate_iff.mpr ⟨h₂.nonempty, fun _ hF ↦ h₂.pos hF,
    lt_of_le_of_lt (fuzzyRate_comp_le (B₁ := B₁) (B₂ := B₂) fun _ hF ↦ h₁.pos hF)
      (ENNReal.mul_lt_top h₁.lt_top h₂.lt_top)⟩

/-- Real-valued submultiplicativity under operator composition assuming
`HasFuzzyRate B₁ FSet (B₂ y)` and `HasFuzzyRate B₂ FSet y`. -/
theorem fuzzyRateReal_comp_le {X : Type*} {B₁ B₂ : X → X}
    {FSet : Set (X → unitInterval)} {y : X}
    (h₁ : HasFuzzyRate B₁ FSet (B₂ y)) (h₂ : HasFuzzyRate B₂ FSet y) :
    fuzzyRateReal (B₁ ∘ B₂) FSet y ≤
      fuzzyRateReal B₁ FSet (B₂ y) * fuzzyRateReal B₂ FSet y := by
  have hle := fuzzyRate_comp_le (B₁ := B₁) (B₂ := B₂) (fun _ hF ↦ h₁.pos hF)
  rw [fuzzyRateReal_def, fuzzyRateReal_def, fuzzyRateReal_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top h₁.ne_top h₂.ne_top) hle

private noncomputable def invShiftAtTwoMembership (n : ℕ) (x : ℝ) : unitInterval := by
  classical
  exact ⟨if x = 2 then 1 else 1 / ((n : ℝ) + 2), by
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hle : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨div_nonneg zero_le_one hn.le, div_le_one_of_le₀ hle hn.le⟩⟩

private lemma invShiftAtTwoMembership_pos (n : ℕ) (x : ℝ) :
    0 < invShiftAtTwoMembership n x := by
  classical
  rw [← unitInterval.coe_pos]
  change 0 < if x = 2 then (1 : ℝ) else 1 / ((n : ℝ) + 2)
  split_ifs <;> positivity

private lemma invShiftAtTwoMembership_one (n : ℕ) :
    (invShiftAtTwoMembership n 1 : ℝ) = 1 / ((n : ℝ) + 2) := by
  classical
  change (if (1 : ℝ) = 2 then (1 : ℝ) else 1 / ((n : ℝ) + 2)) = 1 / ((n : ℝ) + 2)
  norm_num

private lemma invShiftAtTwoMembership_two (n : ℕ) :
    (invShiftAtTwoMembership n 2 : ℝ) = 1 := by
  classical
  change (if (2 : ℝ) = 2 then (1 : ℝ) else 1 / ((n : ℝ) + 2)) = 1
  simp

/-- Counterexample showing that existence of `fuzzyRate B₁ FSet (B₂ y)` and `fuzzyRate B₁ FSet y`
alone does not yield finite fuzzy rates for `B₂` or `B₁ ∘ B₂` at `y`: for `B₁ = id`,
`B₂(x) = 2x` on `ℝ`, `y = 1`, and `FSet = Set.range invShiftAtTwoMembership`, both
`HasFuzzyRate B₁ FSet (B₂ 1)` and `HasFuzzyRate B₁ FSet 1` hold, while both `fuzzyRate B₂ FSet 1`
and `fuzzyRate (B₁ ∘ B₂) FSet 1` equal `⊤`. -/
theorem theorem_3_4_part7_literal_counterexample :
    let B₁ : ℝ →ₗ[ℝ] ℝ := LinearMap.id
    let B₂ : ℝ →ₗ[ℝ] ℝ := 2 • LinearMap.id
    ∃ FSet : Set (ℝ → unitInterval),
      FSet.Nonempty ∧
      (∀ F ∈ FSet, ∀ x : ℝ, 0 < F x) ∧
      HasFuzzyRate B₁ FSet (B₂ 1) ∧
      HasFuzzyRate B₁ FSet 1 ∧
      fuzzyRate B₂ FSet 1 = ⊤ ∧
      fuzzyRate (B₁ ∘ B₂) FSet 1 = ⊤ := by
  intro B₁ B₂
  let FSet : Set (ℝ → unitInterval) := Set.range invShiftAtTwoMembership
  have hne : FSet.Nonempty := ⟨invShiftAtTwoMembership 0, 0, rfl⟩
  have hpos : ∀ F ∈ FSet, ∀ x : ℝ, 0 < F x := by
    rintro _ ⟨n, rfl⟩ x
    exact invShiftAtTwoMembership_pos n x
  have hB1_rate : ∀ z : ℝ, HasFuzzyRate B₁ FSet z := fun z ↦
    hasFuzzyRate_of_le hne (fun F hF ↦ hpos F hF z) (M := 1) fun F hF ↦ by
      have hz : 0 < (F z : ℝ) := unitInterval.coe_pos.mpr (hpos F hF z)
      change (F z : ℝ) / (F z : ℝ) ≤ 1
      rw [div_self hz.ne']
  have hB2_1 : B₂ 1 = 2 := by simp [B₂]
  have htop : fuzzyRate B₂ FSet 1 = ⊤ := by
    by_contra hne_top
    obtain ⟨n, hn⟩ := exists_nat_gt (fuzzyRate B₂ FSet 1).toReal
    have hratio : ENNReal.ofReal ((n : ℝ) + 2) ≤ fuzzyRate B₂ FSet 1 := by
      have h1 : 0 < (invShiftAtTwoMembership n 1 : ℝ) :=
        unitInterval.coe_pos.mpr (invShiftAtTwoMembership_pos n 1)
      have hdiv : ((invShiftAtTwoMembership n (B₂ 1) : ℝ) /
          (invShiftAtTwoMembership n 1 : ℝ)) = (n : ℝ) + 2 := by
        rw [hB2_1, invShiftAtTwoMembership_two, invShiftAtTwoMembership_one]
        field_simp
      rw [← hdiv, ENNReal.ofReal_div_of_pos h1]
      exact ratio_le_fuzzyRate (F := invShiftAtTwoMembership n) ⟨n, rfl⟩
    have hreal := (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hratio
    linarith
  have hcomp_top : fuzzyRate (B₁ ∘ B₂) FSet 1 = ⊤ := by
    have hcongr : fuzzyRate (B₁ ∘ B₂) FSet 1 = fuzzyRate B₂ FSet 1 :=
      fuzzyRate_congr (by simp [B₁])
    rw [hcongr, htop]
  exact ⟨FSet, hne, hpos, hB1_rate (B₂ 1), hB1_rate 1, htop, hcomp_top⟩

/-- Formal disproof showing that finiteness of `B₁` at `B₂ y` and at `y` does not imply
finiteness of `B₁ ∘ B₂` or `B₂` at `y`. -/
theorem not_theorem_3_4_part7_literal :
    ¬ (∀ (X : Type) [AddCommGroup X] [Module ℝ X] [Nontrivial X]
        (B₁ B₂ : X →ₗ[ℝ] X) (FSet : Set (X → unitInterval)) (y : X),
        FSet.Nonempty →
        (∀ F ∈ FSet, ∀ x : X, 0 < F x) →
        HasFuzzyRate B₁ FSet (B₂ y) →
        HasFuzzyRate B₁ FSet y →
        HasFuzzyRate (B₁ ∘ B₂) FSet y ∧ HasFuzzyRate B₂ FSet y) := by
  intro h
  rcases theorem_3_4_part7_literal_counterexample with
    ⟨FSet, hne, hpos, h1, h2, htop2, _⟩
  have hres := h ℝ LinearMap.id (2 • LinearMap.id) FSet 1 hne hpos h1 h2
  have hlt := hres.2.lt_top
  rw [htop2] at hlt
  exact lt_irrefl _ hlt

/-- Monotonicity of `fuzzyRate` under inclusion of membership-function families. -/
theorem fuzzyRate_mono_set {X : Type*} {B : X → X}
    {FSet₁ FSet₂ : Set (X → unitInterval)} {y : X} (hsub : FSet₁ ⊆ FSet₂) :
    fuzzyRate B FSet₁ y ≤ fuzzyRate B FSet₂ y :=
  fuzzyRate_le fun _ hF ↦ ratio_le_fuzzyRate (hsub hF)

/-- Monotonicity of `fuzzyRateReal` under inclusion of membership-function families when the
larger family has finite fuzzy rate. -/
theorem fuzzyRateReal_mono_set {X : Type*} {B : X → X}
    {FSet₁ FSet₂ : Set (X → unitInterval)} {y : X}
    (hsub : FSet₁ ⊆ FSet₂) (hfin : fuzzyRate B FSet₂ y < ⊤) :
    fuzzyRateReal B FSet₁ y ≤ fuzzyRateReal B FSet₂ y := by
  rw [fuzzyRateReal_def, fuzzyRateReal_def]
  exact ENNReal.toReal_mono hfin.ne (fuzzyRate_mono_set hsub)

end Theorem34

section Corollary35

/-- Extended-real iterate product bound: `fuzzyRate (B^[n]) FSet y` is at most
`∏ k ∈ Finset.range n, fuzzyRate B FSet (B^[k] y)` whenever `0 < F (B^[k] y)` for `1 ≤ k < n`. -/
theorem fuzzyRate_iterate_le_prod {X : Type*} (B : X → X)
    {FSet : Set (X → unitInterval)} {y : X} (n : ℕ)
    (hpos : ∀ k : ℕ, 1 ≤ k → k < n → ∀ F ∈ FSet, 0 < F (B^[k] y)) :
    fuzzyRate (B^[n]) FSet y ≤ ∏ k ∈ Finset.range n, fuzzyRate B FSet (B^[k] y) := by
  induction n with
  | zero =>
    rw [Function.iterate_zero, Finset.prod_range_zero]
    exact fuzzyRate_le fun _ _ ↦ ENNReal.div_self_le_one
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have ih' : fuzzyRate (B^[m]) FSet y ≤
          ∏ k ∈ Finset.range m, fuzzyRate B FSet (B^[k] y) :=
        ih fun k hk1 hkm _ hF ↦ hpos k hk1 (lt_trans hkm (Nat.lt_succ_self m)) _ hF
      have hstep : fuzzyRate (B^[m + 1]) FSet y ≤
          fuzzyRate B FSet (B^[m] y) * fuzzyRate (B^[m]) FSet y := by
        rw [Function.iterate_succ']
        exact fuzzyRate_comp_le (B₁ := B) (B₂ := B^[m]) (hpos m hm1 (Nat.lt_succ_self m))
      calc
        fuzzyRate (B^[m + 1]) FSet y
            ≤ fuzzyRate B FSet (B^[m] y) * fuzzyRate (B^[m]) FSet y := hstep
        _ ≤ fuzzyRate B FSet (B^[m] y) * ∏ k ∈ Finset.range m, fuzzyRate B FSet (B^[k] y) :=
              mul_le_mul_right ih' _
        _ = (∏ k ∈ Finset.range m, fuzzyRate B FSet (B^[k] y)) * fuzzyRate B FSet (B^[m] y) :=
              mul_comm _ _
        _ = ∏ k ∈ Finset.range (m + 1), fuzzyRate B FSet (B^[k] y) :=
              (Finset.prod_range_succ _ m).symm

/-- Existence of finite fuzzy rates along the first `n` orbit points (`1 ≤ n`) implies
`HasFuzzyRate (B^[n]) FSet y`. -/
theorem hasFuzzyRate_iterate {X : Type*} (B : X → X)
    {FSet : Set (X → unitInterval)} {y : X} {n : ℕ} (hn : 1 ≤ n)
    (hrate : ∀ k : ℕ, k < n → HasFuzzyRate B FSet (B^[k] y)) :
    HasFuzzyRate (B^[n]) FSet y := by
  have h0 := hrate 0 hn
  have hle := fuzzyRate_iterate_le_prod B n fun k _ hk _ hF ↦ (hrate k hk).pos hF
  have hprod : ∏ k ∈ Finset.range n, fuzzyRate B FSet (B^[k] y) < ⊤ :=
    ENNReal.prod_lt_top fun k hk ↦ (hrate k (Finset.mem_range.mp hk)).lt_top
  exact hasFuzzyRate_iff.mpr ⟨h0.nonempty, fun _ hF ↦ h0.pos hF, lt_of_le_of_lt hle hprod⟩

/-- Real-valued iterate product bound: if `HasFuzzyRate B FSet (B^[k] y)` holds for all `k < n`,
then `fuzzyRateReal (B^[n]) FSet y ≤ ∏ k ∈ Finset.range n, fuzzyRateReal B FSet (B^[k] y)`. -/
theorem fuzzyRateReal_iterate_le_prod {X : Type*} (B : X → X)
    {FSet : Set (X → unitInterval)} {y : X} (n : ℕ)
    (hrate : ∀ k : ℕ, k < n → HasFuzzyRate B FSet (B^[k] y)) :
    fuzzyRateReal (B^[n]) FSet y ≤ ∏ k ∈ Finset.range n, fuzzyRateReal B FSet (B^[k] y) := by
  have hle := fuzzyRate_iterate_le_prod B n fun k _ hk _ hF ↦ (hrate k hk).pos hF
  have hprod_ne : ∏ k ∈ Finset.range n, fuzzyRate B FSet (B^[k] y) ≠ ⊤ :=
    ENNReal.prod_ne_top fun k hk ↦ (hrate k (Finset.mem_range.mp hk)).ne_top
  have htoReal : (∏ k ∈ Finset.range n, fuzzyRate B FSet (B^[k] y)).toReal =
      ∏ k ∈ Finset.range n, fuzzyRateReal B FSet (B^[k] y) := by
    simp_rw [fuzzyRateReal_def]
    exact ENNReal.toReal_prod _ _
  rw [fuzzyRateReal_def, ← htoReal]
  exact ENNReal.toReal_mono hprod_ne hle

/-- Extended-real reciprocal iterate inequality:
`(∏ k ∈ Finset.range n, fuzzyRate B FSet (B^[k] y))⁻¹ ≤ (fuzzyRate (B^[n]) FSet y)⁻¹`. -/
theorem inv_prod_fuzzyRate_le_inv_fuzzyRate {X : Type*} (B : X → X)
    {FSet : Set (X → unitInterval)} {y : X} (n : ℕ)
    (hpos : ∀ k : ℕ, 1 ≤ k → k < n → ∀ F ∈ FSet, 0 < F (B^[k] y)) :
    (∏ k ∈ Finset.range n, fuzzyRate B FSet (B^[k] y))⁻¹ ≤ (fuzzyRate (B^[n]) FSet y)⁻¹ :=
  ENNReal.inv_le_inv.mpr (fuzzyRate_iterate_le_prod B n hpos)

/-- Real-valued reciprocal iterate inequality, guarded by `0 < fuzzyRateReal (B^[n]) FSet y`. -/
theorem inv_prod_fuzzyRateReal_le_inv_fuzzyRateReal {X : Type*} (B : X → X)
    {FSet : Set (X → unitInterval)} {y : X} (n : ℕ)
    (hrate : ∀ k : ℕ, k < n → HasFuzzyRate B FSet (B^[k] y))
    (hpos : 0 < fuzzyRateReal (B^[n]) FSet y) :
    (∏ k ∈ Finset.range n, fuzzyRateReal B FSet (B^[k] y))⁻¹ ≤
      (fuzzyRateReal (B^[n]) FSet y)⁻¹ :=
  inv_anti₀ hpos (fuzzyRateReal_iterate_le_prod B n hrate)

end Corollary35

end Papers.arxiv_2101_00092
