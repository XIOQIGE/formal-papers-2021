module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Coopman, Martin Rubey, "An
   equidistribution involving invisible inversions", arXiv:2111.02973 (v1),
   https://arxiv.org/abs/2111.02973. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.Excedance
public import PaperLib.Combinatorics.Permutation.PatienceSorting.Records
public import PaperLib.GroupTheory.Perm.FirstReturn.Basic
public import TauCeti.Data.Finset.Inversions

/-!
# Permutation Statistics for Invisible Inversions and Equidistribution

This module develops the foundational permutation statistics on `Equiv.Perm (Fin n)` used in the
equidistribution theory of invisible inversions under standard Lean axioms:

1. **Weak deficiencies and value partitions**: `IsWeakDeficiencyAt`, `weakDeficiencySet`,
   `excedanceValues`, and `weakDeficiencyValues`, partitioning positions and values into strict
   exceedances and weak deficiencies.
2. **Invisible inversions**: `IsInvisibleInversion`, `invisibleInversions`,
   `invisibleInversionCount`, and the multiset `invisibleInversionBottoms` together with exact
   value-fiber multiplicity formulas depending on whether `π.symm v` is an exceedance or weak
   deficiency.
3. **Vincular pattern `13-2`**: `IsVincular132`, `vincular132`, `vincular132Count`, and the
   multiset `vincular132Bottoms` with its exact fiber multiplicity formula.
4. **Global ascents**: `IsGlobalAscentAt` and `globalAscents`, with characterizations via prefix
   bijectivity (`Set.BijOn`), upper preservation, and inverse symmetry.
5. **Left-to-right maximum values and cycle maxima**: `leftToRightMaxValues`, `IsCycleMax`, and
   `cycleMaxima`, relating cycle maxima to orbit maxima and `orbitsFinset`.
6. **Non-vacuity and sanity witnesses**: concrete examples on `Fin 3` and `Fin 4` exhibiting both
   positive and negative instances for each statistic.

## Main declarations

* `IsWeakDeficiencyAt`, `weakDeficiencySet`, `excedanceValues`,
  `weakDeficiencyValues`, `weakDeficiencySet_eq_compl_excedanceSet`,
  `weakDeficiencyValues_eq_compl_excedanceValues`,
  `card_weakDeficiencySet_add_excedanceCount`.
* `IsInvisibleInversion`, `invisibleInversions`,
  `invisibleInversions_subset_inversions`, `invisibleInversionCount`,
  `invisibleInversionBottoms`, `card_invisibleInversionBottoms`,
  `count_invisibleInversionBottoms`,
  `count_invisibleInversionBottoms_of_mem_excedanceSet`,
  `count_invisibleInversionBottoms_of_mem_weakDeficiencySet`.
* `IsVincular132`, `vincular132`, `vincular132Count`,
  `vincular132Bottoms`, `card_vincular132Bottoms`,
  `count_vincular132Bottoms`.
* `IsGlobalAscentAt`, `globalAscents`, `last_mem_globalAscents`,
  `mem_globalAscents_iff_bijOn`, `mem_globalAscents_iff_forall_gt`,
  `mem_globalAscents_iff_symm`.
* `leftToRightMaxValues`, `zero_apply_mem_leftToRightMaxValues`,
  `max_mem_leftToRightMaxValues`, `IsCycleMax`, `cycleMaxima`,
  `isCycleMax_iff_max'_eq`, `isCycleMax_iff_forall_pow_le`,
  `cycleMaxima_eq_image_orbitsFinset`.

## Source correspondence

* `invisible-inversions.tex` (`arXiv:2111.02973v1`):
  * Section 1 (Introduction): `vincular132`, `vincular132Count`,
    `vincular132Bottoms`, `IsGlobalAscentAt`, `globalAscents`,
    `leftToRightMaxValues`, `IsCycleMax`, `cycleMaxima`.
  * Section 2 (Definitions): `IsWeakDeficiencyAt`, `weakDeficiencySet`,
    `excedanceValues`, `weakDeficiencyValues`,
    `IsInvisibleInversion`, `invisibleInversions`,
    `invisibleInversionCount`, `invisibleInversionBottoms`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_02973

open Equiv Equiv.Perm

/-! ### 1. Weak deficiencies and value partitions -/

section WeakDeficiency

variable {n : ℕ}

/-- A permutation $\pi \in \mathfrak{S}_n$ has a weak deficiency at position
$i \in \mathrm{Fin}\ n$ if $\pi(i) \le i$. -/
def IsWeakDeficiencyAt (π : Perm (Fin n)) (i : Fin n) : Prop := π i ≤ i

/-- Decidability of `IsWeakDeficiencyAt` on `Fin n`. -/
instance instDecidableIsWeakDeficiencyAt (π : Perm (Fin n)) (i : Fin n) :
    Decidable (IsWeakDeficiencyAt π i) :=
  inferInstanceAs (Decidable (π i ≤ i))

/-- Definitional characterization of `IsWeakDeficiencyAt`: `(IsWeakDeficiencyAt π) i` iff
`π i ≤ i`. -/
@[simp, grind =]
theorem isWeakDeficiencyAt_iff (π : Perm (Fin n)) (i : Fin n) :
    IsWeakDeficiencyAt π i ↔ π i ≤ i := Iff.rfl

/-- Weak deficiencies are precisely the positions that are not strict exceedances. -/
theorem isWeakDeficiencyAt_iff_not_isExcedanceAt (π : Perm (Fin n)) (i : Fin n) :
    IsWeakDeficiencyAt π i ↔ ¬ π.IsExcedanceAt i := by simp [not_lt]

/-- The weak deficiency finset $\{i \in \mathrm{Fin}\ n \mid \pi(i) \le i\}$ of a permutation
$\pi \in \mathfrak{S}_n$. -/
def weakDeficiencySet (π : Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (IsWeakDeficiencyAt π)

/-- Filtering representation of `weakDeficiencySet`. -/
theorem weakDeficiencySet_def (π : Perm (Fin n)) :
    weakDeficiencySet π = Finset.univ.filter (IsWeakDeficiencyAt π) := rfl

/-- Membership in `(weakDeficiencySet π)` holds if and only if `π i ≤ i`. -/
@[simp, grind =]
theorem mem_weakDeficiencySet_iff (π : Perm (Fin n)) (i : Fin n) :
    i ∈ weakDeficiencySet π ↔ π i ≤ i := by simp [weakDeficiencySet_def]

/-- Every permutation on `Fin 0` has empty weak deficiency finset. -/
@[simp, grind =]
theorem weakDeficiencySet_zero (π : Perm (Fin 0)) : weakDeficiencySet π = ∅ :=
  Finset.eq_empty_of_isEmpty _

variable (n) in
/-- Every position of `Fin n` is a weak deficiency of the identity permutation `1`. -/
@[simp, grind =]
theorem weakDeficiencySet_one : weakDeficiencySet (1 : Perm (Fin n)) = Finset.univ := by
  ext i; simp

/-- The weak deficiency finset is the complement of `π.excedanceSet` in `Fin n`. -/
theorem weakDeficiencySet_eq_compl_excedanceSet (π : Perm (Fin n)) :
    weakDeficiencySet π = π.excedanceSetᶜ := by ext i; simp [not_lt]

/-- The strict excedance finset and weak deficiency finset of `π` are disjoint. -/
theorem disjoint_excedanceSet_weakDeficiencySet (π : Perm (Fin n)) :
    _root_.Disjoint π.excedanceSet (weakDeficiencySet π) := by
  rw [weakDeficiencySet_eq_compl_excedanceSet]; exact disjoint_compl_right

/-- The strict excedance finset and weak deficiency finset partition `Finset.univ`. -/
theorem excedanceSet_union_weakDeficiencySet (π : Perm (Fin n)) :
    π.excedanceSet ∪ weakDeficiencySet π = Finset.univ := by
  rw [weakDeficiencySet_eq_compl_excedanceSet, Finset.union_compl]

/-- The sum of the numbers of weak deficiencies and strict exceedances of `π` is `n`. -/
theorem card_weakDeficiencySet_add_excedanceCount (π : Perm (Fin n)) :
    (weakDeficiencySet π).card + π.excedanceCount = n := by
  rw [weakDeficiencySet_eq_compl_excedanceSet, excedanceCount_def, Finset.card_compl_add_card,
    Fintype.card_fin]

/-- The finset of strict excedance values $\{\pi(i) \mid i < \pi(i)\}$ of `π`. -/
def excedanceValues (π : Perm (Fin n)) : Finset (Fin n) := π.excedanceSet.image π

/-- Definitional expansion of `excedanceValues`. -/
theorem excedanceValues_def (π : Perm (Fin n)) :
    excedanceValues π = π.excedanceSet.image π := rfl

/-- A value `v : Fin n` lies in `(excedanceValues π)` if and only if `π.symm v < v`. -/
@[simp, grind =]
theorem mem_excedanceValues_iff (π : Perm (Fin n)) (v : Fin n) :
    v ∈ excedanceValues π ↔ π.symm v < v := by
  rw [excedanceValues_def, Finset.mem_image]
  refine ⟨?_, fun h ↦ ⟨π.symm v, by simpa using h, by simp⟩⟩
  rintro ⟨i, hi, rfl⟩; simpa using hi

/-- The cardinality of `(excedanceValues π)` equals `π.excedanceCount`. -/
@[simp, grind =]
theorem card_excedanceValues (π : Perm (Fin n)) :
    (excedanceValues π).card = π.excedanceCount := by
  rw [excedanceValues_def, Finset.card_image_of_injective _ π.injective, ← excedanceCount_def]

/-- The finset of weak deficiency values $\{\pi(i) \mid \pi(i) \le i\}$ of `π`. -/
def weakDeficiencyValues (π : Perm (Fin n)) : Finset (Fin n) := (weakDeficiencySet π).image π

/-- Definitional expansion of `weakDeficiencyValues`. -/
theorem weakDeficiencyValues_def (π : Perm (Fin n)) :
    weakDeficiencyValues π = (weakDeficiencySet π).image π := rfl

/-- A value `v : Fin n` lies in `(weakDeficiencyValues π)` if and only if `v ≤ π.symm v`. -/
@[simp, grind =]
theorem mem_weakDeficiencyValues_iff (π : Perm (Fin n)) (v : Fin n) :
    v ∈ weakDeficiencyValues π ↔ v ≤ π.symm v := by
  rw [weakDeficiencyValues_def, Finset.mem_image]
  refine ⟨?_, fun h ↦ ⟨π.symm v, by simpa using h, by simp⟩⟩
  rintro ⟨i, hi, rfl⟩; simpa using hi

/-- The cardinality of `(weakDeficiencyValues π)` equals `(weakDeficiencySet π).card`. -/
@[simp, grind =]
theorem card_weakDeficiencyValues (π : Perm (Fin n)) :
    (weakDeficiencyValues π).card = (weakDeficiencySet π).card := by
  rw [weakDeficiencyValues_def, Finset.card_image_of_injective _ π.injective]

/-- Because `π` is bijective, `(weakDeficiencyValues π)` is the complement of
`(excedanceValues π)`. -/
theorem weakDeficiencyValues_eq_compl_excedanceValues (π : Perm (Fin n)) :
    weakDeficiencyValues π = (excedanceValues π)ᶜ := by ext v; simp [not_lt]

/-- The strict excedance values and weak deficiency values of `π` are disjoint. -/
theorem disjoint_excedanceValues_weakDeficiencyValues (π : Perm (Fin n)) :
    _root_.Disjoint (excedanceValues π) (weakDeficiencyValues π) := by
  rw [weakDeficiencyValues_eq_compl_excedanceValues]; exact disjoint_compl_right

/-- The strict excedance values and weak deficiency values partition `Finset.univ`. -/
theorem excedanceValues_union_weakDeficiencyValues (π : Perm (Fin n)) :
    excedanceValues π ∪ weakDeficiencyValues π = Finset.univ := by
  rw [weakDeficiencyValues_eq_compl_excedanceValues, Finset.union_compl]

end WeakDeficiency

/-! ### 2. Invisible inversions -/

section InvisibleInversions

variable {n : ℕ}

private lemma count_map_snd_filter (π : Perm (Fin n)) (P : Fin n × Fin n → Prop)
    [DecidablePred P] (v : Fin n) :
    ((Finset.univ.filter P).val.map (fun p ↦ π p.2)).count v =
      (Finset.univ.filter fun i : Fin n ↦ P (i, π.symm v)).card := by
  rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val]
  symm
  refine Finset.card_bij (fun i _ ↦ (i, π.symm v)) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi, by simp⟩
  · intro i₁ _ i₂ _ h
    exact (Prod.mk.inj h).1
  · rintro ⟨i, j⟩ hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
    have hj : j = π.symm v := (π.eq_symm_apply).mpr hij.2.symm
    subst hj
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.1⟩, rfl⟩

/-- A pair `p = (i, j) : Fin n × Fin n` is an invisible inversion of `π` if `i < j`, `i < π j`,
and `π j < π i`. -/
def IsInvisibleInversion (π : Perm (Fin n)) (p : Fin n × Fin n) : Prop :=
  p.1 < p.2 ∧ p.1 < π p.2 ∧ π p.2 < π p.1

/-- Decidability of `IsInvisibleInversion` on `Fin n × Fin n`. -/
instance instDecidableIsInvisibleInversion (π : Perm (Fin n)) (p : Fin n × Fin n) :
    Decidable (IsInvisibleInversion π p) :=
  inferInstanceAs (Decidable (p.1 < p.2 ∧ p.1 < π p.2 ∧ π p.2 < π p.1))

/-- Definitional characterization of `IsInvisibleInversion`. -/
@[simp, grind =]
theorem isInvisibleInversion_iff (π : Perm (Fin n)) (p : Fin n × Fin n) :
    IsInvisibleInversion π p ↔ p.1 < p.2 ∧ p.1 < π p.2 ∧ π p.2 < π p.1 := Iff.rfl

/-- The finset $\widecheck{\mathrm{Inv}}(\pi)$ of invisible inversions of
$\pi \in \mathfrak{S}_n$. -/
def invisibleInversions (π : Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (IsInvisibleInversion π)

/-- Filtering representation of `invisibleInversions`. -/
theorem invisibleInversions_def (π : Perm (Fin n)) :
    invisibleInversions π = Finset.univ.filter (IsInvisibleInversion π) := rfl

/-- Membership characterization for `invisibleInversions`. -/
@[simp, grind =]
theorem mem_invisibleInversions_iff (π : Perm (Fin n)) (p : Fin n × Fin n) :
    p ∈ invisibleInversions π ↔ p.1 < p.2 ∧ p.1 < π p.2 ∧ π p.2 < π p.1 := by
  simp [invisibleInversions_def]

/-- Every invisible inversion of `π` is an ordinary inversion in `Finset.univ.inversions π`. -/
theorem invisibleInversions_subset_inversions (π : Perm (Fin n)) :
    invisibleInversions π ⊆ Finset.univ.inversions π := by
  intro p hp
  rw [mem_invisibleInversions_iff] at hp
  exact Finset.mem_inversions.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hp.1, hp.2.2⟩

/-- Every permutation on `Fin 0` has empty invisible inversion finset. -/
@[simp, grind =]
theorem invisibleInversions_zero (π : Perm (Fin 0)) : invisibleInversions π = ∅ :=
  Finset.eq_empty_of_isEmpty _

variable (n) in
/-- The identity permutation on `Fin n` has empty invisible inversion finset. -/
@[simp, grind =]
theorem invisibleInversions_one : invisibleInversions (1 : Perm (Fin n)) = ∅ := by
  ext p
  simp only [mem_invisibleInversions_iff, Perm.one_apply, Finset.notMem_empty, iff_false, not_and]
  intro h₁ _ h₂; exact h₁.asymm h₂

/-- The number of invisible inversions $\lvert\widecheck{\mathrm{Inv}}(\pi)\rvert$ of
$\pi \in \mathfrak{S}_n$. -/
def invisibleInversionCount (π : Perm (Fin n)) : ℕ := (invisibleInversions π).card

/-- Definitional equality `(invisibleInversionCount π) = (invisibleInversions π).card`. -/
theorem invisibleInversionCount_def (π : Perm (Fin n)) :
    invisibleInversionCount π = (invisibleInversions π).card := rfl

/-- Every permutation on `Fin 0` has invisible inversion count `0`. -/
@[simp, grind =]
theorem invisibleInversionCount_zero (π : Perm (Fin 0)) : invisibleInversionCount π = 0 := by
  simp [invisibleInversionCount_def]

variable (n) in
/-- The identity permutation on `Fin n` has invisible inversion count `0`. -/
@[simp, grind =]
theorem invisibleInversionCount_one : invisibleInversionCount (1 : Perm (Fin n)) = 0 := by
  simp [invisibleInversionCount_def]

/-- The multiset of invisible inversion bottoms $\{\{\pi(j) \mid (i, j) \in
\widecheck{\mathrm{Inv}}(\pi)\}\}$ of `π`. -/
def invisibleInversionBottoms (π : Perm (Fin n)) : Multiset (Fin n) :=
  (invisibleInversions π).val.map (fun p ↦ π p.2)

/-- Definitional expansion of `invisibleInversionBottoms`. -/
theorem invisibleInversionBottoms_def (π : Perm (Fin n)) :
    invisibleInversionBottoms π = (invisibleInversions π).val.map (fun p ↦ π p.2) := rfl

/-- The total cardinality of `invisibleInversionBottoms π` equals `invisibleInversionCount π`. -/
@[simp, grind =]
theorem card_invisibleInversionBottoms (π : Perm (Fin n)) :
    Multiset.card (invisibleInversionBottoms π) = invisibleInversionCount π := by
  rw [invisibleInversionBottoms_def, Multiset.card_map, Finset.card_val,
    invisibleInversionCount_def]

/-- Exact multiplicity of a value `v : Fin n` in `(invisibleInversionBottoms π)`. -/
theorem count_invisibleInversionBottoms (π : Perm (Fin n)) (v : Fin n) :
    (invisibleInversionBottoms π).count v =
      (Finset.univ.filter fun i : Fin n ↦ i < π.symm v ∧ i < v ∧ v < π i).card := by
  rw [invisibleInversionBottoms_def, invisibleInversions_def,
    count_map_snd_filter π (IsInvisibleInversion π) v]
  refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
  simp [isInvisibleInversion_iff]

/-- When `π.symm v` is a strict excedance (`π.symm v < v`), `v` is an invisible inversion bottom
for `i` iff `(i, π.symm v)` is an ordinary inversion (`i < π.symm v ∧ v < π i`). -/
theorem count_invisibleInversionBottoms_of_mem_excedanceSet (π : Perm (Fin n)) {v : Fin n}
    (hv : π.symm v ∈ π.excedanceSet) :
    (invisibleInversionBottoms π).count v =
      (Finset.univ.filter fun i : Fin n ↦ i < π.symm v ∧ v < π i).card := by
  rw [count_invisibleInversionBottoms]
  rw [mem_excedanceSet_iff, apply_symm_apply] at hv
  refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
  exact ⟨fun ⟨h₁, _, h₃⟩ ↦ ⟨h₁, h₃⟩, fun ⟨h₁, h₃⟩ ↦ ⟨h₁, h₁.trans hv, h₃⟩⟩

/-- When `π.symm v` is a weak deficiency (`v ≤ π.symm v`), `v` is an invisible inversion bottom
for `i` iff `i < v`, `π.IsExcedanceAt i`, and `v < π i`. -/
theorem count_invisibleInversionBottoms_of_mem_weakDeficiencySet (π : Perm (Fin n))
    [DecidablePred π.IsExcedanceAt] {v : Fin n} (hv : π.symm v ∈ weakDeficiencySet π) :
    (invisibleInversionBottoms π).count v =
      (Finset.univ.filter fun i : Fin n ↦ i < v ∧ π.IsExcedanceAt i ∧ v < π i).card := by
  rw [count_invisibleInversionBottoms]
  rw [mem_weakDeficiencySet_iff, apply_symm_apply] at hv
  refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
  simp only [isExcedanceAt_iff]
  exact ⟨fun ⟨_, h₂, h₃⟩ ↦ ⟨h₂, h₂.trans h₃, h₃⟩, fun ⟨h₁, _, h₃⟩ ↦ ⟨lt_of_lt_of_le h₁ hv, h₁, h₃⟩⟩

end InvisibleInversions

/-! ### 3. Vincular pattern `13-2` -/

section Vincular132

variable {n : ℕ}

/-- A pair `p = (i, j) : Fin n × Fin n` is an occurrence of the vincular pattern `13-2` in `π`
if `i < j`, `i + 1 < n`, and `π i < π j < π (i + 1)`. -/
def IsVincular132 (π : Perm (Fin n)) (p : Fin n × Fin n) : Prop :=
  p.1 < p.2 ∧ ∃ h : p.1.val + 1 < n, π p.1 < π p.2 ∧ π p.2 < π ⟨p.1.val + 1, h⟩

/-- Decidability of `IsVincular132` on `Fin n × Fin n`. -/
instance instDecidableIsVincular132 (π : Perm (Fin n)) (p : Fin n × Fin n) :
    Decidable (IsVincular132 π p) :=
  inferInstanceAs
    (Decidable (p.1 < p.2 ∧ ∃ h : p.1.val + 1 < n, π p.1 < π p.2 ∧ π p.2 < π ⟨p.1.val + 1, h⟩))

/-- Definitional characterization of `IsVincular132`. -/
@[simp, grind =]
theorem isVincular132_iff (π : Perm (Fin n)) (p : Fin n × Fin n) :
    IsVincular132 π p ↔
      p.1 < p.2 ∧ ∃ h : p.1.val + 1 < n, π p.1 < π p.2 ∧ π p.2 < π ⟨p.1.val + 1, h⟩ :=
  Iff.rfl

/-- Any occurrence `(i, j)` of the vincular pattern `13-2` satisfies `i + 1 < j`. -/
theorem IsVincular132.succ_lt {π : Perm (Fin n)} {p : Fin n × Fin n} (hp : IsVincular132 π p) :
    p.1.val + 1 < p.2.val := by
  rcases hp with ⟨h₁, h, _, h₃⟩
  have hne : p.2 ≠ ⟨p.1.val + 1, h⟩ := fun heq ↦ h₃.ne (congrArg π heq)
  exact lt_of_le_of_ne (Fin.lt_def.mp h₁) (fun heq ↦ hne (Fin.ext heq.symm))

/-- The finset of occurrences of the vincular pattern `13-2` in `π`. -/
def vincular132 (π : Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (IsVincular132 π)

/-- Filtering representation of `vincular132`. -/
theorem vincular132_def (π : Perm (Fin n)) :
    vincular132 π = Finset.univ.filter (IsVincular132 π) := rfl

/-- Membership characterization for `vincular132`. -/
@[simp, grind =]
theorem mem_vincular132_iff (π : Perm (Fin n)) (p : Fin n × Fin n) :
    p ∈ vincular132 π ↔
      p.1 < p.2 ∧ ∃ h : p.1.val + 1 < n, π p.1 < π p.2 ∧ π p.2 < π ⟨p.1.val + 1, h⟩ := by
  simp [vincular132_def]

/-- Every permutation on `Fin 0` has no `13-2` occurrences. -/
@[simp, grind =]
theorem vincular132_zero (π : Perm (Fin 0)) : vincular132 π = ∅ :=
  Finset.eq_empty_of_isEmpty _

/-- Every permutation on `Fin 1` has no `13-2` occurrences. -/
@[simp, grind =]
theorem vincular132_one (π : Perm (Fin 1)) : vincular132 π = ∅ := by
  ext p
  simp only [mem_vincular132_iff, Finset.notMem_empty, iff_false, not_and]
  intro hlt; exact absurd (Subsingleton.elim p.1 p.2) hlt.ne

variable (n) in
/-- The identity permutation on `Fin n` has no `13-2` occurrences. -/
@[simp, grind =]
theorem vincular132_perm_one : vincular132 (1 : Perm (Fin n)) = ∅ := by
  ext p
  simp only [mem_vincular132_iff, Perm.one_apply, Finset.notMem_empty, iff_false, not_and,
    not_exists]
  intro _ _ h₁ h₂
  have h12 : p.2.val < p.1.val + 1 := Fin.lt_def.mp h₂
  have h02 : p.1.val < p.2.val := Fin.lt_def.mp h₁
  omega

/-- The number of occurrences of the vincular pattern `13-2` in `π`. -/
def vincular132Count (π : Perm (Fin n)) : ℕ := (vincular132 π).card

/-- Definitional equality `(vincular132Count π) = (vincular132 π).card`. -/
theorem vincular132Count_def (π : Perm (Fin n)) :
    vincular132Count π = (vincular132 π).card := rfl

/-- Every permutation on `Fin 0` has `13-2` count `0`. -/
@[simp, grind =]
theorem vincular132Count_zero (π : Perm (Fin 0)) : vincular132Count π = 0 := by
  simp [vincular132Count_def]

/-- Every permutation on `Fin 1` has `13-2` count `0`. -/
@[simp, grind =]
theorem vincular132Count_one (π : Perm (Fin 1)) : vincular132Count π = 0 := by
  simp [vincular132Count_def]

variable (n) in
/-- The identity permutation on `Fin n` has `13-2` count `0`. -/
@[simp, grind =]
theorem vincular132Count_perm_one : vincular132Count (1 : Perm (Fin n)) = 0 := by
  simp [vincular132Count_def]

/-- The multiset of `13-2` bottoms $\{\{\pi(j) \mid (i, j) \in 13\text{-}2(\pi)\}\}$ of `π`. -/
def vincular132Bottoms (π : Perm (Fin n)) : Multiset (Fin n) :=
  (vincular132 π).val.map (fun p ↦ π p.2)

/-- Definitional expansion of `vincular132Bottoms`. -/
theorem vincular132Bottoms_def (π : Perm (Fin n)) :
    vincular132Bottoms π = (vincular132 π).val.map (fun p ↦ π p.2) := rfl

/-- The total cardinality of `(vincular132Bottoms π)` equals `(vincular132Count π)`. -/
@[simp, grind =]
theorem card_vincular132Bottoms (π : Perm (Fin n)) :
    Multiset.card (vincular132Bottoms π) = vincular132Count π := by
  rw [vincular132Bottoms_def, Multiset.card_map, Finset.card_val, vincular132Count_def]

/-- Exact multiplicity of a value `v : Fin n` in `(vincular132Bottoms π)`. -/
theorem count_vincular132Bottoms (π : Perm (Fin n)) (v : Fin n) :
    (vincular132Bottoms π).count v =
      (Finset.univ.filter fun i : Fin n ↦
        i < π.symm v ∧ ∃ h : i.val + 1 < n, π i < v ∧ v < π ⟨i.val + 1, h⟩).card := by
  rw [vincular132Bottoms_def, vincular132_def, count_map_snd_filter π (IsVincular132 π) v]
  refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
  simp [isVincular132_iff]

end Vincular132

/-! ### 4. Global ascents -/

section GlobalAscents

variable {n : ℕ}

/-- An index `m : Fin n` is a global ascent (prefix invariant split) of `π : Perm (Fin n)` if
`π i ≤ m` for every `i ≤ m`. -/
def IsGlobalAscentAt (π : Perm (Fin n)) (m : Fin n) : Prop :=
  ∀ i : Fin n, i ≤ m → π i ≤ m

/-- Decidability of `IsGlobalAscentAt` on `Fin n`. -/
instance instDecidableIsGlobalAscentAt (π : Perm (Fin n)) (m : Fin n) :
    Decidable (IsGlobalAscentAt π m) :=
  inferInstanceAs (Decidable (∀ i : Fin n, i ≤ m → π i ≤ m))

/-- Definitional characterization of `IsGlobalAscentAt`. -/
@[simp, grind =]
theorem isGlobalAscentAt_iff (π : Perm (Fin n)) (m : Fin n) :
    IsGlobalAscentAt π m ↔ ∀ i : Fin n, i ≤ m → π i ≤ m := Iff.rfl

/-- The finset of global ascents of `π : Perm (Fin n)`. -/
def globalAscents (π : Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (IsGlobalAscentAt π)

/-- Filtering representation of `globalAscents`. -/
theorem globalAscents_def (π : Perm (Fin n)) :
    globalAscents π = Finset.univ.filter (IsGlobalAscentAt π) := rfl

/-- Membership characterization for `globalAscents`. -/
@[simp, grind =]
theorem mem_globalAscents_iff (π : Perm (Fin n)) (m : Fin n) :
    m ∈ globalAscents π ↔ ∀ i : Fin n, i ≤ m → π i ≤ m := by simp [globalAscents_def]

/-- Every permutation on `Fin 0` has empty global ascent finset. -/
@[simp, grind =]
theorem globalAscents_zero (π : Perm (Fin 0)) : globalAscents π = ∅ :=
  Finset.eq_empty_of_isEmpty _

variable (n) in
/-- Every index of `Fin n` is a global ascent of the identity permutation `1`. -/
@[simp, grind =]
theorem globalAscents_perm_one : globalAscents (1 : Perm (Fin n)) = Finset.univ := by
  ext m; simp

/-- The maximum index `Fin.last n` is always a global ascent of `π : Perm (Fin (n + 1))`. -/
theorem last_mem_globalAscents (π : Perm (Fin (n + 1))) :
    Fin.last n ∈ globalAscents π := by
  rw [mem_globalAscents_iff]; intro i _; exact Fin.le_last (π i)

/-- An index `m : Fin n` is a global ascent of `π` if and only if `π` maps `Set.Iic m`
bijectively onto `Set.Iic m`. -/
theorem mem_globalAscents_iff_bijOn (π : Perm (Fin n)) (m : Fin n) :
    m ∈ globalAscents π ↔ Set.BijOn π (Set.Iic m) (Set.Iic m) := by
  rw [mem_globalAscents_iff]
  constructor
  · intro hm
    have hmaps : Set.MapsTo π (Set.Iic m) (Set.Iic m) := fun i hi ↦ hm i hi
    exact (Set.Finite.injOn_iff_bijOn_of_mapsTo (Set.toFinite _) hmaps).mp (π.injective.injOn)
  · intro hbij i hi; exact hbij.mapsTo hi

/-- An index `m : Fin n` is a global ascent of `π` if and only if `π` maps every index strictly
greater than `m` to a value strictly greater than `m`. -/
theorem mem_globalAscents_iff_forall_gt (π : Perm (Fin n)) (m : Fin n) :
    m ∈ globalAscents π ↔ ∀ i : Fin n, m < i → m < π i := by
  constructor
  · intro hm i hi
    have hbij := (mem_globalAscents_iff_bijOn π m).mp hm
    by_contra hle; rw [not_lt] at hle
    obtain ⟨j, hj, hji⟩ := hbij.surjOn hle
    exact (lt_of_lt_of_le hi (π.injective hji ▸ hj)).false
  · intro hgt
    have hsymm_maps : ∀ y ∈ Finset.Iic m, π.symm y ∈ Finset.Iic m := by
      intro y hy; rw [Finset.mem_Iic] at hy ⊢
      by_contra hlt; rw [not_le] at hlt
      have hgt' := hgt (π.symm y) hlt
      rw [apply_symm_apply] at hgt'
      exact (lt_of_lt_of_le hgt' hy).false
    have himg : (Finset.Iic m).image π.symm = Finset.Iic m := by
      refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hsymm_maps) ?_
      rw [Finset.card_image_of_injective _ π.symm.injective]
    rw [mem_globalAscents_iff]; intro i hi
    obtain ⟨y, hy, hyi⟩ := Finset.mem_image.mp (himg.symm ▸ Finset.mem_Iic.mpr hi)
    rw [← hyi, apply_symm_apply]; exact Finset.mem_Iic.mp hy

private lemma mem_globalAscents_symm_aux (π : Perm (Fin n)) {m : Fin n}
    (hm : m ∈ globalAscents π) : m ∈ globalAscents π.symm := by
  rw [mem_globalAscents_iff]; intro y hy
  by_contra hlt; rw [not_le] at hlt
  have hgt := (mem_globalAscents_iff_forall_gt π m).mp hm (π.symm y) hlt
  rw [apply_symm_apply] at hgt; exact (lt_of_lt_of_le hgt hy).false

/-- An index `m : Fin n` is a global ascent of `π` if and only if it is a global ascent of
`π.symm`. -/
theorem mem_globalAscents_iff_symm (π : Perm (Fin n)) (m : Fin n) :
    m ∈ globalAscents π ↔ m ∈ globalAscents π.symm :=
  ⟨mem_globalAscents_symm_aux π, fun hm ↦ mem_globalAscents_symm_aux π.symm hm⟩

end GlobalAscents

/-! ### 5. Left-to-right maximum values and cycle maxima -/

section Maxima

variable {n : ℕ}

/-- Alias for `PaperLib.Equiv.Perm.leftToRightMaxima` in `Equiv.Perm`. -/
abbrev _root_.Equiv.Perm.leftToRightMaxima {n : ℕ} (π : Perm (Fin n)) : Finset (Fin n) :=
  PaperLib.Equiv.Perm.leftToRightMaxima π

/-- The finset of left-to-right maximum values $\{\pi(j) \mid j \in \mathrm{LRMax}(\pi)\}$ of
`π : Perm (Fin n)`. -/
def leftToRightMaxValues (π : Perm (Fin n)) : Finset (Fin n) :=
  π.leftToRightMaxima.image π

/-- Definitional expansion of `leftToRightMaxValues`. -/
theorem leftToRightMaxValues_def (π : Perm (Fin n)) :
    leftToRightMaxValues π = π.leftToRightMaxima.image π := rfl

/-- A value `v : Fin n` is a left-to-right maximum value of `π` iff every index `i < π.symm v`
satisfies `π i < v`. -/
@[simp, grind =]
theorem mem_leftToRightMaxValues_iff (π : Perm (Fin n)) (v : Fin n) :
    v ∈ leftToRightMaxValues π ↔ ∀ i < π.symm v, π i < v := by
  rw [leftToRightMaxValues_def, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩ i hi
    rw [symm_apply_apply] at hi; exact (PaperLib.Equiv.Perm.mem_leftToRightMaxima.mp hj) i hi
  · intro h
    refine ⟨π.symm v, PaperLib.Equiv.Perm.mem_leftToRightMaxima.mpr fun i hi ↦ ?_, by simp⟩
    simpa using h i hi

/-- The number of left-to-right maximum values equals the number of left-to-right maximum
positions. -/
@[simp, grind =]
theorem card_leftToRightMaxValues (π : Perm (Fin n)) :
    (leftToRightMaxValues π).card = π.leftToRightMaxima.card := by
  rw [leftToRightMaxValues_def, Finset.card_image_of_injective _ π.injective]

/-- When `n` is nonzero, the initial value `π 0` is always a left-to-right maximum value of
`π : Perm (Fin n)`. -/
theorem zero_apply_mem_leftToRightMaxValues [NeZero n] (π : Perm (Fin n)) :
    π 0 ∈ leftToRightMaxValues π := by
  rw [leftToRightMaxValues_def]
  exact Finset.mem_image_of_mem π (PaperLib.Equiv.Perm.zero_mem_leftToRightMaxima π)

/-- The maximum value `Fin.last n` is always a left-to-right maximum value of
`π : Perm (Fin (n + 1))`. -/
theorem max_mem_leftToRightMaxValues (π : Perm (Fin (n + 1))) :
    Fin.last n ∈ leftToRightMaxValues π := by
  rw [mem_leftToRightMaxValues_iff]; intro i hi
  exact lt_of_le_of_ne (Fin.le_last (π i)) fun heq ↦ hi.ne ((π.eq_symm_apply).mpr heq)

/-- A value `v : Fin n` is a cycle maximum of `σ : Perm (Fin n)` if `x ≤ v` for every element `x`
in the `σ`-orbit `σ.permOrbit v`. -/
def IsCycleMax (σ : Perm (Fin n)) (v : Fin n) : Prop := ∀ x ∈ σ.permOrbit v, x ≤ v

/-- Decidability of `IsCycleMax` on `Fin n`. -/
instance instDecidableIsCycleMax (σ : Perm (Fin n)) (v : Fin n) :
    Decidable (IsCycleMax σ v) :=
  inferInstanceAs (Decidable (∀ x ∈ σ.permOrbit v, x ≤ v))

/-- Definitional characterization of `IsCycleMax`. -/
@[simp, grind =]
theorem isCycleMax_iff (σ : Perm (Fin n)) (v : Fin n) :
    IsCycleMax σ v ↔ ∀ x ∈ σ.permOrbit v, x ≤ v := Iff.rfl

/-- The finset of cycle maxima of `σ : Perm (Fin n)`. -/
def cycleMaxima (σ : Perm (Fin n)) : Finset (Fin n) := Finset.univ.filter (IsCycleMax σ)

/-- Filtering representation of `cycleMaxima`. -/
theorem cycleMaxima_def (σ : Perm (Fin n)) :
    cycleMaxima σ = Finset.univ.filter (IsCycleMax σ) := rfl

/-- Membership characterization for `cycleMaxima`. -/
@[simp, grind =]
theorem mem_cycleMaxima_iff (σ : Perm (Fin n)) (v : Fin n) :
    v ∈ cycleMaxima σ ↔ ∀ x ∈ σ.permOrbit v, x ≤ v := by simp [cycleMaxima_def]

/-- A value `v : Fin n` is a cycle maximum of `σ` if and only if `v` equals the maximum element
of `σ.permOrbit v`. -/
theorem isCycleMax_iff_max'_eq (σ : Perm (Fin n)) (v : Fin n) :
    IsCycleMax σ v ↔ (σ.permOrbit v).max' (σ.permOrbit_nonempty v) = v := by
  rw [isCycleMax_iff]
  constructor
  · intro hv
    exact le_antisymm (Finset.max'_le _ _ _ hv) (Finset.le_max' _ _ (σ.self_mem_permOrbit v))
  · intro heq x hx
    exact heq ▸ Finset.le_max' _ x hx

/-- A value `v : Fin n` is a cycle maximum of `σ` if and only if `(σ ^ k) v ≤ v` for every
`k : ℕ`. -/
theorem isCycleMax_iff_forall_pow_le (σ : Perm (Fin n)) (v : Fin n) :
    IsCycleMax σ v ↔ ∀ k : ℕ, (σ ^ k) v ≤ v := by
  rw [isCycleMax_iff]
  constructor
  · intro hv k
    exact hv _ (σ.pow_apply_mem_permOrbit (σ.self_mem_permOrbit v) k)
  · intro hk x hx
    obtain ⟨k, rfl⟩ := (mem_permOrbit.mp hx).exists_nat_pow_eq
    exact hk k

/-- Every orbit in `σ.orbitsFinset` is nonempty. -/
theorem nonempty_of_mem_orbitsFinset {σ : Perm (Fin n)} {O : Finset (Fin n)}
    (hO : O ∈ σ.orbitsFinset) : O.Nonempty := by
  obtain ⟨x, rfl⟩ := mem_orbitsFinset.mp hO
  exact σ.permOrbit_nonempty x

/-- The cycle maxima of `σ` are precisely the maximum elements of the cycle orbits in
`σ.orbitsFinset`. -/
theorem cycleMaxima_eq_image_orbitsFinset (σ : Perm (Fin n)) :
    cycleMaxima σ =
      σ.orbitsFinset.attach.image fun O ↦ O.1.max' (nonempty_of_mem_orbitsFinset O.2) := by
  ext v
  simp only [mem_cycleMaxima_iff, ← isCycleMax_iff, isCycleMax_iff_max'_eq, Finset.mem_image,
    Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · intro hv
    exact ⟨σ.permOrbit v, σ.permOrbit_mem_orbitsFinset v, hv⟩
  · rintro ⟨O, hO, hv⟩
    obtain ⟨x, rfl⟩ := mem_orbitsFinset.mp hO
    have hvmem : v ∈ σ.permOrbit x := hv ▸ Finset.max'_mem _ _
    have horb : σ.permOrbit v = σ.permOrbit x :=
      permOrbit_eq_permOrbit_iff.mpr (mem_permOrbit.mp hvmem).symm
    have hcongr : (σ.permOrbit v).max' (σ.permOrbit_nonempty v) =
        (σ.permOrbit x).max' (σ.permOrbit_nonempty x) :=
      le_antisymm
        (Finset.max'_le _ _ _ fun y hy ↦ Finset.le_max' _ y (horb ▸ hy))
        (Finset.max'_le _ _ _ fun y hy ↦ Finset.le_max' _ y (horb.symm ▸ hy))
    exact hcongr.trans hv

/-- The number of cycle maxima of `σ` equals the number of cycle orbits `σ.orbitsFinset.card`. -/
theorem card_cycleMaxima (σ : Perm (Fin n)) : (cycleMaxima σ).card = σ.orbitsFinset.card := by
  rw [cycleMaxima_eq_image_orbitsFinset, Finset.card_image_of_injOn, Finset.card_attach]
  intro ⟨O₁, hO₁⟩ _ ⟨O₂, hO₂⟩ _ heq
  dsimp only at heq
  apply Subtype.ext
  by_contra hne
  have hdisj := σ.pairwiseDisjoint_orbitsFinset hO₁ hO₂ hne
  have hm₁ : O₁.max' (nonempty_of_mem_orbitsFinset hO₁) ∈ O₁ := Finset.max'_mem _ _
  have hm₂ : O₂.max' (nonempty_of_mem_orbitsFinset hO₂) ∈ O₂ := Finset.max'_mem _ _
  rw [heq] at hm₁
  exact Finset.disjoint_left.mp hdisj hm₁ hm₂

end Maxima

/-! ### 6. Non-vacuity and sanity witnesses -/

section Witnesses

/-- Positive witness for `invisibleInversions`: in `Equiv.swap (0 : Fin 3) 2` (`[2, 1, 0]`),
`(0, 1)` is an invisible inversion (`0 < 1`, `0 < 1`, `1 < 2`). -/
theorem exists_mem_invisibleInversions :
    ∃ (π : Perm (Fin 3)) (p : Fin 3 × Fin 3), p ∈ invisibleInversions π :=
  ⟨Equiv.swap (0 : Fin 3) 2, (0, 1), by decide⟩

/-- Negative witness for `invisibleInversions`: in `Equiv.swap (0 : Fin 3) 2` (`[2, 1, 0]`),
the ordinary inversion `(0, 2)` is not invisible because `π 2 = 0` fails `0 < π 2`. -/
theorem exists_not_mem_invisibleInversions_of_inversions :
    ∃ (π : Perm (Fin 3)) (p : Fin 3 × Fin 3),
      p ∈ Finset.univ.inversions π ∧ p ∉ invisibleInversions π :=
  ⟨Equiv.swap (0 : Fin 3) 2, (0, 2), by rw [Finset.mem_inversions]; decide, by decide⟩

/-- Positive witness for `vincular132`: in `Equiv.swap (1 : Fin 3) 2` (`[0, 2, 1]`),
`(0, 2)` is a `13-2` occurrence (`0 < 2`, `0 < 1 < 2`). -/
theorem exists_mem_vincular132 :
    ∃ (π : Perm (Fin 3)) (p : Fin 3 × Fin 3), p ∈ vincular132 π :=
  ⟨Equiv.swap (1 : Fin 3) 2, (0, 2), by decide⟩

/-- Negative witness for `vincular132`: in `Equiv.swap (1 : Fin 3) 2` (`[0, 2, 1]`),
`(0, 1)` is not a `13-2` occurrence. -/
theorem exists_not_mem_vincular132 :
    ∃ (π : Perm (Fin 3)) (p : Fin 3 × Fin 3), p ∉ vincular132 π :=
  ⟨Equiv.swap (1 : Fin 3) 2, (0, 1), by decide⟩

/-- Positive witness for `globalAscents`: `1` is a global ascent of `Equiv.swap (0 : Fin 4) 1`
(`[1, 0, 2, 3]`). -/
theorem exists_mem_globalAscents :
    ∃ (π : Perm (Fin 4)) (m : Fin 4), m ∈ globalAscents π ∧ m < Fin.last 3 :=
  ⟨Equiv.swap (0 : Fin 4) 1, 1, by decide⟩

/-- Negative witness for `globalAscents`: `0` is not a global ascent of `Equiv.swap (0 : Fin 4) 1`
(`[1, 0, 2, 3]`). -/
theorem exists_not_mem_globalAscents :
    ∃ (π : Perm (Fin 4)) (m : Fin 4), m ∉ globalAscents π :=
  ⟨Equiv.swap (0 : Fin 4) 1, 0, by decide⟩

/-- Positive witness for `weakDeficiencySet`: `1` is a weak deficiency of `Equiv.swap (0 : Fin 3) 1`
(`[1, 0, 2]`). -/
theorem exists_mem_weakDeficiencySet :
    ∃ (π : Perm (Fin 3)) (i : Fin 3), i ∈ weakDeficiencySet π :=
  ⟨Equiv.swap (0 : Fin 3) 1, 1, by decide⟩

/-- Negative witness for `weakDeficiencySet`: `0` is not a weak deficiency of
`Equiv.swap (0 : Fin 3) 1` (`[1, 0, 2]`). -/
theorem exists_not_mem_weakDeficiencySet :
    ∃ (π : Perm (Fin 3)) (i : Fin 3), i ∉ weakDeficiencySet π :=
  ⟨Equiv.swap (0 : Fin 3) 1, 0, by decide⟩

/-- Positive witness for `cycleMaxima`: `1` is a cycle maximum of `Equiv.swap (0 : Fin 3) 1`. -/
theorem exists_mem_cycleMaxima :
    ∃ (σ : Perm (Fin 3)) (v : Fin 3), v ∈ cycleMaxima σ ∧ v < Fin.last 2 :=
  ⟨Equiv.swap (0 : Fin 3) 1, 1, by decide⟩

/-- Negative witness for `cycleMaxima`: `0` is not a cycle maximum of `Equiv.swap (0 : Fin 3) 1`. -/
theorem exists_not_mem_cycleMaxima :
    ∃ (σ : Perm (Fin 3)) (v : Fin 3), v ∉ cycleMaxima σ :=
  ⟨Equiv.swap (0 : Fin 3) 1, 0, by decide⟩

/-- Positive witness for `leftToRightMaxValues`: `0` is a left-to-right maximum value of
`Equiv.swap (1 : Fin 3) 2` (`[0, 2, 1]`). -/
theorem exists_mem_leftToRightMaxValues :
    ∃ (π : Perm (Fin 3)) (v : Fin 3), v ∈ leftToRightMaxValues π ∧ v < Fin.last 2 :=
  ⟨Equiv.swap (1 : Fin 3) 2, 0, by decide⟩

/-- Negative witness for `leftToRightMaxValues`: `1` is not a left-to-right maximum value of
`Equiv.swap (1 : Fin 3) 2` (`[0, 2, 1]`). -/
theorem exists_not_mem_leftToRightMaxValues :
    ∃ (π : Perm (Fin 3)) (v : Fin 3), v ∉ leftToRightMaxValues π :=
  ⟨Equiv.swap (1 : Fin 3) 2, 1, by decide⟩

end Witnesses

end Papers.arxiv_2111_02973
